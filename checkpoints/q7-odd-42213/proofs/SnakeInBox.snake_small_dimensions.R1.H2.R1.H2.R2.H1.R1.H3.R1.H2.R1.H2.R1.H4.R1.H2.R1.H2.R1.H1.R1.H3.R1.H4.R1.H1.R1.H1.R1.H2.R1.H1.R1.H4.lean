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
private def s2753414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 15033172035) (lf 106113677861009) (lf 106113677861009)) (lf 69823350956091) (lf 12986944728738600452128)) (node (node (lf 110512261111943) (lf 3424627) (lf 110512261111943) (lf 110512261111943)) (lf 10920688686960707141640) (lf 127007486189767) (lf 893035)) (node (node (lf 99516339626131) (lf 10469269532) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 1712209) (lf 2056371)) (node (node (lf 981886983952621714) (lf 16912449571) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653869361651925158) (lf 6376087635) (lf 17114718431))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 29139809902597) (lf 123158724870216) (lf 29139809902597) (lf 29139809902597)) (lf 106115691372719) (lf 107598678058756990325784612)) (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (lf 385069) (lf 128106595147913) (lf 16980484301)) (node (node (lf 87421443301523) (lf 138548935098396) (lf 87421443301523) (lf 87421443301523)) (lf 11879686313) (lf 15101206673) (lf 16980549813)) (node (node (lf 8117414155484147122316) (lf 15771959336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 864792845495894168) (lf 53332555767837) (lf 3195139))) (node (node (node (lf 11074183301) (lf 3211609) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 125358687682646) (lf 125906229436549) (lf 125906229436549)) (lf 1441187619047702576) (lf 108203214782563847118798918)) (node (node (lf 927837191354310790) (lf 9664225296) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094009381) (lf 1925327) (lf 131407143362735)) (node (node (lf 6715326495144419672198) (lf 10604077086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170899) (lf 1761367) (lf 16577781975)) (node (node (lf 8191075032088930599054) (lf 139650057355316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738222026781) (lf 1135030266232520860) (lf 3293463))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 15435915366) (lf 96218610196615) (lf 96218610196615)) (lf 1630403) (lf 7047274569)) (node (node (lf 14161207443) (lf 98966247473176) (lf 14161207443) (lf 14161207443)) (lf 3288719375) (lf 15906480269) (lf 1007699)) (node (node (lf 828750302635262088) (lf 13422362659) (lf 828750302635262088) (lf 828750302635262088)) (lf 9002857884217955877012) (lf 5839167513) (lf 16846119099)) (node (node (lf 35736342700049) (lf 109964048269376) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187765) (lf 123710025162959) (lf 3457321)))) (node (node (node (node (lf 155655) (lf 3473719) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 15435874371) (lf 1335331) (lf 1335331)) (lf 35738356146207) (lf 15101304993)) (node (node (lf 110511187370117) (lf 3408249) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331913224) (lf 127007083520135) (lf 1941739)) (node (node (lf 99516339626117) (lf 100066027552796) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622097) (lf 15101206735) (lf 9224480056518695862450)) (node (node (lf 51131384602653) (lf 98967321215016) (lf 51131384602653) (lf 51131384602653)) (lf 9076653868811560468630) (lf 14832853147) (lf 17114833121))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 15772221512) (lf 55528894275589) (lf 55528894275589)) (lf 140200551866551) (lf 9003074085041039229124)) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (lf 1417379) (lf 1044945627757707400) (lf 9298226494919463764140)) (node (node (lf 100615985504407) (lf 92369580261406) (lf 100615985504407) (lf 100615985504407)) (lf 11879653521) (lf 5704933395) (lf 1040503)) (node (node (lf 52229017165851) (lf 105565196386356) (lf 52229017165851) (lf 52229017165851)) (lf 8254890043) (lf 68725718556701) (lf 3293443))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 138552827412566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421857) (lf 108203214782563297027211302)) (node (node (lf 7674638247921714299016) (lf 117657408552976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 1679437) (lf 15906513073)) (node (node (lf 88520954929301) (lf 11274616867) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 103367511432038389123694614) (lf 2056315)) (node (node (lf 1318945) (lf 109963377180726) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 69825498701915) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3539303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127004935774343) (lf 16912449643) (lf 127004935774343) (lf 127004935774343)) (lf 55531042054213) (lf 7047028777)) (node (node (lf 29139004465171) (lf 13087473688) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 5302181903) (lf 111830139851395718072385586)) (node (node (lf 10404369013426366930962) (lf 14362001443) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34638307581975) (lf 6510256201) (lf 14020088513050675347548)) (node (node (lf 88521357631633) (lf 125357211287616) (lf 88521357631633) (lf 88521357631633)) (lf 106115557138605) (lf 140202833862815) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 811043) (lf 1597547) (lf 811043) (lf 811043)) (lf 69823216705591) (lf 15504023779)) (node (node (lf 110512261177481) (lf 3506553) (lf 110512261177481) (lf 110512261177481)) (lf 128104984289447) (lf 7896134315035445444742) (lf 1941613)) (node (node (lf 30238247673875) (lf 109961632350236) (lf 30238247673875) (lf 30238247673875)) (lf 11215841098488869093392) (lf 14027432137) (lf 958517)) (node (node (lf 86322065875085) (lf 13087604776) (lf 86322065875085) (lf 86322065875085)) (lf 106115288719529) (lf 14698569883) (lf 17114603713))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 15033172052) (lf 95119098552453) (lf 95119098552453)) (lf 140200551833759) (lf 9003074083391570215076)) (node (node (lf 43432789811215) (lf 85771570872336) (lf 43432789811215) (lf 43432789811215)) (lf 1532079) (lf 745549) (lf 13503516619794991923246)) (node (node (lf 118209782161559) (lf 10603749406) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 14698569875) (lf 8523800679)) (node (node (lf 86441664369572614550798350) (lf 12080283700) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 16845873339) (lf 123709890977949) (lf 3416479))) (node (node (node (lf 4764917767) (lf 3342687) (lf 4764917767) (lf 4764917767)) (node (lf 30239321546759) (lf 15033262176) (lf 30239321546759) (lf 30239321546759)) (lf 12953559201) (lf 9076870068535266394278)) (node (node (lf 1204243) (lf 15771762704) (lf 1204243) (lf 1204243)) (lf 11611185293) (lf 14027432133) (lf 1071986469257216176)) (node (node (lf 101715094462601) (lf 12214255651) (lf 101715094462601) (lf 101715094462601)) (lf 11363716796102272647188) (lf 122609976533143) (lf 8523833435)) (node (node (lf 35736342749209) (lf 125356540198966) (lf 35736342749209) (lf 35736342749209)) (lf 35738221912093) (lf 69825364451359) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3162479) (lf 22541666230281) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 139654889193596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 112713432342661) (lf 15638257865)) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 14027448463) (lf 2007251)) (node (node (lf 102814874558611) (lf 15301640227) (lf 102814874558611) (lf 102814874558611)) (lf 11437512780695877238806) (lf 5704851481) (lf 2089087)) (node (node (lf 123705863954585) (lf 138551351017536) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971885) (lf 140202699579599) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 17046683715) (lf 1859747) (lf 1859747)) (lf 69823216672799) (lf 59930430971941)) (node (node (lf 7379454317793297612932) (lf 3375485) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560081976655523119240) (lf 40136939708425) (lf 13429788191944845393964)) (node (node (lf 30238650327059) (lf 125354795368476) (lf 30238650327059) (lf 30238650327059)) (lf 12953460911) (lf 14027432081) (lf 7852564565)) (node (node (lf 6936696433977169445004) (lf 123156577386536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288703129) (lf 68725987057755) (lf 1843393))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 125905424130181) (lf 1925204) (lf 125905424130181) (lf 125905424130181)) (lf 1581121) (lf 61029942616103)) (node (node (lf 113810124955783) (lf 92368640737296) (lf 113810124955783) (lf 113810124955783)) (lf 1053944579064430754) (lf 1794253) (lf 16040911023)) (node (node (lf 100615985488007) (lf 117658348077086) (lf 100615985488007) (lf 100615985488007)) (lf 3691405331) (lf 6241820693) (lf 7986667575)) (node (node (lf 87421577519247) (lf 126455917625396) (lf 87421577519247) (lf 87421577519247)) (lf 16845856923) (lf 139103322218653) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3391845) (lf 11208302727) (lf 11208302727)) (node (lf 56628540137479) (lf 126459138850916) (lf 56628540137479) (lf 56628540137479)) (lf 581699) (lf 9076870067985174806694)) (node (node (lf 10403094675) (lf 86871619387416) (lf 10403094675) (lf 10403094675)) (lf 15906218125) (lf 15906480325) (lf 958515)) (node (node (lf 720660063086346376) (lf 548899) (lf 720660063086346376) (lf 720660063086346376)) (lf 6936804533563976614036) (lf 1108003719927611542) (lf 16980599003)) (node (node (lf 35736342732825) (lf 138550679928886) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810925) (lf 105784551419033653416149022) (lf 3309863))) (node (node (node (lf 84122371432583) (lf 3342703) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 1026932878448541828) (lf 15638241449)) (node (node (lf 83417800140907063963435012) (lf 15771828248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 16040845519) (lf 2023635)) (node (node (lf 837756402579759250) (lf 876579) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107859607) (lf 598041) (lf 14093884496544365527102)) (node (node (lf 106113677893785) (lf 688195) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401632412) (lf 8265145767599913156766) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 15033983072) (lf 123705863905425) (lf 123705863905425)) (lf 35738356211759) (lf 15101321437)) (node (node (lf 84122371432581) (lf 3539315) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331929636) (lf 113812943986823) (lf 909419)) (node (node (lf 86321931657349) (lf 10940022812) (lf 86321931657349) (lf 86321931657349)) (lf 16040452239) (lf 123709085573321) (lf 1859795)) (node (node (lf 1286173) (lf 16912769148) (lf 1286173) (lf 1286173)) (lf 9076653869361651925142) (lf 104576584825608357357961242) (lf 17114587327))) (node (node (node (lf 873787397950718084) (lf 3227973) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 125357748158536) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 128108474179749)) (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (lf 385059) (lf 1044949476249747652) (lf 15906480301)) (node (node (lf 100615582834835) (lf 139648446742556) (lf 100615582834835) (lf 100615582834835)) (lf 12953460909) (lf 1728595) (lf 16443547829)) (node (node (lf 8117414157133615890572) (lf 138549740404776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 864792845361676440) (lf 68725987057741) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3293529) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 126458199326806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187619047702560) (lf 108203214782563847118798886)) (node (node (lf 1187857) (lf 13087408144) (lf 1187857) (lf 1187857)) (lf 7315234853) (lf 1794243) (lf 9372022478413690945710)) (node (node (lf 7896026205551422750854) (lf 15771877406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550856883) (lf 6376054807) (lf 16577781943)) (node (node (lf 8191210140627843104918) (lf 105565330604086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 1135028616763637916) (lf 3326231))) (node (node (node (lf 11208417415) (lf 3408231) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 15772467302) (lf 127005338443943) (lf 127005338443943)) (lf 1728707) (lf 7047274537)) (node (node (lf 14161240211) (lf 100065759117336) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 1269787) (lf 13423108168) (lf 1269787) (lf 1269787)) (lf 9002857885867424645268) (lf 794711) (lf 9372081034554964132026)) (node (node (lf 53330676293657) (lf 12885590080) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 140202833862871) (lf 3522857)))) (node (node (node (node (lf 286727) (lf 3506487) (lf 286727) (lf 286727)) (node (lf 303139) (lf 15436636262) (lf 303139) (lf 303139)) (lf 69823350956079) (lf 1013431976714698912)) (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (lf 92919941079177) (lf 127008023109831) (lf 1958123)) (node (node (lf 702645114753925252) (lf 105563585773596) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416605737) (lf 123709085573265) (lf 1024117)) (node (node (lf 85837127663781805736280084) (lf 100066832859176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719541) (lf 14967070931) (lf 17114833089))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 138551887888456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 9003074085041039229092)) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 1044949476249747592) (lf 1957999)) (node (node (lf 118208171548823) (lf 98966650126366) (lf 118208171548823) (lf 118208171548823)) (lf 12953460881) (lf 6107586579) (lf 974951)) (node (node (lf 34636831121431) (lf 12080144436) (lf 34636831121431) (lf 34636831121431)) (lf 94905178124558541550665754) (lf 68725718491165) (lf 3318163))) (node (node (node (lf 1543577607) (lf 3244383) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 12953575609) (lf 128108608413863)) (node (node (lf 7674638256168252850316) (lf 123154966773776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 6241755205) (lf 1908945)) (node (node (lf 101715094462613) (lf 11275624488) (lf 101715094462613) (lf 101715094462613)) (lf 11363464594523139899412) (lf 122609976631495) (lf 8523849851)) (node (node (lf 18144022470673) (lf 12214501430) (lf 18144022470673) (lf 18144022470673)) (lf 35738221977645) (lf 69825498701903) (lf 3490079))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 16913358972) (lf 100617059360903) (lf 100617059360903)) (lf 55531042021381) (lf 15638257893)) (node (node (lf 46732801122323) (lf 109961363914776) (lf 46732801122323) (lf 46732801122323)) (lf 4228243471) (lf 7449862223) (lf 2023669)) (node (node (lf 87421711769747) (lf 14362632278) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579116744491030) (lf 794709) (lf 14020088513050675347516)) (node (node (lf 123705863954589) (lf 126456722931776) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138589) (lf 140202699612375) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1925315) (lf 1351843) (lf 1351843)) (lf 69823216705567) (lf 8634112179769926238370)) (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (lf 101716168319113) (lf 8486430125394151096454) (lf 68726792429645)) (node (node (lf 47830433718291) (lf 10469670940) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 114912724066449) (lf 8389566565)) (node (node (lf 121506572230805) (lf 109962437656616) (lf 121506572230805) (lf 121506572230805)) (lf 106115288719513) (lf 16846119067) (lf 2072801))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 15301640276) (lf 125905692598437) (lf 125905692598437)) (lf 7084410014100092207262) (lf 9003074085041038983332)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (lf 1925295) (lf 12175328519692063703106) (lf 13503584176538449985582)) (node (node (lf 100615985488019) (lf 13087522846) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 981902380672499858) (lf 8523800663)) (node (node (lf 86441664369572614550765582) (lf 117659824472116) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12819325083) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (node (lf 56628540153895) (lf 15772418144) (lf 56628540153895) (lf 56628540153895)) (lf 12953526433) (lf 8781695141208057757862)) (node (node (lf 1543675923) (lf 138548129792016) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 14832771277) (lf 974965)) (node (node (lf 88520954912905) (lf 12215148598) (lf 88520954912905) (lf 88520954912905)) (lf 11363716799950764670996) (lf 1108007568553951430) (lf 8523833403)) (node (node (lf 35736342749201) (lf 126456051843126) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311917) (lf 69825364418639) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 125907571875973) (lf 15638257833)) (node (node (lf 29139004465157) (lf 125354526933016) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 14966972615) (lf 2007219)) (node (node (lf 120407060603027) (lf 15302156388) (lf 120407060603027) (lf 120407060603027)) (lf 11437512784544503480342) (lf 696345) (lf 14093884496544902529118)) (node (node (lf 123705863954577) (lf 139650862661696) (lf 123705863954577) (lf 123705863954577)) (lf 139100905971869) (lf 122609976598687) (lf 3244337)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (lf 69823216607263) (lf 57731139018789)) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (lf 8560118005452542083208) (lf 114912455614661) (lf 16980484325)) (node (node (lf 30238650327047) (lf 126454307012636) (lf 30238650327047) (lf 30238650327047)) (lf 11879702673) (lf 15101206729) (lf 7852564533)) (node (node (lf 8117288054694580748428) (lf 125355600674856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101716973658265) (lf 68725718605909) (lf 139654889996480))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 16912449620) (lf 99517413499013) (lf 99517413499013)) (lf 35738356260913) (lf 61029808365639)) (node (node (lf 927828394321764486) (lf 98965710602256) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288703013) (lf 1925325) (lf 17114718383)) (node (node (lf 118208171532423) (lf 123155906297886) (lf 118208171532423) (lf 118208171532423)) (lf 92484965266054652776169490) (lf 5704818709) (lf 17114783975)) (node (node (lf 122606218043535) (lf 12080472116) (lf 122606218043535) (lf 122606218043535)) (lf 9224227824150620029082) (lf 139103053652125) (lf 3211543))) (node (node (node (lf 13355786375) (lf 3424613) (lf 13355786375) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 15772450916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 680003) (lf 1908841)) (node (node (lf 12013707411) (lf 10200834072) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 13758931085) (lf 1007735)) (node (node (lf 828750302635278484) (lf 1597475) (lf 828750302635278484) (lf 828750302635278484)) (lf 9002857885867424759972) (lf 1108007568553853078) (lf 16980598971)) (node (node (lf 35736342732817) (lf 139650191573046) (lf 35736342732817) (lf 35736342732817)) (lf 68723570810909) (lf 123710025195735) (lf 3375401))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (lf 26940786663461) (lf 1630279) (lf 128108474212521)) (node (node (lf 83418980732527781374738436) (lf 138548666662936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745419407) (lf 14966972559) (lf 2023603)) (node (node (lf 981871590655615122) (lf 1925155) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 12691792315561036808216) (lf 14093884494345342271550)) (node (node (lf 123705863938201) (lf 1597524) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 9371954918371161129118) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 15301640259) (lf 123708011454617) (lf 123708011454617)) (lf 35738356211743) (lf 15101321377)) (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (lf 10920940888539839889416) (lf 127008023060679) (lf 876643)) (node (node (lf 99516339658901) (lf 92369446043676) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 14027448521) (lf 1859763)) (node (node (lf 33537051025429) (lf 17046683683) (lf 33537051025429) (lf 33537051025429)) (lf 9076626847213796245654) (lf 14967087323) (lf 9408965512754617893054))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 55528088969221) (lf 126457259802696) (lf 55528088969221) (lf 55528088969221)) (lf 140200686117039) (lf 130307497435301)) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318609442) (lf 936859236700815496) (lf 139104127590605)) (node (node (lf 118207768879251) (lf 10603487262) (lf 118207768879251) (lf 118207768879251)) (lf 11879686289) (lf 5839167571) (lf 138554908639412)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 4228358203) (lf 68725987057693) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 14362173526) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1441187619047604256) (lf 108203214755541699262988326)) (node (node (lf 6493974569610265067656) (lf 109960827043856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315365933) (lf 1925339) (lf 1958125)) (node (node (lf 1253401) (lf 138549069316126) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 47834326425623) (lf 16577650871)) (node (node (lf 8191210140627843072142) (lf 12214362166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 33539064504349) (lf 1135030266232406172) (lf 3522841))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (node (lf 100616656707719) (lf 138553901154406) (lf 100616656707719) (lf 100616656707719)) (lf 1859779) (lf 7047258185)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 6375989319) (lf 811059)) (node (node (lf 32437673631771) (lf 688163) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 712777) (lf 2072701)) (node (node (lf 53330676293649) (lf 117660629778496) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021045) (lf 123710025162911) (lf 3162411)))) (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 319523) (lf 876611) (lf 319523) (lf 319523)) (lf 69823350956063) (lf 1859683)) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 101716705222823) (lf 118211393151111) (lf 1925347)) (node (node (lf 810733704834072708) (lf 10469531676) (lf 810733704834072708) (lf 810733704834072708)) (lf 26941055115281) (lf 14027448465) (lf 958565)) (node (node (lf 85837127663781805736280076) (lf 105564391079976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 101717107974313) (lf 16846151899) (lf 2089185))) (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 139651399532616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015642808479) (lf 8707908163813707907236)) (node (node (lf 918828892453732493) (lf 3539327) (lf 918828892453732493) (lf 918828892453732493)) (lf 1925293) (lf 1044949476249731208) (lf 69826438291535)) (node (node (lf 100615582834823) (lf 100066161770526) (lf 100615582834823) (lf 100615582834823)) (lf 7084346957107568115856) (lf 14698602707) (lf 974935)) (node (node (lf 52229017165847) (lf 13087703092) (lf 52229017165847) (lf 52229017165847)) (lf 12819341499) (lf 105180088500219139439820828) (lf 3326211))) (node (node (node (lf 4764803079) (lf 3293535) (lf 4764803079) (lf 4764803079)) (node (lf 30239724216359) (lf 125359358771296) (lf 30239724216359) (lf 30239724216359)) (lf 12953575585) (lf 131407143297191)) (node (node (lf 7674638256168252850312) (lf 125353990062096) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 7315497029) (lf 1908913)) (node (node (lf 88520954929289) (lf 12080021539) (lf 88520954929289) (lf 88520954929289)) (lf 11363716799950764785700) (lf 118211661586583) (lf 8389615707)) (node (node (lf 35736342749213) (lf 117659958689846) (lf 35736342749213) (lf 35736342749213)) (lf 35738221977629) (lf 69825498701855) (lf 3522847))) (node (node (node (lf 22541666164743) (lf 3309933) (lf 22541666164743) (lf 22541666164743)) (node (lf 127005875364007) (lf 17046683755) (lf 127005875364007) (lf 127005875364007)) (lf 97926090784102505085681668) (lf 128108608659657)) (node (node (lf 29139004497941) (lf 10201235480) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 14027448519) (lf 2056437)) (node (node (lf 102815008792731) (lf 15033172003) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503578662) (lf 6510256153) (lf 14020088513050675216444)) (node (node (lf 88521357598865) (lf 12885778496) (lf 88521357598865) (lf 88521357598865)) (lf 139101174472885) (lf 122610245099679) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 16912449603) (lf 1368227) (lf 1368227)) (lf 34638307647519) (lf 1876069)) (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 8486466157489704943750) (lf 68726792429613)) (node (node (lf 30238650343447) (lf 117658213859356) (lf 30238650343447) (lf 30238650343447)) (lf 97318524493969) (lf 15101206733) (lf 8389566549)) (node (node (lf 103914386186381) (lf 11274977320) (lf 103914386186381) (lf 103914386186381)) (lf 101717107875993) (lf 9224371956933029675162) (lf 2072769))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 15435874388) (lf 99517145063557) (lf 99517145063557)) (lf 9371810785588751548590) (lf 1892455)) (node (node (lf 96217938927759) (lf 9663963152) (lf 96217938927759) (lf 96217938927759)) (lf 1532067) (lf 1695949) (lf 17114718439)) (node (node (lf 118208171532435) (lf 109961766567966) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 6241820755) (lf 8523800631)) (node (node (lf 122606352326811) (lf 123157382692916) (lf 122606352326811) (lf 122606352326811)) (lf 16845889723) (lf 139103322218701) (lf 3383707))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 56627600613383) (lf 138553498501216) (lf 56627600613383) (lf 56627600613383)) (lf 1597507) (lf 9076843046387410583718)) (node (node (lf 3422740499) (lf 139647641436176) (lf 3422740499) (lf 3422740499)) (lf 12684992653) (lf 15906513101) (lf 1007733)) (node (node (lf 101715094446217) (lf 12885426211) (lf 101715094446217) (lf 101715094446217)) (lf 103916265447589) (lf 999917328870719638) (lf 8255135803)) (node (node (lf 53328528793617) (lf 12214689846) (lf 53328528793617) (lf 53328528793617)) (lf 68723839311901) (lf 69825364418591) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 40134926082057) (lf 40134926082057)) (lf 8486322021408760414342) (lf 125907840311429) (lf 128108608430249)) (node (node (lf 46732801187861) (lf 126454038577176) (lf 46732801187861) (lf 46732801187861)) (lf 11879702671) (lf 16040714439) (lf 2056439)) (node (node (lf 120409073885339) (lf 15435874339) (lf 120409073885339) (lf 120409073885339)) (lf 101717107957927) (lf 794697) (lf 14093884496544902529086)) (node (node (lf 123708011454623) (lf 13422362691) (lf 123708011454623) (lf 123708011454623)) (lf 139100905906333) (lf 140202699579551) (lf 3227955)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 13422461000) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405495) (lf 107598678076773038304280644)) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (lf 8560118009301034123400) (lf 110514274869385) (lf 15906676941)) (node (node (lf 47832447049751) (lf 10469859356) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 123709085524113) (lf 7852433461)) (node (node (lf 8117414157133615939732) (lf 126455112319016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 68725718605853) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 17046683732) (lf 125906229502117) (lf 125906229502117)) (lf 35738356162593) (lf 61029808365607)) (node (node (lf 927837190414786694) (lf 100065222246416) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 1695939) (lf 140203773452495)) (node (node (lf 118209782210711) (lf 125354929586206) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 51132995510293) (lf 17114783959)) (node (node (lf 122608365592719) (lf 15772057652) (lf 122608365592719) (lf 122608365592719)) (lf 1548349) (lf 1135030266232520908) (lf 3227927))) (node (node (node (lf 10134610055) (lf 3457381) (lf 10134610055) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 138553766936676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 811075) (lf 7047274597)) (node (node (lf 14161191059) (lf 10939990040) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 15906611405) (lf 974899)) (node (node (lf 828746454143238280) (lf 1335363) (lf 828746454143238280) (lf 828746454143238280)) (lf 9002857885867424759956) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 53328528777233) (lf 12885450816) (lf 53328528777233) (lf 53328528777233)) (lf 68723570745373) (lf 140202833862875) (lf 3408169))) (node (node (node (lf 92919001325703) (lf 3359091) (lf 92919001325703) (lf 92919001325703)) (lf 57727112241189) (lf 98530627489893313900199942) (lf 15638012073)) (node (node (lf 86321931657363) (lf 139648178307096) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 16040714383) (lf 2056419)) (node (node (lf 981886983952629915) (lf 1335403) (lf 981886983952629915) (lf 981886983952629915)) (lf 135802505322663) (lf 1794139) (lf 115457101795695841518534718)) (node (node (lf 106113677893777) (lf 14362001475) (lf 106113677893777) (lf 106113677893777)) (lf 35738356244535) (lf 1843297) (lf 3473717))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 8265006124671624773776) (lf 15302418532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956087) (lf 123709890896033)) (node (node (lf 92919001325701) (lf 3375481) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331929608) (lf 118210990497927) (lf 1007723)) (node (node (lf 99516071190661) (lf 98966515908636) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622121) (lf 114912858284177) (lf 1728691)) (node (node (lf 51129505521685) (lf 17046986878) (lf 51129505521685) (lf 51129505521685)) (lf 9076653869361651826838) (lf 16846135515) (lf 2089213))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 13422649416) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 134705543946405)) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (lf 1433773) (lf 8560226109437932765320) (lf 139104127590573)) (node (node (lf 87421443301511) (lf 10940039198) (lf 87421443301511) (lf 87421443301511)) (lf 12953460905) (lf 6107603027) (lf 2023543)) (node (node (lf 18144022454295) (lf 100067638165556) (lf 18144022454295) (lf 18144022454295)) (lf 4094124083) (lf 68725718556749) (lf 3260675))) (node (node (node (lf 7231862348606289805445) (lf 3178845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 15772336214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187618913386528) (lf 108203214782563847118569510)) (node (node (lf 7674566190327676371080) (lf 9664364560) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 1053962173398220994) (lf 16040730801)) (node (node (lf 10330320810210796666888) (lf 139648580960286) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824083) (lf 52232641372183) (lf 206716105818216)) (node (node (lf 8191210140077751713934) (lf 13087719478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723570860085) (lf 1826911) (lf 3244315))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 139653412798566) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 7047258153)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 3154436111) (lf 7449731143) (lf 679987)) (node (node (lf 50029859676187) (lf 1335380) (lf 50029859676187) (lf 50029859676187)) (lf 34638307680295) (lf 712729) (lf 68726792364093)) (node (node (lf 88521357631641) (lf 123158187999296) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021021) (lf 123710025097375) (lf 3195179)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 417827) (lf 1925187) (lf 417827) (lf 417827)) (lf 34638576148511) (lf 6913040483)) (node (node (lf 110511187435657) (lf 3473785) (lf 110511187435657) (lf 110511187435657)) (lf 97318121824393) (lf 127008023044231) (lf 2056427)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 123709085556937) (lf 958549)) (node (node (lf 85837127663781805736230924) (lf 11274838056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 101717107974297) (lf 14967070875) (lf 2089153))) (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 14362001492) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 9003056068993060733092)) (node (node (lf 918828892453707908) (lf 83572547584016) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433763) (lf 647245) (lf 69826438291503)) (node (node (lf 118207768879239) (lf 105563719991326) (lf 118207768879239) (lf 118207768879239)) (lf 1466419) (lf 14430134419) (lf 974903)) (node (node (lf 86441664369572614550798358) (lf 109963242962996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12685107355) (lf 139103322218715) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 56628003282983) (lf 126458870415456) (lf 56628003282983) (lf 56628003282983)) (lf 12953559225) (lf 9076870068535266394310)) (node (node (lf 7674638256168252833928) (lf 126453501706256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992677) (lf 7315628109) (lf 1712305)) (node (node (lf 101715631349911) (lf 12080930868) (lf 101715631349911) (lf 101715631349911)) (lf 11363716799950764785684) (lf 135804653068487) (lf 8389615675)) (node (node (lf 53328528793629) (lf 123157516910646) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311925) (lf 69825364451415) (lf 3178789))) (node (node (node (lf 22541666164741) (lf 3342701) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875298439) (lf 17047576702) (lf 127005875298439) (lf 127005875298439)) (lf 125907840344261) (lf 128108608659625)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (lf 91277957943850287122137102) (lf 14966989007) (lf 2007267)) (node (node (lf 120407194837147) (lf 15033720928) (lf 120407194837147) (lf 120407194837147)) (lf 11437512784544503578646) (lf 696393) (lf 9335178535360133824700)) (node (node (lf 106113677910169) (lf 15772155968) (lf 106113677910169) (lf 106113677910169)) (lf 103915996946589) (lf 140202699612319) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (lf 69823216672815) (lf 57731139264549)) (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 1646665) (lf 13429720636300764741676)) (node (node (lf 47832447000599) (lf 123155772080156) (lf 47832447000599) (lf 47832447000599)) (lf 11879702697) (lf 123709085556881) (lf 8389566517)) (node (node (lf 121506572181645) (lf 117659019165736) (lf 121506572181645) (lf 121506572181645)) (lf 106115288703145) (lf 1810525) (lf 16980385985))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 876628) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751483038) (lf 57731273482279)) (node (node (lf 113810124972175) (lf 10939924496) (lf 113810124972175) (lf 113810124972175)) (lf 1925307) (lf 1679555) (lf 16040911055)) (node (node (lf 118209782145171) (lf 10603888670) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 5704933397) (lf 7986798647)) (node (node (lf 122608365609119) (lf 125356405981236) (lf 122608365609119) (lf 122608365609119)) (lf 12550824091) (lf 123709890863261) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 56628540203047) (lf 139653010145376) (lf 56628540203047) (lf 56628540203047)) (lf 565315) (lf 9076870068535266164902)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 14832738501) (lf 958563)) (node (node (lf 6789122479188201341064) (lf 12886237248) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 1108007568553951382) (lf 17114833147)) (node (node (lf 53330676293663) (lf 15772074038) (lf 53330676293663) (lf 53330676293663)) (lf 33538661785629) (lf 69825364353055) (lf 3227943))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486322024707295297670) (lf 918844288368394372) (lf 15638241481)) (node (node (lf 46732801122309) (lf 10201423896) (lf 46732801122309) (lf 46732801122309)) (lf 16040468655) (lf 13893165199) (lf 2023651)) (node (node (lf 120407194820755) (lf 15436374118) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091751) (lf 794649) (lf 14093884496544902398014)) (node (node (lf 88521223381137) (lf 13423370312) (lf 88521223381137) (lf 88521223381137)) (lf 9298023808194401697964) (lf 140202699514015) (lf 3375413)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 117661166649416) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 107598678076773038304280612)) (node (node (lf 86321394720901) (lf 3441021) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034107016) (lf 114912455614601) (lf 15906676909)) (node (node (lf 84023517438318590189256710) (lf 15771861020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318390276241) (lf 14027399313) (lf 16980549861)) (node (node (lf 8117414157133615939724) (lf 11275165736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 864792845495992488) (lf 68725987057749) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 123159664394326) (lf 125905692565637) (lf 125905692565637)) (lf 11806208975238779502624) (lf 61029808136231)) (node (node (lf 927837191354318991) (lf 105562780467216) (lf 927837191354318991) (lf 927837191354318991)) (lf 7315267629) (lf 1794255) (lf 140203773452463)) (node (node (lf 118209782145159) (lf 126454441230366) (lf 118209782145159) (lf 118209782145159)) (lf 12550840499) (lf 102762974726246480931749908) (lf 17114783927)) (node (node (lf 7010483411371519295630) (lf 138550545711156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738222026805) (lf 1008927827197264028) (lf 3277079))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (node (lf 100617059377319) (lf 139653278580836) (lf 100617059377319) (lf 100617059377319)) (lf 1614019) (lf 57731273498665)) (node (node (lf 10403111059) (lf 92369177608216) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 14832738445) (lf 1007715)) (node (node (lf 828750302635278472) (lf 1597603) (lf 828750302635278472) (lf 828750302635278472)) (lf 9002839869819446395028) (lf 712789) (lf 17114816699)) (node (node (lf 53330676293661) (lf 13087801408) (lf 53330676293661) (lf 53330676293661)) (lf 95509714830349899919622172) (lf 123710025195679) (lf 3424553))) (node (node (node (lf 110511187370119) (lf 3391859) (lf 110511187370119) (lf 110511187370119)) (lf 57727649128487) (lf 118211393167559) (lf 1925227)) (node (node (lf 99516071190675) (lf 86871887822876) (lf 99516071190675) (lf 99516071190675)) (lf 12819226767) (lf 8781650092566125265038) (lf 2056403)) (node (node (lf 981886983818403986) (lf 1925283) (lf 981886983818403986) (lf 981886983818403986)) (lf 7010591510958326464662) (lf 6376104027) (lf 17114816735)) (node (node (lf 123705863938193) (lf 14362894422) (lf 123705863938193) (lf 123705863938193)) (lf 35738356244511) (lf 6510321697) (lf 3506485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ce0e684050885 0x29d62ba856b1439 0x29de51785631461 0x29e62b5855f147d) (w 0x1bec1c34a7794ee 0x1bcc1b1437f86fe 0x8ec1f7835986b2 0xcf41c143638212)) (q (w 0x42411a8358870f 0x29f63a5877694f7 0xae253fc7350832 0x216220fc41f084a) (w 0x17c42a94425913a 0x1b941b848598e7a 0x229c4014a818c8a 0x2a162e68a7e9507))) (q (q (w 0x682543c89d1135 0x18ca544c4db09ae 0xdb2316c62d0dde 0x8b41528417049a) (w 0x1e7c3d287cf0fd2 0x1cd4007879d0f46 0x1bec38286508c67 0x68c1d781809517)) (q (w 0x1b8c1b74a8d8336 0x131a548c777151f 0xdba549c5e70bbe 0x2a5e08e8a958662) (w 0x4ac54cc73d0aad 0x2a7645388a49537 0x2a7e3b687771132 0x2a860b581010331)))) (q (q (q (w 0x2a8e09081270045 0x15562aa86f90ab5 0x28ca552c5e108fe 0x57a553ca3b0d36) (w 0x7bc0af4aa983e2 0x2ab630786409557 0x2abe45288a7110d 0x20c2558c89d1031)) (q (w 0x7bc49d4ab3912e 0xe740af8ab5840a 0x1ed443e86e8956f 0x1fee44687fa90fb) (w 0x279a55cc6d70e8d 0x24ba55bc999156e 0x57c55b820503e2 0x1a62438068956f))) (q (q (w 0x2aee1b68a830fed 0x2af639f84310705 0x18a241cc89d1071 0x19ec3144abf8d36) (w 0x2b0e3da87f69583 0x12143a082670ca9 0x27844f589c3158b 0x237a563c9e5131a)) (q (w 0x23d447788eb158a 0x215c42a4ac591c6 0x2b2655887f890ab 0x2784563867513d5) (w 0x19d45624ac7931a 0x2b1647a88eb11be 0x155a565c4850ab1 0x121c2ad4acd8bca))))) (q (q (q (q (w 0xae22adc73d0bea 0x84c117823714b6 0x2b462438554959f 0x2b42569c4070eed) (w 0x229c40b4ad58bc6 0x2b6632e8a4c95af 0x14fa56dc51b0955 0x7e447f4add8e1e)) (q (w 0x2b86541881695bf 0x47a571c6fb06b9 0xc7415c47bb8f76 0xbac173836c95cb) (w 0xbae401836c85cf 0xd2a573c33106a1 0x15521a5c3530db2 0x1eac3e043538bea))) (q (q (w 0x1fb442788348f57 0xe123e0c2a50966 0xd041ae4ae984ca 0x2bb6243802295d7) (w 0x1fbe15287af0fdd 0x222255dcabb15cd 0x2aea577c7f9113a 0xe0a55dc3310e5e)) (q (w 0x19c14d4af18e7e 0x2bd6372862095e7 0x1ef254dc5f51535 0x4144d847bd910a) (w 0xe544d34af79226 0xe3c4c54af99312 0x12aa57ccaf90736 0x1f0a57dc4a909a2)))) (q (q (q (w 0xb1c15c47c38f5e 0x2bfe44e87f895fb 0x2c064cf839513a9 0x2c0e41e88570ffd) (w 0xd72582c58f0bf5 0x97c1bf4b0787e6 0x10a621482b89613 0x111456bcad71149)) (q (w 0x20f642b883c9617 0x2c364da82051351 0x278a576c46115d9 0xa7a587ca31040a) (w 0x7e44f34b11864e 0x79c49d4b1383f6 0x85414d4b1583f6 0x22344454b178426))) (q (q (w 0x1d1c58dc81b1633 0x2b4258fc445163b 0x17942aa4b218bb6 0x218645388609647) (w 0xe12592c7510eed 0x6fa593c6f90e0e 0x1cfc1c24b2981b2 0x1fb63f682a49657)) (q (w 0xa72596c0fd02b1 0x1b0a597c67504d2 0x5cc2ca4b3189ea 0x8bc14f4b338a62) (w 0x1ec4402431d863a 0x2b9c19887f906de 0x58259ac72f0e22 0x8a59bc1f9020a)))))) (q (q (q (q (q (w 0x494499c9271266 0x24e259cc12b025e 0x2ce44b589ff1546 0x259c55189369677) (w 0x1d141c24aa393f6 0x85410b8953167b 0xcf43908b06967f 0x19f4193829c960f)) (q (w 0x122c2408a1e9683 0x2d1657084429687 0x227a5a3c7fb113d 0x2d1c3b64b49911a) (w 0x1db25a6c34b1697 0x161c3844b4f8b4a 0x2d4604781588b0f 0x1d8a5a9c08f02bd))) (q (q (w 0xacc158858d0efe 0x29cc570836a8b1b 0x2a0c44c477f880a 0x110c2ff876c96ab) (w 0x200c45388171132 0x1d2c203873506da 0x1db45aa836c8bff 0x200e3a584070e6a)) (q (w 0xdb25aac6dd0699 0x2d141b64b57880e 0x26525a2c735080e 0x226a2b4c9930ad2) (w 0x2d662218ab19562 0x206a5adc10302c1 0x20fa5aec7df111a 0x152640685490f66)))) (q (q (q (w 0x12b241fc7610e11 0x2d2c1a64b5f8a22 0x2d8e0eb88d896c3 0x2d962598ab310e5) (w 0x86c1414b678d62 0x75c206844496d3 0x22ac446880696d7 0x2db63bb836d100f)) (q (w 0x1fa45b7c8850f45 0xfc415c4b71801e 0x1f7e44687de87e3 0x20ca1f8c3e507e1) (w 0x2dbe259800f16de 0x187a5b9c3310699 0x16cc2ca4b758dbe 0x1a943144b7782de))) (q (q (w 0x2dee198836c96f3 0xfd415c4b7d8e6a 0x88c31043e787ce 0x7041d9843487eb) (w 0x1ebc3d64b7f838a 0x1ebe1a080e48f5b 0xd7421382cf0571 0x2e0619e838706be)) (q (w 0x12b25c1c3430e11 0x4045754b85810a 0x2df62038b7c95d7 0x1c225c3c40716d9) (w 0x10645b64b898eb2 0x2e2e3a587350b9a 0x1db25c6c8990ed9 0x2b242214b8f96b2))))) (q (q (q (q (w 0x2a5a5c9c34f1723 0xa341384a978e72 0x1d7c15c4b9585e2 0x2e5e558876a8ebf) (w 0x241a3e2c7b30f89 0x1e8c00740ef81de 0x1ed417547a38f4a 0x1e960b681c285d7)) (q (w 0x1da23dac52d107d 0xcf41ad4b99899a 0x2e7619e89bc9737 0x20323f1c7b30fc5) (w 0x98c15c480d8f66 0x1ece3d98800973f 0xa92400cb710549 0x1b941b647e98fd2))) (q (q (w 0x20ce41984b296e3 0xae25d0c3e10571 0x18aa5d1c3ef07c6 0x10943ee4ba58d36) (w 0x2ea6167835c974f 0x3ba5abc73516ad 0x1a9c31540ef81e2 0x2eae37187768d4f)) (q (w 0x1e763cf879d001d 0x1d7a3cfc87b0fc1 0x5bc263475f8d1e 0x1ce420283728fc3) (w 0x2da65b4862e975b 0xdaa5cac2151729 0xdc21b5c3730dba 0x1b645c743738662)))) (q (q (q (w 0x2e3e3a58b45080e 0x155a5d7c4310f09 0x32a5d8c10f0b8e 0x1b8c3b64bb38142) (w 0x226c5dbc34f176b 0xe0a3d8c7b10ff2 0xc9406547f9865e 0x2ee60b580e49137)) (q (w 0x1c5c45087ff176d 0x228604180c68fff 0x56a5c3c735170d 0x3640e04bbb83ce) (w 0x2efe2028b7a977b 0x1c225c8cb910699 0x1c221dcc3b9076e 0x2acc424458d8b1a))) (q (q (w 0xbec06248498966 0x228604f88a09567 0x2f25e0c3af07ed 0x24c0b04bc385f6) (w 0x2f1e1878446978b 0x2e825e4c3db1215 0x2b841b54ba187d2 0x13dc3f04bcb888a)) (q (w 0x118454981c50386 0x2a4e2f2860a8fc3 0x2f3631784d90c55 0xa0a5e7c4ed0c15) (w 0x7642234bd18fc6 0x14bc3844bd387aa 0x1754206877697ab 0x2f6617d80c097af))))))) (q (q (q (q (q (q (w 0x1df632086df0ef9 0x1f025edc0b50199 0x10da5eec16502ce 0xae25efc2a70556) (w 0x2d2442d4be18d7e 0x176c2a9485b8ed6 0x14bc2ac4be38a5a 0x2f9e3a2813717cb)) (q (w 0x2fa603280670709 0x2fae35686af0f81 0x19425f6c51b0959 0xbe41394bef8c22) (w 0x1c1c593838317e3 0x2fd602c815e97e7 0xe141c18be917e1 0xd7a5f8c1310ab2))) (q (q (w 0x2fde0838161006e 0x22925fcc5d514fd 0x21ec43348a59586 0x2b0e0988b3e90cf) (w 0x2245ad4bf197e2 0x2ff61fd8a7c97f7 0x4c42ac864b0709 0x217643d885c97ff)) (q (w 0x30060af803502b5 0x1912445cb491115 0x5b41dd4b4988f6 0xd401b83589807) (w 0x19a43318a24980b 0x1c2c3878a3a980f 0xdec03182709813 0xbcc57e4c0b85f2)))) (q (q (q (w 0x303602d865495fb 0x303e377870506b5 0x3046377870506bd 0x3a609c4e1015d) (w 0x26c5ee47ad8f5a 0x2f760e5818b031e 0x155260ac5db0aa9 0x1d0432a4c178bc6)) (q (w 0xe1260cc6110cd6 0x9bc1c24c1b80b2 0x307e05a81c4983b 0x10a2610c3ad086d) (w 0x16a43b64429885e 0x309615883f89847 0x309e391824106bd 0xcf41c382f90709))) (q (q (w 0x1bd43ad82b91853 0x30b630786429857 0x3082617c743070d 0x12aa618c3871852) (w 0x2ea41af4c338912 0x30d62f18a989753 0x1c2261bc79313e1 0x207c40e4c398762)) (q (w 0xdfc17d81c4903b 0x10a41c34c3b885a 0x30fe3078644987b 0xd746148b811861) (w 0x1cfc61e4b81867a 0x31063a5876c987b 0x310e28d86710955 0x31602c805f0189))))) (q (q (q (q (w 0x311600c80110215 0x2b0a432c88d10c9 0x11bc3144ac386ca 0x18443274c478d3a) (w 0x1f3640f87cc9893 0x310a625c74b0ee9 0x1d2c5eb4c4d8912 0x27641ea890897af)) (q (w 0x29941ea891a989f 0x28ac1ea891098a3 0xcf40948abc98a7 0x2f6602f8bd898ab) (w 0x302a5e1c05f1785 0x85413a4c0b842a 0x1d8e347876284eb 0x1252361c68b0d85))) (q (q (w 0x1184249449588c2 0x184e23286128927 0x14ca248c4610921 0x117c23c453388c6) (w 0x11de22f847688f3 0x9da138c21504e1 0x8541394277842a 0x1aa634486a884e7)) (q (w 0x90a123c213048d 0x84c12442438426 0x91610982448493 0x3152598c68b1661) (w 0x84c57e4c55871e 0x1a66340869895fb 0x96a34bc6810d2d 0x83412e425b841a)))) (q (q (q (w 0xcee107833a84bb 0x8aa23ec45908f9 0x1a0c359422b8416 0x11b622b846c8d67) (w 0x8b2358c6830d61 0x1c44573422d8416 0x156e09d855a95cf 0x2cba59bc399166d)) (q (w 0xe5c18e4b2f8102 0x1a9e38f86a6863b 0x1dda450c1f71141 0x1cd45694c578e52) (w 0x2aee3888aba95a7 0x2f5a5d6c11d1759 0x7ac3f04bd78e66 0x2fce37c8bf28fc3))) (q (q (w 0x2ffa5b6c73516d9 0x1cc43be4bff8e82 0x2fae3418bea8efb 0x18ca5f8c36517e1) (w 0x1ea400746338416 0x1e863d0800e8f53 0xa92007c7a7001d 0x1f9c15247a78fca)) (q (w 0xa963f582a48fcb 0xcea177c7f105dd 0x203c1d5433b8fea 0x1fae40883aa8fcf) (w 0x12ca1d5c8130755 0x20c425947f1905e 0x203e41a84b28feb 0x160a259c8370965)))))) (q (q (q (q (q (w 0x21fc3744583908a 0x204e44086e89023 0x1f9a374c8830dd1 0x22743f547e7914e) (w 0x160e44e85828fd7 0xbba408c89d1021 0x223440942ef90f6 0x1f2e42b87ca9027)) (q (w 0xeaa3e4c81f0f91 0x225443843ab903e 0x1e9e44a87a6903f 0x1e823f8c8950fe1) (w 0x225c3f247a1912e 0x1fd644b87f48fcb 0x1f5a3e8c8850fa1 0x221441147d7910a))) (q (q (w 0x20a644288289047 0x3a19dc8850675 0x21dc152400f90ee 0x20964278824854b) (w 0x210a415c84f1055 0x213c426482f909e 0x1ea642787a89063 0x8a407c84f101d)) (q (w 0x12f401148359426 0x118e2318022897b 0x8a22fc45f0045 0x2844011483792b6) (w 0x115622a80229087 0x8a230c4610045 0x12dc011446588ca 0x130e2618022896f)))) (q (q (q (w 0x8a422c9910045 0x27dc011484d940e 0x215e4fd8022909f 0x8a438c9df0045) (w 0x286c0114877942e 0x21fe4ff802290f7 0x8a440c9c70045 0x23a401148839416)) (q (w 0x22365018022910b 0x8a44ac9ad0045 0x243c01148979186 0x8601084c68047) (w 0x131a44ec95f098d 0x742634017802e 0x131e4bf889c803b 0x184a41ac97f1069))) (q (q (w 0x82441b46138432 0x210e4be8842906f 0x119222ac95d08a9 0x252c42244658432) (w 0x21364b9884c908b 0x215a427c963109d 0x255c438485792ce 0x21de4c1887690e3)) (q (w 0x21fa43dc98710f5 0x254c440487f92d6 0x220e4bb88829103 0x2232442c8dd1109) (w 0x253c44a488d92de 0x225e45b8896912b 0x2fc2011c9030045 0x1b941a8489d8e8a))))) (q (q (q (q (w 0x22de58e8446914f 0x230e1118af50699 0x3132474c40d163d 0xf3c490490f80fe) (w 0x199c5114953879a 0xccc400495b8cd2 0xd2c1a78221066a 0x2ea401b824692bf)) (q (w 0x1094461499186be 0x12b2461c71b15fe 0x26b633b851b08e6 0x99c4e3c7430ca9) (w 0x22b4406836e93bf 0x474198841917f2 0x1a7c1fc49f78e5a 0xd641af862b067e))) (q (q (w 0x19e411b87231822 0xa6c163824893f7 0x27fe1348675165e 0xcc43a38aef069d) (w 0x281e2148af09407 0x22da505cb1b0885 0x282c3a34a11879a 0x12aa509c40d1417)) (q (w 0x287250bc51b0cfa 0x1f0250dc55f0aca 0x188434082bf099a 0x10144ed4af58c3e) (w 0x2c745394b1f881a 0x2cbe11a835e963b 0x2fc6516866514bd 0x2fe649e86651269)))) (q (q (q (w 0x31364e886651391 0x316651986651439 0x316e1e783d5120d 0x3176593826508c5) (w 0x317e385870d14b9 0x31863868711136d 0x318e52e86651455 0x2a2e35a86731515)) (q (w 0x319609681231129 0x1d1409f80c50709 0x319e3558774818b 0x11b2634c04106b5) (w 0x149c5b748219042 0x9544004b6f8a52 0x17245924c6b849e 0x31b60808856964b))) (q (q (w 0x30b2637c6ff0ab1 0x135c23c4c7184a6 0x300e19f8c0298e7 0x31d6106820b0505) (w 0x1d642f6852d16ed 0x14bc09a80e496ef 0x31de080816b0682 0x446088833906dd)) (q (w 0xe2c09e84230705 0x223a63cc745067a 0xe2c5cd4c7b8f3e 0x31fe26d80ae98fb) (w 0x183c640c2530c89 0x10642e6877a9907 0x216623f8858990b 0x5c00e802110e1)))))))) (q (q (q (q (q (q (q (w 0x3226371836c990f 0x29bc00b801d10f5 0x27c04280ce9917 0x323e1c58382991b) (w 0x25c2648c4130eed 0x324e10582110c3e 0x29a2568c13b15a1 0x325634086870ed6)) (q (w 0x1db264bc5f30aa9 0xf261e48c998e9e 0xa1a64dc73d0f09 0xb8c3ba4c9d849a) (w 0xcf41d04c9f85be 0x1a621d0c35906c2 0x328634087f110d6 0x327a651c21b0509))) (q (q (w 0x322616f82dd1912 0x32963a084850aa5 0x187a653c2bf0d31 0x1b943224ca98d0a) (w 0x32b616f836c9957 0x32be106820b0509 0x191264cc3c31931 0xb746164cb180a2)) (q (w 0x21744474cb385c6 0x32c60278cb0996b 0x187265bc3fb06d9 0x5a40d84cb98c1e) (w 0x329c3f7886e82d3 0x1a0c3b94cbb8d02 0x1d4c62b4cbd8d0e 0x12143274cbf8802)))) (q (q (q (w 0x330e35a86711983 0x3316395860f1961 0x19c4242851f094d 0x129e5168a6711aa) (w 0x32a261fc72b187d 0xaf43b54ca98d02 0x10042214cc78d2a 0x323e19e8c8e9993)) (q (w 0x110a665c04508bd 0x5a21ffc3c307fe 0x2dd4663416985c2 0xb414242e18d2a) (w 0x8400e884c96eb 0x1ad43c24cc7802e 0x8940378288999b 0x30b63958c2c80df))) (q (q (w 0x323a667c7211475 0x31ec1444cd18e8a 0x1cf435a865699a7 0x332e1098cca99ab) (w 0x155266bc13d0711 0x27bc6434cd98b8e 0x336623d8cd8990f 0x1dd2204c4090889)) (q (w 0x18343104cdb8ea6 0x3376433888e8c1b 0x143605b850d0195 0x1a5a66fc02108c1) (w 0x1ac2670c80f10da 0xf0c6644ce390f2 0xc1c18587ec9993 0x1ae4136865099cb))))) (q (q (q (q (w 0x5c00e887e99cf 0x1ac2674ca470042 0x33ae3bb87790e62 0x1ad42ae87030c9d) (w 0xa1a676c671090a 0x1e125aec44516ba 0x33b43278c0b0dfa 0x12143a086b519aa)) (q (w 0x121c09f855899ab 0x20742214ced8e8a 0x10043a98cea99df 0x33ae3fa87c110e6) (w 0x1de2678c81b0885 0x2b5c3bcc77b0db6 0x1d6c3b7477b888a 0xdbc3718ad299e7))) (q (q (w 0x31c267aca83153a 0x2e9c1424cf78e6e 0x2e9e30782530c42 0x335267cca9d0eed) (w 0x139c3224cd58ce2 0x1cdc307865f18e2 0x12142554c7184a6 0x43c23d855499f7)) (q (w 0x33fe3388cfa99fb 0x101c5accb591881 0x21a640688689a03 0x203a5cbcb970885) (w 0x1f6a2e4c5cb0b92 0x8464542eb85d6 0x1cd43ba45cb94de 0x28f42fa89369917)))) (q (q (q (w 0x2af609e8abc9a07 0xc6619183190571 0xc8e10b821306b5 0x337a682c70106bd) (w 0x320266fc47f090e 0xc6c0654d078e6e 0x205c541836e9a13 0x33d639a8cf49a17)) (q (w 0x111a686c4710959 0x12142aa4d0f9562 0x2bec23c84a89a23 0x85c5c484c69a27) (w 0x33d25c4c46508c2 0x2142554cf5880e 0xbf41384d158a3e 0x12aa68bc6550c9e))) (q (q (w 0x184a68cc07b0a3e 0xe425146138d1a 0x11e42514d1b8956 0x153459f8bf29a3b) (w 0x31a41ae454d86ca 0x347e129828298d3 0x1554690c10f06d5 0x121c09f85549a47)) (q (w 0x349e29784629a4b 0x1802694c4790949 0x1d2c3b945018a02 0x2af619e8abc8c03) (w 0x32a695c0a30345 0x1022696c31b016a 0x32cc22243098612 0x34be202836e8813)))))) (q (q (q (q (q (w 0xdb2698c05308f9 0x34ce39b840304ae 0x32a69ac25906e1 0x154a69bc0cd0066) (w 0x1cf46614d398bd6 0x34ee1e7876a9987 0x19427985510921 0x171425c85c09a7b)) (q (w 0x33401980ae8b83 0xbfc05e45c58196 0x177c69fc1c30382 0x20444544d41897e) (w 0x13ec02e80c09a87 0x137c0cb80ae9a8b 0x31c06682cb0076 0x351e03f884489bf))) (q (q (w 0x5826a4c48517cd 0x2b6a6a5c089020e 0x171c62b4adb8cb6 0x30763a18c1c9a9b) (w 0x5fa6a7c13102b5 0x16c2494d51875e 0x155c2ac85e11aa7 0x2b360958acc9aab)) (q (w 0x18b2606c0591819 0x1640ae4d578d3a 0x4c42ab4d59870a 0xbf432682729ab7) (w 0x20c0b0464d80ce 0x15626afc1031abb 0x118a6b0c131164e 0x49c0af4d6380fe)))) (q (q (q (w 0x359e03c81ed1acb 0x35a64c986611339 0x35ae0838c0502b9 0x35b60ad805702c1) (w 0x18aa6b7c0bd0389 0x21126b8c69f047a 0x18aa6b9c0fd0206 0x18c1394d758c22)) (q (w 0x16a41ed8a9e9aef 0xdb254fc71d0e96 0x221a6bcc20d041e 0xd046654d7b9506) (w 0x27e26bec35906ba 0x1e645004d7f8ad6 0x15cc4fc4d819afe 0x361606f81409b07))) (q (q (w 0x18726c3cd8311cd 0x15bc4fc4cb5996a 0x1d1a6c5c9f51b13 0x15bc4fa4cb5996a) (w 0x363e3c98a149b1b 0x26b26c8cd7f1402 0x37c22a8d938112 0x239c4fa89fd0aae)) (q (w 0x1c942b9856f0abe 0x1d941a486eb13f2 0x36566c8858f0b22 0x243432e83d51639) (w 0x24c424281fb1412 0x146c56685530c16 0x157c47389f513fa 0x28144fc85730ade))))) (q (q (q (q (w 0x1bac6ca89ab0e46 0x1cbc2c4858f0b22 0x27746c8870b138a 0x26b43094d959b02) (w 0x182a0bcc1790772 0x5e40fd8d978a36 0x37c24284550112 0x27d44fe85570aa6)) (q (w 0x16444fc856f0abe 0x155a0bcc5890b1e 0x239c2b389fd1b0a 0x36542c7859102f2) (w 0x27f42af89f882f3 0x5e46c38acd1b0b 0x16a45ac41798b22 0x7240fd890d07aa))) (q (q (w 0x28642038d971b2b 0x15bc4fe89f50e7a 0x16242c789f90abe 0x5e46c3870b13ba) (w 0x5e66c08d91138a 0x5e46c8cd7f1401 0x333639d8ccc82f3 0x1af46ccc4810c9d)) (q (w 0x199c3104d9b8e76 0x9044c78a051b3b 0xd741b0839b0436 0x115c22a817f076e) (w 0x8dc1ac4d9f88ba 0x21f45c64da18736 0x117422d8331079e 0x2f3e2f08bce971b)))) (q (q (q (w 0x5c6d1c0a71519 0x3696507845502f6 0x369e0fd81f102f5 0x2a94305850f002d) (w 0x182a6d4c12b0bca 0x36926d5c5e10a06 0x11546d4817b0206 0x33026d2cdab141e)) (q (w 0x28243088da98e82 0x199c33186ab140a 0x74c474877b0cb6 0x171c2f2830f1262) (w 0x182c203898f1182 0x143c50c8093011e 0x37c0108c3502b2 0x36ac6d280d901c6))) (q (q (w 0x27e4387872f141e 0x36546c7477b9b16 0x37c2028c351432 0x7c46d3893101c6) (w 0x1dee4fc870f0ef6 0xe7a6d2c78d1431 0x36b60ac815b0126 0x27740bc877b1b09)) (q (w 0x11523bdcd91138a 0x14246d7c021002e 0x367a269ca0f09a6 0x2c0c56e4d519aa2) (w 0xcc407a83cd069e 0x2c0e387845708b6 0x2b346cfc55f13f9 0x1d1a6d8c6eb0de2))))))) (q (q (q (q (q (q (w 0x263c50288890cce 0x354411a8241084a 0x2c0c4d58db106c2 0x5ec0bf83b7075e) (w 0x1154387872f121a 0x27d423f8d1a875f 0x157c2b7865b13fa 0x28221dbc70f0e8e)) (q (w 0x2243d38c430d5e 0x27f44fa87b908fe 0x157c2b780f907a6 0x2b7464c876d0eea) (w 0x221c41c8a87153a 0x1d2c5c683b71112 0x16e42db8a15002e 0x283c22a83af0306))) (q (q (w 0x1c506895908b6 0x165c0a28457001a 0x1e3450c84070e5e 0x3102003c70f09a6) (w 0x285448680f987aa 0x2a9401085b50b6e 0x157c2b789fd13ea 0x1c3c2cb8a0f150e)) (q (w 0x2d640ed88c0875f 0x243425683d5011e 0x16d42db84d7142a 0x27f44fa8aa50042) (w 0x1d1c2af856f0cb6 0x1c06f83af1112 0x286420389f90e1e 0x165c50784d30f1a)))) (q (q (q (w 0x1cbc4ee8d910ef6 0x27e2003c179138a 0x2c0c4d541798e1e 0x115448689f9020e) (w 0x165c00380d90326 0x1e4e289dd0ef6 0x27d206cc4f10389 0x157c2b789fd154a)) (q (w 0xebe07a834e8327 0x1a1dbc1ef02b5 0x1d042ac40079b02 0x115c1118d9c89a7) (w 0x345a278c71108ba 0x28143a084850c22 0x198c33389f51412 0x1dee4c7865b0cd2))) (q (q (w 0x2044506c8890e8d 0x24c0ae4d518e96 0x2b2e3a08aca9b03 0x320622e84591901) (w 0x3676242851b1a35 0x3472003c0071b0d 0x115c1fa4d1d9a36 0xcc0ac43f588ba)) (q (w 0x217a6d8c1030346 0x13cc2ac4db38f66 0x7240d14db58aae 0x36e60f68b509b6f) (w 0x36ee43e87f7069d 0x36f60f6808d02ad 0x110a6dfc329019d 0xc3c2224d0b9a16))))) (q (q (q (q (w 0x370e2388b5e9b83 0x15226e2c74b15a5 0x101408e8a970e72 0x17a42f1893113fa) (w 0x15262e3845b08b2 0x1cd43a58d431b89 0x116c2e385491432 0x152638b833108ba)) (q (w 0x2a5e2a980650aad 0x4ec6e3c48d0aa9 0x10140eb84449b93 0x1f2e3e5880a9b97) (w 0x1562405c4770c5d 0x1c5c1a74dcd80c6 0xf341a74dcf8662 0x564229815c9ba3))) (q (q (w 0x374e2438afa88a7 0x5ee2c785e502f5 0x37563a38cdd0c81 0x6be0d787cb06dd) (w 0x28023e5c4871b15 0x20426ebcd7f0f26 0x1f2c60a4dd98662 0x110a3e5cd85025e)) (q (w 0x1f2c6c34ddb83b2 0x37762f28ad08f97 0x15240bd81051355 0x4bc24381590aaa) (w 0x369c6c2807f0032 0x6450a8d8311ce 0x35fc5008dd70f96 0xd3a0bdc9c5000e)))) (q (q (q (w 0x145430545498662 0x5ee0bd8d8a8f97 0x2a9457d8c150039 0x27f432d812f090e) (w 0x2044444855f0e8e 0xcc43c88a190e96 0x116c5078b371356 0x1fc385872f08ba)) (q (w 0x369e4fc8d8913ea 0x57c0ac83990219 0x377c0978d9e9bbf 0x27d403f89f91b4e) (w 0x4400c82051b12 0x143c3054da79b0e 0x143c23784a49bbf 0x5ec6d389dc9bc3))) (q (q (w 0x35fc5008dd7142a 0x110a003c007138a 0x19c50b417b83a2 0x54c22a84770536) (w 0x1a6c4fd80ff020e 0x8dc315862f09b2 0x8140fd87230736 0x1dec0978ad482a7)) (q (w 0x157c58e8a1913fa 0x243439783d51b2a 0x7c4498840503f6 0x1c3c4e2820513ba) (w 0x27e44fdcd8d1b1e 0x36120a9cd8702a6 0x24c3bd4d958bb6 0x1dee25184ad00b6)))))) (q (q (q (q (q (w 0x11cc010801d08a9 0x27f46d5877b08de 0x2c643a389f90abe 0x171c6ca8dc51156) (w 0x36244fa851b0c16 0x1e643c689dd1432 0x239c3c98a150e16 0x1cbc50781531b06)) (q (w 0x3fc0724153938a 0x1dee3818705024a 0x115403f84870955 0x367c3bdc77b1b07) (w 0x54c4fc800708e6 0x13cc3054d958a36 0x24c3bd89fb092a 0x128c256805b0112))) (q (q (w 0x1844003851b1b2a 0x27e46c6815313f2 0x19dc6c541539b0e 0x1d1a0a9c1530ef7) (w 0x263c6408861110e 0x1cbc338867d1412 0x23a46d249fb8e1a 0x24c44ee88c1061e)) (q (w 0x7240f882050406 0x2a746e24d8d931e 0x277450a8a19110e 0x1e643c9878d0e8e) (w 0x1cbc6c6860b0b8e 0x33fc6c24d8d8e1a 0x36566c489f50a36 0x3fc1a0852f01c9)))) (q (q (q (w 0xc5c13b4da7824a 0x332c6ebc29f0536 0x27f42438da71bc7 0x12ac6ca89f90abe) (w 0x36341cd8093095a 0x281400389c513f6 0x36244fa851b02a6 0x263c0498d9493f7)) (q (w 0x27ec32e86671412 0x54c5028d8913ea 0x2a94590801c82a7 0x54e0a98d8693f7) (w 0x2c86507801d1b5d 0x39c621815106b1 0x14fc5a188e713ea 0x15cc2b7855f0326))) (q (q (w 0x24342d889f91642 0xef41ea821b1412 0x21843b686211902 0x1d2c41c8425150e) (w 0x285450c8889110e 0x116c3c9878d0e8e 0x165c397845d08ae 0x28144c7866702f2)) (q (w 0x2a1c6208da49903 0x24341ea87471112 0x32042da85b7142a 0x263c333879913ba) (w 0x5e42cb89c50e5e 0x31ca640ca0502a6 0x24c1cd84ad1a96 0x19f44fc857311ce))))) (q (q (q (q (w 0x378a639cd8b0a36 0x285c2568cff090e 0x27f4049839b1b4e 0x1c2b9855f11ce) (w 0x19f40a98c730c0e 0x54e6c589f91902 0x1784303c12f1b8d 0x369c6c98d8298e7)) (q (w 0x15cc2af88e713fa 0x27d428d867713f2 0x54e00381531b12 0x27ea640c50f0949) (w 0x1fc09784871bc2 0x361e2f3860a9b07 0x4bc2438c8113f5 0x41c07f845500fe))) (q (q (w 0x1ac0ac49fb941e 0x176c2f08b209903 0x365620384409b1b 0x17762ee875d0b29) (w 0xd3a6d2c67d131d 0x116c6a84daf95fe 0x2c0c4ee4d5188ba 0x2c0e0fd8205121a)) (q (w 0x277450a874b1719 0x1e343cc87931432 0x2e362cb87110e5e 0x116c3a58d4314fd) (w 0xdba6a1c72f08ba 0x24c408788050832 0x1d2456685571022 0x17742ca8a190dea)))) (q (q (q (w 0x1c22e845b0a5a 0x2e3438883310e5e 0x27f44e281531356 0x27e42b988e70abe) (w 0xf3432d8a02800f 0x14e44ee890d0956 0x2c0c10281fb029a 0x64c281847f1b56)) (q (w 0x1c4439780071642 0x27140a989ab171a 0x157c4fe856f13ea 0x36344fc857311ce) (w 0x1e4fc855f13fa 0x263a0a6c0890949 0x222421283f5142e 0x121432b41938cb6))) (q (q (w 0x350c6c743f58e82 0x1c442e385e51262 0x27f42f18a190662 0x54c4d589f90abe) (w 0xf345c945dd938a 0x2774498890d080a 0x8140f881fb0a72 0x177430581c91606)) (q (w 0x27d447380070a1e 0x2e344fc856f0ae6 0x54c4d583310e22 0x7ac3054007938a) (w 0x101c1b741538b6e 0x27161e7834c8bbb 0x2642581c52f1595 0x28c0674b8d8126))))))))) (q (q (q (q (q (q (q (q (w 0x371e0ef84429a87 0x155403f84ef0949 0x1fc25e4de1825e 0x1e0038d909bc7) (w 0x12a26f2c67d1a25 0x337c5908be71bc6 0x378e0038a0f12ba 0x2b2c04981551139)) (q (w 0x14042564de78262 0x14fc41c88531bce 0x27e42d081cf0e3a 0x26ac07380fd121a) (w 0x24c41a28da701ca 0x36342f684551402 0x155c67685c70b1e 0x115c22d8de30a5a))) (q (q (w 0x168600381310e8a 0x1682429c3fb0711 0x74c47445a196be 0x2b3461a89311432) (w 0x2774187856b1402 0x27e439586630726 0x2b2c0bc8a09113a 0x230422a83450a5e)) (q (w 0x24c047807f131e 0x1c3a281310b42 0x1686296855682f3 0x143c498cb211b1a) (w 0x3644590c0070e8a 0x22425684a909da 0x362c003813102f2 0xf3422141799b0a)))) (q (q (q (w 0x3636133829a89db 0x4b46f1c07f02bd 0x35660968d589bcf 0x2c9a6f4c1fb02b5) (w 0x192e61a8c170c96 0x367a0bcc77b02f1 0x1dee4fc80070262 0x12b26f5c7450711)) (q (w 0x27d44c7851b0126 0x5e450286650cce 0x28326f6cd7f1402 0x24c4c784f1084a) (w 0x28360bc8a050e1a 0x2fb23bdc77b02bd 0x37b46bf8a01141a 0x12146c54ded9b16))) (q (q (w 0x28645048131182e 0x1cb4394872b13fa 0x35fc50080071bda 0x28441878da49bdb) (w 0x7ec4ee88c1121a 0x1dec0e482050406 0x1c346bf8a01141a 0x37b432d8179140a)) (q (w 0x4c4325477b9b16 0x1cac4fe8a191412 0x37b43bd872d0e52 0x192e6bf8a01000e) (w 0x22243d98b550e8d 0x13c411188c310be 0x27744c783cf0cce 0x115c3258393072a))))) (q (q (q (q (w 0x5e4502870d000e 0x115e6bf8a011b1e 0x3602325c2670709 0x27f44fa813113f6) (w 0x35fc500855f0ade 0x1c22b89ab071e 0x1bc4565477b93f2 0x30a40ae82731322)) (q (w 0x4c44fd8d59070a 0x15bc4fe89f50e8a 0x35fc50081790abe 0x115c4d5838f067a) (w 0x5e64fc877b000e 0x574665849d17cd 0x115e09887451ab2 0x379c123820517bd))) (q (q (w 0x360c56a8ddd04ca 0x11422b80ff1996 0xe141c38179141e 0x1c098833d0e8a) (w 0x814618835a88af 0x2b546ee8de70de2 0x4c43a2833d19da 0xe4021815c8ef7)) (q (w 0x3fc24e815c9183 0x1dec460845517ce 0x27f44fa813108ae 0x1c4fc855f0ade) (w 0x18140af445782f2 0x27e42b789f5093a 0x11542978be70aae 0x1c09888c10e8a)))) (q (q (q (w 0x7ec086477b82f2 0x1c09888c102be 0x3582486c01902f2 0x26463a2805900b6) (w 0x1dec4c8890d02b9 0x361422b80070262 0x12745f38d8488af 0x11546c5800702f2)) (q (w 0x24c23bdc1790072 0x1d1a486c0070e8a 0x109450c88890e52 0x281429784f1186a) (w 0x2434238846f08aa 0x5e40038131154a 0xe544c78d850e22 0x1c22b838f1356))) (q (q (w 0x367a0bccd8913ea 0x2b6c50489f9090a 0x36244fa81790cc6 0x115c1ca898f0ef6) (w 0x64c3a34179800e 0x2b6c2558a050e52 0x121c6c18b211432 0x1c445078aa515aa)) (q (w 0x361403f8007025a 0x1c22b838f1356 0x5e66c88d8b02f2 0x18aa0c9c4b90bf5) (w 0x1c8c1af44558d8a 0x3fc1af4457867a 0x57a278c723046e 0x2e340ae477b8126)))))) (q (q (q (q (q (w 0x14c40b980e4921b 0x26ae34f862a9263 0xe224eec73f175d 0x1c1c4fac73f0862) (w 0x19d4045829a93f7 0x28161e7844293fb 0x7400b802110ad 0x10ac6014a099472)) (q (w 0x3fc08388568857 0x155c2478d26941b 0x215a56dc7410aaa 0xd6a590c0fd0206) (w 0x2b925aac237067e 0x1d0c1c043138626 0x2e3639d864e95cb 0x2ebe267857f0965))) (q (q (w 0x195a5c1c7431705 0x90a601c6b50e76 0x18444ef4c31808a 0x7940eb88b29a4f) (w 0x2d8e0f18b629ab3 0x1b4e36c86d306dd 0x33ce15c83e719e5 0x35fe07580f70f59)) (q (w 0x5c00e80211109 0x35c5de4d8591f2 0x36261d9817e977b 0x362e281850f0039) (w 0x2eba6c7c3ad0571 0xd3c3b5802d0f5a 0x2ea6c8c34d0eda 0xe4c1bf805d0252)))) (q (q (q (w 0xd414a40bb9786 0x14b469c4d9f8082 0x36240e04d398e7a 0x1d2c1ed8b4e9b4b) (w 0x37b60988554969f 0xfda693c66f1a4d 0x27126f7c2a70562 0x37c638b820b041e)) (q (w 0x22726f9c1310ab1 0x33643bb4df58cfa 0x204443188a90c8a 0x8344ba8df50a46) (w 0x4c432d8211041e 0x20dc083890c90c7 0x9bc33686f10a5e 0x15bc4b0886317fe))) (q (q (w 0xe1c1c283fb12ca 0x1ca419e81310e8a 0x157c4b24863871e 0x218c6fac96917ff) (w 0x2592431c74b0e16 0x37e646d8df78ae6 0x4fc574486390c6 0xf540e68a0a95d3)) (q (w 0xe3c2b988da9bf7 0x207c3db4dfd92ca 0xc3c27380770d66 0x31d414286430c8a) (w 0x224c44387e310c2 0x19c44ba872b0e8e 0x82c0058005041a 0x125c32d82a30422))))) (q (q (q (q (w 0x2594431870b0ae6 0x1de2f18dec800b 0x16002867d1291 0x143dbc56f12c1) (w 0x4c453b400592ca 0x143c78954903f 0x2592002c863130a 0x1e4c4c048638ad6)) (q (w 0x16431896d000a 0x31d63a38cdd0c85 0x37d266ec7451be9 0xb246c74dff8262) (w 0x8d40438359053e 0x25826c7c97b0412 0xb242b7829f0126 0x2e845d183ad07f2))) (q (q (w 0xd7c1ac89650e42 0x30a4002897b0412 0x337419e8dff070e 0x1bc40724e01871a) (w 0x10741d98b811c07 0x38041178c3d0572 0x25ec1048d8f106e 0x9941c38c29000a)) (q (w 0x337419e8dff070a 0x41c41b4d8f871a 0x9946c78e0181fe 0xcf466e8dff070a) (w 0x110a6c7cdf9071a 0x37fc46d4e05839a 0x1b4266eccdd1852 0x37dc66e4dff8a36)))) (q (q (q (w 0x2fbe1368bee99bb 0x3372703c4851831 0x218c4b64cdd9bfa 0x148410180cc90c7) (w 0x38263088cc29bfb 0xe1441b8d4904e5 0xe3c098808900fe 0x33746c7833d1bf2)) (q (w 0x2fa46894cdd8e8a 0x4c40ae8e01020e 0x1d14002833d071e 0x25b2002ccdd1bf2) (w 0x360c4314d498ad6 0xe3c098815d1c02 0x144bd8df711b6 0x15bc4b2400599ba))) (q (q (w 0x146c7c96119bb 0x26440af40059bea 0x38363a08d169c17 0x249448083bd0efd) (w 0x43c09581fb1afa 0x146c0ae8161095a 0x2544107820d0126 0xd7a3bfce01000a)) (q (w 0x35ec3a34d7d8e0e 0x38463c988629c1f 0x3302709c125106d 0x11ec60b4cc18c22) (w 0x2d5c322810f130a 0x834541886106e2 0x1dd270ac211041e 0x136423b4e17900e))))))) (q (q (q (q (q (q (w 0x1e1437f855c9c33 0x1c5429288109c37 0x14964b28211041e 0x2e1a6dec39b1b79) (w 0x171c2f189850e96 0x38444c0820f041a 0x2ffc4b4800512a2 0x1d1c70a8886970f)) (q (w 0x38444c0870b0e5e 0x2ffc4b4800512a2 0x25ec6c1877e9c2b 0x37e41cd8bff12d2) (w 0x19844b0477f8e46 0x19744a489710efe 0x218c70a865b0cc6 0x12146c7477f92ea))) (q (q (w 0x1dfc09585551b1f 0x2e1c6fc8bff12d2 0xe6c5974e1590c6 0x1c0c7008d17106e) (w 0x4bc09286f10e0e 0x1dfc3a085550aa6 0x2e1c6fc8bff12d2 0x221c3a3865b10c6)) (q (w 0x24942028d791506 0x2604385872f1c2a 0x363c00289511c22 0x1dfe5ff89690efe) (w 0x352c4b282051a91 0x2b2c0978125106e 0x25541cc8cdd12c2 0x13e400e49258efe)))) (q (q (q (w 0x1fc2aa8afb165f 0x2e841ae8e01025e 0x824327865505fa 0x25541cc874112f6) (w 0x1c0c38386f10efe 0x19c424289250a5a 0x37d46fc89650f6e 0x1c8c1f08b548f6f)) (q (w 0x352c7094925872e 0x25b46c1820502b6 0x25942b7856b12c2 0x2e1e3bf895512f6) (w 0x15ac4b08d8312d9 0x2e1c70089650ade 0x2e1e6fc8df512f6 0x25545c383991bf1))) (q (q (w 0x1cbc3a3477f8efe 0x2604385800512a2 0x1dfc4b8865d1c22 0x20425c3c7b712ea) (w 0x209c3fa874d0a4e 0x15044b2846908fa 0x25e44ac800b041e 0x10943108c930d26)) (q (w 0x2604385820b1112 0x191432184e71c22 0x8445c3888710c2 0x197400289510e5e) (w 0x1edc4ba877f12e2 0x2d94359400b841a 0x2564151874b0e9a 0x1094649869312f2))))) (q (q (q (q (w 0x38444c0870b1112 0x2184322864309ce 0x1cbc1088b87110e 0x25c432e800512a2) (w 0x8343db89750efe 0x222400589690a4a 0x38444c0872f170e 0x2532002c00512a2)) (q (w 0x2f6a005c0051be2 0x24c0ac4211862a 0x11a620684428547 0x2fba292cc7b0e8d) (w 0x99c249477f8e86 0x21c0b047b789e6 0x12a24bcc39d12b3 0x2c0a5c3c4730112))) (q (q (w 0x14b45974bdb824a 0x3034565855515f6 0x2e1c5ed8837025e 0x1d0430884850c9e) (w 0x25ee5ff896912f6 0x4c44a8872f06e1 0x25a4107820d021e 0x25ec4b04b2f97fe)) (q (w 0x25c6333866912e2 0x26024bdc79910c5 0x201457f800b1c22 0x7ec151400b965e) (w 0x15bc4b689611303 0xf3448089650ad6 0x82c10787f7069a 0x2c002894d0e22)))) (q (q (q (w 0xe125c3c97b12aa 0x2f9c1a285570f6e 0x24c04388370a5e 0x1d141ca815d1322) (w 0x2e1c5418b5712a2 0x25a4107820d0016 0x1ede4bd895517fe 0x1dea5c3c0e71bf2)) (q (w 0x15bc4b689610c0a 0x1d142ab89650ad6 0xe540058bff12d2 0x2d5c4a88df711b6) (w 0x2e1c1a887f71506 0x834107820b0e22 0x144a6897b12aa 0x724276890097df))) (q (q (w 0xe0c600810307f6 0x2fbc383852f18ba 0x236c00587b7072a 0x2d5c4a887451bee) (w 0x1fdc57f8a831032 0x25ec4aa8b8706a2 0x82c104820f041a 0x25343888bff12d2)) (q (w 0x1e344b6400b800a 0x259400589850ad6 0x7fc28e8c8c8017 0x258445a8901106e) (w 0x1c4076813f026e 0xdc446d89510af2 0x2ffc4b4810f165e 0x1ecc1a88caf101a)))))) (q (q (q (q (q (w 0x1f8c1418305041e 0x83438887471126 0x2c4a48005129a 0x25c44ba40718416) (w 0x2c4a4865b0cc6 0x5640fd89008413 0xd4403580e701ea 0x224c3f187b3195e)) (q (w 0x236c104874700e2 0x82c10789650ae6 0x253400589490e22 0x1e344c24005800a) (w 0x1643180050e52 0x3512005c17911cd 0x197461f40718376 0x6ee32e8c2c82f3))) (q (q (w 0x2ba2104c65d1989 0x1a045d7420b8e8a 0x83e3918b54841b 0x3212276c39b09e1) (w 0x1d146b044f18e6a 0xc260e983088f6f 0x27fa41bc717169d 0x1cbc50148638022)) (q (w 0x236e39a8c88916b 0x2842473c7291aa1 0x1ca450949018e22 0x25363978b1c9293) (w 0x2e9a474c72911d1 0xaec17049518cbe 0x194c37b865685c3 0x13b61a084ec8ca7)))) (q (q (q (w 0x218a32bc65f19ed 0x1c4445a48638102 0x239e38588e6916b 0x344a170c71305c1) (w 0x29624aac4a90086 0x233a4b0c6630cce 0x2f92466c8cd0cba 0x2cfc62e496581ae)) (q (w 0x25a65f387450ab2 0x183c111871b0c41 0x25c66038d6892db 0xe940698cb11001) (w 0xa0c1a8834d05be 0x1f8c3d98b7b06e2 0x94c39b8331101a 0xaf41a64801800a))) (q (q (w 0x1f8c3d988010506 0xa0a400c2530662 0x197c65982ed05d6 0xbae32b82530e6e) (w 0xbc65880d30f51 0x2a0c1a8862106e2 0x1f743ed8aff084a 0xd9400383310e36)) (q (w 0x197c11187370c1e 0xd424bac00504a6 0xcc43d98801004e 0x1ba2400c365000e) (w 0x1ea4236874d0a52 0xac24c84cd194e 0x217c310861f15ea 0xa14141804d1002))))) (q (q (q (q (w 0x1e9c412886b12ea 0xd94003871b0fda 0x94c32f864518e2 0xcc4175860f0e6e) (w 0x1432b86830446 0x1d5429586e88057 0x11b45b786e885d7 0x20cc65088230e9e)) (q (w 0x2082295c005099a 0xbac374879d0a4e 0xafc015852b0eaa 0x188430f8499099a) (w 0x1c38d880110be 0x195c3418c7106ca 0x1914142804d0506 0x183c39b82530cbe))) (q (q (w 0x8a41a842eb800a 0x14ae12983708933 0x1c6c1a88db30c41 0x1d3e5b886428dd3) (w 0x331a16fc2e305be 0x1cfc384475594b6 0x1b5c45347578eae 0x1f4132829a9043)) (q (w 0x229e33884a89047 0x25d6097812510f5 0x15642ab84f31609 0x64008810c92f7) (w 0x71c0f3817e930b 0x41c6ae41c7838a 0x49407f815a93ff 0x1ca439789da9407)))) (q (q (q (w 0x1cb439789cc9423 0x22cc0ee88fe9427 0x73c0ea88b083bb 0x1a2c5f041cf83ba) (w 0x17fa0eac73b0cb2 0x77619883cf0e2e 0x7400b8021112d 0x13c08f45ff91a2)) (q (w 0x1552574c36f06da 0x155257ac06300ce 0x1d1a582c05700b6 0x1ca453f8aaf955e) (w 0x179409a8ada963b 0x2f8a597c01f0026 0x34a259fc741090a 0x2faa5a7c01100f6))) (q (q (w 0x182c2e38773197e 0x1dac2cb859b0d2a 0x1d2c38787291882 0x142c00b4b55800a) (w 0x145ee4b6f8a2e 0x2e1e0028bea96e3 0x31aa4afc00512bd 0x143ce4ba7800a)) (q (w 0x3e002800e8f3b 0x1eb23d0c0050f41 0x143d147ad800a 0x1ea600287a88f47) (w 0x1fba3f6c0050fd9 0x143f447ef800a 0x1e9e00287a68fd3 0xa923f2c0050fc9)))))))) (q (q (q (q (q (q (q (w 0x1467542a5800a 0x1f0600287c0975f 0x32ea5eec00519c9 0x146c84be1800a) (w 0x160028d7e97c7 0x2eaa0bdc40d02f5 0x75c5c94bab8dba 0x17343bb86d51756)) (q (w 0x1f6412e4be5881a 0xba431c87d98f52 0x33d45be80d30236 0x23b25f5ca830b9a) (w 0x274a5f7c9cb072a 0x2fba5ffc9d10cba 0x207c0ae4bef8ad6 0x272c53a8093103f))) (q (q (w 0x2fbc2b585fd11da 0x1de4005874717d6 0x39c2e687770daa 0x2c6440b802d04f2) (w 0x10345f284431036 0xd325f2c57703ae 0x1ddc36a8be50ff6 0x33c420685cd1756)) (q (w 0x17ea3fdc40d03ae 0x15ac4ca4be58b0a 0x28cc3a18cc097d7 0x17f453a8a3514ee) (w 0x9f45bd89cb0ad6 0x1d1c2b5865b0cc6 0x19b4660427d8446 0x1aac13e8bea97df)))) (q (q (q (w 0x17343bb86d50ef2 0x2c6440b8a83081a 0x206457f834d1036 0x2eac0eb87fb0886) (w 0x10342e687770daa 0x1fee3d487ec84fb 0x21d635887a310e9 0xa5213ec72904f9)) (q (w 0x33bc4564c2d811a 0x75c206827d187f 0xb4c16386d084fb 0x8b43d487d298d7) (w 0x1fb43e3816898f7 0x96a0b4c7a90f46 0x22323e3c7e90fae 0x294c0108017003a))) (q (q (w 0x32262af88ec990b 0x385c5bd4c9391de 0x328612b86af082e 0x14bc3a281370aad) (w 0x6840da81a2994f 0x32be1118350836b 0x32ce394872b14cd 0x32ee07880ed1225)) (q (w 0x30a25cfc215173d 0x2c140ac4cc1871e 0x2c140344cc5825e 0xe0a663c12f15ea) (w 0x1c1c37c81310726 0x1fc442385ac99bb 0x2b6c24985548b5b 0xd3c0168c7a8fe3))))) (q (q (q (q (w 0x8fc3164847869a 0x31ee1cc8d4a847f 0x1ac2672c38d1735 0x3d45db4ceb85c6) (w 0x2ede5438aff0b52 0x33be083838f184d 0x29ca678c2d90159 0x33de202836f15c2)) (q (w 0xebe38e83cd075d 0x287c694c56f145d 0x15bc5144d459436 0x192a6a4c0171412) (w 0x19c46d4464b8e86 0x35762b58c849aa3 0x19426b0c5751451 0x19c3274d698cd6))) (q (q (w 0x2f444494d798ca2 0x35fe098838497a3 0x291c6c7c55f1471 0x1d5611187549b23) (w 0x36ce0af80d702c1 0x1d526f8c5651451 0xcbc37983510c56 0x1a2426284c10976)) (q (w 0x94c5bd47558d1a 0x37de2b98a389beb 0x2e1a6fcc5771909 0x1dd453e8e018ba2) (w 0x384e2b58a389c23 0x130425d85751909 0x15bc51c4e15898a 0x357270eca291c2f)))) (q (q (q (w 0x130425d8a390f32 0x10641b54e1f898a 0x4c44a189d704a6 0xa1a710c10f0256) (w 0x14941414e2384a6 0x1044162802a9c4b 0x1cc41988df5069a 0x1f6c4308a8315fe)) (q (w 0x88c3ee84250c3e 0xe0a015c65f0c1e 0x1da2208c3811aee 0x1fbc67147dd8e96) (w 0x18ac618862899c7 0x30c63468689055a 0x20d26bbc0e71169 0x71a713c0ff020e))) (q (q (w 0x38a600c806500c2 0x38ae08280ff02fd 0x2fd2716c74b1845 0xe4c6a74bf580c6) (w 0x291c6a88a289c5f 0x1a34345855f0ade 0x38c60e688e89aa3 0x57a6a8cd511471)) (q (w 0x1845bf4e338262 0x75c4a14e3580ca 0x3f42304e37888a 0x38e60fb81590206) (w 0x18aa71dc1d111d1 0xadc1598a5b159e 0xdb2567c68d0d12 0x221c4068a9d1756)))))) (q (q (q (q (q (w 0x2c9c2ab4e3d9126 0x39060948aa89c7f 0x17d43c24e438126 0x1c8c5674e4594de) (w 0x151c1b54acf94b6 0x101c72289429c8f 0x1a2c34783fb080a 0xb04162861e9c8b)) (q (w 0x392639e8a6e858b 0x27bc1828e451b2a 0x280c41a4e4b9c3e 0x24c70e4e4d80fa) (w 0x39466fb88f89c9f 0x101c7244e4f9c9e 0x2fb45294e459c8a 0x11e42b7856b1452))) (q (q (w 0xa6c11a84bb1472 0x393c6fb88f90736 0xdfa567cacf0c2a 0x392c4eb8131072a) (w 0x27bc182844107f6 0x1e4c5354e499c3e 0x387c4f783cf1c97 0x247c0fd8b2c9c9f)) (q (w 0x29ac0928c410b52 0x1e4c243846114de 0x296c50b878d135a 0x2a1c58c87470cba) (w 0x393c72488191036 0x23e45148a530126 0x28e42b9856f0ad6 0x2b3c4de87111b22)))) (q (q (q (w 0x3544531872b12fe 0x2b265648440959f 0x96435680050419 0x2b4c1a7876b1882) (w 0x2bfc5438b7b0eea 0x205c40c8a83153a 0x1cc420383310882 0x2cb61e7874b0e3a)) (q (w 0x392604382350535 0x250a727c08f0955 0x32ac5ab4e53881a 0x224c406873104a6) (w 0x20b2655c88710c2 0x139c3d6c47d0f5a 0x12c01483390a8e 0x32ac141836b0eea))) (q (q (w 0x101c6e28e2316ae 0x1f8c406874b04a6 0x1d1c4438a9d1126 0x151e39886630e16) (w 0x34545f38d1908bd 0x10dc1c44d158946 0x4dc65383450bca 0x39563a282b70566)) (q (w 0x30447481c9018d 0xc1426082b31286 0xe8272bce1f13de 0x155c6dc83bd0de2) (w 0x7cc2f2813d16aa 0x25b434989bd1cae 0x296c51c860f0c3a 0x332c4d68043007e))))) (q (q (q (q (w 0xcb42908467093a 0x2a1c21282b3055a 0x1d1c4438a9d1112 0x1d1439886630e16) (w 0x268424b854713ae 0x387c4f78d5114c6 0x121c41a8a0f060a 0x121c72a8835170a)) (q (w 0x275c3b8897f1a2a 0x29ac70e84970a8e 0xab419685210f26 0x2b3c4d08a530566) (w 0x387c4f78d5114c6 0xe866c88a0f060a 0xe842a3c563148d 0x24045ce8dea96ab))) (q (q (w 0x111448f8b8587f6 0x27bc18281c903d2 0x11125cec13d1c3e 0x27bc18281df170a) (w 0x39c3aa4b859c3e 0x30c4630824516a2 0x1bcc19e89bd0746 0x26841568deb06fe)) (q (w 0x34542438834848b 0x23e45a880fd0206 0x9141fd844503c6 0x4f45ce8b85123e) (w 0x32ac40e87b313ae 0x1cc4182897f1126 0x354453189a10cc6 0xcb428f83a113de)))) (q (q (q (w 0xacc70f82ad159e 0x1c3c51c475596aa 0x2e7409e8244970b 0x11141fd840713ae) (w 0x11ec72788f903c6 0x1ecc5b589430eaa 0x2e143a38893103a 0xcb4182851f16aa)) (q (w 0x198c39882b3055a 0x35445318acf1342 0x9161d08e1f13de 0x1eea3aac22314b5) (w 0x35823ddc3390f42 0x1d52122c3a1048a 0xe3c37989bd1862 0xe864d0837f0712))) (q (q (w 0xc141fd84311c6d 0x17e23aace1f13de 0x131426081290262 0x29bc3c68e148bf3) (w 0x4145a84a5b848a 0x26f408788f9123e 0xdac0e481e303be 0xc14722844516f6)) (q (w 0x1cac2a38e1f13de 0x151e5148d5114c6 0x23e21d0c5f90741 0x1d543c283a10aee) (w 0xa0c2a389d70e7e 0x207434583050d1e 0x1d1c44987e3101a 0x26843318a5b170a))))))) (q (q (q (q (q (q (w 0x294c6a88a630e56 0xcb41228a6f0f1a 0x387c15982ad159e 0xcbc4e289bc8a8f) (w 0xe841bf8389071e 0x1e142bb88f90bf2 0x94c4eb873f0eaa 0x29ac40e87b30a8e)) (q (w 0x2e143a387871126 0x1a2c347872b0cc6 0x26846a88a6313de 0x914537878d14a6) (w 0x247a122ce1f159e 0x1c343a343a187aa 0x91636682448a8f 0xd6a2fcc12b0aa9))) (q (q (w 0x2db2347c6eb0df6 0x38f43a386d90daa 0x391a3aac5c70d9b 0x224c6558e3d101a) (w 0x271612984070e62 0x57c5fa813104ed 0x346433b8b4e94b7 0xab419684bb0a3e)) (q (w 0xacc13980671c3e 0xcb670e82451aa2 0x294c50b80670929 0x35442608a470ac6) (w 0x28a4122832d051e 0x230441a44959c2e 0x181413b8131194e 0x294c5f68a17090e)))) (q (q (q (w 0x125452d8a390ad6 0xa3c1468e171452 0x37dc47c832d0522 0x9161228d510566) (w 0x29f2146c0671b99 0xa3e2e385e51ca6 0xa4635987ef10f1 0x1daa196c0670925)) (q (w 0x16645c344958e96 0x4ac6008ada8b33 0x1c6c1a6487983e2 0x18424948f98446) (w 0x296e199834c80c3 0x1ea2535c6ad0ee5 0x1e9c4354acf8412 0x2d3e5d3864490d7))) (q (q (w 0x896112846b0c41 0x1e8a5aac51d0c15 0x1dba5b5c7e904a2 0x15fc3b44b858e3e) (w 0xe341c347698e9a 0x1ca45578a7c973b 0x1f943ea4c318e16 0x10043f64c6184ba)) (q (w 0x2f0c0e24d158816 0x55c082817e9aa3 0x6402f80590382 0x131415b82b304e6) (w 0x2aa46008e4d1ca2 0x10dc0f885e510f2 0x1d140988387070a 0xe3c19e8d8f148e))))) (q (q (q (q (w 0x394415b82b312fe 0x1f405e417f8ee2 0x13041598dbd02ae 0x70c7158e510736) (w 0x10d472884c516fe 0x2b6a6b0c2b3056e 0x2f453181590106 0x11ec71a8cab1c4e)) (q (w 0x2dfc6b085551342 0xacc4bf812b03e2 0x37142e387710982 0x2a744f7817f13ae) (w 0x1ca43858747110e 0x39446c78a471c96 0x2b6c2428d488567 0x12ec4bf8cab14c6))) (q (q (w 0x155423d84c50982 0x291c4f78dc50b8e 0x2a740bf89d71b1e 0x1ca43858747110e) (w 0x300472644c19c96 0x13044d0839b02be 0x13067288d8f148e 0x283c710825110e9)) (q (w 0xba4394836f0672 0x94203810f06d6 0x39440978125106a 0x26841cd895890eb) (w 0x494713883510ea 0x224c40684c1025e 0x101c3ba8dc509d6 0x1d2c4f7817f13ae)))) (q (q (q (w 0x1c2c3a38887153a 0x363c52387291c96 0xe84234417f9ca2 0x250c0bf81c903f6) (w 0x207472889ef0566 0x392c38587471126 0x2c1441a417f8e52 0xace728815f1802)) (q (w 0x2e9a0bfc79902fd 0xa241438221043a 0x37b21d0ca0f0cfe 0x10344a185e51c52) (w 0x394426282b707f6 0x13167258a528983 0x28e243ac0ab0345 0x3f44acc91f176e))) (q (q (w 0xe224bfc7111ca2 0xe841258a630e86 0x11041fd8401050e 0x1d1c44987e3103a) (w 0x37c21d0c7290e22 0xe8418788d11b72 0xd144bf815900d6 0x22241e7883501a2)) (q (w 0x2f5c4a181f10252 0x1c443a38887153a 0x3944394817f137a 0x8744af43a19342) (w 0x1c44507867f0696 0x247c03c8874960b 0x2c14073818702b2 0xab422384410816)))))) (q (q (q (q (q (w 0x1242cb8e510976 0x39c03c81588977 0x327c187895f11a2 0xe8402484bb0616) (w 0x1ecc40e8a0f0cfe 0xf3c620874b1126 0x7c40948889150e 0x221c54e8bd71286)) (q (w 0x5fc4de87110e8e 0x39441ca89a10e52 0x21d46d8895890eb 0x2a1c1e78c410b2e) (w 0x250c0f881291112 0x1d1c4438a9d17ae 0x1ca40bf89bd0e22 0x327c58248759ca2))) (q (q (w 0xe8407380490976 0x1ecc4d08c0102b6 0x21d40f88c410e96 0x39445eb89430252) (w 0x2a1c4438a9d079e 0x1d1c449881d1112 0xfdc4de87110e52 0x5fc15682b70eca)) (q (w 0xe8652989ef098a 0x56c03e897f1069 0x21d41d0815f1802 0x2f5c4a1812903e2) (w 0x221c54e88891ca2 0xf3c39487110e8e 0x1d941fb89bd13de 0x5fc15682b7098a)))) (q (q (q (w 0x1ca414743a194a6 0x12ee1878440851f 0xe5426088d11342 0x182c15988350a42) (w 0x7ec6d8828f194e 0x4c451c8bb7123e 0x207472883a1148e 0xfdc4438a9d1126)) (q (w 0x165c15682b70eca 0x222454383cf1882 0x5fc4de87110e8e 0x13144f7872914a6) (w 0x61c00285ac851f 0x13ac2bf820d009e 0x22d41b787750886 0xcc42038b7d1b8a))) (q (q (w 0x3104267828f13ae 0x13143a583cf0ed6 0x20744068a87153a 0x1d1c4498889110e) (w 0x1ca4507867f13de 0x294c0bf89bd0e22 0x128424e862c800b 0x294c3cc800482ff)) (q (w 0x8360498a16800b 0x294c002878d14dd 0x1a243458dfe800b 0x1432d8a53048a) (w 0x19846ff8a28851f 0x294c12286890d16 0x37c2122c0050cb6 0x36a470e428f851e))))) (q (q (q (w 0x1a34345828f148e 0x1432d824514c6 0x9161878900800b 0x2dea147c6df0c85) (w 0x190a156c44104f6 0x12159c2e505da 0x17d466640059c26 0x2ba400787be856f)) (q (w 0xe8601c847685db 0xa12260c72f0a8d 0x1316111860f1002 0x370233fc3451771) (w 0x3dc3d1468983ca 0x1a363c689a48d17 0x321a400c6950ed5 0xd2a41ac5b10b6e))) (q (q (w 0x315a43ac223079a 0xa9440a48d19a2a 0xf4c40042a587be 0x20061c78c2e87bf) (w 0x19c440ac51b0945 0x272462a8934923f 0x256603f88769287 0x25fe082838f160d)) (q (w 0x30aa4d0c38f1655 0x9bc32a49bd800a 0x108410a82b893af 0x141c18385083a) (w 0x13df 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,235),(3,1491011),(5,548888),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(21,735374771010397199157640470569),(48,1035941177416278159),(52,64987179143083960426365063),(55,89464348029139843910148101),(56,122607224676495),(59,9408852905718818726041),(93,62266801009150399167463567),(98,4361173682034490242070852326752391),(108,67103094659984316997820566),(119,810733700538114069),(124,114852638899398225093468189),(136,11437512784544503373843),(166,7674750867053080682629),(169,8302034746649542385821),(180,1753254225954763819422961832527388271059811970501207703556),(188,1612345298226036774),(189,11806488200064943775769),(191,8707894637619850805385),(201,9371954918370355814558),(215,2393557084698662332589892580884502),(218,67405731857672160349945996),(221,1612349146651205670),(227,4503234731298638596562915014361230),(231,711654512695975969),(234,631419243840446821342454792354),(238,38388006895667805359087654),(260,1612345298225651719),(261,7932928714643804070023),(262,1013420430365892761),(263,8449455565305607004329),(264,62870599741582824055120008),(274,881448370657337264749968433157),(277,10773132750418941878276),(278,10773348923201055662084),(287,8707908163811694452869),(289,810742502202318980),(290,292185283740975168139364114449),(291,1026915284316102788),(292,1026919682631049348),(301,10846928735012546469894),(302,10847144907794660253702),(312,819750800968704134),(313,1035923583082487942),(314,1035927981128999046),(315,1035927981531652230),(318,4685909879624235917343),(326,1108003719927357575),(327,108203399286036679835312166),(328,38085258972469627871150124),(337,7416352313939464470676),(338,307041168638452088749129302044),(342,53175407670547263537568700017148239909),(345,108203214755541699262930991),(347,9408965504506736918687),(354,107598678058756990325727277),(367,7261870196598804012843447135625254),(368,114861087508177387602190381),(371,11437512780695877312527),(373,59488956659663841706005026728650768388),(374,3456776133339973017135667135255494038388785156),(375,128452426897000134244352014),(388,1441187618040832017),(393,8633945523490613698722),(396,1053948428160475298),(398,8560158544446727987336),(401,1098981675520925859),(406,1035941177416278183),(413,14646976032994075500562),(421,1387141674136010772),(425,1148536115768320150),(428,846777897163456660),(433,828761848849604741),(437,1396149973036613654),(441,11437512780696078565398),(447,855785096552431766),(451,9076653869361651949718),(464,112163609419913),(469,130870721258093759498174490),(471,11363577191111095369757),(475,7121271962204766388372),(476,9076897086833086128283),(484,14020088509750529450013),(495,114852565098911131977130029),(499,9335106447525364908189),(504,9335106447525834768546),(506,8781695141207319584934),(511,11806479192865621934111),(516,59489443474633438990124932787513712672),(520,609136019573626447386241253544),(527,9408893426020367302818),(530,3416421),(532,9408893424920318804130),(533,77078245219249011094184093),(553,869278850789572744),(554,9003087595839921340580),(555,8449437548707872800916),(559,887298196832829572),(560,896305396087570564),(561,950348591616016516),(562,124804368744580),(564,11806488200064943783967),(566,11953868503918762827780),(571,112163609419908),(572,125358017388676),(574,12027664488512367419398),(584,963883583378350214),(585,1035941177416278150),(586,14020097521899197530172),(588,93091568209844249846513669),(595,628938526951513701686440427536),(601,15053020595190753755202),(603,923326993851793540),(605,11806208975238779445265),(606,932334193106534532),(608,206715166171191),(609,986377388634980484),(610,4828598669015099560052797649971023293461110822),(611,119860593524899),(617,1040449725517054102),(623,66800826099900788803485832),(630,1031423831812808851),(632,14093884489946423025695),(640,12987449133546267705376),(646,7637744768021773295756),(658,163285396521064),(661,93696104915636158038614038),(665,119861130453138),(675,206716105719909),(676,11363716799950899027988),(678,569517405619501529370367164550),(682,122060220711062),(685,1148536115969646727),(692,109962437861416),(705,126035018123768025208995866),(707,74357940935342691024781490),(710,623996137740767002339090776239),(716,21104030009139818081447655068085469228),(720,1108007568822427798),(726,2150173130585465956269840052797468),(736,138553499295900),(738,515044718053547161499015979150),(740,122408425186410819356295234),(741,1144034165945630846),(750,93696437024588977114857494),(764,999917328065093785),(767,981897982155816976),(768,14093884498194169970782),(771,999917328669024391),(774,107602773289986198843457572),(777,15436906723),(790,1062977070777794724),(793,28318010464902690997973752619012672195767316824068),(805,8523224525002509721750),(806,131404995559591),(809,1071984270166769830),(811,13208364209366676987945),(831,63475357754257671850197139),(836,11806353092076256960529),(837,119989023840511190087385094),(838,123706333446184),(839,1112492474403037348),(843,1639370194458083372),(844,1639378441399271468),(851,9335097462319832473764),(852,1135037413527748780),(856,1648378493358686254),(857,1648386740299874350),(865,1144045712428351662),(870,38387748672791914205339686),(873,1396180210076278806),(884,257522057164172478927826354196),(935,7261870196599025378302320429162534),(938,67402300447992233511542822),(939,77078356151936474907336882),(943,1148555905367113890),(945,1144052860663316666),(948,14020088509751603486811),(956,1720444884026638398),(957,7416419872882147139734),(958,7748766872050519959116362566647870),(959,8781695141208258961583),(974,1751936540138848260),(975,3481897),(976,1769950938648330244),(977,1787965337157812228),(978,67102393593621030745907350),(979,1751958533056086060),(980,1823994134176776196),(981,3318039),(982,212949263467218831024366600196),(983,7748447747163028619411),(984,126035128903311657187844116),(985,3547445),(986,74357940935341591244529842),(987,7932991765588678590617),(989,1744450650623841049373604325670916),(990,3252503),(992,262470492037476332793191841836),(993,3350807),(994,3547417),(995,262460819745340580137078677510),(996,3547421),(997,1013431976714674336),(998,3547423),(1000,3252517),(1003,3252519),(1004,252559716987521837668862312452),(1006,14020097521899197530204),(1007,3449129),(1008,579423947990079194407487381654),(1009,3547433),(1010,1769972931565568044),(1011,124826092160020613624643610),(1012,1783483730447679532),(1013,126035017979635242799349786),(1014,1819512527466643500),(1015,1842030525603495980),(1016,549710364806472495737670254724),(1018,14499618272979467206722),(1020,9076653869361651695667),(1021,262463237744553761983627837444),(1023,15790975927630359339028),(1024,8523251546600475140246),(1025,2576175539735826751410799137669158),(1027,3137847),(1029,604184865318429934081275101316),(1030,3547447),(1031,14942340130748496445506),(1032,126035018231867610875183154),(1033,127243944051482240049889330),(1034,1044958822098583748),(1038,3547457),(1039,8264970107968898105480),(1040,1387163114612752404),(1041,70124486763719268796407943),(1042,3318085),(1044,3252551),(1045,3318087),(1047,3318105),(1048,3318111),(1049,14610298737421724516418),(1050,8302030241949530955840),(1051,14020097521897922011165),(1052,3416405),(1054,3514709),(1055,74357940935341590908985522),(1057,80273342496875),(1058,756685010740740136),(1059,419247151880939454853230208444748456411142),(1060,12950091770787864870978),(1062,1026900988382969956),(1063,900800198816596040),(1065,9076622340864584368191),(1066,3514721),(1067,80273342496852),(1068,1148536116574019785),(1069,13171538285660035973180),(1070,3481957),(1072,3383655),(1073,69823878703367138647023751),(1074,3449191),(1075,3481959),(1076,2941239),(1077,1643872141999194156),(1080,864771401797632064),(1082,93091014645392451370721300),(1083,1134987379439861884),(1084,571996308418521753707340882073),(1085,1143994578694602878),(1086,124826092412252981700476978),(1087,963850593599782998),(1088,819735405523927094),(1089,1035908187637710950),(1090,684627416702812184),(1093,3121529),(1094,1008886589873487968),(1098,810728206269186100),(1099,657604719426961424),(1101,7674624745369370738828),(1102,569517405582540486678446145689),(1104,7674552683927042113669),(1106,3137845),(1107,1040442028130336904),(1114,468407350286786580),(1115,35667591791666760671166496),(1120,887310291930628229),(1121,126034354072493372836585513),(1126,1035953268285317136),(1128,1000371008844382951361867161644),(1133,14094708658021262041135),(1139,572025879132659762),(1140,38387674885799675508817951),(1148,11363649245956354228265),(1152,35667148894162008299274269),(1158,4949472504704233369552123816231060),(1159,1040455222470844551),(1167,1040455222471213252),(1170,1031430430090764457),(1176,8080475631340185878675),(1177,711649014467035166),(1185,77076400513297743734030366),(1188,38387674885799676314124319),(1190,35062685984358542472372253),(1192,287233222680611878381157646344),(1193,1134992872366907445),(1194,8560316181430479790216),(1196,76169742915970285777748092),(1197,125357748199465),(1199,419247152002633912475140212974033521770502),(1200,126459138875433),(1202,1108003719121903763),(1204,532374065510010513126495125558),(1206,107598235332395619655786537),(1208,126457260343401),(1210,9371914347487110922366),(1212,7121204408760111628421),(1213,628947897159989213744088703126),(1215,1139511323186667673),(1216,68009493705635181274251412),(1218,98966516703367),(1224,7932928714642126086279),(1232,77075773324012987813666966),(1237,9003056068993060544676),(1238,1031448023215964293),(1246,626473526762809314453939830934),(1250,933445176853336177676560818217),(1251,8560329705973257527462),(1259,74357498236005667501957255),(1262,9408965508355497320607),(1263,8560329705973257527465),(1271,74356059178275094828253334),(1274,9408663734191356371094),(1275,4686035992508094652447),(1277,9408789837729701814422),(1278,69822882502617717389164677),(1279,6789217058628868120709),(1281,7932928713543084351635),(1282,11806479192865823432736),(1283,631420148985217471730276384918),(1284,119860593524820),(1285,35667591791666760805482528),(1286,815235655193903188),(1288,17047142519),(1289,14362787959),(1291,1013420430365892744),(1293,1638487),(1325,11363716799951167463460),(1333,115457101795695841048772687),(1337,11806208974138932191261),(1338,1638497),(1339,1835222),(1340,15034138709),(1341,6936804533563372576901),(1342,14093884498194169839678),(1343,14093884498192558907423),(1344,7261870196598804012851693875413014),(1345,3383607),(1346,14093884498192760234015),(1347,3416445),(1348,7564052382712138514580),(1349,1148544910586355878),(1350,544759509646406076895413289100),(1351,11437535333329435811862),(1352,945879886451055134943434170390),(1353,8302025743298779676831),(1354,11437512784544503603222),(1355,1108007568553951367),(1356,1148539965200285846),(1357,1148536116573626521),(1358,3383679),(1359,314474553264204533479919493149),(1360,56826191963905616159858828),(1361,689133764974641182),(1362,1013428127551529110),(1363,130300450209876),(1364,8301863582922177691784),(1365,7121271962204766388360),(1366,108203214782563847118823494),(1367,210564396515432),(1368,3121473),(1369,53199193175658590463164552),(1370,869283249036984350),(1371,455608181404255965171851526174),(1372,206716105719907),(1373,2287643992259098345492),(1374,9408807852679108141215),(1375,9335151507164830122180),(1376,73753182891143743537709225),(1377,968375087236669593),(1378,559594840701660380353788182552),(1379,559606929959856526646206447656),(1380,1391648023146627120),(1381,1040449725517078678),(1382,9076811512392851906713),(1383,1002839634482497711011386245124),(1384,999917328266420359),(1385,14093884496543291547703),(1386,9408852905719019782279),(1387,3137857),(1388,1026943867390058592),(1389,8523395679379461947524),(1390,12544200348022960848916),(1391,7121168378863580069916),(1392,2629943),(1393,9113790554088039424148),(1394,8523251547150365376678),(1395,1387138925356941332),(1397,9002857885867424587923),(1398,7933005284632488460420),(1399,3088693),(1400,9408695262688423854230),(1401,70125040170545079710187655),(1402,122060220457095),(1403,689132662241525788),(1404,833250047327371304),(1405,1044947826982305928),(1406,1053947328648847525),(1407,3416373),(1408,833250050884157480),(1409,1040449724912681107),(1411,9334881264245931221140),(1412,7010591510958125162646),(1413,1724914395571945504),(1414,6641553030194527731764),(1415,725163659089313856),(1416,8560158546095726952584),(1417,725165861937872960),(1418,725165861937872926),(1419,1044936279962443912),(1420,3449209),(1421,3088705),(1422,38388006981257641373130783),(1423,1144014365272825887),(1424,707149264137011284),(1425,1013428126947205270),(1426,14093884494344469831742),(1427,950360688727212182),(1428,57429880105953286979477646),(1430,2576175535806559587752570792615984),(1431,1040455223410417811),(1432,1144045712428294318),(1433,9224371956933029240979),(1434,2287643992258964013076),(1435,869294244422164616),(1436,968358042658701342),(1437,689133764974657566),(1438,7932928714643804045462),(1439,1040455223679312073),(1440,7416460413525734768776),(1441,1040445326731427912),(1442,38385793119740276106379296),(1443,3121461),(1444,108206203191132585085124646),(1445,11400650854583918886972),(1446,309521886338902304169849552916),(1447,32702415023542671729326757736682564768141433520132),(1448,7416311777694326096017),(1449,7416419867933875028113),(1450,8302034753246343725201),(1451,11437553318590417354790),(1452,314474553190408538990710325280),(1453,6789122481387425824901),(1454,257511175503540295367743766536),(1455,1044947826982289544),(1456,309521886338902304169849667620),(1457,711652310518341665),(1458,13540387581146570522690),(1459,274854729019115366590001463342),(1460,49186385326458575875424773454640259110),(1461,17613609726801645310645872814238875652),(1462,38387896201690914952200230),(1463,8634089656273022886021),(1464,3166850113202627131669033295454382120826470417),(1465,11363716799950899028004),(1466,89464347758918367367462917),(1467,1139531116677685405),(1468,76473561146694288360972484),(1469,11437512784544503603238),(1470,11437553318590417379366),(1471,5152281742740121736583994464714894),(1472,345767763502031222306502102209136212230292),(1473,75566866777478066511241399),(1474,9335178530961617551548),(1475,314470321470415540720478142508),(1476,42041825443638678169279933591151755396),(1477,38388006895662307465281567),(1478,9408911461862038323398),(1479,314474552304843223513463832608),(1480,287221736446443471758726299680),(1481,287221736446443471758726266900),(1482,833265998501306502),(1483,309521886338974364513270726688),(1484,114852565098911131373248581),(1485,9002857885867559002276),(1486,9076653868811761819798),(1487,8634116660276118233255),(1488,8633945525140149616802),(1489,8633927506343123763357),(1490,9335151507164830122148),(1492,9002839869819446468756),(1493,1720444882952634419),(1494,11437373174605322436639),(1495,519972560299795235629690440237428496515116),(1496,1108003719926767639),(1497,62870636653085369849487502),(1498,14020088509750529458227),(1499,126035128903307808897146909),(1501,6789117977787798569108),(1502,8191075032088595030158),(1503,93696104744499372399837215),(1504,9298023808193998979227),(1505,113260906021007),(1506,7416419872882147139732),(1507,11806208974137992675345),(1508,7084252354570109820981),(1509,19647332212727234408218646),(1510,9003056068993060806820),(1511,8302025743298712887456),(1512,13909313432329279291428),(1513,11806479192864883712025),(1514,75566940623001156840734867),(1515,14093884498192089227295),(1516,113260906135695),(1517,1040449724912705683),(1518,14905446628855839596585),(1519,1144019871287582878),(1520,37480722140567033904218156),(1521,284377893859581743626061815833913518716677039432286214),(1522,9371954918371362455710),(1523,118210789040275),(1524,9076694401758298259591),(1525,11275083816),(1526,1044958822098567304),(1527,9076870067985376272585),(1528,1144039663100477545),(1529,569516195697485668369336287366),(1530,828754151395762311),(1531,73751264213560904599675013),(1532,1026930676807311390),(1533,7416419867934143488133),(1534,14094172729670303137886),(1535,1035953270835454006),(1536,828750302635278469),(1537,1148545463832068262),(1538,846777897163235461),(1539,126457259827241),(1540,2064501),(1541,105014636109975),(1542,9076843046387410083975),(1543,1022420481855627428),(1544,1022418282630906004),(1545,1067447680156934276),(1546,1013430327111630998),(1547,1148541614467629206),(1548,1040457422433992870),(1549,74355727132375417770549383),(1550,8523224525002509566087),(1551,67102393539577835217404049),(1552,9371810785588952809630),(1553,114852565098911130903347229),(1554,9298023808193663434908),(1555,8449437547608159715461),(1556,9076626847213997645974),(1558,55617081717386495296479377),(1559,8523251547150365401238),(1560,572025879132880958),(1561,8560329696077853819015),(1562,1148541614467727510),(1563,123707944042560),(1564,74357940935336641697374386),(1565,67102172214685994126139542),(1566,631420148985217473379543826582),(1567,1724914395572043808),(1568,14020097521899197399100),(1569,1040455222471213192),(1570,85772108734599),(1571,9003056068993060806857),(1572,9076870068535266418886),(1573,14093884498194169970750),(1574,1026930678417924150),(1575,9297978754048064987190),(1576,9298194926832661831741),(1577,9298059818841827450941),(1578,1148518522441425049),(1579,1720444884831944766),(1580,125357748199508),(1581,810733703222796349),(1582,522466313918402277334697787524),(1583,16913301621),(1584,262474118076930293647676858374),(1585,1135032463845720169),(1586,6752319063033396625460),(1587,14094388902452215595070),(1588,9002857885867424759941),(1589,1071984268623061157),(1590,6678428501746964791380),(1591,1130538760830238870),(1592,13208332683068297371689),(1593,1013428127551135879),(1594,35667591818709801798221862),(1595,968373436358566035),(1596,968380035039142047),(1597,7416460411875863240837),(1598,9002880406064719110308),(1599,887303695062114436),(1600,720660063086346249),(1601,886400735277397602011667947561),(1602,1008926177124515936),(1603,981897982156210240),(1604,10201260056),(1605,14093884496544365264951),(1606,62871559003799854209179781),(1607,9076667383459068944534),(1608,115457101795695840444506143),(1609,14362542104),(1610,1711506404651393084),(1611,968387732626989206),(1612,14020088509750529499195),(1613,9408965508355497582782),(1614,89464347821974261453889544),(1615,14093884496544902029359),(1616,38387896309799845997486127),(1617,10921215642751927107592),(1618,1040453574143393993),(1619,122060220588179),(1620,13134604256868827963428),(1621,933445176853336168330711982121),(1622,93696104699460627078701094),(1623,93091568209844249846685716),(1624,108203214755541699262603271),(1625,17047535735),(1626,35667591809702602409263172),(1627,11437841578103627202598),(1628,107598678076773038438522948),(1629,85765463941141),(1630,1720444884563615838),(1631,1720444882952659003),(1632,9076622342514455814294),(1633,1148544913740849353),(1634,8191322730618124664967),(1635,8191322753158112985223),(1636,11806488233050628382752),(1637,108312969494662),(1638,1148555359436914878),(1639,134702322122836),(1640,7932969250889076744342),(1641,13909313432329279275016),(1642,9408879931166014644392),(1643,74356870862035935812698271),(1644,118207567093831),(1645,14093884494345342009403),(1646,7933050317332106633369),(1647,579421832775745762476176982148),(1648,269902968788186869195566759980),(1649,33551602663459632861003820),(1650,9002857885317668872356),(1651,9076843046387410460847),(1652,981902380337037398),(1653,1648378493358686257),(1654,968389382095954055),(1655,8449433044008532385925),(1656,1067465272343003277),(1657,5132053815798301307210009802981533),(1658,15237582613718174720022),(1659,292173496529775496914805170198),(1660,15237582629114894598206),(1661,8560329699926614810760),(1662,122060219670551),(1663,1040449725382860936),(1664,314474553190408538990576066592),(1665,1004420922860011550),(1666,9261364504478491115668),(1667,108202698242201285109932073),(1668,7674633752568625479820),(1669,292173496603584993957834391574),(1670,8560226111637156855941),(1671,1715907196182986784),(1672,1040453574143320214),(1673,8560316181430479683716),(1675,609136625549358428175966994566),(1676,1044945627757289607),(1677,1044949476249747589),(1678,8560316185279173566662),(1679,89464348038150891925479460),(1680,1396198901773951014),(1681,93699942342885263777652774),(1682,999917328266616967),(1683,1040457421293019305),(1684,14362001481),(1685,66498484090639526938181777),(1686,7674633752569565028492),(1687,93696104744499372198453270),(1688,12027664488512367419431),(1689,11437445232199360462895),(1690,93696104915636158038458375),(1691,7674638256168252850309),(1692,140202431144134),(1693,114852565098911132446892085),(1694,122608969900183),(1695,549707643026093256057979797638),(1696,557139212270719285252192338054),(1697,62871706577752443885592712),(1698,1753288),(1699,60754721230774898969837608),(1701,7416419879479216906373),(1702,1720497661725851710),(1703,7932928714642595979412),(1704,549707644132933932576710770832),(1705,1035941177416278153),(1706,609136020865038158979241525385),(1707,1044961021390258340),(1708,711647912471830561),(1709,9076798001593969991833),(1710,1008926177124515925),(1711,6789122481387425898629),(1713,63778253305456582278062212),(1714,6789122482486937452679),(1715,828749752879423623),(1716,9076870067985376362662),(1717,6936804533562298777733),(1718,828750302635262087),(1719,4503205020737253030085446568378502),(1720,9003056068993060610221),(1721,6198813158030546354216),(1722,9003074085041173471396),(1723,671093523109830709),(1724,9076870068535266394247),(1725,3088695),(1726,9002961468658854166676),(1727,74356870835014338048475289),(1728,7416419872881677353108),(1729,70730610069669692843434119),(1730,981897982155882520),(1731,8302025739450421870751),(1732,981889732597473426),(1733,8634089656273023344775),(1734,70126220762173494038659208),(1737,1031448023216103557),(1738,11806488200064943972400),(1739,1013431976714641568),(1740,74357719601440902302261449),(1741,9408884439714182586569),(1742,8560329705424642711685),(1743,6789194545579406041221),(1744,8449455562006065258644),(1745,4462669916623847844076646281920645),(1746,4503234731599910820776388678795406),(1747,968373436022988947),(1748,8781695141208057897161),(1749,8302025743298712903840),(1750,497709930947489951444236419220),(1751,15385107008019447037972),(1752,66497856775238581711192197),(1753,828750302635253896),(1754,1108003719927685270),(1755,8117414155483744403489),(1756,7416307274094698725521),(1757,2474746160557239841457292339200020),(1759,7674606730970861240456),(1760,11806208975237504303121),(1761,1044947826981798021),(1762,14093884498192558989367),(1763,11806353092076257116189),(1764,999917328669073543),(1765,11806353092075787255839),(1767,11363757332347545362452),(1768,93091568047714663261249556),(1769,8560257636834548449415),(1770,35667591818709801798221894),(1771,574473698252265855907775185030),(1772,1032478869355459468289500438581),(1773,11806208975238779346969),(1774,1013428127148531847),(1775,8302034753246612496544),(1776,64987400661665223802036359),(1777,7416419867933875028103),(1778,8412620629999650668676),(1779,7416419880578728534151),(1780,8301863581822666064020),(1781,7932955736241568268438),(1782,999917328065290393),(1783,1135012671898681519),(1785,9076766473646994022553),(1786,93696104915640006664953897),(1788,1008926177124515865),(1789,309520677413136735485586300957),(1790,8301827550826086908040),(1792,2576140873485828577022894038941727),(1793,9039706321523815121043),(1794,11806208975238779363357),(1795,1040457422434017446),(1796,1148544913942175945),(1797,64986552030352146263359623),(1798,574474002033395896488501248134),(1799,170981977915496),(1800,4259615217133407037068699517697311712884391967),(1804,130305551278212),(1805,631423777755100336306609701014),(1809,89464348038150891925479432),(1810,35667591791657413547180068),(1814,114852638899398224623665181),(1815,7932969247039242313876),(1816,38387674885799675508809757),(1817,7932928714642595979400),(1820,492749102924242514252317917318),(1821,38387674885799675508809753),(1822,113945944503149959179591718),(1823,74357129229043508522041494),(1824,8301863596116719902856),(1825,68009493773203470409785497),(1828,70124486754712069675884677),(1831,8560226109437932413073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753414,get4 s2753414 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753414 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2762013c02716e9 0x2682507c8fb071e 0x19c46014a29867a 0x7c410188b29473) (w 0x8741e5834a948f 0x298e3a98c9094a7 0x1ddc27387510965 0x8743194a6f8ef2)) (q (w 0x1dda319c2230662 0xa0a3bbc753074a 0x18445c64ae9857a 0xe22582c66b0d6a) (w 0xe4c0ad4b2b8e7e 0x169c2cd883296eb 0x1a6c33b862c971b 0x296e1e38a5a974f))) (q (q (w 0x69e0d581a70fcd 0x9ca0d5c39906b1 0x7c447f4bb980be 0x1e4c3ca89e69807) (w 0x85c10a83809857 0x1e2c3c489e69923 0x8741eb834a9a2b 0x3586199887c9a93)) (q (w 0x1cec30886b51ad1 0x363e12986469ad3 0x36463c3879314ad 0xa226dec7931369) (w 0x1e4c4e742898586 0x37c633586289b9b 0x37c26fbc24b1ad1 0x1420f4df18c22)))) (q (q (q (w 0xae600282b8883f 0x2e8a1f3c00507cd 0x145d04ba3800a 0x1f8600287e09743) (w 0x10a257ec00515f9 0x141f84429800a 0x2e060028b8087e3 0x281a61ec0051879)) (q (w 0x1400b4a07800a 0x76002801c802f 0xc62010c0050041 0x1466f4319800a) (w 0x360e0028d8299bf 0x362a189c0050625 0x146794d8b800a 0x2dbe0028b6e99e7))) (q (q (w 0x2362002c005173d 0x7d655a88f103ea 0x2e7e0fc8205122d 0x248a6ffc0171129) (w 0x384e48488ff18aa 0x220270ac4030fd9 0x2aa270bc0170042 0x744414e1d811e)) (q (w 0x2fb270fc0170042 0x37fa710c0930cfa 0x26aa6ffc021003a 0x2e7a713c6790466) (w 0x844224e2981ea 0x7bc56f4e2b802e 0x38d6307861e95bf 0x49c05c8da50389))))) (q (q (q (q (w 0x2b8e3758ae28173 0x110271bc09f008d 0x39161a688470576 0x391e1df83cb0fd9) (w 0x2f12725c3d51209 0x7844584bc583f6 0x85c109835e9c9b 0x394e30786209ca3)) (q (w 0x36fe10185211b7d 0x3bc46b80f511c1 0x2c54601891681df 0x268613289a09807) (w 0x395607e81031119 0x242a72bc7cf0459 0x339272cc20503f6 0xae2672c723046e))) (q (q (w 0x12a272dc42d084e 0x4244424e5d8cfa 0x160a72fc8d70202 0xcf44d045838e9a) (w 0xf2c113834c9343 0x398e1a2864a9cc3 0x39960fd82031161 0x385a715c01d1c55)) (q (w 0x107415c4e17803a 0x399e05a80c6883b 0x2b9212ec2e504b9 0xc4c14f4e6984ce) (w 0x249611b89250cf6 0x223220ec4210839 0xd32735c1330272 0x33ac2204e6d8586)))) (q (q (q (w 0x1e9415c4ceb8eea 0x1e6461b47a59cb6 0x39be64f8440986f 0x2f12738c7931345) (w 0x38845134bc5820a 0x4a40f8815a9ce7 0xa5416484289ceb 0x42a73bc73f0702)) (q (w 0x42e06b8011025a 0x194273cc0250f51 0x1d7c21546b98d72 0x380c1ae442b8572) (w 0x1d7e1a0810102d6 0xa7a6a0c1771a81 0xbcc0e24e038cf2 0x1a9e35382b89cf7))) (q (q (w 0x24c106867d15e5 0x19d4244895495e7 0x83c60786a69cfb 0xa6c14f82f107e2) (w 0x4145d18358841f 0x8dc58b820e8d4f 0x18ac0218e18841f 0x1bec1af8e198c5e)) (q (w 0x8bc15c4e7f8dee 0x2e8c1ae8359067e 0x16c42db80209d03 0x1a74237862c9d07) (w 0x39be2058e6e9d0b 0x3a1e1a785390ed9 0x3a2640e87b31c89 0x3a2e37586f70c5d)))))) (q (q (q (q (q (w 0x11ec4aa4e8d88e6 0x3a465f484609d1f 0x3632749c2f104ed 0x166c3e04d8d8cde) (w 0x21ac34b4e958b4e 0x3a5e216838890d7 0x1fea74cc5a911ad 0xcc42ee47fb84b2)) (q (w 0x2a2e545864a8bbb 0xae270ac3fd1c29 0xb041524e9b8d72 0x3a7e5c3877c9d3b) (w 0xbaa750c0f51245 0x1ba43fb846b10c2 0x88c307802b06a2 0x18ca751c3310e3a))) (q (q (w 0x35244af46338442 0x376638e8dd89a93 0x32a752c6b70ca5 0x24c18e4ea785a2) (w 0x11cc120862e863b 0x3aae03186549d53 0x3ab64cc86671499 0x2c5a5d2c71f1749)) (q (w 0x194258bc9630126 0x199c4794eaf8d7e 0x26dc33389889d63 0x219c11282ea9d67) (w 0x201440484250f3e 0xcc4111860f0e32 0x92c10d8aba9d6b 0x2745b84eb781ea)))) (q (q (q (w 0x744274b71831e 0x3a9275cc021002e 0x147574ea58902 0x2de2002c73b0572) (w 0x20473e473b88de 0x366635b8d9896f3 0x38d273eceb51be9 0x2b5c5d54e358cbe)) (q (w 0x3ad60ec89169d5f 0x3aee3ac85b30edd 0x3af6355824b0ca5 0x35d2673cce70571) (w 0x197c7514d758cd6 0x3afe3d48e469d47 0x36ba760cb1f1259 0x9b474b4daf8dba))) (q (q (w 0x3b0e19883ae9d2f 0x11cc0ac80410c5d 0x3abc5c94ec58112 0x3a5e3a18e969d5f) (w 0x14ca763c58f0301 0x2e0c1dd80e30b22 0x2b241a740e38686 0x31fa1ddc331080e)) (q (w 0x13846784591807e 0x2fbe3a08bee9707 0x3a1263fc33d19dd 0x19c47524cef8cee) (w 0x208e1ca882299e3 0x39224b6c65f12d9 0x1ca43004e498736 0x1f7638587dc9d0b))))) (q (q (q (q (w 0x2d525e2c39b1789 0x2346df4ea58406 0x390e1ca8e429b7f 0x3aa22eec7350bb9) (w 0x1c442a44ea98e46 0x36663388d988a93 0x12625f0c2bf17c1 0x198c71144998e36)) (q (w 0x38fe3a28e3e9c47 0x363a6fac7371be9 0x1c641124d8f8e6e 0x398638d8e60844b) (w 0x10aa1cbc3971249 0x1c5c69d442b9746 0x34ee00c8d40924b 0x25a26a0ce511d01))) (q (q (w 0x1c5c5db496986ca 0x328639a8ca0976f 0x21e271ec7351c79 0x6405c48798bca) (w 0x39fe3758e7e8173 0x2c725c0ce511701 0x95c16f4b1d8e22 0xbae11182ea85bf)) (q (w 0x2f8a22cc45914dd 0xf6c5db4a6f8e2e 0xae38d802a976f 0xb7a05cc4bf0171) (w 0x32f422c42df8e6e 0x21843cf82ea88b3 0x3a0640b843e97c7 0x1e9255fc677157d)))) (q (q (q (w 0x5a60fce5b183e 0x1912764c50f0a06 0x70a765c36d10d2 0x3abc2214ecd82de) (w 0x77c0f188d69d5f 0x3b4604181589d9f 0x17725bfce7b16fd 0x256c4c94e7b901a)) (q (w 0x24a4333893c9da7 0x266c32e899c9dab 0x198c5274ed792c2 0x198c47a4ed99332) (w 0x3ac446f4edb91be 0x3b4c332899a9d63 0x134423b4ed392b6 0x140c6c3449b8936))) (q (q (w 0x297c32e8a669b0f 0x26dc32e89b89dbb 0x2b6656c8a4e936f 0x350276fc0f71d7d) (w 0x197447a4d41820a 0x19744bb4ee191e6 0x19745124ee392e6 0x198452c4ee58cca)) (q (w 0x1192772cee51446 0x3b9e00e8021002e 0x2b9438283430009 0xe12002c2670852) (w 0x1fe2572c217042a 0x31a3fcc34f07f6 0x6e60b781b916de 0x179c774c0b70389))))))) (q (q (q (q (q (q (w 0x3bb623686209dd7 0x277a777c2f30571 0x6e24efc46508c2 0x1fb20dcc09f03d6) (w 0x3aba1ebc3c507ae 0xccc1a74ef1881a 0x32be38d8cae9de7 0x111c221840117b9)) (q (w 0x2cce59980209deb 0x2c3ce87b901f5 0x105c1268b7a81f7 0xe540918e628f3b) (w 0x398e05980c68f73 0xf5c07480f30f51 0x3bde38f8d7487af 0x2d02564cac911f1))) (q (q (w 0x12aa77cc39d0126 0xef47404efb8a0a 0x131c2314e819506 0x1f8c12984c49dfb) (w 0x1712262c2231952 0x11122e2c2a70636 0x9ec0dd4ca9860e 0x32a277fc70d1c6a)) (q (w 0xc6c15c4ca98816 0x273c73583888637 0x1292735c3fb080e 0xc8c4a74f01811e) (w 0x3c0e65e8a6c8647 0x111a2e2c0b50b89 0x213a1e8c3d10616 0x3be44b14f058106)))) (q (q (q (w 0x61c45a4ef9842a 0x250c4d741898312 0x85461688969287 0x7c00a801b0426) (w 0x3c1e1fe87e4985b 0x191a107c67b041d 0x1344314464788f6 0x19744f444d189aa)) (q (w 0x19944f04f0993d6 0x199448c4f0b93d2 0x27ac33089e09e1b 0x3c4600b84629e1f) (w 0x3c4e53386611459 0x3c564dc8661135d 0x1d1a78bc9c50e8d 0x80c3054f199c7a))) (q (q (w 0x12b402d84a29e37 0x3c7e09c83889e3b 0x5a702c3cd1c09 0x2d52790c5050a22) (w 0xa4c2564b5583fe 0x3c8e20584408527 0x3ea78fc26f1e3d 0x7944584f2581a6)) (q (w 0x101c4c54f2783be 0x2acc14a4f29934a 0x27c11a86a7062a 0xe6c04681f7002a) (w 0x2ace0988aca862b 0x3c82795c3cf172d 0x15cc51b4f2d9a72 0x289c24280769e5f))))) (q (q (q (q (w 0x28dc2b5856f14a2 0x27545308f2f11ee 0x28da798ca6d148a 0x23047394f338ad6) (w 0x2fa45f988430ade 0x329c31a874512fa 0x1c1c2f18a3700ee 0x3752739c131186a)) (q (w 0x2c04331872b0e1e 0x1dc23d8a371ce6 0x39ce4ea86850d06 0x23da79ac88b0e8d) (w 0x29447398f2f9e5e 0x3cc45368a451e66 0x26ec49289ec9ce7 0x3cde4c888429e63))) (q (q (w 0x24c4b480430951 0x19844cf8a271b02 0x190c23d865b0cc6 0x4c434286830c92) (w 0xfec2e387788c93 0x57a4b4c37f1c7e 0x3cde0988c011e6e 0x19a45308acb144d)) (q (w 0x22ac58c87470cc6 0x1ca42ab85c7197a 0x1a0c3318c749e73 0x1e4c5344c758d0a) (w 0x32f44548a87124a 0x1ca434386810b8e 0x37563318dd4997b 0x155423d848514c2)))) (q (q (q (w 0x15bc5288a27197a 0x27b43888a370ad6 0xe3c1c98b011376 0x1ca409886850d06) (w 0x381448e468593aa 0x20744f689411603 0x22b410281f103f6 0xfec2b5877514a2)) (q (w 0x14bc1c18f37146e 0x1a1c3888f390e0e 0x1ca409887450d06 0x369c6b58842997b) (w 0x3cda421c3ad0766 0x81421b4d6b9406 0x35ac7998a5110f2 0x1924530826f1086))) (q (q (w 0x92c3ba88ab10ca 0x33041c3838507f6 0x1a0c343897d067a 0x1ca409887710e8a) (w 0x207458089ec8c93 0xfec456820503f6 0xdfc4b48f371282 0x25f413387b910f2)) (q (w 0x1dd2421c1310d06 0x24742068e0515ae 0x1a1c0f881fb1282 0x14bc6aa491d8d06) (w 0x57c3bd8f371283 0x27b23bdc1310e8a 0x210c3bd8205123a 0x3ccc528477b8e52)))))) (q (q (q (q (q (w 0x26ec65e899f0ef6 0x19264ea86850c92 0x154a342c6b71891 0x1924797477b8de2) (w 0x3caa324ca451ce6 0x117a421c1d1081a 0x1b0c635491d9a36 0x25a615384b50a22)) (q (w 0x3ea4eac24d16d5 0x1e8c4198b8d0b3a 0x5943f548338016 0x179c06c860a8fd7) (w 0x2c06098838881b3 0x1944327806704e1 0x2e362bc88ec96d7 0x15cc624c56f11d5))) (q (q (w 0x32f61e6894898d7 0x28ba6aac0670711 0x11fc2a94d6b8ae6 0x3cbe2bc8a1c9ce7) (w 0x39ca799c7291495 0x346c2314e738bc2 0x11fc7398d25194e 0x3cde2f087450a06)) (q (w 0x67c0ce803b0155 0x117c66f891e9e73 0x7401080171c3e 0x37ce3a28df29e77) (w 0x3cf6674855f1411 0x154c79fc7030cb1 0x1c0c2a94f418e82 0x254611189509e87)))) (q (q (q (w 0x28227a2c5151bfd 0x1bac3bd4f478a2e 0x3d262b988848ef7 0x3d2e38787111361) (w 0x3d36255867708f1 0x23f47a7c5731479 0x31be37a8c6e9ea3 0x15542ac858b0bf5)) (q (w 0x4fc09b845e9ea7 0x110c57086d29eab 0x33a7abc40716b2 0x2fa7acc51f064a) (w 0x10da05fc1bd09f6 0xe1417983430626 0x48444b41bd86fe 0xbce04780891166))) (q (q (w 0x24d446281211e09 0x5840ad8d6d05e6 0x1d246a6855685e7 0x392189c6f50dfe) (w 0x13ee2978345026e 0x1d2637d87070aa5 0x353623084630aa5 0x24ca782c5c71861)) (q (w 0x3d6e4408871129a 0x27927aec56b10ad 0x1d1a7afc9e30abe 0x206c5418b190da6) (w 0x4a440046d3902e 0xf5457b835c9003 0x205a7b0c349077a 0xf3413e4cf999f2))))) (q (q (q (q (w 0x208c04389de9ec7 0x1ee41ca82670536 0x277e2af8a309047 0x3d9610a82190ca9) (w 0x3d9e4b58741090a 0x2f6c251828d1239 0x131a48ec4850e82 0xafc1414f698b62)) (q (w 0x224c3f1821f1c6a 0x1eb210fc889084a 0xdac1b6804d01aa 0x1cbc16f82b31c46) (w 0x1363f1880d04a6 0x6c00a801f10ad 0x3bde34d8ef681ab 0x2b0a7b5c56f12cd))) (q (q (w 0xe545614f6d871e 0x547b5884e9edf 0x3da27b5c01b003e 0x2abc3ba4f698b6e) (w 0x2abe385874b0e52 0x17627b8c4cf0b59 0x2c0444048499092 0x215a7b9c3fb080e)) (q (w 0x7c7b94f758ade 0x85400d8015042e 0x3dde2af88569ee7 0x5400f86711ece) (w 0x25de7b589770036 0xd4e4938b3b06a5 0x2c0443d8881080a 0x85410b83fb1ee6)))) (q (q (q (w 0x6c00f801510fe 0x541a9887e9ed7 0x3d9a1a9c01b003e 0x157c4b34f678ce2) (w 0x88c7b7894a9ee7 0x7c45a834b1102 0x2e227bcc01b002a 0x6c00a801f08fe)) (q (w 0x1cac65587469713 0x1e2443d4f7b8cc6 0x17942aa847b1ef6 0x22044388f5b0256) (w 0x6c01189770cc6 0x25ba7adc015003e 0xfe47ad8f7d8ad6 0xef438782b50552))) (q (q (w 0xc2c19b87c09eb7 0x13ac2bf85a7060e 0x31046ca8b57155e 0x1e344c384071b8a) (w 0x2a1c54e856b12de 0x2224443881d101a 0xfcc4c187471126 0x211433182531eb6)) (q (w 0xd841af83bd0736 0x25f44ae8213042e 0x21c443f89770e56 0x23747b980d50e1e) (w 0x6c00a8881129e 0x2d241a943f3803e 0x31043b6887b0dbe 0x22244438a8710c2)))))))) (q (q (q (q (q (q (q (w 0x16a41ea8747129a 0x6c00f80150e56 0x1e247be43538e1e 0xd4c5a4c9830f13) (w 0x21c44bb80d51102 0x8c00d8015003e 0xd4e00d8015003e 0x3dec3a38cd91c79)) (q (w 0x3366129872b080e 0x52c66c835310f5 0x25dc1298f5b0646 0x354387887110fe) (w 0x7c00d80151102 0x3520a5c94f020a 0x76c61643538f12 0x20746ca8443060a))) (q (q (w 0x261c20387471126 0xc8c1de83f906a6 0xaa40a5894b0736 0x21c44bb872b056a) (w 0x8c44080d50e1e 0x7c00d894f020a 0xe6c58b414b802a 0x196c33086631296)) (q (w 0x310454d887a8553 0x25344448927150e 0x260c2d483d50e8e 0x52c01186f10e42) (w 0x21c443f872b020a 0x253c15480d50e1e 0x6c00a888112ee 0x365c4b7414b803e)))) (q (q (q (w 0x171c2cb859f0392 0x101c6e28c410886 0x58404788968647 0x101422181c903a6) (w 0xc8c43d8a9b1266 0xc8e00d8015003e 0xc8c1a9c56f109d 0x20741098359077a)) (q (w 0x2a744448a871126 0xaa44c18747110e 0x21c438789770e56 0xc8e00d8015003e) (w 0x11ec2ac8f6b1a41 0xe6c422825302f2 0x221c40688610646 0x1c8c42687471126))) (q (q (w 0xfcc37586f10e42 0x21fc39588810296 0x6c00a801f10e2 0xaa47b980d50e1e) (w 0x3db446e8977129e 0x3dcc43f88dd129e 0x52e00d801f002a 0x19dc322847b1c9d)) (q (w 0xd2c372897304f6 0x147c073834f1ef2 0x724187889716a2 0x1ecc43084430882) (w 0x1d1c4498887103a 0xfec098872b079e 0x85c10a87451602 0x547b788450cc6))))) (q (q (q (q (w 0x3522154c01f0036 0x25f44ae83cd01ea 0x11bc35286308647 0xfce38f82190426) (w 0x11fc5c4852d098d 0x10da1fcc3f30e3e 0x131c352c5f10be6 0xfe42ac85550a5a)) (q (w 0xfce15a82af07e6 0xabc23f86a50aa9 0x39845c343f9856a 0x2eac65f8779164a) (w 0x224c44387b3153a 0x10dc2f2874712de 0x257415a82af130e 0x6c00a801f10e2))) (q (q (w 0x1a962e383fb0e56 0x155435280771ef9 0x260c1f9884d0cc6 0x25dc06a870f0552) (w 0x854580813110e2 0x3dbc4228745042e 0x7c00d801510fe 0x6540518d3e80ef)) (q (w 0x16ec0f3876f09c6 0x119c12a83231206 0x25b40bc85110d42 0x1abc3d9842510c2) (w 0x1bc44498889110e 0x155c3a38dd50dfe 0x2d244c384370d4a 0xabc264807708f6)))) (q (q (q (w 0x2114331872b056a 0xfcc426860f1ede 0x35438782a91306 0x4c41fc897710e2) (w 0x85c10a87451602 0x6c00f801510fe 0x17ac2f6843680ef 0xfe403b84c70b42)) (q (w 0x1d1458082b5055e 0x21fc0988217042a 0x1de00d801f002a 0x85e2f585f1098d) (w 0xd4a12ac6ad1091 0x6c00a801f00ee 0x1e1c43d407781aa 0x54449880d16fa))) (q (q (w 0x1d1c129801b003e 0x21c439583cf1306 0x1dc44080d50e1e 0x198c00f801b002a) (w 0x2cec5dd42a992ee 0x20344818bbf124e 0x22d444980e701ea 0x1c3c00a872b0e8e)) (q (w 0x37d2191c2530cc6 0xaa419143f39c1e 0x21c44bb8845073e 0x1dc440834901aa) (w 0xaa600f801b002a 0x3df4191c5b71bbd 0x155424982a3021a 0x18d400d8015003e)))))) (q (q (q (q (q (w 0xbb2151c4b50692 0xfe619880eb01ee 0xaa406a82a312ed 0x10cc21a85f50256) (w 0xabc0a58077056a 0x5400f8f7310fe 0x3df2151c8dd0036 0xabc21982a303e2)) (q (w 0x52c03b80d5056a 0x258a151c8dd1ee6 0x84c3308ee319de 0x2c9474f44338c6a) (w 0x25bc20385c908b2 0x25743c38793130e 0x1f0221ac4c912fa 0x1fbc21a46a189ca))) (q (q (w 0xefc1e589831c8e 0x25f445a8435879e 0x34cc4438a9d10c2 0x10cc3a38893101a) (w 0x2204198870f0e56 0x1a9600f801b002a 0xdc221ac97d0869 0x1e8c11682590412)) (q (w 0x25f44ae87e90fa2 0x1d4c0d342098e56 0x96415d83f90412 0x17745be8d950886) (w 0xaa413c895d080e 0x3dc21a8b73103a 0xcc469986a501d6 0x20344438861153a)))) (q (q (q (w 0x10cc3a388930f66 0x1c3c43889770e56 0x52c03b888101aa 0x6c00a88dd1ee6) (w 0x1fcc18841a7803e 0xfe43d1831183a6 0xff45bd844304b2 0x9e44ae82bb0412)) (q (w 0x10d45b9881d0552 0x34cc35280eb01ee 0x221c4308a9d0662 0x1d1c44987b3101a) (w 0x21c44bb872b0866 0x1dc44080d50e1e 0x5446e8f730296 0xa623c4c01f0036))) (q (q (w 0x2f433c8329011a 0x39842fa81c712e6 0x101410489271676 0x21ec3c4844107fa) (w 0x3dc21a8b73034e 0x2a7469986a501d6 0x207440687b310c2 0x10cc3a38893110e)) (q (w 0x12e415482790546 0xabc10a8213096a 0x21fc4bb872b056a 0xcc406a870f10e2) (w 0x23747b980771102 0x52c00f801b002a 0x13dc27e8e1a817b 0x168426341a78e7a))))) (q (q (q (q (w 0x85c0e281a70413 0x21ec4938b3b0e7a 0x36541fd84050392 0x5443f8441088e) (w 0x822151c01b003e 0x71a104c2170e7a 0x85c10484bf034e 0x7c1fd840710f6)) (q (w 0x71e15a801b002a 0xa620d3c1a70389 0x196c331894b0126 0x258c6d680e7116a) (w 0x71c22181c90ade 0x85410989271676 0xc141a480d510fe 0x1dc44080bd0546))) (q (q (w 0x21c44bb8f730296 0x237400d8015003e 0x58433d839e838f 0x393c252819708f2) (w 0x33406084f71b56 0x5428e808f019e 0x225c1a982af0036 0x7240eb81d312de)) (q (w 0x101453984431206 0xa8c18281c7034a 0xd2406a887110fe 0x23747b980771102) (w 0x52c00f801b002a 0x34bc59d40bd817a 0x252c4b78981021e 0x1984331856b12c6)))) (q (q (q (w 0x15243a3890301ce 0x2a0c57f8b19075e 0x2f440b88191036 0x1c3c43889770e56) (w 0x1dc440833101aa 0x6c00a88dd1ee6 0x1a2a03bc14b003e 0x1e4c7be40bd81d6)) (q (w 0x52c03b83cf1306 0x5400f887101aa 0x13dc0e040778036 0x1da06ac5551a7e) (w 0x52e4b38f7d0f32 0x65e10c82131799 0x19020e3c3931585 0x1ff2104c6431a62))) (q (q (w 0x85e19887f717c6 0x171c2f28b1d1265 0xa8e28e8a928433 0x2c8a154c13d183d) (w 0x166c3b642af8256 0xcc41e78d0a856b 0xcf439087568867 0x179c0f880b8886b)) (q (w 0x179e2f08a968173 0x1daa321c5db152d 0xa261ee830d0512 0xc3607f810710fd) (w 0x21fa1eec12d1341 0x21fa345c123025a 0x1022352c07d010e 0x398a204c60f0566))))))) (q (q (q (q (q (q (w 0x2ed447c407b80f6 0x2f1a3c4caff150e 0x74c22347d183ca 0x145c2e547f3861e) (w 0x2ae432245cb8a16 0x1f6c3cf8861111e 0x1e7e24586848c8b 0x16823edc25306e5)) (q (w 0xf3c5c847fd8bda 0x3c8425648f98e2e 0x27bc1a182b89207 0x257632d8746924f) (w 0x36024b1ceab1a2d 0x183c37449738736 0x25f630889c692ef 0x16424c0c08f019d))) (q (q (w 0x334c3a3498385a2 0x66c5e081a2930f 0x268604680ce8337 0x27be1ea81db088d) (w 0x25da55cc3931c15 0x176c2d049778446 0x1e642b58a569603 0x247e242891e962f)) (q (w 0x28f258bcb1713e5 0x36c2304b238ad6 0x3b45c940418082 0x1dd206dc33103b2) (w 0x2a744198dc509d6 0x205c01680e9009e 0x23e45c98d0b0b56 0xcc45a28d010886)))) (q (q (q (w 0x101c06d87350e96 0x1fc206dc3d50e2e 0x74c6e048338bca 0x2e260478bec9693) (w 0x5a5dac1250ab1 0x2b325ddccdf08fe 0x16dc6d14bc18e0e 0x40c0ac4bc78972)) (q (w 0xc0e18180c0979b 0x2d625f1cad715a5 0x49444a4c1f881a 0x15b44704c2d825e) (w 0x336667a881699a7 0x2b6c09d81351a99 0x2034432874e8277 0x337e2848f4490cb))) (q (q (w 0x2752690c57311c1 0x21944554d2f866e 0x219639a8775115a 0xee438485930ec5) (w 0x34c62b789ae8b27 0x3926d1c1d311d1 0x1d043cf4dd5868e 0x377e34e8df08f3f)) (q (w 0x1f72705c57911c1 0x1d142ae4e1b9e6a 0x13f41814e9f827a 0x13f63a28d5a8607) (w 0x25326adc55f1365 0x26c2755c70b18b6 0x101c6454ee38ad6 0x1ca479a8c409917))))) (q (q (q (q (w 0x94c78c4f458e16 0x34d66588d349e33 0x322a7adc5731361 0x332c2544a8f951e) (w 0x358e0448d629ed7 0x64a3f3c3370fcd 0x29c2714193896a 0x3b8c6de40a788e2)) (q (w 0x1e7e335879e9edb 0x134a0f4c1e90551 0x4dc1c242a9891e 0x30c2269c745068a) (w 0x3aac4834f6f8832 0x176c2f08dfe9d57 0x125638584949ee7 0x1a227bcc1ff0c15))) (q (q (w 0xecc7774f7b880e 0x3340fb80ae9efb 0x40c5e34f7f8192 0x11da7c0c1fb0026) (w 0x23aa7c1c03f09b6 0x3e164d78911020a 0x3dae5ed84851ed5 0x215a555c12b1555)) (q (w 0x3bba7c3c12d0246 0x354a777c3ad0592 0x12866da85590942 0x275a6a9c72d1e65) (w 0x161a799c7430912 0x14c441f45878a62 0xd741bc87ae907f 0xc041c44f89867a)))) (q (q (q (w 0xc063a1826d0efe 0x311e0108c470921 0x1c8c30889c709ea 0x3e2e298852f0032) (w 0xcf41d6837706b9 0x3e3e6cc80209f1b 0x18bc31584d908ee 0x1d0c0718c2f06aa)) (q (w 0x1bfc00987230c22 0x38629880e10a5e 0x3847c68f8b0ca1 0x1c8c308874301ba) (w 0x13d409b8c4681bb 0x644e386510712 0x37438483b50ec2 0x1c8c3a18611067a))) (q (q (w 0x18ac26c8f8e81c3 0x30bc1ab8e190c5e 0xed40708f8901ae 0x1c241dc83b10ec2) (w 0xcf4308874301ba 0xf5448940dd8e46 0x35c415c40e193c6 0x7c391861104da)) (q (w 0xd5c4d540e381ba 0x35c18083850572 0x37400f8723067a 0xd563a1861101c6) (w 0x8f431582d706c1 0xd5474d82d78e46 0x1d0c00f80dd01c6 0x30e200fc33d0c22)))))) (q (q (q (q (q (w 0x12fc1b082b90a66 0x18ac2488e190d3e 0x1c8c00882411d52 0x1dfc10a826f08c2) (w 0x18443a186510c9e 0x117a06ec01f067a 0x18bc0218e191e66 0xcf4308823d05ae)) (q (w 0x18a2071c01f0e46 0x12e423b82d78d8a 0xe241da87090a66 0x3ccc13789c700ca) (w 0x1c8c19e86110e86 0xb5a137c0dd003e 0x1c8c308826f08be 0x38c15c80dd003e))) (q (q (w 0x9bc120845484df 0x9be06e87230c22 0x1942308ea90921 0x9b43608301138e) (w 0x7c19e861104de 0x84c22a426f81ba 0x1c8c30880dd04de 0x9be3918d7081bb)) (q (w 0xc063a1848f13ad 0x117c23a86b7002d 0x38c15c87b505ae 0x19543278f6504da) (w 0x7c391833d0e86 0x9b630880dd0602 0x11d400b87b519cd 0x38c23082410c5e)))) (q (q (q (w 0x7c391833d0e86 0x9b424586110602 0x65c405401f81ba 0x121400f80150426) (w 0x1c8c30880dd04da 0x90423a8630802b 0x19ac00a401f8e46 0x3763a18f1e802b)) (q (w 0x10745d0823d18f9 0x74447f40e38e46 0x9b60968c1c832f 0xcf45d48a071701) (w 0xd562af899685af 0x74c49d4357932a 0x356c4d843b19196 0x149c2cd8582876b))) (q (q (w 0xdfc19e83a28773 0x11746b043a38712 0x21cc3fa87e508b6 0xb8c26782bf0d62) (w 0x249464a84eb0afe 0x315c3ba84411882 0x1ecc54e88191146 0x1d9439487f715fe)) (q (w 0x11561e7874b0e16 0xb8c275857f16cd 0x1ca42208c570eea 0x221c54e8893103a) (w 0x24942678765192a 0x1c2c1e78c410e96 0x2bf222dc889150e 0xc3c4f7445d8686))))) (q (q (q (q (w 0x118422f88a688ef 0x1b547078b568a4f 0xdaa299c7290dc6 0x1c2c20c87471af6) (w 0x133c5b245838e5e 0x1c2c7a2876b19d6 0x1db42bf874b0e52 0x2a1c449881d0e96)) (q (w 0x1d1c4438a9d1112 0x30c4275870b0e52 0x15cc0a546b1955e 0x107c362c9670d83) (w 0x1b562b98966883f 0x9741b8476180ee 0x124c2ac425d86de 0x202e5808b6e8eff))) (q (q (w 0xf4c22082bf0ed5 0x11045588c40914f 0x2db24d5c40707aa 0x2fa4e3c3310832) (w 0x4c434540bf85fe 0x106109804085ff 0x3baa109c71f0e75 0x19ac342468b83e6)) (q (w 0x190e29686428d0b 0x2ed20f9c1f30545 0x1d1466b42a38a5e 0x38e21080e28e77) (w 0x3d1a0d3c5f7034d 0x4c5e349d78a16 0x4ee3a0813a93df 0x338a558c12d1571)))) (q (q (q (w 0xcc41754ab98d06 0x2d963958c7485d7 0x3cea369c72f0da5 0x85448e4b6f898e) (w 0x87e32f821e923b 0x25da322c72b0c89 0x394416b49778cbe 0x2e0639b8e7c85af)) (q (w 0x1e220decae50379 0x1cdc69a47898e26 0x131632f84c4976b 0x2dc232fc7171085) (w 0x2c1fc41cb8396 0x210e3318f1887f3 0x33c06382f50181 0x27346ca89e485eb))) (q (q (w 0x19845324b719496 0x1145f64bc79456 0x24fc32e893c983b 0x299432e8a5c985f) (w 0x272433089d29873 0x31d63408f30988f 0x182a63ec46f1bbd 0x2daa66bc5fd1806)) (q (w 0x338e368865105e2 0x10a2498c3451261 0x268a20fc41f0ec2 0x21f23b0ca5d0cce) (w 0x142427f4ce78c2e 0x2444330891a89ff 0x28ac33489a299d7 0x12541618b729a6b))))))))) (q (q (q (q (q (q (q (q (w 0x224c3d9870b07b2 0x28826adc889150e 0x11bc5b74d6194ea 0x18d448f879f167e) (w 0x28d4331899496df 0x30961538c249ae3 0x11842318df31101 0x29344b68a4e9103)) (q (w 0x1d342bf876c92db 0x336666c84689af7 0x138a6f9c55f1465 0xe02054c0a90d46) (w 0xa0a20ec38b083a 0x15bc5104cad995a 0x19b4239862e9cfb 0x494097888c9d37))) (q (q (w 0xe9c1d2836e9dd7 0x3c7e08381aa9e33 0x3cc628585171d71 0x1a4454e8c670da1) (w 0x282c5cb88170cb6 0x319e385874b0886 0x7642038c3f1915 0x8dc24d8ce29e77)) (q (w 0x18443a0864f0482 0x1c8c3358df11aea 0x338e0ed8dc08c9f 0x1b8c1b388a713a9) (w 0x20ca1b3c339066e 0x7c4600815f00b6 0x3422419c12b055e 0x157c51a4d098a42)))) (q (q (q (w 0x142c2f0860a9b83 0x37066e08a429be3 0x3a127a3cad718ad 0xdaa273c4e509ce) (w 0x1c203836f06ce 0x494072436786ca 0x2eec243846102e6 0x3e2609f8dea9ecb)) (q (w 0x15544ee864d13e9 0x4a427e86ff0e0e 0xcc45c9464d8bea 0x3e2e0448bcc93bb) (w 0x3e3625184d71a39 0x2a02175c86705d5 0x224c443880d10c2 0x2a062b98a3a90cf))) (q (q (w 0x16527c7c3231775 0x28aa0b7c16f0b62 0x3e4e51d8f918ade 0xa7a724ce490cfa) (w 0x205c21f83050ce6 0x30941b582771506 0x39241ac824b077a 0x10140838011046a)) (q (w 0x2532724c9f113b2 0xdbc1978c270ec2 0xef421f88171506 0x1014397870f06b2) (w 0x38c43c68a70887f 0xc3c21f82410ec2 0x4c44ec8e491346 0x43c387855f1492))))) (q (q (q (q (w 0x251410188d30392 0x248410289f103e2 0x10fe083816103f6 0x38c63a38b1b0d11) (w 0xab6406881d0559 0x392608380ff10ed 0x256210bc46b042d 0xc3c5ae49598112)) (q (w 0x138e2cb84e296bb 0x2b9a7cac3bd1415 0xf5e3888b7307ae 0x17b42ae8e9f12c5) (w 0x393a4b1c52d0e82 0x157c51d4e4f890a 0x11bc28884a29f2f 0x3e6e2b58a3a9f33))) (q (q (w 0x29245b78f9d94aa 0x34d43318a651f2e 0x29523b0c9a30ec2 0x49443b4d358ad6) (w 0x1b5c7654f9f825e 0x1cbc65587470db2 0x3c8425246d784a6 0x41c07f8e909d97)) (q (w 0xc147014fa1867a 0x11fc1818f409c07 0xbd44508a650bc2 0x147404f824b04a6) (w 0x2d2440688d306d6 0x1d843a386d31126 0x29545e281fb1346 0x43c397870f0ad6)))) (q (q (q (w 0x10147cf8089025e 0x157c524812b128a 0xce44ea4bc59476 0xf04406836b06de) (w 0x1b4c4a6889307a2 0x29a44d187610e8e 0x734202872f142a 0xe6c21f8d348783)) (q (w 0x2245e289210782 0x4ac7cf8945004a 0x1c3c2af8a49021e 0x1b1c6d443c19476) (w 0x19f46eb8d1b053e 0x10fc2428dd6887f 0x3e7c11a8c110cfa 0xe6c4b98131025e))) (q (q (w 0x24c51d855f1492 0x24c50b8d34887f 0x41c07f8877090e 0x10fc51d855f1492) (w 0x1b1e3768d04887f 0x3e4a4b9c6f11af9 0x4bc6f1443f887e 0x285619e8b3c93ab)) (q (w 0x157c52489d51f25 0x32ac5324a699476 0x2b2c3a08f3e967b 0x92c12986ab14ca) (w 0x15542e38e3d0ef2 0x221c54e8f93090e 0xe644f884070e8e 0x5140978a69141e)))))) (q (q (q (q (q (w 0x1c3c4d1855f1492 0x1ca421f87611476 0x121479f4a6994e2 0x1aac5328acb0e82) (w 0x38f43bc824b04a6 0x2cf25e2c887153a 0x171c2aa847b090a 0x157c52483c1178a)) (q (w 0x268c39487610e8e 0x101c51d870f087e 0x2cf651d8a711f22 0x58450189591f21) (w 0x29a4724855f1492 0x2cf44f883991476 0x2a4620c8a90967b 0x2cf44ec8a0f1a9d))) (q (q (w 0x29240a28a691c92 0x21da507ca3b0abe 0xe6463d89d51406 0x29a651d855f1492) (w 0x2cf6092852f1869 0x256456a8e4902b1 0x29245078f9d167a 0x27624acca3b0abe)) (q (w 0x27c44ac81310782 0x28ec2af8a4914d2 0x34d21e0ca3b1f22 0x23a418788d30406) (w 0x251438781c914e2 0x1d1c58d8b4892b3 0x2562507c4050e5e 0x3e6c52a81f10f1a)))) (q (q (q (w 0x268c1e0876113e2 0x3e7221fca3b087e 0xf061e0843f040a 0x1c3432e860f1969) (w 0x1d8600a8a42887f 0x1aa616c84e10d51 0x109434a82c50929 0x21840bc4959950e)) (q (w 0x2c6e1fd8a0a94d3 0x342a5a9c20116a5 0xc6a5e2c3c3066e 0x16a44d5431b864a) (w 0x16a46804cb58e2a 0x11cc04584ac9a0b 0x3c840458d0c9a6b 0x21542804d0d802e))) (q (q (w 0x121c0478e388a03 0x353e40e8f7a90ab 0x121c5dd8dc31129 0x15542d0852f1ac6) (w 0x33226bec94f0aae 0x2ebc3e088ad103a 0xc2c68783de975f 0x371a687c71307a6)) (q (w 0x8c44fe4dd7880e 0x226e050889a93fb 0x378e24585e11bd9 0x179453e840d1255) (w 0x34c271cc7290b8e 0xe0a724c9b116de 0x2b6c1a285c717fa 0xe4c5588c01112a))))) (q (q (q (q (w 0x1d0c4a789a9161a 0x238409889c10e52 0x39244da4b0d9eb6 0x3926290860a97fb) (w 0x3d125fecbfd0769 0x12146984f3f8b2e 0x4c45868e390aaa 0x221c54e89b1076a)) (q (w 0x1c2c5fe8eb30e8e 0x1ca44da8f6d137e 0x9e47ad88e11382 0x2ff607e8894961b) (w 0x572586cee31619 0x123c44a80871b3e 0x4c443c87b7037a 0xd9457c8743129e))) (q (q (w 0x2c344c482670f72 0x3d6c4708ee3136a 0x3b8c4da41bd876a 0x19bc11988228f73) (w 0x99c54581bc9047 0x25401c823e9517 0x363418f82cd02fe 0x141198823052e)) (q (w 0x99c693866f00ca 0xc8433982968073 0x3194705409584ce 0x2a2c4d780950462) (w 0x1afc69e8784812b 0x1c141a182b903aa 0x2542148e690e02 0x99c0de8743129e)))) (q (q (q (w 0x159c4d940959516 0x319444a88e1026e 0x19d4431800513fa 0x253c5458039012a) (w 0x2382002c267037a 0x1457c80399eb6 0x334a002c27906ca 0x178c38189b51566)) (q (w 0x140de8cd51986 0x26c42b789af1362 0x3db44df4005876a 0x316c42a8d30812b) (w 0x80c30585971e8a 0x224c40e8b491176 0x253c4c486630e8e 0x5fe206870f0e56))) (q (q (w 0x31744608e211a61 0x26e44a7817f072a 0x37b43c689c1000a 0x155c5808cdf194e) (w 0x348404a87450262 0x6f63a88b8682ff 0x17f471c8dbd137d 0x90a0eac5e31382)) (q (w 0x11bc6c989691c42 0x30c2118c67719de 0x3db44df8231136e 0x1034690856f135e) (w 0x171c2f18f731382 0xed43dc800502fe 0x193433e8d7c82ff 0x27042fa856f135e))))))) (q (q (q (q (q (q (w 0x1d140bf892b0252 0x253c7c78d30847f 0xb360f882af1602 0x165c1668c5b1e89) (w 0x337c3c9860b137e 0x4a43dc8b0103e2 0x8fc3a2817f1256 0x40c768423f876a)) (q (w 0x8fc2f287b8859b 0x8fe0bf892b076a 0x198c4c48e430f71 0x144dc823f1e2a) (w 0x1dba002c17f1256 0x14690417f8de6 0x337427e40059362 0x143cc89a8847f))) (q (q (w 0x1e9a002cee3136a 0xb64609431f8806 0x19363c687b885b3 0x25435fcc5b1a09) (w 0x144d389b11e96 0x7244d4864d1382 0x2563dc81fb120e 0x144d386bf1361)) (q (w 0x1c2c483864d1382 0xb6459886d08d7f 0x5644d7803b19fe 0xabc095865b0ade) (w 0x157c2d489b31e8a 0x23419482111362 0x24ac45d85211b7e 0x316c35f81cd03b6)))) (q (q (q (w 0x241c32689c10f72 0x34c47c7820c8077 0x253c2db85b11ee6 0x3db44df803b0f72) (w 0x15bc4d842119362 0x5647c58bfc85b3 0x24c3058551090e 0xb644d7851b041a)) (q (w 0x26fc01d87b90422 0x26a404a83b51eda 0x20cc5a4892a8077 0x253c29085091176) (w 0x144d384070f72 0x26e204ac64d1382 0x21e423d820d9956 0x144d3894f055e))) (q (q (w 0x122c10642118f72 0x83600289a708f6 0x43c616802506cd 0x37fc106855505b3) (w 0x26fc75585b70b62 0x22ec10187930c16 0x8444958a0f03aa 0x20345438a9d012a)) (q (w 0x224c4448887103a 0x26ec24b86690e8e 0x270400289a70e5e 0x157c4d98f4b0c9a) (w 0xb6204ac7b91362 0x144d3872f1376 0x2a1c449880d103a 0x198c65541d59112))))) (q (q (q (q (w 0x155423d84851372 0x221c54e8e3903aa 0x26fc3dc8005134e 0x2dbc4dc41d59eda) (w 0x7543a386631d66 0x157c4d98095135e 0x269c39789b11e96 0x19344e080050f72)) (q (w 0x26a401d839f1312 0xb6c5b54005800a 0x33f41b5403b9572 0x101c12986631956) (w 0x36a204ac893101a 0x16413b41d59e86 0x1e640028038841b 0x21c5e640058f72))) (q (q (w 0x21e4095813b073e 0x84609581588073 0x2eea030c4f700c1 0x15ac51f42d9898e) (w 0x284c395876086cf 0x20343f18cac876b 0x35ac4774509849a 0x1afe1ed85488c9b)) (q (w 0x2e8400246f381ea 0x1ee627286408ec3 0x1ea2411c571145d 0xcdc1b78bb50232) (w 0x8ac3e787d30f4e 0x187c30e82bb0062 0x221c406842510c2 0x8ae30788931112)))) (q (q (q (w 0x2e621f6c3ed0009 0x14cc43244cb8996 0x23ea299c40704a6 0x179c00e461d9502) (w 0x19ac13745e78c86 0x12140ea426f8c22 0xe3c16b41d58e82 0x3ea321c6f10df2)) (q (w 0x3ee01681190236 0x15ac51947d39a16 0x1dd42758ce090c7 0xab45b9486594fa) (w 0x49458042ad8f66 0x22ee09782a8912b 0x3592470c3391a5d 0x3e5c524490780fe))) (q (q (w 0x32bc10b89769257 0xbe413b42178662 0x253e1ed88b485f3 0xbba0b7c5df02dd) (w 0xb9c357825705be 0x236c1774977882e 0x105c17386af04ae 0xdc417287fa84af)) (q (w 0xb96198872f152a 0xb9e39e85eb0b41 0x1bcc1ed85a91695 0x120c25142ef8e22) (w 0x3fc0928d80882f 0x19c02c84a48907 0x26261c58a148ff7 0x346a4d3cf350929)))))) (q (q (q (q (q (w 0x244a4d4c671090a 0x269a4d7c8d70ae6 0x290a4d8c71107b6 0x35aa4d9c72d0e56) (w 0x157c51e49b58ace 0x244a4dcca4b136f 0xdfa4ddc9150abe 0x2aba4dfc05900ae)) (q (w 0x118425149c18d56 0x27f609f81371eaa 0x74010845f0945 0x3cdc4fe8b011776) (w 0x31ac50e4a818e8a 0x1e642b58a209517 0xb0c1a54af9943a 0x2c361ec84950587))) (q (q (w 0x23b2598c3c111f5 0x2f6c1394b4b8ad6 0x28344408d8116d7 0x1fec0c984789733) (w 0x2b0c1b28b991a4a 0x1d1409883851982 0x8ec78f4bb5867a 0x121c2828f52979b)) (q (w 0x2b0c1b28b99176a 0x1d1409883851982 0x38c5e6856b067a 0x330464789271742) (w 0x1d140988c791586 0x2d2c53b87710716 0x2b0e3cc8af9000a 0x2e662cf85a51225)))) (q (q (q (w 0xc72561c5771585 0x2dac440431d8cfa 0x141423c87fa96d7 0x121c6928f530326) (w 0x2e845e6831d16d6 0x2624660892701c6 0x28fc3a28c7919a2 0x25bc1c5836513be)) (q (w 0xc764ef8a3e81c7 0x38e071838b8262 0x28c43fdc57311e1 0x26262b98a30924f) (w 0x1dc456180e3124d 0x38e0028af90f32 0x2c8c4efc78f14ad 0x38c561c78f0f32))) (q (q (w 0x2be62bb8b4a81c7 0x26225d0cb2314ad 0x2be44784bb58aee 0x2ff63cc8bb4979b) (w 0x7122ccc5a30b31 0x391c77a45a380ca 0x20fc0104c139952 0x17be2f78ecc907f)) (q (w 0x249223ac475002d 0xf4c3f74c2d8dc6 0x30b6616834e98b7 0x179409e880b0c15) (w 0x15c62b88a1e9017 0x31762db85b1002d 0x3bc2632cb471881 0x16ec5044c7983a2))))) (q (q (q (q (w 0x42463645b38b66 0x27f456545bb9226 0xb3403c846298db 0xf3c6e74c8f82b2) (w 0x2f161fe8bc4995b 0xd441fcc04f07f1 0x20343d985dd16fa 0x1c7419884070e6a)) (q (w 0x20341fc85dc99a7 0x77413e8c411146 0xf3c38e8735080e 0xdbc1fc836c99bf) (w 0x46c76f43f98662 0x334c2ee834d06a2 0xd94003880d0f66 0xdaa67ec71d0662))) (q (q (w 0xd94003836f11c2 0xc1c564869691c3 0x203c5b3886d0542 0x1dd42bf84cf09d6) (w 0x1aac01d42a19b8a 0xa84492403b8c6a 0x228c4568c41192a 0x1c39a874b055a)) (q (w 0x1c5c1e7833106ca 0x203e0958c968543 0x30ca150c4070541 0x1d94150486d981a) (w 0x33246548ab88543 0x317474184609593 0x325e7648d1a9867 0x143c2818d8b1e21)))) (q (q (q (w 0x349e00b8efc9a43 0x2d9a697ce4b1345 0x2e5c6bd8c8b099e 0x2a7467a8a87192a) (w 0x342c40b88190db2 0xd9400384431eae 0x1b66203874b0e6a 0x245264acd2f1319)) (q (w 0x2ba67ac9e507aa 0xb2e06680c70596 0x322a698c5171ef1 0x746934d3d900e) (w 0x35f61df8c609acb 0x5021a3c347107d 0x20fe56585530bda 0x34f63a58d3d0bb9))) (q (q (w 0x1daa6c0c4050865 0x362e38b83d91cda 0x36c6208187069d 0x36361ea87170662) (w 0x1d2c5cb84071d81 0x36a620384329b3f 0x2e4a6dec1d91c99 0x33ba5c9c331080e)) (q (w 0xa4e288846f0526 0x266218fc3fd063d 0x373e2ed8dbf8ad6 0x1ba21f5c3eb0009) (w 0xeda374c46b0452 0xcac6a143b78256 0x31a400241fd83fa 0x17de2fb8ee88657)))))))) (q (q (q (q (q (q (q (w 0x2654634c56f1325 0x37fe2af89949a87 0x36fa705c57311bd 0x38e64ca8e218f32) (w 0x31b2721c47f101d 0x19c41fa4e4b9352 0x378623f8de087eb 0x2a3a726c519019d)) (q (w 0x224c443880d153a 0x151a547c735080e 0x3402734c99b1dae 0x30cc4828c9503b6) (w 0x1d944c6894b0b2e 0x241464a8d049cdb 0x2eba682c765131a 0xc240d888a70162))) (q (q (w 0xee440e87cd150e 0x58c45688a90992 0x24a46d38dc51c56 0x2a4c6d685c71b9e) (w 0x34140fd80fd0c16 0x1c3c1b2899f131e 0x494552898d080e 0x2a4c49443098e96)) (q (w 0x39b418481c903a6 0x494552898d0e1e 0x36cc07f839e8613 0x494101808f16a2) (w 0x146c1848e708773 0x360c42283b91172 0xc261b28e211b26 0xc247cc8c151c55)))) (q (q (q (w 0x364c4228125154a 0x237c4cc89971b06 0x196c2b9856b0abe 0x39a44ca870f0e8e) (w 0x2632184cd430e6a 0x19c2a643b99c72 0x4c427e8e3f0aaa 0x1ec638b87b08a9b)) (q (w 0x3b42082c1050009 0xd0400248b983da 0xe661cc80048683 0x244c2dd80b31765) (w 0x2ce42308554933f 0x2ce600e80170042 0x121f7c3ef0009 0x8bc002423b8476))) (q (q (w 0xd6e1ad8004845f 0x121afc35f0009 0xe1c002436386c6 0xd761ae8004870f) (w 0x121f0c3e10009 0xd8400243e987d2 0xd661ac800486c3 0x12550caa10009)) (q (w 0x4240024a7b94f6 0x4361a4810c8213 0x12080c1010009 0x41c00240ff81fe) (w 0x1c863908004820f 0x12392c3490e49 0xe6c00247238e46 0x8d611a80048737))))) (q (q (q (q (w 0x121c6c38d0009 0xcf4002438f871e 0xcfe19f8004867b 0x121f1c3e30009) (w 0x8dc00243e587ca 0x8f611e8004846f 0xe7a120c2410009 0xd24121439f8692)) (q (w 0x9261a482488487 0x121fbc34907ed 0x2cdc0024b07960e 0x2e6e5cd8004966f) (w 0x125d1cba30009 0x31540024baf980a 0x2ea65d48004980b 0x121f8c3f10009))) (q (q (w 0x30a40024c15987a 0x2fde5fb80049853 0x12613cc270009 0x30440024c0f981e) (w 0x30f663b80049823 0x1262acccf0009 0x352c0024c7799a2 0x2af655e8004999f)) (q (w 0x12668cda10009 0x28340024d059b4e 0x24364868004941b 0x126a5c3491bdd) (w 0x115c00247af8f5e 0x13b6276800488af 0x12501ca030009 0xd244c249ff93fe)))) (q (q (q (w 0x31ee63d8004930b 0x12347c68f0009 0x31fc0024cc19982 0x2e765ce800498ff) (w 0x124dec9bd0009 0x28a4002497f92fe 0xe5e1cb80049453 0x12077c34901dd)) (q (w 0x10ac0024da19cbe 0x1d7e3af80048857 0x12672cce50009 0x2b8c0024da79c26) (w 0x373e728800495c7 0x12353c6a70009 0x2bac0024def9cfe 0x384e754800495d7))) (q (q (w 0x12107c20f0009 0x3d840024315862a 0x200640080049c7f 0x36b20d5c1ab0009) (w 0xd240cd4dad8692 0xf761ee80048337 0x1221ac4350009 0xd2463a4015802a)) (q (w 0xb5e16b800498eb 0x1200fc01f0009 0xd24118441d883a 0x193e32780048463) (w 0x1250aca150009 0x1b1c00243c18782 0x25ce4b980048d8f 0x12728cfa10009)))))) (q (q (q (q (q (w 0x2cc400243b5876a 0xc3618680049663 0x1201cc3490071 0x190c00243499a82) (w 0x16ee2dd80048c87 0x12241c4830009 0x267c002426f84de 0x57c03f830c800b)) (q (w 0x198c618499f82b6 0x397e3088e9a9a83 0x1dd453e84eb1091 0x10543f64e698e96) (w 0x1ea43df811f081e 0x8741a5400f801e 0x4e4099887e881f 0xd3c38e8a2e882b))) (q (q (w 0x1e6451f47bf81ce 0x32f63888cbc9cdb 0x39fe49b855f1271 0x111274dc3bd06c1) (w 0xf8c1b04ea9880a 0xbec0664eab867e 0x3ace5d181ff05e2 0xa3a2c4c58902f9)) (q (w 0xf0c62d428f8db6 0x17e62fa85f898b7 0x19d47a08c0b0f09 0x1bfc2aa8d9b0d7a) (w 0x12143a085530e06 0x302e1028c7a8d7b 0xe1a5c7c253171d 0x2a1c6164d9b871e)))) (q (q (q (w 0x23e2616c71715fe 0x101c1988b970c32 0x3b061e7874b0e26 0x3b2603b88811109) (w 0x1562766c3d51299 0x179c0a08b0105b2 0x1ec444442d99ce6 0x1d2c70845e78e8e)) (q (w 0x1e863d088409c23 0x33bc7458b01002d 0x3b464d68473006e 0x3b7e2d785b51775) (w 0x101c771c79913c5 0x244c0708dda9dd3 0x2544ca4ddb8872 0x28d432d867d0e8e))) (q (q (w 0x215c4e589a91a36 0x1ca42aa8135027a 0x28ec51e8f8f0e16 0x1e4c3c685b113c6) (w 0x259c0f5860b0f32 0x3bc66ee851b0bca 0x25477ac78d1479 0x28d462f872f0e8e)) (q (w 0x179432d86710cee 0x212262fc765132a 0x13ac5c785ab0afe 0x2a740ea8a7d146a) (w 0x376c79d88170d56 0x28f439a84070e96 0x28dc0708c5f0f1a 0x15040d285fd13f2))))) (q (q (q (q (w 0x76421c89950bca 0x28ea2bfcef11226 0x15fe2bf8b8f8f26 0x28d420386630dad) (w 0x1e3423d8485147a 0x26542bf88ed055e 0x165c0f988c68aff 0x20740f9cf4508ee)) (q (w 0x1d1c3c68893147a 0x384385872b1ae2 0x121451a87931476 0x15fc4e5813d0aaa) (w 0x3bc448985e5132a 0x9522bfc79913c6 0x3d145578c310b3a 0x11bc34e8ac084ab))) (q (q (w 0x101c12a865d1466 0x30d437586f7147a 0x28ec29780e10aae 0x34342648793096e) (w 0x27e44b38a371776 0x19f448985410bfa 0x121451a8aa513c6 0x26844764ac18aaa)) (q (w 0x7240ec83051a76 0x16542cb8d011356 0x12e40bb8e27015e 0x2b0437586f50dee) (w 0x215c29781350aae 0x3bc469a891301c2 0x28cc50e851b1bba 0x196c32e8d710cc2)))) (q (q (q (w 0x18d421c85e5034a 0x16ac7a249a18e16 0x3dc212ac3d504aa 0x2a1c7a289a71af6) (w 0x2b0638587471112 0x5e442b82591cf1 0x12364fc847b091a 0x2184246880f1719)) (q (w 0xf3c61e8ef1143a 0xce41e187ed1226 0x1da434b860f10fa 0x224c40e88a70962) (w 0x16044378889150e 0x2b0462d88510bb2 0x28dc35789f904aa 0x1ab40d285410bfa))) (q (q (w 0x1d2c2038c31155e 0x1c2c4d08747110e 0x16dc3e5448d8e6a 0x17642be848d1412) (w 0x7ac5608c5b10a2 0x1ab435782551226 0x28dc4d08aaf1862 0x15040d285fd13f2)) (q (w 0x123620387350bca 0x21841b686e51a0d 0x12c64498887101a 0x21b47a0865b1381) (w 0x1c0c297814115ea 0x121428785550aa6 0xd944da8f2f0e82 0x24dc20c8145146a))))))) (q (q (q (q (q (q (w 0x41c1cd83588283 0x1d140898a2e8b03 0x9e403783a30f52 0x43c1b489cb0f8e) (w 0xfec125814513f2 0x3bd2089ca370fda 0x11b421f869909ce 0x15dc1048a31095e)) (q (w 0x209454e85670af2 0x1fbc43787ed1056 0x109416283a5146e 0x1024307870d1112) (w 0x221c4308aad103a 0xda632e85471126 0x305c6ee813510ad 0x28c421fca3d126e))) (q (q (w 0x15dc5478ea9143a 0x1bc12d8579136a 0x1f5c0898369004a 0x28dc21d83a50fd2) (w 0x11ec0dd80530fc6 0x20742048439155a 0xb1444388611126 0x19742a38889084a)) (q (w 0x10fa037c60f0e1a 0x139427484590366 0x28741048a31095e 0x15e44da85670aee) (w 0x224c3e6860f004a 0x2184556847b153a 0x44e32e8547110e 0x82413d84af1dd9)))) (q (q (q (w 0x4442b385790f8e 0x209441581130f52 0x27e451b87ed0fde 0x2ab40dd8053101a) (w 0xb1444388610812 0x183c3868889084a 0x224c40e806f088a 0x1d5a088c65d0a8e)) (q (w 0x28ec62a833d0a46 0xf0c4e58811147a 0x3c641d483a719b6 0x1c343078111077e) (w 0x222431a86150c26 0x221c54e8893101a 0x446037865d0a8e 0x1cf408a8d030ab9))) (q (q (w 0x151421a8a2f1396 0x204451e8a3b0a46 0xea41d38cdb0786 0x44e087847b077e) (w 0x17620d9cd030aa9 0x1de43a884e50aee 0x45451781b31916 0x20c4087847b022e)) (q (w 0x1bc08881130fda 0x18543098a9d155a 0x224c40e84090c6a 0x1094162888710c2) (w 0x1c3432e85471112 0x28c208bca370c1e 0x2abc51e85770f1a 0x3bfc31084cd0d32))))) (q (q (q (q (w 0x21bc08b87c704f6 0x111408881130fde 0x183c51b82c500de 0x18d430a86130e1a) (w 0x14c54e8889084a 0x20742048aad0376 0x151c44388611126 0x2f8c6ca40538cba)) (q (w 0x215c2438d1280df 0xc9c33e829f046a 0x4461cc80930906 0x2a7453f878f1479) (w 0x24dc2e38547110e 0x1fc2438aab0aaa 0x19743978399025e 0x125c07189cb1466))) (q (q (w 0x221c23d8a688227 0x243437585470ab2 0x197409283410a5e 0x13414841179466) (w 0x21841e48c710cae 0x2224443821f150e 0x151c2c188671126 0x5745cc8913021e)) (q (w 0x31ec0448b0f03f2 0x24dc08b8857004a 0x94c0898a0d076e 0x444307865d132a) (w 0x10e44fc8a371466 0x38c4e5872f0732 0x1363858541092e 0xfa45c1801f0159)))) (q (q (q (w 0x11c60881f90402 0x31ec04484730356 0x340200fc3990482 0xd842ca83bd0b2e) (w 0x176c58080d701be 0x1c0c73982d91412 0x33bc37b86fd0e0a 0xd9439182370c56)) (q (w 0x380455740ad8cfa 0x197434a86931862 0x27e434880ad1466 0x123449b8ee90e16) (w 0x23a4357822a815b 0x28dc32e854700a6 0x744385872f13f2 0x1c1c1a082d880a7))) (q (q (w 0x20450b40d78df6 0x35c1b085bb090e 0x28cc391823719de 0x367c1de83d500a6) (w 0x2874246893703a2 0x9e42bb85791462 0x1c2c3b88365028a 0x5140568407136a)) (q (w 0x1cbc08a8bc5136a 0x14e2bb8a3103a2 0x12145bc896510ad 0x28d44d4874116de) (w 0x28c428d89b500a6 0x37c54440ad8aee 0x336456583bd01c2 0x50442b85c70a5e)))))) (q (q (q (w 0x33ec48f8d1d0102 0x28d44d48b6f090a 0x26d433e8053015a 0x146c08a81d10872) (w 0x14e49b85771462 0x1b4c2eb82531591 0x343c6188aaf0b06 0x2b6203874b0cce)) (q (w 0x35c4088c2530b05 0x2b45198b6f146a 0x15dc5188053132a 0x26d449b81d1022a) (w 0x2b657c8a3080a7 0x26d40a28113891a 0xf4c1e1803a822f 0x30c455786b109d6))) (q (w 0x31f44b18a088077 0xec3348a1d090a 0x19ac308879f0e46 0x1d044ca89f9146e) (w 0x3b946a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,34563498022873671881755490069946728476),(3,1491011),(5,548888),(7,144294014114227627264418196650797851262980),(10,127008962437172),(11,119860593524869),(14,119860593524871),(15,69218419633334002146910260),(16,119860593524883),(17,702641815212294172),(19,10920940888539839766533),(21,89767428043307229095829545),(28,2576042361450953893984680267703603359835693109),(29,2553727998310653099407988333242586140139569204),(32,896314743211597958),(38,4624921764605117138145217209860148),(41,4077155557774406772501275835007001),(48,126457260597391),(52,64987179143083960426365063),(55,38387896201692564555227184),(56,122607224676495),(59,12886237208),(61,62871558931741709610090631),(74,933473892936837304670130462761),(83,71334740861516989435453573),(84,8117504253867792375965),(86,15033630804),(92,8301967165713808564359),(93,62266801009150399167463567),(94,14647097636781151133702),(95,122608365469839),(98,4361173682034490242070852326752391),(106,549710363109187388973622886534),(107,4564074536701151770123606389096500),(108,68010194853064910488985750),(109,314474552821352054828417941533),(110,8523251546600273862791),(112,864776898751397949),(113,106115153592372),(119,702645110458195989),(124,114852638899398225093468189),(125,207990550695162275771933974549),(127,84122639949876),(128,86321663205428),(130,86321931657268),(131,84122639835188),(132,86321663090740),(133,824244503850426503),(134,702643465285042229),(136,314474552747736215318614499350),(137,4361111775661469073433291720761399),(139,393703320499673627267076382745),(157,8523395679379462021252),(165,1335320),(166,7674750867053080682629),(169,8302034746649542385821),(180,1753254225954763819422961832527388271059811970501207703556),(183,9224385467181551575197),(188,1612345298226036774),(189,11806488200064943775769),(191,9335178530961013309619),(196,3837341632337058996253),(201,1144037465621373086),(203,5829873724570430832665),(205,5111711971772292256281481385705525),(211,77076954032733892203765910),(215,2393557084698662332589892580884502),(218,67405731857672160349945996),(220,557121078272726585324201902213),(222,314473948543080836582510903340),(227,968380035038994585),(229,386578382959305066761281567924922548912145),(231,711654512695975969),(234,8781695141207789461705),(238,38388006895667805359087654),(244,549710363957796167558068674705),(249,29232541873129128689795895545803451937535761391645),(250,869283245211238424),(254,7674768878700193783944),(260,59489565169092874325779411905010057288),(261,7932928714643804070023),(262,1035927981531652233),(263,76473007604735745788543028),(264,7932820615056929751176),(265,9335097462319832735945),(267,31133566480215799031472148),(268,306291186820306705427460282050742082527285),(271,113945538607230190308630566),(274,107598235323386772274356229),(278,10773348923201055662084),(279,95119098552372),(280,628943061641223229214865694773),(282,92919806599220),(283,125905424130100),(285,95118829854772),(286,125905692565556),(287,8191322748762549837977),(288,125905155432500),(289,774711505958502453),(290,292185283740975168139364114449),(291,1026915284316102788),(292,1026915284114505781),(298,1416267478904535608512830372912762623734562845),(299,8620969961438410985317472563249199),(302,6288274921542192697173355966676998),(310,8523224525002509590663),(311,127008962355252),(312,819750800968704134),(313,1035923583082487942),(314,1035927981128999046),(315,1035927981531652230),(318,4685909879624235917343),(324,517278381691273799240357174214102670778376),(326,1108003719927357575),(327,13208422760010325221414),(329,8560320687229332037801),(336,38388006918185803495940137),(337,1108003719121936531),(338,307041168638452088749129302044),(340,1040449725516660871),(342,8782575547291691768124030245576745),(343,1013428126947205273),(345,108203214755541699262930991),(346,114852565098911131306205244),(347,9408965504506736918687),(348,102266259734690),(353,11363685274753373151252),(357,515044717463179285298995593348),(358,5903665252851260727429),(363,609140250887782074881311670324),(367,108210298305266000844955695),(368,114861087508177387602190381),(370,421967749342159459622661977496996930535428),(371,140202431144086),(373,1052338497703708889209842769924),(374,3456776133339973017135667135255494038388785156),(375,4612235504314862706717),(377,55616491349508640773226512),(378,515045321926098099812703469702),(380,1035932929870848134),(383,824242854582845526),(384,8560329705974398378119),(385,131402243891334),(388,13872987463711378038824),(390,7895895596213285339188),(392,980468157966578024442530897951),(393,14094442994028134785086),(394,6235706646177697013812),(396,106115355779234),(397,102266460979345),(398,15034138720),(399,14352044306644888641580),(401,8302034745000006516893),(405,9002857885867223064628),(406,1035941177416278183),(413,14646976032994075500562),(414,12282388532),(415,12550823988),(416,12013690932),(419,74357940935334443680751763),(420,73751264182030759204429876),(421,1387141674136010772),(425,900800198816596053),(426,117659019157544),(427,14362673192),(428,846777896022474804),(429,9002857885867223318580),(430,9002857885867223187508),(431,9002839868169239298100),(432,9002857882567748780084),(433,828757449729155124),(435,123159664312405),(437,1396149973036613654),(441,11437512780696078565398),(447,855785096552431766),(451,9076653869361651695668),(453,1008906932113825888),(454,101717107875892),(455,101717107744820),(459,69218419633342799179481140),(460,106115288473652),(461,101716168220724),(463,864792845495894069),(464,112163609419913),(465,609124534778335596562311479446),(469,130870721258093759498174490),(471,11363577191111095369757),(472,8264852992934283845665),(474,1031441970398674996),(475,7932969247588931018900),(476,11274813480),(477,314471831225602389870454898708),(480,138548733771828),(488,11806208965891655467037),(491,6247244621162348395399592877989894),(494,9408663729242681434164),(495,114852565098911131977130029),(496,106115557187636),(497,103916399468596),(498,139100906020916),(499,1139514621251829917),(500,106115557072948),(501,106115556941876),(502,139101174472756),(503,103915459944500),(504,1139514621251829812),(505,292188911957505241304017575977),(506,1071983719337238694),(507,9298023808194401632309),(508,51509978373950099690528759772688351253),(511,11806479192865621934111),(516,7261894955399589720474234959290400),(519,11363464594522804396052),(520,609136019573626447386241253544),(522,7896030709700805820502),(523,8560226112736668975239),(526,609124836751513567388557918260),(527,140200551833772),(530,3416421),(532,1148522920622260386),(533,77075441242078467832651828),(537,309520675531379683284700364822),(553,869278850789572744),(554,93394205601230858849075253),(555,8449437548706731819060),(557,933445177628094913627862581301),(558,860288146155643045),(559,887298196832829572),(560,896305396087570564),(561,950348591616016516),(562,124804368744580),(564,11806488200064943783967),(566,11953868503918762827780),(570,1031444175261311109),(571,11806479192864413949969),(572,125358017388676),(574,12027664488512367419398),(577,64987179224159199817785396),(584,963883583378350214),(585,1035941177416278150),(586,1711437685778645052),(588,11363649242107861958661),(589,114912321380484),(592,74357535124984168784773257),(595,628938526951513701686440427536),(600,7646760605861822754118595105857574),(601,15053020595190753755202),(603,923326993851793540),(605,11806208975238779445265),(606,932334193106534532),(608,206715166171191),(609,986377388634980484),(610,8783169831047979680099375392399401),(611,119860593524899),(613,14020088513050675093573),(616,9003056068993060839629),(617,968375087236694163),(623,66800826099900788803485832),(625,8707800064226497757277),(630,1031417233669251124),(632,14093884489946423025695),(637,968374535534575763),(638,999917328870596761),(639,8781663611061588770958),(640,15828247720897538654240),(644,1072091741169988442425332670500),(646,7637744768021773295756),(658,163285396521064),(659,69822882403525879189782660),(661,93696104915636158038614038),(665,38387453524891682856165417),(675,206716105719909),(676,1387141674270367764),(678,69521425950584991823233177),(682,122060220711062),(685,1148536115969646727),(692,109962437861416),(696,963880277192122393),(703,8302003217601377067092),(704,6936736970222039244852),(705,38388006927187504051511318),(707,74357940935342691024519315),(708,995397782834741403),(710,623996137740767002339090776239),(712,108313439338637),(713,628949711360505988119847649435),(716,2576175538225075449395465035399212),(720,1108007568822427798),(721,67102725648525156399825031),(726,2150173130585465956269840052797468),(729,1139532215585316948),(733,671110017394835484),(736,138553499295900),(738,62871669679760696973426833),(740,122408425186410819356295234),(741,9371959419221404950654),(750,11437553318590417379350),(755,309520677413136750328859238420),(759,77077101530108795473338518),(763,77076658808251026444042385),(764,1148536115768320153),(767,981897982155816976),(768,14093884498194169970782),(771,999917328669024391),(774,107602773289986198843457572),(777,15436906723),(782,16912679036),(790,1062977070777794724),(793,421971238626495623837783361260723659489286),(801,63777921358638847949439028),(802,1337626270846468134),(803,108206203191135883687157798),(804,7181353014),(805,8523224525002509721750),(806,14362542166),(807,71939794170730649237241908),(809,1071984270166769830),(815,314474553411841525468658655257),(831,63475357754257671850197139),(834,1108012517295775942),(836,11806353092076256960529),(837,8301967182756440096913),(838,123706333446184),(839,1112492474402897972),(848,2150170653798176453410861072367660),(850,7895967656007152246870),(851,55617007907890002828402740),(852,138554371768461),(856,2576175536713955090868480648921148),(857,1648386740299874350),(860,9076843046387410395302),(862,9408879931166014693577),(863,11363757329598631878676),(864,1335381),(865,1144045712428351662),(866,163),(867,1130504672546816052),(870,38387748672791914205339686),(873,1445712659151773718),(874,1335321),(875,314468205850141137079292583977),(876,343025729886292820511488802258858587455510),(884,257522057164249040121491521541),(889,11363757346091440709661),(912,16980549684),(913,16443547700),(914,138554908639285),(925,7932955736241568268447),(932,122060220711091),(935,7261870196599025378302320429162534),(938,67402300447992233511542822),(943,56826302639865358808408116),(944,869298643609600052),(945,1144052860663316666),(955,14093884494344268259387),(956,1720444884026638398),(957,134705074331846),(958,7748766872050519959116362566647870),(959,609136020496080757307890385030),(964,126035128835757662777286697),(974,93696437024583479422476329),(975,127008962699471),(976,1553778156534546436),(977,1787965337157812228),(978,4503148070659668846165739286274198),(979,1751958533056086060),(980,1823994134176776196),(981,3318039),(982,212949263467218831024366600196),(983,7748326147773932134452),(984,15385147558008749203476),(985,3547445),(986,74357940935341591244529842),(987,7932991765588678590617),(988,886400735498763035597200941135),(989,1744450650623841049373604325670916),(990,3252503),(991,93095183987873621645631538),(992,262470492037476332793191841836),(993,3350807),(994,3547417),(996,3547421),(998,3547423),(1000,11806353092076122742801),(1001,10779511295097465441416218476302006581748218134549),(1004,252559716987521837668862312452),(1005,93696104915636158239940630),(1006,1711437685778645084),(1007,3449129),(1008,68009604521225754697244822),(1009,3547433),(1010,1769972931565568044),(1011,124826092160020613624684570),(1012,1783483730447679532),(1013,1032478867289171909012273487901),(1014,1819512527466643500),(1015,1842030525603495980),(1016,549710364806472495737670254724),(1017,11806208974137992667153),(1018,14499618272979467206722),(1020,51180267766099007765533847600513851412),(1021,123155503644757),(1022,1108005919286091926),(1023,15790975927630359339028),(1024,8523251546598998745140),(1025,2576175539735826751410799137669158),(1027,3137847),(1029,4990029902014842348417731548815493),(1030,3547447),(1031,968387732626989209),(1033,127243944051482240049889330),(1034,1044958822098583748),(1038,3547457),(1039,8264970107968898105480),(1040,1387163114612752404),(1041,117653516132377),(1042,3318085),(1044,3252551),(1047,3318105),(1049,557138005042184789482498416793),(1050,8302030241949530955840),(1051,14020097521897922011165),(1052,3416405),(1054,3514709),(1055,334876234950961818386421260202835061129350),(1057,314472437570273768928474226729),(1058,756685010740740136),(1059,419247151880939454853230208444748456411142),(1060,2150173131189928875084353894891550),(1062,1026900988382969956),(1063,900800198816596040),(1065,9076622340864584368191),(1066,532374972757682964120619630737),(1067,80273342496852),(1068,1148536116574019785),(1069,13171538285660035973180),(1070,3481957),(1072,3383655),(1073,15301640289),(1074,34894767858756870447681650797645953932665435963436),(1075,933442456770242035414397665302),(1076,2941239),(1077,32947139744644019507281964),(1080,864771401797632064),(1082,93091014645392451370721300),(1083,1134987379439861884),(1084,69823768085953089964859545),(1085,1143994578694602878),(1086,124826092412252981700476978),(1087,963850593599782998),(1088,64985740238497216365363254),(1089,1035908187637710950),(1090,684627416702812184),(1093,3121529),(1094,1008886589873487968),(1098,9076811514592210657427),(1099,657604719426961424),(1101,7674624745370176069774),(1102,569517405582540486678446145689),(1104,7674552683927042113669),(1106,3137845),(1107,940931148534693700615275003949),(1114,468407350286786580),(1115,35667591791666760671166496),(1116,5866753748655930482821),(1117,1040449725516685447),(1120,887310291930628229),(1121,126034354072493372836585513),(1126,1035953268285317136),(1128,1000371008844382951361867161644),(1133,14094708658021262041135),(1136,6287839163020111044943508718927876),(1139,572025879132659762),(1140,38387674885799675508817951),(1148,37781330218939061262123040),(1152,35667148894162008299274269),(1153,8560271145434071761029),(1155,7416419867934277705863),(1159,1040455222470844551),(1166,574474001627545014367587459225),(1167,1040455223410761924),(1170,14020088513050138124341),(1171,15033630816),(1173,16913186940),(1176,8080498149338322731155),(1177,711649014467035166),(1184,609136020865038153478327918729),(1185,77076400387152422738755614),(1188,38387674885799676314124319),(1190,35062685984358542472372253),(1191,4612154423028761206804),(1192,287233222680611878381962993672),(1193,1134992872366907445),(1194,8560316181430479790216),(1196,1032480380770988406907712847917),(1197,125357748199465),(1198,206723823353972),(1199,419247152002633912475140212974033521770502),(1200,126459138875433),(1202,1108003719121903763),(1204,76775349870719781553152165),(1206,881482829618542753614930550825),(1208,126457260343401),(1209,950360687451996212),(1210,9371914347487110922366),(1211,70622499146272975151635090492348579887),(1212,7121204408760111628421),(1213,628947897159989213744088703126),(1214,8560329707622524969126),(1215,1139511321576022068),(1216,62871559003799853940744332),(1217,108312969576589),(1218,85771907293237),(1219,35667591791657413547163656),(1220,15033171993),(1224,7932928714642126086279),(1231,529899092125700871961054986292),(1235,38388006990271438637563964),(1236,1040449725382860933),(1237,314474553190408538990240464925),(1238,1031448023215964293),(1239,10470227996),(1240,38388006990267040322199581),(1241,15436791927),(1242,1753113),(1243,17046683735),(1244,17047404670),(1245,14362574876),(1246,626473526762809309505466318900),(1247,855785096552194183),(1250,933445176853336177676560818217),(1251,38387896201687066527186975),(1258,7933005276386017091719),(1259,1013429776952729684),(1262,287221736446443472858439221268),(1263,123158255353952),(1271,68009641239055924328562821),(1274,9408663734191356371094),(1275,4686035992508094652447),(1277,9408789837729701814422),(1278,574469165665971592675795853444),(1279,6789122479187865673780),(1281,7932928701997742448692),(1282,11806479192865823432736),(1283,77075810226508334890238102),(1284,119860593524820),(1285,35667591791666760805482528),(1286,689132665597231156),(1287,35062685984355792753778705),(1288,17047142519),(1289,14362787959),(1290,7932928714642998607924),(1293,1638487),(1300,9408663727593414115380),(1308,1148544912062988454),(1315,1013398437112299536),(1321,11363487112520941248532),(1325,11363757363134139375652),(1329,14093884494344268242975),(1333,115457101795695841048772687),(1335,34714098371530974360876913147404806476809793323014),(1337,11806208974138932191261),(1338,1638497),(1339,1835222),(1340,15034138709),(1341,6936804526965497307188),(1342,14093884498194169839678),(1343,14093884498192558907423),(1344,4706076166052303528145285402607748),(1345,3383607),(1346,14093884498192760234015),(1347,3416445),(1348,7564052382712138514580),(1349,13423018056),(1350,544759509646406076895413289100),(1351,13909417049207180025878),(1352,945879886451055134942964211734),(1353,8302025743298779676831),(1354,11437512784544503603222),(1355,1108007568553951367),(1356,1148539965200285846),(1357,1148536116573626521),(1358,3383679),(1359,314474553264204533479919493149),(1360,56825417196149820548546612),(1361,689133764974641182),(1362,1013428127551529110),(1363,130300450209876),(1364,8301863582922177691784),(1365,7932969247588931018888),(1366,108203214782563847118823494),(1367,572025879535616062),(1368,7932969247039242313863),(1369,8523364151435908800665),(1370,869283249036984350),(1371,455608181404255965171851526174),(1372,4095636594410358423596),(1373,2287643992259098345492),(1374,9408807852679107960884),(1375,9335151505515361149124),(1377,1581182),(1378,559594840701660380353788182552),(1379,559606929959856526646206447656),(1381,1040449725517078678),(1382,9076811512392851906713),(1383,1002839634482497711011386245124),(1384,999917328266420359),(1385,14093884496543291547703),(1386,9408852905719019782279),(1387,3137857),(1388,1035953273654026336),(1389,8523395679379461947524),(1390,12544200348022960848916),(1391,869283249036443676),(1392,2629943),(1393,1112492474402766900),(1394,1107986675685154966),(1395,1387138925356941332),(1396,89464347848994209547993124),(1397,9002857885865813893172),(1398,7933005284632488460420),(1399,3088693),(1400,9408695262688423854230),(1401,68009493773195773492797575),(1402,122060220457095),(1403,689132662241525788),(1404,1245281),(1405,1044947826982305928),(1406,105015844151461),(1407,3416373),(1408,1108009218089869462),(1409,1040449724912681107),(1410,140203236565190),(1411,9334881264244320534580),(1412,7010591510958125162646),(1413,1724914395571945504),(1414,114859316629765052390809620),(1416,8560158546095726952584),(1417,725165861937872960),(1418,725165861937872926),(1419,139646433140800),(1420,3449209),(1421,57730561840674674288590880),(1422,38388006927208945669283871),(1423,1144014365272825887),(1424,707149264137011284),(1425,17046683745),(1426,14093884494344469831742),(1427,950360688727212182),(1428,57429880105953286979477646),(1429,9408695262138332397718),(1430,2576175535806559587752570792615984),(1431,1040455223410417811),(1432,138546787024920),(1433,75566055071188231870718099),(1434,2287643992258964013076),(1435,869281050014056500),(1436,549711271832905644724637081630),(1437,689133764974657566),(1438,1148541614467260563),(1439,1040455223679312073),(1440,7416460413525734768776),(1441,1040445326731427912),(1442,38385793119740276106379296),(1443,3121461),(1444,11806208975237504294929),(1445,10201341976),(1446,309521886338902304169849552916),(1447,32702415023542671729326757736682564768141433520132),(1448,7416311777694326096017),(1449,7416460413524660895889),(1450,8302034753246343700625),(1451,11437553318590417354790),(1452,314474553190408538990710325280),(1453,6789122481387425824901),(1454,257511175503508768520681955336),(1455,1044947826982289544),(1456,309521886338902304169849667620),(1457,711652310518341665),(1458,522476387559612454),(1459,274854729019115366590001463342),(1460,49186385326458575875424773454640259110),(1461,35727079581903862787723366113033093174),(1462,38387896201690914952200230),(1463,1040457423105220809),(1464,792358399828260159625506553904),(1465,11363716799950899028004),(1466,7121267459154894831764),(1467,1139531116677685405),(1469,11437512784544503603238),(1470,11437553318590417379366),(1471,5152281742740121750094793346826382),(1472,257522661737839316826474324009),(1474,9335178530961617551548),(1475,314470321470415540720478142508),(1476,8560302670631463493777),(1477,38388006895662307465281567),(1478,10201235529),(1479,15100510292),(1480,287221736446443471758726299680),(1481,314471831225602389870454767636),(1482,833265998501306502),(1483,309521886338974364513270726688),(1484,85770296369245),(1485,9002857885867558862900),(1486,9076653868810956357684),(1487,869283249036984348),(1488,17047486590),(1489,851275997957562420),(1490,1139538264443338916),(1491,1139536613296603300),(1492,9002839868169843277876),(1493,1720444882952634419),(1494,11437373174605322436639),(1495,846777894210412596),(1496,1108003719926767639),(1497,62870636653085369849487502),(1498,1835033),(1499,1878069769794920477),(1500,1035923583082487951),(1501,8043748802220925706402),(1502,8191075032088595030158),(1503,93696104744499372399837215),(1504,9076811512390771531929),(1505,113260906021007),(1507,1135033563357347945),(1508,7084252354570109820981),(1509,19647332212727234408218646),(1510,15033630744),(1511,8302025743298712887456),(1512,13909313432329279291428),(1513,11806479192864883712025),(1514,75566940623001156840734867),(1515,14093884498192089227295),(1516,113260906135695),(1517,1040449724912705683),(1518,14905446628855839596585),(1519,1144019871287582878),(1520,4575283464424686755886),(1522,9371954918371362455710),(1523,118210789040275),(1524,9076694401758298259591),(1525,11275083816),(1526,1044958822098567304),(1527,1071983720276877513),(1528,1144039663100477545),(1529,569516195697485668369336287366),(1530,828754151395762311),(1531,73751264200040209642987572),(1532,1026930676807311390),(1533,7416419867934143488133),(1534,1581081),(1535,1035953270835454006),(1536,828750302635278469),(1537,725163659088871452),(1538,1148518520964980788),(1539,126457259827241),(1540,2064501),(1541,8301940162807540523060),(1542,9076843046387410083975),(1543,1022420481855488052),(1544,1022418281489924148),(1545,1000352270494106844472881258528),(1546,77075810226505035684167732),(1548,1040457422433992870),(1549,74355727132375417770549383),(1550,8560302670629382979717),(1551,314474553190408538990575878175),(1552,9371810785588952809630),(1553,114852565098911130903347229),(1554,1135012671898640540),(1555,8449437545956878884916),(1556,9076626847213594787892),(1557,16979329088),(1558,126035128867268016761905172),(1559,1035953269224841246),(1560,572025879132880958),(1561,68010231742054406217244806),(1563,15100510272),(1564,1135033565236396137),(1565,67102172214685994126139542),(1566,968361341596360756),(1567,1724914395572043808),(1568,14020097521899197399100),(1569,1040455222471213192),(1570,85772108734599),(1571,1035937877672665142),(1572,109961364021272),(1573,14093884498194169970750),(1574,1026930678417924150),(1575,9297978754048064987190),(1576,9298194926832661831741),(1577,9298059818841827450941),(1578,134698496589876),(1579,1720444884831944766),(1580,125357748199508),(1582,1013431426018943109),(1584,262474118076930293647676858374),(1585,1135032463845720169),(1586,11400659863432441069628),(1587,4219176990841382892281190762905632),(1588,109962437763112),(1589,13423018069),(1590,4706091021332848757699277539786884),(1591,138003139313814),(1592,13208332683068297371689),(1593,1013428127551135879),(1594,14020390255875379257397),(1595,7932969250889076490292),(1596,2576153250165031459983562138394644),(1598,1099005318041018569),(1599,1031424930250530868),(1600,720660063086346249),(1601,886400735277397602011667947561),(1602,1008926177124515936),(1603,981897982156210240),(1604,10201260056),(1605,14093884496544365289527),(1606,62871559003799854209179781),(1607,4279989567306056674019465418129553),(1608,1107989974287311011),(1609,14362542104),(1610,9298023796647515365416),(1611,8560302679977648242821),(1612,14020088509750529499195),(1613,9408965508355497582782),(1614,89464347821974261453889544),(1615,14093884496544902029359),(1616,4686022490505305563183),(1617,10921215642751927107592),(1618,1040453574143393993),(1619,122060220588179),(1620,11806488200064071442464),(1621,933445176853336168330711982121),(1622,11363757335096324431892),(1623,11363649242107862130708),(1624,108203214755541699262603271),(1625,17047535735),(1626,38388006841624609830600733),(1627,11437841578103627202598),(1628,107598678076773038438522948),(1629,85765463941141),(1630,38387231988294922868613149),(1631,1720444882952659003),(1632,9076622339214444511284),(1633,1148544913740849353),(1634,8191322730618124664967),(1635,8191322753158112985223),(1636,11806488233050628382752),(1637,108312969494662),(1638,1148555359436914878),(1639,7416419867933874888756),(1640,8449455555407921709108),(1641,71947041350829614212139073292420235288),(1642,9408879931166014644392),(1643,68010268698597895616839708),(1644,314465182133594509408584589334),(1645,14093884494345342009403),(1646,7933050317332106633369),(1647,172884213550892417266390324625393731174421),(1648,269902968788186869195566759980),(1649,11806208975237504278545),(1650,1031427681043161140),(1651,8376937259345317314067443151683621),(1652,981902380337037398),(1653,1035937875927834652),(1654,968389382095954055),(1655,125907840344228),(1656,127007486189734),(1657,626471413061253001856599474333),(1658,7896071240446439505981),(1659,292173496529775496914805170198),(1660,11843381719552337100862),(1661,8560329699926614810760),(1662,4828284216538291188727425512424797253046304786),(1663,1040449725382860936),(1664,314474553190408538990576066592),(1665,1004420922860011550),(1666,968358592548855860),(1667,108202698242201285109932073),(1668,8301823051074750234764),(1669,292173496603584993957834391574),(1672,1040453574143320214),(1673,8560316181430479683716),(1674,140204711870528),(1675,609136625549358428175966994566),(1676,1044945627757289607),(1677,1044949476249747589),(1678,8560316185279173566662),(1679,89464348038150891925479460),(1680,68010121084113462272213138),(1681,93699942342885263777652774),(1682,999917328266616967),(1683,8043730788922128744582),(1684,14362001481),(1685,66498484090639526938181777),(1686,7674633752569565028492),(1687,9297915703653281800232),(1688,8302034753246612136081),(1689,11437445232199360462895),(1690,8560320688878599348357),(1691,7674638256168252850309),(1692,140202431144134),(1693,68010157747890537482051728),(1694,38388006954214600514904086),(1695,549707643026093256057979797638),(1696,4686036001306804994089),(1697,13423149096),(1698,1753288),(1699,60754721230774898969837608),(1700,419247152002633912475140212972383449022470),(1701,1135012671898640437),(1702,74357129229031411410845828),(1703,130870905883163232062218257),(1704,549707644132933932576710770832),(1705,17047404663),(1706,74356280566225577106915463),(1707,1044961021390258340),(1708,711647912471830561),(1709,13909417057452846129197),(1710,1008926177124515925),(1711,6789122481387425898629),(1712,15034024008),(1713,7785431311701242953865),(1714,981900731069595794),(1715,828749752879423623),(1716,140203236565158),(1717,14362001433),(1718,828750302635262087),(1719,4503205020737253030085446568378502),(1720,126455112343636),(1721,6198813158030546354216),(1722,1099008066954502308),(1723,671093523109830709),(1724,9076870068535266394247),(1726,17614339910880350967769306588158156806),(1727,74356870835014338048475289),(1728,309520675531348156986387849238),(1729,8449622213886123122823),(1730,981897982155882520),(1731,8302025738900263403679),(1732,981889732597473426),(1733,114859316620756203868667949),(1734,7708078258839841491549495354630173),(1735,108202919607636518030991401),(1736,16979574880),(1737,1031448023216103557),(1738,11806488200064943972400),(1739,1013431976714641568),(1740,1108012517094449353),(1741,9076653868809882615860),(1742,8560329705424642711685),(1744,5608481308422950846488),(1745,38387674885799675508809745),(1746,4503234731599910820776388678795406),(1747,47153752236140336288874524),(1748,314474553264073912597447180310),(1749,8302025743298712903840),(1750,497709930947399875603196969013),(1751,15385120549605124513812),(1752,66497856775238581711192197),(1753,828750302635253896),(1754,1108003719927685270),(1755,8117414155483744403489),(1756,7416307274094698725521),(1757,2474746160557239841457292339200020),(1758,702640711069343769),(1759,123156577296424),(1760,15436791910),(1761,1044947826981798021),(1762,14093884498192558989367),(1763,11806353092076257116189),(1764,999917328669073543),(1765,11806353092075787255839),(1766,139100435513398),(1767,1098979475088113716),(1768,93091568047714663261249556),(1769,8560257636834548449415),(1770,7748474768760792842387),(1771,96718751479049958212427805),(1772,1032478869355378396349382189109),(1773,96719821516317468628860953),(1774,1013428127148531847),(1775,1099005318041018564),(1776,7933032307332046069895),(1777,8523409190181364228249),(1778,8412620629999650668676),(1779,7416419880578728534151),(1780,8301863581822666064020),(1781,7932955736241568268438),(1782,999917328065290393),(1783,74659729681887830950051892),(1784,8302025743298712567953),(1785,15301640279),(1786,11437445230550093045801),(1787,140203236565031),(1788,1008926177124515865),(1789,309520677413136735485586300957),(1790,8301827550826086908040),(1791,11275001896),(1793,8449437541010150326321),(1794,11806208975238309601309),(1795,1040457422434017446),(1796,1148544913942175945),(1797,92369177976872),(1798,574474002033395896488501248134),(1799,170981977915496),(1800,519972560685220443149892958278675641761823),(1801,8560320698774203703348),(1802,14905446628856175190060),(1803,981897982156128310),(1804,73753035317191153793925269),(1805,38388006990271438637563996),(1806,68009493773190275196436625),(1807,1035947774888738918),(1808,106114147065896),(1809,10920936392637465042952),(1810,35667591791657413547180068),(1812,58336611337101117405700117),(1813,981897982156013608),(1814,114852638899398224623665181),(1815,7932969247039242313876),(1816,292188911957478221355990458385),(1817,7932928714642595979400),(1818,107598678076772488547999780),(1819,59243416400319521383055493),(1820,12953387048),(1821,38387674885799675508809753),(1822,13909417040410885677094),(1823,4949363559028308842917982860976180),(1824,8301863596116719902856),(1825,968387732828315801),(1826,29233467219286267020100236437038163127508077264902),(1827,14905446628856040955950),(1828,1013431976714305681),(1829,574474001627545014367587590306),(1830,7563957791725995524232),(1831,70126220901798828529885329),(1832,609126650177158989979445272628),(1833,107598678058758090038738980),(1834,8264848494286016135264),(1835,14315123785353289572356),(1836,1013398437112578076),(1837,860288145685758111),(1838,905332389907341448),(1839,9003051565391755378821),(1840,11363649248705133297709),(1841,62870046294216368882516103),(1842,1013398437112283152),(1843,62870599701049876713406600),(1844,4259615217133325877717608864581077478777798686),(1845,40878304570894211339735576678628859967),(1846,117660696969302),(1847,945882908765622199109221318703),(1848,123706333429800),(1850,8301863596116719902868),(1851,42372976196676532995588376372647837832),(1853,15975452360722967076886),(1854,123158724870229),(1855,14362591262),(1856,11474726029915203174432),(1857,1013431426018943123),(1858,1720444885033402462),(1859,7708078258235267946324730235494450),(1860,4828269243116819972885765104543256983550181382),(1861,1112516666678870180),(1862,9113736533433640059013),(1863,8560316181427191349319),(1864,609126650177158998776142250116),(1865,1035927981732978822),(1866,2535563671855448907461402672087084),(1867,8523220018653901873302),(1868,5756068766866458976280),(1869,9002812838873819226164),(1870,307041168638452088749129244700),(1871,8191322758108935544991),(1872,9371648620261259255829),(1873,314467903544966805623409025044),(1874,8302034753246343667857),(1875,62870636653088118829883534),(1877,9002853371271070253108),(1878,1026943871617933408),(1879,2576153250165031468994611160285204),(1880,1026913084218613784),(1881,4564057201005875482563798098837556),(1882,8264843959344669401113),(1883,50478740777295149074391069),(1884,981897982156275784),(1885,9335151509363181977757),(1886,1044962120431427623),(1887,2150098845719558045365482201071620),(1888,314474552784620701765276704800),(1889,11363577191111229612061),(1890,4949482416688578006461015777263749),(1891,1004404982089474194),(1892,64986847011609844342243352),(1893,8043685748527271575685),(1894,37783211975992361391218717),(1895,702645111263600673),(1896,574473397533592605425816223877),(1897,125357748715625),(1898,1026913084621266974),(1899,126459139391593),(1900,1035951070872674400),(1901,1035920283473354776),(1902,1144040764491153513),(1903,76472860120872193237770402),(1904,1035953268822188056),(1905,15100182592),(1906,126459139653737),(1907,124809201172684),(1909,8265109703064537825376),(1911,105016045478050),(1912,8302003217600773070932),(1913,11363716799951167463444),(1915,139103724937380),(1916,869287647755051080),(1917,1044948926493933704),(1920,7674750867053080682641),(1921,1720514703551979614),(1922,1004372544281444414),(1923,118780872779649556926545964),(1924,1035953271506542656),(1925,1026930679089012800),(1926,1026906483994468380),(1927,1035937878343753792),(1929,1144040762612105321),(1931,2576158208575719649096349497352233),(1933,8302034753246813429905),(1934,1044949476249731207),(1936,119860794826885),(1937,11806488200064943915055),(1938,25388475337674377253666820),(1939,702640713217089569),(1940,9371765736939972976680),(1941,309521886338974364513270669344),(1942,9408807866424211587205),(1943,13422460953),(1944,8302016732800453058632),(1945,8560329705973458854023),(1947,70125999540869394259697826),(1948,544755279439118145865691381904),(1950,119861130412236),(1951,995365345026703420),(1952,8781690632659889864870),(1954,572025879132864572),(1955,1445725307562344510),(1956,684627416702812245),(1958,62871669796875180555960452),(1959,17046683673),(1960,17046896766),(1961,628947897159989211547749826710),(1964,7416370328337436999816),(1966,80273342496865),(1967,14362869824),(1969,4685909879623765975069),(1970,292677731925005703811526673069905338859652),(1971,127007083225174),(1972,1013431426018992285),(1973,574474001627504458328219648134),(1975,4686036001856560750623),(1976,2211045119104011747347490360803356),(1978,80273342496841),(1979,80273342496855),(1981,96718751479049957876768785),(1982,860284847150874779),(1983,4219246330294658315468693994274948),(1984,8301958157964865118341),(1985,13423386765),(1986,7379368705414207340568),(1987,824242854582845524),(1988,7932955736241568268423),(1989,7416311779893550694533),(1990,8560316192426267582662),(1991,4564091872093458728512109260570781),(1993,16913072252),(1994,57126098930867359701254176),(1997,16912449633),(1998,16913268860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753414 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae403a88db1939 0x287440687e3153a 0x221c27583d30786 0x2abc358857f1126) (w 0x199c51887471862 0xa8401d8a330aee 0x27e451b8995022e 0x26d4385872f06ca)) (q (w 0x3bc4797403b880e 0x20746ed89b51462 0x15dc38587471126 0x2c0a03ac72f080e) (w 0x344c0408857026a 0x26d424280750cb6 0x2dbc0564075946a 0x26d451a814500ea))) (q (q (w 0x14b441f40759e5e 0x4404584ab1e42 0x51403a86750026 0x3cbc242874106ca) (w 0xee01d8a35136a 0x74408a8d8100a5 0x3cbc397803b126e 0x15e40298a1c8077)) (q (w 0x24dc0e881151b02 0x51401d81130e5e 0x1e5c4f1403b936a 0x2782029ca3b1462) (w 0x2f041d140758ade 0x27a2056c7450e76 0x179401c411396de 0x15540a7835e8073)))) (q (q (q (w 0x190a08ac77b0e92 0x348a08bc4fd0262 0x27fa0a0c47b0c7e 0x1bec1af41ab8406) (w 0xf6c61141b38dd6 0x3bec64341bb8e2a 0x2272115c9571776 0x12c212dc38f067a)) (q (w 0xdc213dc2530e6e 0x18a2128c2510236 0xa46237869d0cee 0xb1603f812f02b1) (w 0xb6608180fd096d 0x342a1b4c79914ed 0x240a1d1c331079a 0x2b845df43a58cee))) (q (q (w 0x31941a743a794e6 0x167c19883cf19be 0xc7e18f8e568753 0x14aa1e4cc7f05fd) (w 0xcbc19e89cd0e6e 0x1e4c51f4435932e 0x41467a8a490ad6 0x28bc391833d06ba)) (q (w 0x29da21dc3bd0872 0x17443f443f8f26 0x2bac6468157019a 0x292467a810503ee) (w 0x232428f808f087e 0x10e43918305061e 0x11666948a1f077a 0xc3443f834106b9))))) (q (q (q (q (w 0x198c5218d93121e 0x29dc40d8b190e8e 0x1c3c39183b5088a 0x4140b0448d945e) (w 0x232448a808f095f 0x287c0e481d3039a 0x123420289cc8963 0x12c450f83bd0876)) (q (w 0x33d4524443b9a52 0x13b4352820f020a 0x10ea107c3bd19a2 0x287c107899708b2) (w 0x292221dc4391a52 0x10e40828cf50f0e 0x92c3318e2488b3 0x2e6c1bf8a430436))) (q (q (w 0x292c20389cd1002 0x1c8c1da83fb08b2 0x24e41de8a2f0e1e 0x116621d81071676) (w 0x116424681c9120d 0x10ec49c83bd061a 0x21fc03f815c88b3 0xd7412083411676)) (q (w 0xef4391845906b2 0x90459d44598876 0x2cc186835902ae 0x147c0f6808f019a) (w 0x1164182830f1192 0x351421d8939077a 0x303c33c8e18819b 0x265c11b8cd1041e)))) (q (q (q (w 0x10e439183bd019a 0x83e5548a76819b 0x13b435281071676 0x1a94701443b834a) (w 0x27fa22cc23709da 0xbdc3c2448d83da 0x28fc14a83490bd2 0x7941fd824b122a)) (q (w 0x11045b8837103b6 0x10e440e880d088e 0x384c6a242f7939a 0xbdc44987470cb6) (w 0x43c59d848d1192 0x334517870f076a 0x1b1c0d284ed0d4a 0xcbc22b8c110366))) (q (q (w 0x8dc391843b06be 0x13b4352820f08b2 0x574579830c841f 0x1a9411b8d4514ee) (w 0x115c0a142f789da 0x1b4c2204349861a 0x2734182865b080a 0x18c09682950536)) (q (w 0x24e417b810f0692 0x8dc27686a5041e 0x243c53b420f819a 0x19a43318a1f1486) (w 0x37f451f42f78da6 0x110c464830503ae 0x101417b87f30882 0x4402e80571676)))))) (q (q (q (q (q (w 0x12344644057821e 0x1761078997061e 0x10d41b88df71485 0x333c6a242f7865e) (w 0xd2640b84470392 0xed420382f71495 0x1741a48a8306de 0xcbc087887f0286)) (q (w 0x273402b830d06be 0xed4066820f132e 0xc341af83410e46 0x33439189cd00ae) (w 0x12c202bc20f132e 0x101451784430ade 0x33402b82411676 0x292202ec3c9139a))) (q (q (w 0x1bc2eb87930db2 0x12c453b8d691496 0x174369866904fe 0x92c12682531486) (w 0xed41b7836b0dc6 0x43c1078997019a 0x15c1208b3b080a 0x12c202ec3c9139a)) (q (w 0x221c22187470cd2 0x101402e8a83102e 0x273402b82411676 0x28bc38783b50792) (w 0x15e1078997019a 0x7b402ec99f1a89 0xc3c20288c91272 0x265c06684470886)))) (q (q (q (w 0x172037c057041e 0x1bc02b81438392 0xbde3c98a4880df 0x92c6b48a4b196a) (w 0x1ac1af821b0502 0x24540ae8341061e 0x7ec186887f1192 0x290c4878d930406)) (q (w 0x198c6a28a7700ba 0x206c58c87df0e8e 0x1c3c39183b500de 0x15c1078997145e) (w 0xc3c0a1844680bb 0x1c3c3a38893103a 0xc340ad406f945e 0x198c03788c900f2))) (q (q (w 0x1744e680151486 0x334107899700ae 0x50e02b815f076a 0x23240a1820306cd) (w 0x54521866300de 0x265c02b805d139a 0x28bc1da80cd041e 0x1761b489e480af)) (q (w 0xce408f405780ae 0x9ec5ab836b00a2 0x2ae43de82530cc6 0x101c449880d0fd2) (w 0x336371876a80df 0x50e1ed85a50f61 0x83e00e8505082d 0x83e10785111e39))))) (q (q (q (q (w 0x2bc2032c0651aa9 0x17345314281865e 0xd9e3888dd08693 0xdc6202811d0745) (w 0xed65eb840d187d 0x2a021e4c3bf1de5 0x14bc4c5825b0462 0x364c58c88450612)) (q (w 0x25c4455851b1b06 0x252c6188a7d0cb6 0x26542af89970ee2 0x329c690832c882f) (w 0x2b456680d90c16 0x2c040f882af0bca 0x10343a281311252 0x265c20b83fb1e52))) (q (q (w 0x1dc44ca894b0abe 0x2b64ca8dbf0872 0x268c5f587931331 0x1cc431a88df015a) (w 0x2b42b98994815b 0x2b4710898c815b 0x382c4ca40ad932a 0x2664056868c882f)) (q (w 0x4240d140ad97d6 0xaec5b94435813e 0x2cfc64b88448877 0x237c4cc8d8317b6) (w 0x19b44ca85730ad6 0x26746a18357090a 0x3c41fc40ad815a 0x111e2b7899487f3)))) (q (q (q (w 0x11662e885d70965 0x1f9436f88270411 0x12363988cdb0eea 0x1cc464f82dd051d) (w 0x12ce0fd8e0a8963 0x2412266c995192a 0x13345ac85a90966 0x146c4d1860b0392)) (q (w 0x173420689990f26 0x265438780ad0b8e 0x111c4c98e39131a 0x2a4c0f88e0a8967) (w 0x24a46df89950a36 0x111c4c989950966 0x12b42688bba888f 0x1bc431780370952))) (q (q (w 0x19dc239852d0e06 0x4bc70544b39296 0x12cc23184870aaa 0x171c4ca894b0a5e) (w 0x49470544b3815a 0x26b44cc44cd932a 0x211420b808917d6 0x12cc54b8a99099a)) (q (w 0x269439e80ad0b8e 0x2662056c569088e 0x111c4d280ad0f1a 0xf345c940ad86ae) (w 0x13c54a435781ea 0x16c4715444796f6 0x2fac4cc80ad0b6e 0x310444583088967))))))) (q (q (q (q (q (q (w 0x265c5b780ad0b2e 0x350c5f589991bfe 0x262c34689950e1e 0x2fac4cc8c951346) (w 0x3b14444895c8613 0x1bc43818463176e 0x13f40988ca7071e 0x252c30186090612)) (q (w 0x241420b8d83015a 0x267439589950e1e 0x26646ff899716de 0x13364d18d4317d6) (w 0x178c2e1823104b5 0x4c42a68b0117e6 0x2dbc056894b0e8a 0x2fac4cc84171b06))) (q (q (w 0xc246a18dff132e 0x11cc0a6425b899a 0x140c5528125108a 0x16bc76f8e2b029b) (w 0x360c056894b0b6a 0x265c5f58999082e 0x96a184cd431bfe 0x96e18489951c42)) (q (w 0x16c42598bbb0299 0x105c6c1825b0b6e 0x2fac4cc8dff132e 0x2b64a580ad1a86) (w 0xe7c4d28e9b1e89 0x12946658e390f1a 0x196c422808917f6 0x49409887491ae6)))) (q (q (q (w 0x1784303877b1f1a 0x38ac5dd8503154a 0x16e42db85b11346 0x7ec056894b0b2e) (w 0x38ac2ed8d96829b 0x4ac092884513de 0x35cc0fd814d1b56 0x10344ac8e1084b7)) (q (w 0x38e43c9898d1346 0x22244438a9d14c6 0x38ac2648ed70a8e 0x2a4c2e385db1252) (w 0x1c644c7849f0c16 0x266c3078dab132a 0xc264ce8731015a 0x106476b8c311ce1))) (q (q (w 0x2f9c49485c71316 0x269418482af0aaa 0x5644228bdb167a 0x2b46b9825b1f16) (w 0x315a0a6c14d03f6 0x26344d1840d0e96 0x221c54e8e390f26 0x196c2e387290a8e)) (q (w 0x344c2aa8929134a 0x4bc03f8ddd15aa 0x266c0a68011090e 0x144448e414d815a) (w 0x330c2f887031dce 0x121466a8d391472 0x351c689425b8ce2 0x2662184c0ad0546))))) (q (q (q (q (w 0x8220a6c14d17d6 0x127e41388730d66 0x2654634814d082d 0x6ea0a6c99506aa) (w 0x1b9c37083af168e 0xd563ff883d0a7e 0x1d0424289a90611 0x265c056865b1dae)) (q (w 0x15cc28d88df1bfe 0x26942d48f451da6 0x1e4c3c689a31a5e 0x53448280ad132a) (w 0x2b64ca8dbf0772 0x23b20a6c43900b9 0x2b2184c8eb0ade 0x15bc5c643af873a))) (q (q (w 0x23b220bca8b0773 0x3c1a077ccbb01de 0x97454a87d50806 0x1cbc198800901a6) (w 0xcc43888e448013 0xdc2069c365000e 0x2f5212ec739039a 0x184c1178885137a)) (q (w 0xfc46728b9b0656 0x82c32588dd0e42 0x82e3a28c29067a 0x37aa1b8c56b11e1) (w 0x10b609f826b085a 0x2d2c259c79911e1 0x1c0c28d8e4a899b 0x199c3328ac511d6)))) (q (q (q (w 0x18d41b288dd0cb6 0x19c40ea44d191de 0x171c3558c6b03ab 0x13462688c31155e) (w 0x15ac478855f11de 0x1552274c3fb09cf 0x4f40f584171f1e 0x172446c857d11e2)) (q (w 0x1fb446b8e11170e 0x1a541ea83c3153a 0x171c44386af0d26 0x2abc70d8f4511de) (w 0x3b842af8c310a8e 0x237400584e911ea 0x239438583fb11ee 0x13a630a8729099a))) (q (q (w 0x7240e98e49115d 0x25644248e951992 0x222435686af103a 0x151c55785c71126) (w 0x23d4770860f1862 0x1c2c1fd88f70016 0x165c30a872911ca 0x23c42af859b0b4e)) (q (w 0x157c47784d10b3e 0xfec274859f11e2 0x2dbc47744d1899a 0x105c2b5855f11e2) (w 0x221414584d289d3 0x33bc149820f17da 0x27f45408b0108de 0x196c76d851b1a6a)))))) (q (q (q (q (q (w 0x23742b7874711d6 0x23bc3a287290e16 0x2d24457420f8abe 0x4f404280ad11b2) (w 0x221476889ad1a6a 0x3cdc28d8ca71a4a 0x171c62488dd0cee 0x221c40e8a9d18ae)) (q (w 0x157c477820f1126 0x83e47984e90e96 0x23941fd84d1179a 0x1994475428b899a) (w 0xa2c476429391e6 0x133667280ac8517 0x105a15ac74d0569 0x1c2c6fd44d196aa))) (q (q (w 0x13b63c688f089d3 0x14ae47e878d1799 0x1cc5ae428b8516 0xfde1d683f680e7) (w 0x2c4229fc40708b5 0x157c4e6439d873a 0x11d46ab45459396 0x36bc40c454d802e)) (q (w 0x15e610289788ad3 0x12fe25a84bf0b7d 0x6c21aac0f506a9 0x2732058c5d70162) (w 0x2d9a0d8c057071e 0x15fe34985d70ba2 0x5842cfc45106b1 0x15fa2d2c1070732)))) (q (q (q (w 0x3dbc5578253049a 0x294475685831c36 0x2b439a8419149a 0x1c640a2800b0b52) (w 0x383c1b7457f949a 0xfb41ae832f1d5a 0x8d42bf83c10e42 0x24ec20c87350b4a)) (q (w 0x43c0b08b9f076e 0xe640ae8131139e 0x28c45268719020e 0xa7c056457f93be) (w 0x15fc120859e853f 0x15fe083839902c2 0x28c42bf80891cf9 0x309c769457f829a))) (q (q (w 0x2c641b78747065e 0x1db4451889f101a 0x1cd420c85a90e96 0x272449a8911145a) (w 0xfac1de87150ade 0x23822c1c791175e 0x20343f18a870512 0x1c2c3a388931112)) (q (w 0x1ca43a584190cd2 0x24dc50e89cb1226 0x160c51e8a37118e 0x1ac5d783eb0f22) (w 0x5841e083b7021e 0x6ac0568e2f02b6 0x15e410287971816 0xe6401281070afe))))) (q (q (q (q (w 0xfb41ae4289829a 0x280c446435d8e42 0x53414487990732 0x26c3f387c087d7) (w 0x1f24058818d013a 0x1db445188990f9a 0x1e3c52b874b0832 0xb6c63b857d139e)) (q (w 0xf843b0844902fa 0x58c528896f077a 0x1dc44bd409d8392 0x16a404e8ae30a5e) (w 0x2ad45cf82011196 0xfac21c8b1303de 0xd741e08a310e1e 0x5140058eeb1a0a))) (q (q (w 0xe6444680ff0682 0x277c0a682890f32 0x366473e409d8f32 0xaa42478f530e06) (w 0x3782058c7710e82 0x288403f81639e9a 0x447a984ef0ade 0x4bc2aa81931462)) (q (w 0x3b647b7417d8ee2 0x6341cb8de4831b 0x273c2b78a2100fe 0x15542e3817d0e8a) (w 0x2c455a80110036 0x2c60978a3103de 0x2c40bec4871cf9 0x15bc51840b19462)))) (q (q (q (w 0x1e541e0418d9442 0x1292058c0b10403 0x1292144c4d909aa 0x293a154c07f0a22) (w 0x20ec42e8e531986 0x119c3118add149a 0x28c4387821b0552 0x57407387030a46)) (q (w 0x1fc57d865b0732 0x642aa85f11aca 0x4bc39e855905ce 0xaa4228835a8553) (w 0xf042d487070732 0x1cf42ac86f10f16 0x28c40588a57025e 0x5f45188e7d173e))) (q (q (w 0x2c6518814d013a 0x2b20bec3270159 0x275473e4237846e 0x5341cc8a310162) (w 0x15bc516409d813a 0x306460340b1947a 0x1e6404e42a992b6 0xc9e2b58a34813b)) (q (w 0x221c54e8a851645 0xd6e385872f0e8e 0xd6c1aec56b126d 0xedc2b58a0c86b7) (w 0x29d403f878f06b6 0xd6e04e814d0732 0xe821f0cf75109d 0x18446ba862f0d3a)))))))) (q (q (q (q (q (q (q (w 0x196c4ad8c070e46 0x12142328d168743 0xd7a1f5c74117b6 0x1c8c1f6c0ff0682) (w 0x1fc1f58ed71106 0x196c1cc83a10112 0x35c21d0c0ad0cc6 0x196c03f83eb0ad6)) (q (w 0x34121f5c3a1006e 0x1e3c1a0852f0b26 0x18443a08c0d109e 0xfac4ad8c070e46) (w 0x196c33483a1006e 0x2740a6836506b6 0x272a1adc765015a 0x10845b543a18ad6))) (q (q (w 0x71c0988a1518ee 0x29d4044807f0742 0x2740a6839906b6 0x38e24b80e2838f) (w 0x7c193856b0099 0x3d7404e814d020e 0x5340978125013a 0xd6e7b38526803f)) (q (w 0x1d0468b8f6b1821 0xd6c0838671090a 0xe64092812f003e 0x7e0a681c701c6) (w 0x1c0c12d8d991ea5 0x17f43a084851596 0x171c28084aa84b7 0x1d1c2aa86771122)))) (q (q (q (w 0x28d46b88487009a 0x2d4c0e7870b141a 0xe640ae8b991556 0x7c12d856b166e) (w 0x2aac07183a10e5e 0x71c04e814d0732 0x7c53a809c803f 0x2bb4689401f8402)) (q (w 0x3be41ce8397046a 0x125c24180930cfa 0x7c0a68a750732 0x3c34488401f813a) (w 0x2764348d06809b 0x1dfa071c1311981 0x57401b808912e6 0x394a0a6c1070022))) (q (q (w 0x150453b41c7884a 0x7e3cc801f039f 0x2b203ec07d0159 0x253c52a42018536) (w 0x92c5a080ac84b7 0xe5e3d98ae68537 0xd6e2a08bdb06b5 0xe6622f84611cb9)) (q (w 0x28821cec2dd0fb1 0x32121f5ca4d0cca 0x162c6b18d9915f6 0x1086338896f0e06) (w 0x1126098838f1829 0x11462f985ed1909 0x322c241c4eb1571 0x14063718bab09ab))))) (q (q (q (q (w 0x2e8a293c02d1e49 0xcf4648838104be 0x15bc1794579871a 0x414602838f126e) (w 0xbce3b883651b4e 0x9ca2becabd1925 0x7a40e282a70166 0x324c2bfc4310bea)) (q (w 0x1dc39f833d0712 0x4f464945838862 0x3b3c2be838d0b06 0x7941798b63115e) (w 0x10e40e481df03ae 0x2452276c4ed05e7 0xe3c489855f1c66 0x157c71989388afb))) (q (q (w 0x1a9c2be81cd126e 0xe3c0e482a7045e 0x27fc49942a7811a 0xf740e481cd0afb) (w 0x30141538c150246 0x13b421c8077071e 0xc5618a89ba8b07 0x12f41948bd91bf9)) (q (w 0x160c18a808d111a 0x112460a83810246 0x1cfc19e82a70852 0x3014179843900ee) (w 0xa9e27683dd071e 0x4c41bd85791375 0x21c2c081571cee 0x72419e8107046a)))) (q (q (q (w 0x24ca179c38f0e7e 0x56a18ac89703a6 0xbcc18a812301fe 0xf741c78c050392) (w 0x76c0e688b285e7 0x1dc15382f3062b 0xa9e2768c050872 0x33045148bf504e5)) (q (w 0xdee1c7873f05e7 0xdec09681230af9 0x7240ed81cd1166 0xa9c276838f180a) (w 0x2fec2b2894287bb 0x4b409189391266 0xd9447f837b0262 0x231a1bdc38f180a))) (q (q (w 0x11261c78f8713fe 0x157c46489ff10fd 0x4b4098838f0892 0xf741bd81d30246) (w 0xbcc27681c9054e 0x724276838f054e 0x2d45dc42a78e7e 0x2e742bf8a76816b)) (q (w 0x232c49d843113ea 0xcf43c6891712de 0x78c0f0873f0392 0xbce15381d903a2) (w 0x1e3449d813d0639 0xa9c0f181d105e6 0x7640e688d8854f 0xbcc0cb88d685e7)))))) (q (q (q (q (q (w 0x24ec0e888f0832f 0x4c409e82f396c6 0x8a1bdc78d14ee 0x23fa1eec88d03be) (w 0x23c2224c1df03ae 0x1e34276cecf1d6a 0x23bc37682b68af3 0x23b411d855f06c2)) (q (w 0x22bc0508aa1110a 0x60c4788da103ca 0x2e8c179842b0392 0x33342fa8570856f) (w 0x28c437680850abe 0x8ec26b83611c6e 0x2a844468109086a 0x232c2fb80a1190a))) (q (q (w 0x2e8c15b81e103c6 0x27d42f782150856 0xbcc21880dd1d2e 0x72419e85790f1a) (w 0x56a06ec2a706f6 0xade1c78215820a 0x374215c38f02b5 0x24ca2bcc1c906f6)) (q (w 0x41c07f8023039a 0x9b415b85790afb 0xdec06e8c05071e 0x3760e4833d054e) (w 0x24cc0ed80831165 0x20c458426d91fe 0x9b40e681d30046 0x56c6b681610246)))) (q (q (q (w 0xc544dd40238392 0x2fd40af8a1500f2 0x724011857d0216 0x157c4634023871e) (w 0x26ec0ed810b9192 0x7246f3883300f2 0x2e421c814500ee 0x7240af838f0046)) (q (w 0x2e60118129071e 0x2834764855f0619 0x5141b2810701fe 0xe3c01180b91cea) (w 0xe3c73a40238872 0x2ea205cc023020a 0x16472d83850dd6 0x56a136c33d137e))) (q (q (w 0x4141c782a78392 0x157c7c342b78046 0x74c73f431585fe 0x4c418a80830216) (w 0x4140b080b9056e 0x8e1c781c90046 0x2e644681d71265 0x27fc15bcd590761)) (q (w 0x4a409681230172 0x2e6011838f0392 0x3c9c46581db122d 0xdc0d98cc10d4e) (w 0x72408381570106 0x10e40a28077071e 0x223218ac0b90046 0x55c321826d0cfe))))) (q (q (q (q (w 0x51403b838f020a 0x72405c842a82af 0xdee6b383dc84db 0x76c465826d01fe) (w 0x72449d8157122e 0x2e40118439071e 0xdec7934157862a 0xe3c08280ff0892)) (q (w 0x55c15383150046 0x245a0abc38f0172 0x55c0e681d7042a 0x7241c780230172) (w 0x2e8c17d8d088047 0x104205cc09f175e 0xc0c0388a7b03aa 0x32340638eb305e2))) (q (q (w 0x27c05c83090a3a 0xe0409b813f110a 0x2c1c598828b070e 0x22bc03b81c9067a) (w 0x3224477874503a6 0x8c0d282f30872 0x1e4c598407183a2 0x4fc1c3828b0173)) (q (w 0x23bc3a280711b42 0x6940e882f31912 0x2362038c1830046 0x24dc03880230ae6) (w 0xdc733407180e2 0x215c46389d7013e 0x724644855f03c2 0xde09981390046)))) (q (q (q (w 0x30c43a3843d17a1 0x2b42e3824b0cc6 0x7245848c3b06fe 0xdc32641378e16) (w 0x2e8c10d8e5b026e 0x6cc5d48dcf1256 0x8c19e8b0715c6 0x1bd40b787270dd6)) (q (w 0x26e43a18dc10df2 0xde3a280dd00e2 0x4e420a855f0b75 0x16ec2af887e826f) (w 0x64428b8e6282af 0x16434581bf003a 0x1be437a816f06fa 0x147479841918166))) (q (q (w 0x6cc03d85708367 0x1203dca2f1046 0x1a3c2af8afd13ae 0x109c05083ef00f6) (w 0x42c0c8837f1cb6 0x55c649801b03c2 0xdc0848101026e 0x1bd437c874502de)) (q (w 0x1c40c180230392 0x4e460d8e62800b 0xfbc0508aa110ae 0x66201bc33d06c6) (w 0x1ee04f8baf0372 0x1ee03d8d2d1745 0x4cc2dd8857013e 0xdc72d83870272))))))) (q (q (q (q (q (q (w 0xe1a01bc18312ce 0xd8c04f8e5b00f6 0x398a03dc96b0212 0x2843af887f00b2) (w 0xe146148e5b1746 0x25ac03d8415070e 0x148419e80370abe 0x1403881c90216)) (q (w 0xde0118c9303c2 0x396c1b18e910aa9 0x179461e8ae5070e 0x1c40028037027a) (w 0x78c4654005867a 0x7944784037915e 0xc94062407183c2 0x27e19e888500f7))) (q (q (w 0x27c0f1807b1119 0xe1c72d83630142 0x1d1409e8c3d15ca 0xdc17981c9067a) (w 0xde011800500e2 0xdc64981e30639 0x26ea002c0050046 0x646c481c10bca)) (q (w 0x3a9a01bc0b30272 0x1641c2868f058e 0xcf401b84b90596 0x6c72d81390022) (w 0xb5406540378166 0x2cc29080370592 0x13b40e481d91b7a 0x140cb801b1cb6)))) (q (q (q (w 0x1c845d440378046 0xdc1458b31188a 0x65c00d8e5b067a 0x245200dc023000a) (w 0x1d1464981d90ace 0x65c09c801b070e 0x26ba00dc023000a 0x8c002803783b2)) (q (w 0xcac09d827280e3 0x2cc439083f10416 0x285461483870516 0x324c3a2813d0bca) (w 0x10e419e807100ee 0x8c00284ed032e 0x8c01b40058036 0x37ac05a81c48037))) (q (q (w 0x1e4c2764037827a 0x5475840718046 0x16a401b8f4500f7 0x1c4598828b07aa) (w 0x17940ed88ed115e 0x6c47e8c9311ae 0x3740e4833d09da 0x6e002838d0046)) (q (w 0x1bc42db87e11d3d 0x8ec05283610346 0x36844428ba30f4a 0x17940e2805f05f6) (w 0xcf46f58c3d0306 0x7241458bcd027a 0x10e40118c9300ee 0x8c5e640378036))))) (q (q (q (q (w 0xde01b8b310f26 0xc8c3fe8d270aad 0x1c62f28ddd154a 0x2cc04c8c5d0869) (w 0xfbc44d80cf0a1a 0x7a40508521064a 0x4f461e80710bca 0x15cc01b40718e8a)) (q (w 0x1b5403888c70133 0x141c680230392 0x6e01b81e10036 0x6e00d89b5006d) (w 0x78c00d80991461 0x5449f401b806e 0xde05686631daa 0xdc0e8807b1db5))) (q (q (w 0x8c002801b071a 0x1e4c1078b30800b 0x23b446c88fd081a 0x8c00d82f301ba) (w 0x384447a40378c2a 0x1f7464c84e70d26 0xf7c20687290016 0x1342038c74b0e1e)) (q (w 0x30c42e380710b2e 0xdc47987931662 0x22244438a87153a 0x23b4457870f0e8e) (w 0x2364394840d03a6 0x65c17980dd11fa 0x1600280230036 0x140e889370ae6)))) (q (q (q (w 0xde432c40058036 0x178435b848b0aba 0x24c1cc401b8e8a 0xde3388e0c8047) (w 0x2232038c51f1e01 0x353c449407b8ad6 0x1d1c438887b111a 0x1c343ca87870f26)) (q (w 0x387c3318737109a 0x12f42328365006e 0x225c05684b70986 0xde230845f00e2) (w 0x117a04cc71f157d 0x215a04fc8570d82 0x52a059c0770ae6 0x15b444240b5828a))) (q (q (w 0x1e644468967016a 0xdc44040b38166 0x12dc2618f3d0046 0x21dc04c80b3097a) (w 0x2b2011c465013e 0x8c7a440378cfa 0x12f425b84c31d72 0x3532011c8570166)) (q (w 0x8a059c73d0bea 0x17cc6e440239eea 0x3762f28450818b 0x1e7209bce29003d) (w 0x1a1c63a41398e6a 0x6463978a9482af 0x19fa0d9c1f70599 0x7c32141338266)))))) (q (q (q (q (q (w 0x6fe38b8a5a8373 0x34c20f0cf691865 0x14640fe41e38b6e 0x7a62f886bc83cb) (w 0xad20fec72f06e5 0x1c4c1ef420b8e2a 0x85619e841c841f 0xe92136c38f1ca1)) (q (w 0x1cbc22342a788e6 0xb1e340886a856b 0x38fa08bc01f022d 0x1a0467042cb879e) (w 0xbc639b8866859b 0x26c2179c7291c35 0x1ca44d343098e52 0xdce2638b38862b))) (q (q (w 0x32f21bcc0f70dd1 0xb8c258437b839a 0xe6633b8ed086fb 0x13121d2c3cf1859) (w 0x1d2c32f43b18e36 0xf7e331853287bb 0x202a1f7c74b1cdd 0x7dc64744118e8a)) (q (w 0x107639a8a90882b 0x25da15fc2bf19c1 0x1cdc12b44278e62 0x3e005800e84af) (w 0x8a1aac3db06a9 0x1ca463342198432 0xc8619080ac8857 0x2b2117c22f0159)))) (q (q (q (w 0x19bc05644358cf2 0x111e33d80ac887b 0x2b2224c6730159 0xe4405644518cea) (w 0xca619480ac8723 0x2b218bc3170159 0x244056408d811a 0x24e04980ac8123)) (q (w 0x2b2043c0870159 0x8d405640818102 0xe561ca80ac846b 0x2b21c6c38d0159) (w 0x984056425f84be 0x98e13180ac84c3 0x2b2134c2690159 0x8cc056426784ce))) (q (q (w 0x8e611c80ac8467 0x2b2045c08b0159 0xe6c056426584ca 0xa5e14b80ac8737) (w 0x2b214ac2950159 0xa64056429d853a 0x9d613c8274815b 0x9ca138c27904e1)) (q (w 0x9e4123427384f2 0x90e13c8242848f 0xe7a04bc279012d 0x1cc4708427984f2) (w 0xe7e39b88428533 0xf8222fc68110c9 0x20546ae43e18cee 0x90a232c84f10ae))))) (q (q (q (q (w 0x12c6317862905a6 0x119225cc17d0539 0x12dc230809f1eea 0xf861f084bd0986) (w 0x37e2232c0930951 0x12dc25e84c3102a 0x213c01b8465110a 0x12a2262c09f08c2)) (q (w 0x1312263c093006e 0x1dc42b84c58ade 0xd4a268c145003e 0x3b2450785ff00e2) (w 0x1c2c04f82af1266 0x12dc230802310ae 0x51403b84bd0986 0x21fc333801f10e2))) (q (q (w 0x215c03d84d11eee 0x1c41f0884c80e3 0x1c60a2801f00ee 0x514426814b07c1) (w 0x8642f1887a80ef 0x21ec0888882813f 0x155439e8741021e 0xabc499809f1a9a)) (q (w 0x8c05a84611102 0x3ddc43f866700e2 0x8e42b807b00ee 0x1312038c4190321) (w 0x8e42b8023016a 0x187a03bc8571e92 0xd441a586e50ece 0xba4280407b8e2e)))) (q (q (q (w 0x83c1b7836b066e 0x27e3a584071916 0x2d619082330159 0xe5404384d300ed) (w 0x52e1c884b88223 0x80210cc329040d 0x33ea174c3950126 0xe546bf43538a36)) (q (w 0x69c6a843918e8a 0x69e09e89f50862 0xf860bb85df0385 0x3932230c26500ed) (w 0xc5c15c44b78652 0xc11644bd8642 0x1eac3d3811f0f9e 0xd4472383bf0796))) (q (q (w 0xfe41b78259069e 0x2034198873706da 0x1eda001c71d0f66 0xdc255422d84ca) (w 0x32c40a343518126 0x101c39a836e828f 0x28bc2f289368987 0x33c02a80ca898b)) (q (w 0x138401e863080ab 0x57c0968076807b 0x26fc03b44d19b66 0x1f403b44e789a2) (w 0x1da280c4d109db 0x3004558850d81fa 0x4c41c981f91c5e 0x6445d88f6e8a33))))))))) (q (q (q (q (q (q (q (q (w 0x14ce4e78a550832 0x1576132813f06fd 0x15b6488856f1225 0x14322b8c08d02bd) (w 0x4c40af815b1322 0x4c403889ce8a1b 0x1ca47078071821e 0xf9c0d045798e22)) (q (w 0x1e544f38e05122e 0x199c35583f504c6 0x1d2c52a85790ef2 0x106440b88ad18ae) (w 0x20342e38be50b1e 0x154c52689cf1506 0x11cc01f813100e2 0x12a47a9852d0086))) (q (q (w 0x26a404485051e42 0x1d044b781a50ee2 0x2b6a038c671090a 0x1c47758acb0842) (w 0x25bc3a0848517b6 0x358c282816280e3 0xa8c2ac8f53111a 0xe7a2a9ceeb12de)) (q (w 0x11e4263439f8e22 0x171c0388a4f073e 0x154c3a289cf0832 0x15f63b881a50326) (w 0x30ac1de82b71721 0x1a6c5d2876f0436 0xef4589819e8aff 0x2ac29b8847195a)))) (q (q (q (w 0x2a1c05a85291b16 0x92c12c8dd90f66 0x18dc48b88ad1152 0x3dbc1778a7d138e) (w 0x163c2bf8a550e96 0x1bac37b85c717ca 0x3bac2a9855518de 0x141428f8473190a)) (q (w 0x24c1a884c715f6 0x1c4439481a50ee2 0x18540388a4f1402 0x10641988a310cee) (w 0x131c33183f2898f 0x293c38887290832 0x358c77d43f380e2 0x4c45f385591ea6))) (q (q (w 0x19dc1f989cf0e8a 0xfce4b781a50ee2 0x672263c78f13cd 0x15fe1de83cf1626) (w 0x279c58983af02c1 0x49c09080768b03 0x217c40681fc8243 0x49e527896d04a6)) (q (w 0x134c578842f04e5 0x1fc03b8bdb068a 0x4c40ae80890126 0x5c60b88dd4885f) (w 0x5c425e87810da1 0x3bac03b852f1532 0x12b416c847109b2 0x25bc57d8511090e))))) (q (q (q (q (w 0xa8a26cc0370126 0x3bac03b82e71776 0xd422c1c73d12de 0x6622c5cbbb1e42) (w 0xadc0ba81911d02 0xca425e839b029e 0x1140568201060a 0x71a0a7c10f007e)) (q (w 0x293456c88050a76 0x86c11c8191166a 0x1b3c14e80ad0736 0x273c202814f095a) (w 0x43c098893b149e 0x34e41738a9b090a 0x16042c1858b0a5a 0x28c4387896f1caa))) (q (q (w 0x29dc26c80370126 0x32120a7c98911e2 0x121c17383510a0a 0x23c426c814f025e) (w 0x4520a7ca771312 0x1144e78a8d024e 0x4c433b8467007e 0x12944468e55021e)) (q (w 0x16f430385550956 0x17c428282a31ac6 0x203c42c81e90f0e 0x1cf44b78c851776) (w 0x94c1788746822b 0x273c3958663024f 0x12140878131149e 0x5d669c82e708f6)))) (q (q (q (w 0x2b64527847b024d 0xa9c4d4872f1d96 0x3bac4e7808908e2 0x14440ba810f0262) (w 0x2c546408286824f 0x19144f38a0f061e 0x11ec12986630f1e 0x1214527848705b2)) (q (w 0x49c4b788551196 0x27ec54d419991e2 0xf3c18788b7056e 0x1e1c51489e714aa) (w 0x198c0cc89cf0a32 0x215452788cb0e56 0x23c4093896f090a 0x2fc0fb8f588333))) (q (q (w 0x41205fcf89083e 0x79420a89d504f2 0x279a0e3cd6303ee 0x232c0f2c78f141e) (w 0x1a405f89cf038e 0x129423884db00ee 0x293c3838d630cc6 0x28e42ac85551276)) (q (w 0x49c0cc85f90546 0x53c0ba81150a22 0x1cf44c488f112de 0x1a6518870f14ee) (w 0x6e205fc1e5139d 0xc3c45b83cf020a 0x1e1c4f38a55056e 0x24ec46580bf0a32)))))) (q (q (q (q (q (w 0x31a05fca4f0e56 0x2b6426d80bf03ee 0x358c2108291094a 0x15545ec86f10e06) (w 0x25bc2fc82a30ab2 0x49c28884b50e7a 0x17d40d340bf89b2 0xc3c45b81c9056e)) (q (w 0xdd44f38a55079e 0x1e1c660872b0cc6 0x293c465842f0a32 0x215416c827504e6) (w 0x49c05f8487090a 0x2fe39e896f09b2 0x2a6c721852d1909 0x53e2828350824f))) (q (q (w 0x45464281759776 0x1aec64d411592de 0x1214098827705f2 0xb9c2f5875d051a) (w 0x2fc08a852d1a72 0x28c439e870f00d2 0x1a64c488f114ee 0x63205fc4330735)) (q (w 0x10144ee406980d2 0x66657a8272822b 0x15520d3cd2504e5 0x25bc5dd8c850be2) (w 0x20403b41b985ce 0x1c442f341c78116 0x199c5828a4c83cb 0x7c76689e684eb)))) (q (q (q (w 0x1cbc3a38889176e 0x1c0c661428d8e1e 0x9d414689cf1566 0x1e1c52a4275890a) (w 0x17e449d827505e3 0x29dc2b78a21090a 0x9d65188069122e 0x198c68a828d14a9)) (q (w 0x201457f86f2851b 0x43c3c581fd14aa 0x1c0c14843758372 0xa3449d8a9b0de2) (w 0x3d410b8a4d06ea 0x94c51089e7003e 0xa44526428d949e 0x11a1bac0f5042e))) (q (q (w 0x151a01ec03d0482 0x29340bc8861110e 0x11c41ba8107007a 0x14bc6b180b308f6) (w 0x17e409386f10e06 0x1cac4b78a9b0ab6 0xbc201ec2530cc6 0xf449d840509d2)) (q (w 0x293c331872b051a 0x1e0c663403d9442 0x33041c38bd904e6 0x1cf41c78a29180a) (w 0x273c09881b9096a 0x2ce2d481e4808f 0xbc4093c3cd01ea 0x198c3958917008e))))) (q (q (q (q (w 0xf6c0f24047949e 0x3d43c58a550b52 0xf402389e7003e 0x15bc39586631442) (w 0x28c4034891714ee 0x326a01ec275149e 0x341c35586e5196e 0x1cdc54188611b1e)) (q (w 0x370c576404784a6 0x28842978d630372 0x15bc54d812b0bf2 0x39f213ac96f14ee) (w 0x28c401e8275006e 0x9a432942759276 0x2a0c0c8428d8912 0x273c76184050fee))) (q (q (w 0x322178c10f0262 0xa742568bd909b6 0x144c25a80370652 0x6e40af82070193) (w 0x15bc51081b98126 0xbc40d28439007a 0x1a448b82751462 0xe5408a89ce85e3)) (q (w 0xf438e80f505e2 0x1a448b8275039a 0xca414f42f19462 0x3bac6678235040e) (w 0x288404980370372 0x69421c80690ade 0xf41cd8a3104ea 0xf20dcc2f1007b)))) (q (q (q (w 0x1a448b81b9079a 0xf649384c714ee 0x171c06e8f6f1275 0x6e654e841c80d3) (w 0x2ada13ac4191275 0x57a178c3af0126 0x8fc6538d63089a 0x8fe1c9813109fa)) (q (w 0x1f2454e8a6b0395 0x2a7c45188990836 0x28c407a81bb0b52 0x1ca45288a0103ea) (w 0xe4c0988b531196 0x29541ed8a570e96 0x7c28c89170f2a 0x8fc2e38485149e))) (q (q (w 0xf44f3898911e2 0x198c05941cb92de 0x57c07380931462 0x121452781cb1c5e) (w 0xe4c0988a570e52 0xf43ca8a5507b6 0x23c400f8519122e 0x2a7a059c9e71312)) (q (w 0x171c66e8a3107f6 0x295405985550ab2 0x295c394801f0f2a 0x245c0988745007a) (w 0x262447889e70a32 0x39c10b40b3831a 0x15f455a82f1058a 0x7c01e8a57149a))))))) (q (q (q (q (q (q (w 0x4405989cf13ce 0x4bc0c684870aaa 0x72e518898911e2 0x19dc49d8afb01b9) (w 0x7c01e8a5707e6 0x121c2aa807f13ce 0x2624478812f031a 0x85e3388a4e83eb)) (q (w 0x121c0fa8d130396 0x2624478801100fe 0x1ff479041cb831a 0x24ec03b8d1b0256) (w 0x2f6c24287410ce2 0x7c01e8a5700e2 0x6344f3898911e2 0x2ad410841f58396))) (q (q (w 0x5f414f42119276 0x10645c083af047f 0x28c45268ad90422 0x12a423980431996) (w 0xf452b80130112 0x279c4c488f1003e 0x72c0c680b3139e 0x344a1bac1f5149e)) (q (w 0x10641f9839f0126 0x2cc4e7803d14ae 0x293c0c689e7003e 0x3bac2aa85c703ea) (w 0xe7e4c488f106ea 0x1ac526846712a1 0x144457d82910946 0xe7c49d82f101ba)))) (q (q (q (w 0x155415186eb0dee 0x1c441ba8eeb111a 0x23c400f80b3139e 0x72c0c689e71312) (w 0x28c21bac1f5149e 0xbaa1cfc0e71d46 0x37d455d8809004e 0x1ac1cf82110832)) (q (w 0x2934111802b050a 0x196c01b867704a6 0x2cc4e7803d14ae 0x279c4c488f1003e) (w 0xbae0fa8a4f031a 0x5e204ec09d1be9 0xa74125836d10d2 0x183c04e83af02fa))) (q (q (w 0x27600f83310cba 0x3bac073813702b1 0x92c10d82391576 0xebc0be829d053e) (w 0x9ec3a34137803e 0x28c409b836d8cc6 0x1ca4388809d149a 0x2cc4e7803d14ae)) (q (w 0x279c4c488f1003e 0xdd423d81f5149e 0xdb4049409d85d6 0x295c3948711013a) (w 0x7c05989cf007a 0x6344f3898911e2 0xdd423d81f5149e 0x328c677409d85d6))))) (q (q (q (q (w 0x29542ab80690c8a 0x7c25880990dd6 0xbc4129866308f6 0x27420c893b0256) (w 0x293c4f3803d14ae 0x1ac05989cf03ea 0x14bc1758375093a 0x26244788089111a)) (q (w 0x90a09bc1cb031a 0x2eec677836d92d2 0x22409b86f70ffa 0xdd40fa801f12de) (w 0x24ec09582f105d6 0xf452b809d0832 0x23c40c680b3139e 0x96a09bc9e71312))) (q (q (w 0x39c72a89171856 0x72c00f81370422 0x24ec09582f10cc6 0xf452b809d0832) (w 0x293c0c680b3139e 0x279c4c488f103ea 0xa140358210826f 0x2934111802b073e)) (q (w 0xbc43318253026e 0x27420c893b0256 0x273c0c681f5149e 0x7c01e8a570166) (w 0x29dc4f3898911e2 0x2acc1338b268057 0x2b641ca8a21013b 0x4c452686670cca)))) (q (q (q (w 0xe54098809c8167 0xa741a184bc813b 0x5e209bc3950722 0xdc09b824b1d1e) (w 0xe540ae809d149e 0x221c430813112de 0x73c51f80b30e8e 0x295c526870d0e52)) (q (w 0x2d24465409d807a 0x245c60181f7081a 0x57c073887502f3 0xac01e8a5702ba) (w 0x171c3d488d08397 0x28c40248d2508d6 0xcd448b86211caa 0x32bc43a88210dc6))) (q (q (w 0x294450080e714a6 0x222421288930f66 0x1ca43a38887153a 0xf452b802b0e1a) (w 0x5e452b41f58446 0x21d20bcc02b007a 0x20bc2bd817901ea 0x7d40ac81c91826)) (q (w 0x5145288497013a 0x224c3d9881d0262 0x73c51f80b30e8e 0xac526870d0e52) (w 0xd9a04ec03d14ae 0x2740c640b3865e 0x22341328390813b 0xcf408380ff14ee)))))) (q (q (q (q (q (w 0x154a0fac38f103e 0x28841c381b70326 0x1d1450a8af517d2 0x28c453b888d0ade) (w 0x5740af810701fe 0x2741c7833d0716 0x154c510409d807a 0x2bd451881930ade)) (q (w 0x33040ae827304da 0xe3c63f8015142a 0x1d1404e803d12de 0x232c42a83f2836f) (w 0x245c449881d1692 0x293c331837b0e8e 0x28c42b78a2100e2 0x24ec206872912de))) (q (q (w 0x1c44015803d14ae 0x2eea0dbc09d036e 0x171c2d085550192 0x60c1e682071d5e) (w 0x24ec206843912de 0x1c44015803d14ae 0x2bb411642118392 0x3f472a810304b7)) (q (w 0x15bc5108211122e 0x5740af80e71462 0x25bc0db839503ea 0x144464241b78e8a) (w 0x293c510879f19fe 0x2d7a0fac6630cd2 0x3214108c46f0cee 0x1d140db87fd1c86)))) (q (q (q (w 0x29dc098818d013a 0x300c1e68a0a813b 0x245a0dbc7110392 0x33c69f42eb86ce) (w 0x2e4c1dd81c9060a 0x2e941e6849b1306 0x39542e089170132 0x3414072859501ce)) (q (w 0xac4b78aed02ee 0x1c3c04e89cf14ae 0x14b456885550cb6 0x1ff437d86f70dea) (w 0x3740d28e4306e6 0x15bc510803d0422 0x3a32178ca771462 0x293c33182f10472))) (q (q (w 0xdcc2aa87fd090a 0x196c0d28e4301ba 0x15bc5108a770422 0x3cac1cd42f19462) (w 0x1b2452a829f0e96 0x8e43168ba70d22 0x147c52782b70cc6 0x11cc29684ad1596)) (q (w 0x2744e78407054e 0x196c387802b14ae 0x28c42b78a2114ee 0x341219ac2f1007a) (w 0x29542c7874b1e56 0x18b45d385570d22 0xac01e8a571d16 0x3aec48b43738a5a))))) (q (q (q (q (w 0xf3438f869b06eb 0x23e45c88a55077a 0xdcc10d82370662 0x12b4576851f056e) (w 0x273c203896f0952 0x1c3c0158a57013a 0xcd4178803d0cb6 0x14b45658a4f0cc6)) (q (w 0x28c42b78a2114ee 0xef41e6837486e7 0xdd647c8b9114aa 0x73415b8855122d) (w 0xcc41f98375070f 0x86c11b86250c4e 0xf452b840712de 0xdd649d8a770056))) (q (q (w 0xe1e49d896f070d 0x161452a857f0855 0x1c1425e8557174a 0x5cc7b281710df6) (w 0xac01e8a571caa 0x25bc57684870a5a 0xd5c48b438b94ee 0xfcc24d83870716)) (q (w 0xac01e8a57080e 0x28841ba893b14ee 0xd5e518870f0ade 0x57c14f81050431) (w 0xdd41ab839b02ba 0x2b2c527866306e6 0x273c01584390a5a 0x84432d870f013a)))) (q (q (q (w 0x28c42b78a2114ee 0x53a10cc33505e2 0x8646428bbb03ea 0x288453b896f0422) (w 0x3bea0a7ca310ade 0x7d64b78c851776 0x295412983751749 0x1a406e86f71c7a)) (q (w 0x155425485590b8e 0x1ca40a78747080e 0xac387809d139e 0x2b2c527803d14ae) (w 0x19dc10881f50a5a 0x28c42b78a2114ee 0xd5c1cd829e80d3 0x11ec13d847306ea))) (q (q (w 0x14b45658a4f080e 0x1d1c33b821103ea 0xe1c47483050e52 0x29dc2b78a2100d2) (w 0xf452b809d139e 0xac518870f1276 0x14cc1cd4219829e 0x20347458ba7053e)) (q (w 0x101c23d827b1126 0x7d42968acb149e 0x1ca43a386770422 0x1a41c388e9060a) (w 0x273c53b856f1442 0x24ec01e8a57013a 0x53c0158a310e1e 0x3ac67e42198432)))))))) (q (q (q (q (q (w 0x86410d823715ce 0x24ec1c388e905be 0x20342a0814514a2 0x221c43088930f66) (w 0x101c034847b04f6 0x7d42968acb149e 0x288453b86770422 0x1ca40a787470ade)) (q (w 0xf452b8a310e1e 0x86604e89cf0056 0xb7e10d8cd3046d 0x1d2c0bb89251a09) (w 0x11cc52a869115da 0xb7c7458ba50c56 0x6943fe86eb0dee 0x1a423d827b0432))) (q (q (w 0x7d42968acb149e 0x5144b786770422 0x288453b8541080e 0x222454388930ade) (w 0x273c394814f0e8e 0xac518870f013a 0x309a034c03d14ae 0xdac19782530736)) (q (w 0x397c4068a4f0986 0x15bc3a38a211126 0x41c1208a310e1e 0x101c39485790e46) (w 0x43c015803d14ae 0x29dc095893b1dd6 0x295405f829e829f 0x8e43168ba70d92)))) (q (q (q (w 0x147c52782b70cc6 0x11cc25484ad090a 0xf452b84070e52 0x4ac775810f0056) (w 0x1a40a7865b14ee 0x1a60c6809d139e 0x1c41de839b06b1 0x10c49d82b719b2)) (q (w 0x3bac09585c71ed6 0x2b2c65288bb021e 0x144425481f50a5a 0x288467f84850a3e) (w 0x196c333866515b2 0x273c015803d14ae 0x1c60348a4d013a 0x101c5478ebd06d5))) (q (q (w 0x321205fc893101a 0x2b2c2aa852d09de 0x2bec25580bf021e 0x1214015803d14ae) (w 0x273c03885470ce2 0x1a45268729013a 0x2fe0c6803d14ae 0x5841ac81c91f29)) (q (w 0x53e08382350736 0x8660738e5505d5 0x282c15bc1191d7d 0x8640ac81c9036e) (w 0x177415a8427021e 0x101c5288a010662 0x1ecc406888f0e1a 0x151c44388611126))))) (q (q (q (w 0x2934394809d139e 0xf452b802b00d2 0x2542e38e3c836f 0x293c0db814f04a6) (w 0x101c0088025017e 0x273c03885470e1a 0x1a45268729013a 0x2fe01e8a570056)) (q (w 0xaac16985890edd 0x7b43908361048e 0xf541de88cb14aa 0x5e4505818319c6) (w 0x3fc1a081590392 0x224c40e870d1a0a 0x101c05f8eeb0626 0x1c42a38887153a))) (w 0x2934394809d139e 0xf452b802b00d2 0x29f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,324018750586683675547937799715462178970998249663741976),(2,100609676443681),(3,1491011),(4,51509735024642892240254338878251638803),(5,548888),(7,17614015387373118663031096323856187396),(10,127008962437172),(11,119860593524869),(13,571996610760657136103563141303),(14,119860593524871),(15,12953264180),(16,119860593524883),(17,84122438516868),(19,10920940888539839766533),(21,15033172032),(27,15638011944),(28,314458295933522079771380542223615937159221),(29,4686035990859498315801),(30,17114595424),(32,896314743211597958),(35,68626567915882336072864278090709655593),(38,1026930676673093660),(41,68176164061248),(42,7674638256168252833927),(43,8449572657244570042420),(46,14362001472),(48,126457260597391),(50,9076694405056833142919),(52,1031447470238924896),(55,282116493951242171458068508748995358889949901894172696),(56,8265109703063530971232),(57,257513593465923039463133675537),(58,109964048375872),(59,9798992004),(61,7221300427746963705813745826824212),(62,84121834545192),(64,110510113611816),(67,84121834528808),(69,110510113595432),(70,84122371432488),(72,110510650499112),(73,110511187370024),(74,933473892936837304670130462761),(75,7379346223155702169641),(76,1139536614974365892),(78,1008906932113703008),(79,520014601272855207361281402985826274959382),(83,71334740861516989435453573),(84,8117504253867792375965),(86,8560081975006121230376),(88,17047289982),(89,11364000529476068024340),(90,8560320669634796781608),(92,123703380049944),(93,62266801009150399167463567),(94,14647097636781151133702),(95,8265109703063531200608),(98,118211392823431),(100,61964864675116579030106152),(102,14020088509751603200051),(105,435612606965040863805064496957662720835590),(106,549710363109187388973622886534),(107,4564074536701151770123606389096500),(108,68010194853064910488985750),(109,314474552821352054828417941533),(110,1004420928095117408),(112,864776898751397949),(113,9076766458802043297844),(119,85772107948053),(124,114852638899398225093468189),(125,207990550695162275771933974549),(127,84122639949876),(128,86321663205428),(130,86321931657268),(131,84122639835188),(132,86321663090740),(133,14362476560),(134,702643465285042229),(136,64986515060298955814387752),(137,69823768085962437826478144),(138,287221736372633977464543240212),(139,8191322743262508384308),(144,87421443301508),(147,37783285762979652016971805),(153,7748456757111532191891),(155,574469164743476751457884110888),(156,11437553313092724973609),(157,8523395679379462021252),(160,767589927672524290240012599351),(161,15385147560757058314260),(163,487330874804218207627628101256438194700295),(165,8560158545545769582632),(166,4990042279903745890808618032341044),(167,554662123008020439946527932457),(169,8302034746649542385821),(171,1711473419906539573),(177,35727221640486012529168690148675739780),(180,1753254225954763819422961832527388271059811970501207703556),(183,9224385467181551575197),(184,7748474770410060284051),(186,539806844529100977525688049704),(189,11806488200064943775769),(190,12953460776),(191,9335178530961013309619),(196,3837341632337058996253),(198,15034024032),(200,1396149973036736534),(201,1144037465621373086),(203,711654513232584737),(204,8486502191232848289833),(205,5111711971772292256281481385705525),(211,569519521387268814209994252329),(213,8301863579623105798196),(215,2393557084698662332589892580884502),(216,8449572640197643255860),(217,707149264204210309),(218,67405731857672160349945996),(219,4543638601978417564068442058170372),(220,124833028428544995624214550),(221,14020088513048594522141),(222,314473948543080836582510903340),(223,1387177408666705956),(227,110510717607976),(229,435612609480354311893604725016591170183209),(231,1835095),(234,1071983719807115465),(238,38388006895667805359087654),(240,8302030241950000717958),(241,1013431975707648145),(242,37783285762983499972124692),(244,1148544913002586313),(249,29232541873129128689795895545803451937535761391645),(250,574471886118063669007902376032),(254,1396146124611698710),(256,8560118003803140194344),(260,59489565169092874325779411905010057288),(261,1711436583985127484),(262,1035927981531652233),(263,14020088513049668362285),(264,125907840344200),(265,9335097462319832735945),(266,74356059173765447081541684),(267,1049461871969353824),(268,6247536801309224674467570570928178),(271,113945538607230190308630566),(274,107598235323386772274356229),(277,574470072618604241376110510144),(278,64987068543702454141771816),(279,95118829191208),(280,628943061641223229214865694773),(281,125905692565544),(282,90718635196456),(283,125905154768936),(284,125905155432488),(285,95118829854772),(286,125905692565556),(287,8560158546095391178792),(288,125905155432500),(289,774709854475821097),(290,292185283740975168139364114449),(291,1026915284114505769),(292,1026915284114505781),(296,93696104699460626541699079),(298,1416267478904535608512830372912762623734562845),(299,1052364497245899770231578312751),(301,35727079606667196860746549488455286824),(302,3210026233041367851037),(303,100617059360808),(304,96218475716648),(305,127005338427432),(306,100616522227752),(307,127005875298344),(308,127004801294376),(310,74356280534688833165500468),(311,127008962355252),(312,819750800901324841),(313,1035923583015108649),(314,8264852983588434993207),(315,1035927981531652230),(316,864792845494951977),(317,113945095885355379990126633),(318,4685909879624235917343),(320,9408695262688423624755),(324,1067465825119158408),(325,860288144343277592),(326,8781695141206379520040),(327,13208422760010325221414),(328,1099004218328064201),(329,1026930676404658200),(330,6789194543930004275240),(331,8560118009300832780328),(332,63473212974265539158703144723340951583),(333,7416460413523519143975),(334,8560118009300832550952),(335,8560118009300698333224),(336,38388006918185803495940137),(337,1108003719121936531),(338,307041168638452088749129302044),(339,1031444174925267077),(340,7933000780483373375529),(342,8782575547291691768124030245576745),(343,1013428126947205273),(345,108203214755541699262930991),(346,1396149973036736519),(347,144290691023950803611259265665017258754052),(348,102266259734690),(351,269902968788186869195566759985),(353,11363685274753373151252),(354,7933005263191407755399),(355,4021840609816753848364),(357,604170356326697856801511579709),(358,32946918338680239438708780),(363,609140250887782074881311670324),(364,7563894739682481840262),(368,114861087508177387602190381),(370,421967749342159459622661977496996930535428),(371,140202431144086),(372,70125113953016125653721128),(374,3456776133339973017135667135255494038388785156),(375,4612235504314862706717),(377,4686036008454570442844),(378,515045321926098099812703469702),(379,123709420437590),(380,1035932929870848134),(383,824242854582845526),(384,8560329705974398378119),(385,131402243891334),(388,4686036004056255078429),(390,7895895596213285339188),(392,980468157966578024442530897951),(393,14094442994028134785086),(394,4686036008454570442812),(395,11879702568),(396,106115355779234),(397,102266460979345),(398,15034138720),(399,2150183025642303247206571399487492),(400,11879686184),(401,8302034745000006516893),(403,15435874401),(404,11879456808),(405,9002857885867223064628),(406,1035941177416278183),(413,14646976032994075500562),(414,12282388532),(415,12550823988),(416,12013690932),(419,74357940935334443680751763),(420,14093884494344469569567),(421,1387141674136010772),(424,936859236700463144),(425,8560329705424642711688),(426,309520072064697645889489379357),(428,846777896022474804),(429,69823399088004176815374468),(430,10603995166),(431,9002839868169239298100),(432,9002857882567748780084),(433,828757449729155124),(435,11363487112521276694548),(436,1753281),(437,1396149973036613654),(438,5152306513026551402355797151621161),(440,123155503554584),(444,31435797993682744155455493),(445,4685941404821157568541),(446,115465624213968196416708655),(447,855785096552431766),(454,101717106917416),(455,101717107744820),(458,101717107744808),(459,1950088878778253332),(460,69219305176157872622583941),(461,101715093651496),(462,252559717098202302111119622148),(464,12214607926),(465,292173496603562474858977927190),(466,15385147566805177770004),(467,292173496529775498564542390301),(468,21104030021517404679707631406633361432),(469,130870721258093759498174490),(471,106115288473640),(472,1072164286016540534145626316841),(474,38388006850631809420754975),(475,7932969247588931018900),(476,1245257),(477,314471831225602389870454898708),(480,138548733771828),(484,11363716802699946532884),(488,11806208965891655467037),(491,6247244621162348395399592877989894),(494,38388006945207401125765145),(495,4685968447310448222249),(496,68010157882999076662984851),(497,103916399468596),(498,139100906020916),(499,1139514621251829917),(500,106115557072948),(501,1026943873765417056),(502,9002839860471919697972),(503,945882908765635709908103430191),(504,1139514621251829812),(506,1071983719337238694),(507,9298023809294114586677),(508,6287839156976330528628998995689493),(511,11806479192865621934111),(516,7261894955399589720474234959290400),(519,11363464594522804396052),(520,557139516531424126707732455557),(522,522459663867091640850098307217),(523,1638552),(526,115463853326531619520241686),(530,3416421),(532,1148522920622260386),(533,515036253764817218455659315232),(534,7932924208295196221575),(535,77076954005708997448114324),(538,15638241320),(541,93091568025197764837515309),(542,128108608659496),(543,2072790),(547,128108474212392),(548,15638257704),(552,128108608430120),(553,869278850789572744),(554,93394205601230858849075253),(555,8449437548706731819060),(556,123315119551120690450546719),(557,933445177628094913627862581301),(558,860288146155643045),(559,4259615217133407037070513791978543282880233516),(560,824250550828695592),(561,950348591616016516),(562,8560194582591139160104),(564,11806488200064943783967),(566,11953868503918762827780),(570,1031444175261311109),(571,11806479192864413949969),(572,125358017388676),(574,12027664488512367419398),(577,4095636603756207259692),(582,34897343597547565584627032955580259486736526458924),(584,963883583378350214),(585,1035941177416278150),(586,1711437685778645052),(588,11363649242107861958661),(591,533622236840718681041137433640780383715374),(592,74357535124984168784773257),(595,628938526951513701686440427536),(599,6789122481387425824820),(600,604184865318429929678664278057),(601,106113073414168),(603,7563885725885284810792),(604,8560158546095525396520),(605,11806208975238779445265),(606,102266460979240),(607,123160135065756),(608,206715166171191),(610,1013432517476909086),(613,14020088513050675093573),(614,1031427681042202664),(616,6789226065828122787972),(617,968375087236694163),(618,63473212966837597392507728418763554860),(623,66800826099900788803485832),(625,8707800064226497757277),(627,57430765657760713921413252),(628,37783285762968656699187229),(630,689131016531509288),(632,14093884489946423025695),(637,968374535534575763),(638,999917328870596761),(639,8781663611061588770958),(640,55617339931263982550155304),(644,1072091741169988442425332670500),(646,64986552030352146531819652),(652,968380035038945433),(658,163285396521064),(659,25388807397082652425232390),(661,10201579544),(671,933445177628094913627862523957),(674,14362787894),(675,206716105719909),(676,1387141674270367764),(678,8560320694376492990597),(682,122060220711062),(686,7932955736791659372584),(692,11843345687452890603540),(694,13423050780),(696,6789122479188201316392),(705,5172569111056065789645742257766496),(707,74357940935342691024519315),(710,623996137740767002339090776239),(712,108313439338637),(716,2576175538225075449395465035399212),(721,67102725648525156399825031),(726,2150173130585465956269840052797468),(729,1139532215585316948),(738,62871669679760696973426833),(741,9371959419221404950654),(750,11437553318590417379350),(764,1148536115768320153),(768,14093884498194169970782),(771,999917328669024391),(774,107602773289986198843457572),(777,15436906723),(782,16912679036),(790,1062977070777794724),(793,421971238626495623837783361260723659489286),(803,108206203191135883687157798),(804,7181353014),(807,71939794170730649237241908),(834,1108012517295775942),(836,11806353092076256960529),(848,2150170653798176453410861072367660),(851,55617007907890002828402740),(852,138554371768461),(856,2576175536713955090868480648921148),(860,9076843046387410395302),(863,11363757329598631878676),(865,1144045712428351662),(866,163),(870,38387748672791914205339686),(875,314468205850141137079292583977),(913,16443547700),(914,138554908639285),(925,7932955736241568268447),(935,7261870196599025378302320429162534),(938,67402300447992233511542822),(944,869298643609600052),(945,1144052860663316666),(955,14093884494344268259387),(956,1720444884026638398),(958,7748766872050519959116362566647870),(964,126035128835757662777286697),(975,127008962699471),(976,1553778156534546436),(977,1787965337157812228),(982,212949263467218831024366600196),(983,7748326147773932134452),(984,15385147558008749203476),(985,3547445),(986,74357940935341591244529842),(988,886400735498763035597200941135),(989,1744450650623841049373604325670916),(991,93095183987873621645631538),(992,262470492037476332793191841836),(993,3350807),(994,3547417),(996,3547421),(998,3547423),(1000,11806353092076122742801),(1001,10779511295097465441416218476302006581748218134549),(1005,93696104915636158239940630),(1006,1711437685778645084),(1008,68009604521225754697244822),(1009,3547433),(1010,1769972931565568044),(1012,1783483730447679532),(1013,1032478867289171909012273487901),(1014,1819512527466643500),(1015,1842030525603495980),(1016,549710364806472495737670254724),(1017,11806208974137992667153),(1018,14499618272979467206722),(1020,51180267766099007765533847600513851412),(1021,123155503644757),(1022,1108005919286091926),(1025,2576175539735826751410799137669158),(1027,3137847),(1030,3547447),(1033,127243944051482240049889330),(1038,3547457),(1042,3318085),(1044,3252551),(1050,8302030241949530955840),(1051,14020097521897922011165),(1052,3416405),(1059,419247151880939454853230208444748456411142),(1062,1026900988382969956),(1065,9076622340864584368191),(1066,532374972757682964120619630737),(1069,13171538285660035973180),(1072,3383655),(1073,15301640289),(1082,93091014645392451370721300),(1084,69823768085953089964859545),(1086,124826092412252981700476978),(1088,64985740238497216365363254),(1094,1008886589873487968),(1098,9076811514592210657427),(1104,7674552683927042113669),(1106,3137845),(1107,940931148534693700615275003949),(1114,468407350286786580),(1115,35667591791666760671166496),(1116,5866753748655930482821),(1120,887310291930628229),(1121,126034354072493372836585513),(1126,1035953268285317136),(1133,14094708658021262041135),(1139,572025879132659762),(1140,38387674885799675508817951),(1148,37781330218939061262123040),(1152,35667148894162008299274269),(1155,7416419867934277705863),(1159,1040455222470844551),(1166,574474001627545014367587459225),(1167,1040455223410761924),(1170,14020088513050138124341),(1171,15033630816),(1173,16913186940),(1176,8080498149338322731155),(1184,609136020865038153478327918729),(1188,38387674885799676314124319),(1190,35062685984358542472372253),(1193,1134992872366907445),(1194,8560316181430479790216),(1197,125357748199465),(1199,419247152002633912475140212974033521770502),(1200,126459138875433),(1202,1108003719121903763),(1210,9371914347487110922366),(1214,8560329707622524969126),(1215,1139511321576022068),(1216,62871559003799853940744332),(1218,85771907293237),(1219,35667591791657413547163656),(1237,314474553190408538990240464925),(1238,1031448023215964293),(1241,15436791927),(1242,1753113),(1243,17046683735),(1244,17047404670),(1245,14362574876),(1247,855785096552194183),(1250,933445176853336177676560818217),(1258,7933005276386017091719),(1275,4686035992508094652447),(1281,7932928701997742448692),(1282,11806479192865823432736),(1283,77075810226508334890238102),(1284,119860593524820),(1285,35667591791666760805482528),(1286,689132665597231156),(1287,35062685984355792753778705),(1288,17047142519),(1289,14362787959),(1290,7932928714642998607924),(1293,1638487),(1300,9408663727593414115380),(1315,1013398437112299536),(1321,11363487112520941248532),(1329,14093884494344268242975),(1335,34714098371530974360876913147404806476809793323014),(1338,1638497),(1339,1835222),(1340,15034138709),(1342,14093884498194169839678),(1343,14093884498192558907423),(1344,4706076166052303528145285402607748),(1345,3383607),(1346,14093884498192760234015),(1347,3416445),(1348,7564052382712138514580),(1350,544759509646406076895413289100),(1353,8302025743298779676831),(1357,1148536116573626521),(1358,3383679),(1361,689133764974641182),(1362,1013428127551529110),(1363,130300450209876),(1364,8301863582922177691784),(1365,7932969247588931018888),(1366,108203214782563847118823494),(1367,572025879535616062),(1369,8523364151435908800665),(1370,869283249036984350),(1371,455608181404255965171851526174),(1372,4095636594410358423596),(1373,2287643992259098345492),(1377,1581182),(1379,559606929959856526646206447656),(1381,1040449725517078678),(1382,9076811512392851906713),(1383,1002839634482497711011386245124),(1384,999917328266420359),(1385,14093884496543291547703),(1387,3137857),(1388,1035953273654026336),(1389,8523395679379461947524),(1390,12544200348022960848916),(1391,869283249036443676),(1395,1387138925356941332),(1396,89464347848994209547993124),(1398,7933005284632488460420),(1399,3088693),(1403,689132662241525788),(1404,1245281),(1405,1044947826982305928),(1407,3416373),(1408,1108009218089869462),(1413,1724914395571945504),(1414,114859316629765052390809620),(1417,725165861937872960),(1419,139646433140800),(1420,3449209),(1421,57730561840674674288590880),(1422,38388006927208945669283871),(1423,1144014365272825887),(1424,707149264137011284),(1425,17046683745),(1426,14093884494344469831742),(1428,57429880105953286979477646),(1429,9408695262138332397718),(1430,2576175535806559587752570792615984),(1431,1040455223410417811),(1432,138546787024920),(1433,75566055071188231870718099),(1437,689133764974657566),(1438,1148541614467260563),(1439,1040455223679312073),(1441,1040445326731427912),(1442,38385793119740276106379296),(1444,11806208975237504294929),(1446,309521886338902304169849552916),(1447,32702415023542671729326757736682564768141433520132),(1448,7416311777694326096017),(1449,7416460413524660895889),(1450,8302034753246343700625),(1451,11437553318590417354790),(1452,314474553190408538990710325280),(1453,6789122481387425824901),(1456,309521886338902304169849667620),(1458,522476387559612454),(1460,49186385326458575875424773454640259110),(1462,38387896201690914952200230),(1463,1040457423105220809),(1465,11363716799950899028004),(1466,7121267459154894831764),(1467,1139531116677685405),(1469,11437512784544503603238),(1470,11437553318590417379366),(1471,5152281742740121750094793346826382),(1474,9335178530961617551548),(1475,314470321470415540720478142508),(1476,8560302670631463493777),(1477,38388006895662307465281567),(1479,15100510292),(1480,287221736446443471758726299680),(1481,314471831225602389870454767636),(1482,833265998501306502),(1483,309521886338974364513270726688),(1485,9002857885867558862900),(1488,17047486590),(1489,851275997957562420),(1490,1139538264443338916),(1494,11437373174605322436639),(1496,1108003719926767639),(1497,62870636653085369849487502),(1498,1835033),(1499,1878069769794920477),(1501,8043748802220925706402),(1502,8191075032088595030158),(1503,93696104744499372399837215),(1504,9076811512390771531929),(1505,113260906021007),(1507,1135033563357347945),(1508,7084252354570109820981),(1509,19647332212727234408218646),(1510,15033630744),(1511,8302025743298712887456),(1513,11806479192864883712025),(1515,14093884498192089227295),(1516,113260906135695),(1517,1040449724912705683),(1518,14905446628855839596585),(1519,1144019871287582878),(1520,4575283464424686755886),(1522,9371954918371362455710),(1523,118210789040275),(1526,1044958822098567304),(1527,1071983720276877513),(1528,1144039663100477545),(1530,828754151395762311),(1531,73751264200040209642987572),(1532,1026930676807311390),(1533,7416419867934143488133),(1534,1581081),(1535,1035953270835454006),(1536,828750302635278469),(1537,725163659088871452),(1539,126457259827241),(1540,2064501),(1542,9076843046387410083975),(1543,1022420481855488052),(1544,1022418281489924148),(1550,8560302670629382979717),(1551,314474553190408538990575878175),(1552,9371810785588952809630),(1554,1135012671898640540),(1557,16979329088),(1559,1035953269224841246),(1560,572025879132880958),(1563,15100510272),(1564,1135033565236396137),(1566,968361341596360756),(1568,14020097521899197399100),(1569,1040455222471213192),(1571,1035937877672665142),(1573,14093884498194169970750),(1574,1026930678417924150),(1575,9297978754048064987190),(1576,9298194926832661831741),(1577,9298059818841827450941),(1578,134698496589876),(1579,1720444884831944766),(1580,125357748199508),(1582,1013431426018943109),(1584,262474118076930293647676858374),(1585,1135032463845720169),(1589,13423018069),(1590,4706091021332848757699277539786884),(1591,138003139313814),(1592,13208332683068297371689),(1593,1013428127551135879),(1596,2576153250165031459983562138394644),(1598,1099005318041018569),(1599,1031424930250530868),(1601,886400735277397602011667947561),(1604,10201260056),(1605,14093884496544365289527),(1609,14362542104),(1611,8560302679977648242821),(1612,14020088509750529499195),(1615,14093884496544902029359),(1616,4686022490505305563183),(1618,1040453574143393993),(1619,122060220588179),(1620,11806488200064071442464),(1621,933445176853336168330711982121),(1622,11363757335096324431892),(1623,11363649242107862130708),(1624,108203214755541699262603271),(1625,17047535735),(1626,38388006841624609830600733),(1628,107598678076773038438522948),(1631,1720444882952659003),(1633,1148544913740849353),(1634,8191322730618124664967),(1636,11806488233050628382752),(1637,108312969494662),(1639,7416419867933874888756),(1643,68010268698597895616839708),(1644,314465182133594509408584589334),(1651,8376937259345317314067443151683621),(1652,981902380337037398),(1653,1035937875927834652),(1654,968389382095954055),(1655,125907840344228),(1656,127007486189734),(1657,626471413061253001856599474333),(1658,7896071240446439505981),(1659,292173496529775496914805170198),(1660,11843381719552337100862),(1663,1040449725382860936),(1664,314474553190408538990576066592),(1665,1004420922860011550),(1666,968358592548855860),(1669,292173496603584993957834391574),(1672,1040453574143320214),(1673,8560316181430479683716),(1676,1044945627757289607),(1677,1044949476249747589),(1678,8560316185279173566662),(1679,89464348038150891925479460),(1682,999917328266616967),(1685,66498484090639526938181777),(1689,11437445232199360462895),(1691,7674638256168252850309),(1692,140202431144134),(1693,68010157747890537482051728),(1694,38388006954214600514904086),(1696,4686036001306804994089),(1698,1753288),(1700,419247152002633912475140212972383449022470),(1701,1135012671898640437),(1705,17047404663),(1709,13909417057452846129197),(1711,6789122481387425898629),(1712,15034024008),(1713,7785431311701242953865),(1717,14362001433),(1718,828750302635262087),(1719,4503205020737253030085446568378502),(1723,671093523109830709),(1724,9076870068535266394247),(1726,17614339910880350967769306588158156806),(1729,8449622213886123122823),(1730,981897982155882520),(1731,8302025738900263403679),(1732,981889732597473426),(1733,114859316620756203868667949),(1734,7708078258839841491549495354630173),(1736,16979574880),(1737,1031448023216103557),(1738,11806488200064943972400),(1740,1108012517094449353),(1741,9076653868809882615860),(1742,8560329705424642711685),(1744,5608481308422950846488),(1745,38387674885799675508809745),(1746,4503234731599910820776388678795406),(1748,314474553264073912597447180310),(1749,8302025743298712903840),(1750,497709930947399875603196969013),(1752,66497856775238581711192197),(1754,1108003719927685270),(1755,8117414155483744403489),(1756,7416307274094698725521),(1757,2474746160557239841457292339200020),(1760,15436791910),(1762,14093884498192558989367),(1763,11806353092076257116189),(1765,11806353092075787255839),(1766,139100435513398),(1769,8560257636834548449415),(1771,96718751479049958212427805),(1772,1032478869355378396349382189109),(1774,1013428127148531847),(1775,1099005318041018564),(1776,7933032307332046069895),(1777,8523409190181364228249),(1780,8301863581822666064020),(1781,7932955736241568268438),(1782,999917328065290393),(1783,74659729681887830950051892),(1784,8302025743298712567953),(1785,15301640279),(1786,11437445230550093045801),(1790,8301827550826086908040),(1794,11806208975238309601309),(1795,1040457422434017446),(1796,1148544913942175945),(1801,8560320698774203703348),(1802,14905446628856175190060),(1803,981897982156128310),(1804,73753035317191153793925269),(1806,68009493773190275196436625),(1807,1035947774888738918),(1809,10920936392637465042952),(1814,114852638899398224623665181),(1816,292188911957478221355990458385),(1817,7932928714642595979400),(1818,107598678076772488547999780),(1821,38387674885799675508809753),(1822,13909417040410885677094),(1824,8301863596116719902856),(1825,968387732828315801),(1831,70126220901798828529885329),(1833,107598678058758090038738980),(1834,8264848494286016135264),(1836,1013398437112578076),(1837,860288145685758111),(1840,11363649248705133297709),(1842,1013398437112283152),(1844,4259615217133325877717608864581077478777798686),(1845,40878304570894211339735576678628859967),(1846,117660696969302),(1853,15975452360722967076886),(1854,123158724870229),(1855,14362591262),(1857,1013431426018943123),(1858,1720444885033402462),(1859,7708078258235267946324730235494450),(1860,4828269243116819972885765104543256983550181382),(1864,609126650177158998776142250116),(1865,1035927981732978822),(1866,2535563671855448907461402672087084),(1867,8523220018653901873302),(1868,5756068766866458976280),(1870,307041168638452088749129244700),(1871,8191322758108935544991),(1872,9371648620261259255829),(1874,8302034753246343667857),(1877,9002853371271070253108),(1879,2576153250165031468994611160285204),(1883,50478740777295149074391069),(1885,9335151509363181977757),(1888,314474552784620701765276704800),(1889,11363577191111229612061),(1890,4949482416688578006461015777263749),(1891,1004404982089474194),(1892,64986847011609844342243352),(1902,1144040764491153513),(1904,1035953268822188056),(1905,15100182592),(1906,126459139653737),(1909,8265109703064537825376),(1911,105016045478050),(1913,11363716799951167463444),(1915,139103724937380),(1921,1720514703551979614),(1922,1004372544281444414),(1924,1035953271506542656),(1925,1026930679089012800),(1927,1035937878343753792),(1929,1144040762612105321),(1931,2576158208575719649096349497352233),(1933,8302034753246813429905),(1936,119860794826885),(1937,11806488200064943915055),(1939,702640713217089569),(1942,9408807866424211587205),(1945,8560329705973458854023),(1947,70125999540869394259697826),(1948,544755279439118145865691381904),(1950,119861130412236),(1951,995365345026703420),(1952,8781690632659889864870),(1954,572025879132864572),(1955,1445725307562344510),(1959,17046683673),(1960,17046896766),(1961,628947897159989211547749826710),(1966,80273342496865),(1967,14362869824),(1969,4685909879623765975069),(1973,574474001627504458328219648134),(1975,4686036001856560750623),(1976,2211045119104011747347490360803356),(1981,96718751479049957876768785),(1982,860284847150874779),(1983,4219246330294658315468693994274948),(1984,8301958157964865118341),(1985,13423386765),(1986,7379368705414207340568),(1987,824242854582845524),(1988,7932955736241568268423),(1989,7416311779893550694533),(1991,4564091872093458728512109260570781),(1993,16913072252),(1997,16912449633),(1998,16913268860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753414 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171c71e8253042d 0x288457685551a26 0x25bc0a78a310ade 0x273c0388547080e) (w 0x1a45268729013a 0x3bac01e8a570056 0x9e40e5414f817e 0x1ecc40e8439029e)) (q (w 0x27403885471126 0xac0348a4d0e52 0x2fc775803d14ae 0x2bb401b8d12829f) (w 0x5e6518856f1442 0x2fc034896f0032 0x3dc24c41cb829e 0x236c63081b71462))) (q (q (w 0x7245058445077e 0x39840e5821902b2 0x29441988b7d056a 0x203440e870d080e) (w 0x221c54e88930f66 0x2744e780710a8e 0xac0348a4d0e52 0x2fc775803d14ae)) (q (w 0x3fc0bc4071829e 0x53c038839b02ba 0x1a44b780bf1dd6 0x2a1c54e809e80d3) (w 0x224c4448887101a 0x43c73d88a280e3 0x1a453b409d924a 0x27e279832c80d3)))) (q (q (q (w 0x2fe12583050539 0x53e083823506b1 0x2b2034c069124d 0x2bb20bcc24b0436) (w 0x2c2c3ba41b78a5e 0x85e13381108397 0x1a4493807f1cf9 0x149471142199462)) (q (w 0x28c4035870f0cc6 0x24c04788cb061e 0x2f6c52787310056 0x8640348089111a) (w 0xb4e01e8a57031a 0x315c1c783cb0379 0x39ac26984410efa 0xa1c65f84c90496))) (q (q (w 0x1f8c4308a9d01ba 0x224c443893b103a 0x1c3c33187471b46 0xc3c518806b1402) (w 0xac049808f1196 0x295c5ed8a4f0e62 0x171c1a28745007a 0x2f9c23d852f09fa)) (q (w 0x22444682d3139e 0x1fec10c8069031a 0x802015ca771462 0xa7206ec29f1d26) (w 0x6361bf838508ba 0xd0c1bf825f0571 0x115a0deca070852 0x112414e4219846e))))) (q (q (q (q (w 0xbc57342d384ce 0xf1c77940318062 0xbae0d68a0a85bf 0x25f2178c4cf058d) (w 0x802196c267087a 0x994040818d831a 0xe047778296865f 0x102c3578c4a866b)) (q (w 0x180415986a086af 0x183c5c38775155a 0x187a159c74b0e62 0x216c38b8695044e) (w 0x89e38b83d90d2a 0x8521b9c6110131 0x8561f4876104be 0xaa1bac56b13c5))) (q (q (w 0x1ad4146437f8ad6 0x8bc14f428d806e 0xe0613080590572 0x1dc5f3809f194d) (w 0x27e03e80870222 0x44622482630d71 0x224c40682530e9d 0x1da1c3c88710c2)) (q (w 0x5e00b801d0042 0x388a010c5b50b5e 0x5041c3438b861e 0x224c406841904f6) (w 0x178435b81d48283 0x9ee03a89e283ab 0xe1e21a82370c59 0xe466c98d8300ed)))) (q (q (q (w 0x37d21c0c381052d 0x27644a2839f8832 0x1da1f4ca7114ca 0x106e03e83f3810e) (w 0x106a20fca750079 0xfec1404421868a 0x48c07f82d68503 0xe6c5fb8500884f)) (q (w 0x41c2304429867a 0x1cfc21382d71452 0x4fc50a44338736 0xa7a09fc38d04ca) (w 0x10a222bc329011a 0x86421984270292 0x5261ca873f0e46 0xc5c1c083f3053d))) (q (q (w 0x10d408286a71d56 0x8dc1cd872307da 0x10ce29781328853 0x385418f8acf05c9) (w 0x96406942e587fa 0x34e3958bbf080a 0x15a18fc3951c65 0x101449b445d8736)) (q (w 0x43c095819108c3 0x12262308a0a88d7 0x272220fc78d083d 0x7e45ad44998ade) (w 0x40c12d8f5c8937 0x96e1ca842f01fa 0x160c5dd82a31eb9 0x8cc316846f08e6)))))) (q (q (q (q (q (w 0xb9c00b42a38e7a 0xf2251ce430256 0x146c549403d8ad6 0xf63c6803c8987) (w 0xf341b382811b8d 0x96c217891301ce 0x207436283950262 0x79c24442818f66)) (q (w 0x22d40738dad0392 0x224c40689cb08d6 0x11ae4f187110e8e 0xf3c244c7871475) (w 0xaec17244c793c6 0x77c4808dc701d2 0x2dcc235802d1226 0xa044e584c7116a))) (q (q (w 0x203440e89f9146e 0x221c43088930f66 0x1cac4f187110e8e 0x1a7c151428195f2) (w 0x4c417381bd065e 0x6f601b873d072a 0xa8e16f82c70749 0x1b144e581bd15f1)) (q (w 0x5a0deca331462 0x342c08782e702ea 0x128c49b81d7080a 0x131c57c80930422) (w 0x197451981bd0662 0x1b1420f8a310502 0xf451a872b13c6 0x13420baca770f1a)))) (q (q (q (w 0x7ec049839517f6 0x5d63c68174837b 0x29da140c02f08d9 0x9b44aa42bb8f1a) (w 0x1cf40498149085e 0x5340db4149871a 0x390c09585f91536 0x16c47c7414d8e7a)) (q (w 0x2445aa81ff0956 0x12ba0dbc6c50a3a 0x98406e41ff83f6 0x24c1cd86a70402) (w 0xb9618b829e84c3 0x8d409781250045 0x96c082826102ba 0xdc57c80930736))) (q (q (w 0xf420f817512ce 0x24dc4a689ca8047 0x2be41cd814d0292 0x278c011891301c2) (w 0x1e1c51d8c09006e 0xf420f817512ce 0xca410389d484b7 0x5340a4829f01ba)) (q (w 0x2be401b80930736 0x197451982370046 0x259c51a8a3104b6 0x1e3401e841f02ea) (w 0x24c1cd81fe8047 0x80403380dc8293 0x8e01182ba80cf 0x536395872f13a5))))) (q (q (q (q (w 0xc0a011c78f0045 0x2f643288655091e 0xad415e8d7c82eb 0x10146e582dd0886) (w 0x63212dcbbf03ae 0x99c0988395042e 0x85e21e86110602 0x24c232847306b5)) (q (w 0x381c134848508a2 0x2474796835a84c3 0xfd414684490126 0x330c38184850d6a) (w 0xa3628a801684d3 0x386415c833f06bd 0x9bc11b87230222 0x44622486c50c22))) (q (q (w 0x112418b82630539 0x2be41348a7484c7 0xf40118a3114ee 0x11ec02342698f1a) (w 0x1cf42ab85550dfe 0x2cac17e8272808f 0x9ca032c0650f0a 0x7dc69542dd85f6)) (q (w 0x64415b82ac85fb 0x9445df8405049a 0xab63978331101a 0x9e44848d5f1179) (w 0x18443368212856f 0xbd616282f48427 0x329c692810708c5 0xc0e1c784fd085e)))) (q (q (q (w 0x1ed21d2cc0f1c31 0x4ac45c441f867e 0xce4294887c885f 0xcc428483d688d7) (w 0x1c443a388930f66 0x9c57343d78e5e 0x94c08c800f0442 0x1ecc3f18df50fb6)) (q (w 0x2034198872f04a2 0x88660084e6801f 0x238a16ec05f05b9 0x366a251c9c3003e) (w 0x1b6c74344af8262 0x2a1c58c87470dba 0x110440c881b15fe 0x23ca268c70f079e))) (q (q (w 0x2cf41c844d9803e 0x13ce29e834a89cf 0x5a26cc4d913d1 0x140669c891d0a22) (w 0x88c3c484f31185 0xf3c5b044f3879e 0x147628f8e4e8a13 0x10241df83cf17c1)) (q (w 0x218471a84450886 0x88c0eb881d084a 0x24dc4498889110e 0x10c426487471466) (w 0x2eec388829107f6 0x1bc4383870300ca 0x155c2aa83030dfe 0x28d439582690d8a))))))) (q (q (q (q (q (q (w 0x4c4173873d007a 0xc0e01e848880cb 0x88c46182810695 0x23c41282111466) (w 0x1f4445b88c717ba 0x22242648a37079e 0x1d1c44987b3103a 0x1e0c25742818e16)) (q (w 0x224c40e83ff0502 0x5c181870b0e8e 0x19468185f103ae 0x29d42ba813105ce) (w 0x9a43b889cb15f2 0xf451a872b1462 0x11841b540658e7a 0x2034023810f0256))) (q (q (w 0x30243a38893110e 0x28d4129872b0f0e 0x282a023c269007a 0x10e401e8711098e) (w 0x7dc05182f48503 0x231c0708af7011e 0x28ec7188a0b09d2 0x144414087871812)) (q (w 0x17ac20281d7002e 0x11c68185f50be2 0x1dc40328af914ea 0x1cac51882690872) (w 0x11e53b803d146a 0x330c24287030a01 0x29dc0f4867107ea 0x11c35a8af914ea)))) (q (q (q (w 0x11e3c6803d1462 0x28745198e090575 0x198c3348667146a 0x11e01e8269008e) (w 0x278a032c0a70485 0xf601e80470f1e 0x11e11b84350159 0x124a053c13500ed)) (q (w 0xa7a0f4c0610b46 0x28c25b42698472 0xaee1e78bc88503 0x5c2173c0370959) (w 0xbd6297812501fa 0x99c09b84d30835 0x10d412443038892 0x1a0c64586488493))) (q (q (w 0x5ac20d43f58d0e 0x4f446c44098386 0x8ce119829e8863 0x2fc4222c741042d) (w 0xf478989db11fa 0x2fe4222893e88c3 0x111649a8661125a 0xc0a218c1310861)) (q (w 0x1c040bf43038d8a 0xb8e1718ab882ff 0x101439b87d311f1 0x1c5c1e78331022a) (w 0xae41a18382822b 0x5a244c6c51cb6 0x2a403244938bda 0x1da032c46f19de))))) (q (q (q (q (w 0x2d42054c2c51f16 0x94c5be44b783ee 0x134e3c98a4e898f 0x3642aa851b03d1) (w 0x33e422140d98c16 0x142c28b801683d3 0x14062068a7c8887 0x312a285c40d03d1)) (q (w 0x1bd40b74517953a 0xa020b7c52d1602 0x80c2b84281811a 0x103e1ec840e8a4b) (w 0x106a294ce9911d9 0x584299c15b024a 0xf1c1ec87e88a77 0x154e3fe80168a7b))) (q (q (w 0x3a7c38382dd1bd5 0x2c0400b42dd80c2 0x1b1415c455b954a 0xf9e36283e68573) (w 0x1d822b8c6c51745 0x1b141f845798d8a 0x118e362846287e3 0x2eea18cc6c50631)) (q (w 0x1b1456d457d8d8a 0x16063628cf28aff 0x21e22c1c6c50fe1 0x1b1472d45858d8a) (w 0x162e3628f368b13 0x358a09dc6c50275 0x1b1444045938d8a 0x167e3628eee8b2b)))) (q (q (q (w 0x3a422d0c6c51ef9 0x1b1418d45a38d8a 0x169636288548637 0x9b22d7c6c51f1d) (w 0x1b1420a426d8d8a 0x16d63628c6c882b 0xb622ddc6c51501 0x1b1401c42d98d8a)) (q (w 0x16f63628aec8073 0x4da214c6c50851 0x1b1425e41378d8a 0xe063628380897b) (w 0xcd210ac6c50429 0x332c5f643358d8a 0xdc03b808b053e 0xb7616e81c48b7f))) (q (q (w 0x8ca2e0c331195d 0x369416e4233888e 0x1d140988b0103e2 0xb766f68061194e) (w 0xcc407480f305d9 0x20343d98cad01d3 0x200c0e688a304b2 0xf3420380db1882)) (q (w 0x3ce38b87370662 0x1c0c46082390c5d 0x36d465380770de2 0x4c43a285e10c0e) (w 0xe541814239872a 0x1a8c19086d085db 0x4dc12f84890d86 0x4ac01b8093072a)))))) (q (q (q (q (q (w 0xdb209bc7451c86 0x19dc1088cef0112 0x3d4c3818d988607 0x12143a081311566) (w 0x56c07e841a8643 0x11fc1a8436d82be 0x4643d145c98a0a 0x46c1b745e38236)) (q (w 0x3104451880d1d12 0xf3c20283310e6a 0x1a142828d1c8bcf 0x375a25ac671096a) (w 0x16942ac4505879a 0xa5c106829e8b4b 0x274c1508a64841b 0x28d41d48a648bd3))) (q (q (w 0x10f432845eb94ce 0x1daa2f7c61104ce 0x17c63a58c411ee2 0x20e03c808308c5) (w 0x99c1c284210319 0x10861ca87430892 0xd52204c40902b1 0x106a1aac7170b52)) (q (w 0x15406044638246 0x352c16480a11766 0xed2050c1a30336 0x2b5c62540c1839a) (w 0x2ca4110419b8882 0xe4c2118b750176 0x76c06d40bb8252 0x886283801681b7)))) (q (q (q (w 0x24aa164c3ef12bd 0x1d0c2f743b58f26 0x104c0d483aa8847 0x224c1e3833314c6) (w 0x1d2c3948887153a 0x1c44066834e8353 0xcce01e89da819b 0x5a1d5c03d14cd)) (q (w 0xf453844138bb6 0xf6434a84948a0f 0x17ce01e89468bdf 0x295a2fac03d13e5) (w 0x28c05045f7807a 0x17fe01e8a6c8bf3 0x3361ec82c30199 0x22d444982c1072d))) (q (q (w 0x1da160c7110e8e 0x1c441e442c38602 0x2b4c17583f8872f 0x224c40684070bba) (w 0x1c443a38887153a 0x10ec6ca42eb8e52 0x149a1e4c3cb0e22 0x32b45b982b505d6)) (q (w 0x1c4420385dd1b1a 0xbc21e5c3cf0e96 0x134c53242f18802 0x100601e8a5e87b3) (w 0x24dc242813d0aa9 0x26d450e84c51396 0x10ee2bb802b0ae6 0x18064f087971441))))) (q (q (q (q (w 0x15dc303c7930055 0x187e01e8f4e8c13 0x272a304c6090c39 0x292a310ca33065a) (w 0x144c1104623807a 0x1de436f87b88443 0x101c1fa8c8b091a 0x1764414884a891b)) (q (w 0x1d4432084e50412 0x1dd43bc8e3b0dbe 0x2184357837d0816 0x1c443a38887153a) (w 0x1e4c18e42098e56 0x1b94036814686fb 0xf340ec83671a92 0x224c3d987c501da))) (q (q (w 0x198c3a3888710c2 0x28f2036c72b0e22 0xa3c3b94147807a 0x28b2127c6af049e) (w 0xf4491428f807a 0x224c3d980cc8817 0x4ea066c889150e 0x15cc77144e5992e)) (q (w 0x17662bb802b0a27 0x27a2312c79913c1 0x1a4c65c42b38566 0x175c2f846278996) (w 0x1a040f48a870ba2 0x5ec1ee840d1032 0x3c41e7871103a2 0x18a63a5872901da)))) (q (q (q (w 0x7ac09e83230ab5 0x131449b89cb0e8a 0x18b601d8913145e 0x3c44fc862901da) (w 0x18242bb85d90ace 0x51c1dc80f1143a 0x3c62bb802b01e2 0x15cc54389f90be1)) (q (w 0x206434085d10bae 0x1c440bd83dd18f2 0x18b450e45f1879e 0x117a317c5730be2) (w 0x2a1c1a58b0d0c32 0x133c2e88a9d15fe 0xdec60f88171032 0x5ec1ee840d18f2))) (q (q (w 0x1d2c39483cf0e22 0x11c4173417b83b2 0x71c03b855b0a1e 0x1d146538ad1027a) (w 0x272c51784c5126e 0xf3c38881d91726 0x27e42bb862f02f6 0x3c41dc85670ae6)) (q (w 0xee450e86090bb2 0x3c62bb802b0ae6 0x3c6078803d1ea1 0x28d4331820900d9) (w 0x19242fe89f90876 0x2e4c2b989f902f6 0xf3c38880ed03b2 0x18b431485f080db)))))))) (q (q (q (q (q (q (q (w 0x17f4036857313f2 0x2792036c5731dc6 0x1b407840ed8f32 0x27aa036c3b90c12) (w 0x3c633186670226 0x1b65da806d082d 0x1ca438883cf0591 0x1c4406682a28227)) (q (w 0x33644987b31112 0x1b630f856700d9 0x4f43a28cef0ab5 0x186c471821b11e6) (w 0x49c1778355169a 0x1c4446b80ef0a52 0xf447e874b0e52 0x23ac3cc88e511da))) (q (q (w 0x29a077c06d0772 0x16c42be85551a36 0x3bc0f581530986 0x23ac28d85e51bba) (w 0x307a053c3b900da 0x14a43cc88e5032e 0x3be03688d90e22 0x2f9c0e98ec111c5)) (q (w 0xd4c04881c7115e 0x2c47a86b1090a 0x29c46c840d11ee 0x23f41dc88eb006e) (w 0x2e1a0bdc06d007a 0x2abc2d3859b0352 0x89c7a289490e8e 0x1c440bd860f0cba)))) (q (q (q (w 0x23b43a587290016 0xdc05388d9081a 0xf447e83b911d6 0x2c34166417b80da) (w 0x14e42eb8aff150e 0x7a440c84cf0b36 0x1c442348b97183e 0x766206874b0e52)) (q (w 0x6dc10885e10825 0x7620dbc0370122 0x23cc0db88af03a6 0x2364476800b02f6) (w 0x23ac01b80a701de 0x1b401e88fd0772 0x5ee3cc88e481df 0x5ea077c06d01de))) (q (q (w 0x2f3403680ef079e 0x3be03688ef00da 0x1b4104c79311f5 0x89c0368bcc844f) (w 0x1d142ad40ef81de 0x12142724227827a 0xa8e2f28451167e 0x4d60b5813501a9)) (q (w 0xb2639483c90919 0x92c278880716f5 0x1ca45f78e070d56 0x322407742cd8832) (w 0x1ecc27940ef80da 0x199c3a388931112 0x175c15f42e78e22 0x30c426884cf0b36))))) (q (q (q (q (w 0x198c20683151e8a 0x2dbc05388f511b2 0xf3c17388f30cee 0x3bc47b800b0e22) (w 0x1ca41dc88eb11da 0x29e036803d11fa 0x822077c40d1691 0x1b43cc88e5014e)) (q (w 0x1b4649806d11e2 0x1994520406d95f2 0x1b417680a7943e 0xac60e82fe8413) (w 0x82404982e9031a 0xe5432d874304ce 0x119c1aa420980da 0x24c5f68ac71236))) (q (q (w 0x184c0de8799092e 0x8245278a351dca 0xafe1b2865b00da 0xd2e0968d930921) (w 0x13d4015842105fe 0x1d0c211832d042e 0x15bc512421780da 0x5c51a8231065b)) (q (w 0x4c411c87451602 0x293c1d58a430ee2 0x1b432d82bf042e 0x82610483d88473) (w 0x8e4104821707b1 0x204c44f84948413 0xd3c30b86190a6e 0x101c22a8239869a)))) (q (q (q (w 0x3b4198874b079e 0x29044e68a2f1496 0xf450887110056 0xee61a9802a857f) (w 0x1b4049865b057e 0xbdc01542bf8412 0x196c15f83b905ef 0x37f215fc06d0126)) (q (w 0x362c42343b98652 0x20343d98a87056a 0x171c53e88ad1152 0x21c06881250b06) (w 0x51400587110836 0x1d2c397833100da 0x179c673889887bb 0x14dc29c80eb0eda))) (q (q (w 0x11541e78cad069a 0xe47858bf9080e 0xbbc02681fb0f32 0x51400587110e96) (w 0x3134397833100da 0x318a01cc03d17e2 0x82462c80390f26 0xafc1f582bf014e)) (q (w 0x11541e782388073 0x101c19887110e96 0x1e644f58a3507b2 0xeac52c814d13a6) (w 0xe61048039149e 0x14e40ac85e71675 0x24541a787bf03f6 0x101c17780d108aa)))))) (q (q (q (q (q (w 0xcc43a583cf00ee 0x292c4878d9301da 0x28bc01589cd05ee 0x1c440498261007a) (w 0x185403681450016 0x82401c8d45029b 0xafe24c89ca8473 0x7c4597841b02b1)) (q (w 0xf721f5c06d0256 0x101c1e7806d00fa 0x74c07d8da887bb 0x28dc49b88c701b6) (w 0x24d206dc06d028a 0x15bc29c80eb0bce 0x5d41ee83b901b6 0xd3c5b980e707d6))) (q (q (w 0x1c441e7840708aa 0x1b43a081450016 0x1e64508827b0662 0xad474440db807a) (w 0x36c05840fb963e 0x185432d879f057e 0x534015803d0c22 0x2c610482390072)) (q (w 0xac11cc7931f25 0xe4104814d0162 0x5360f08b328163 0x246c1aa879314c9) (w 0x156c2ed86f5029a 0x27ac092801708ce 0x84451a8bed0956 0x1e646c183910b92)))) (q (q (q (w 0x82603680930a36 0x824512856f1469 0xe40588a4f1486 0x140c25540398cb6) (w 0x5cc0ce40b19686 0x126c03b420981fa 0xdb4092812f0836 0x1d1c29f86228773)) (q (w 0x24e21eec9cd1426 0x292c09486b1081a 0x514005878d0842 0xf3c5218a4500da) (w 0x514005871107ba 0xac17b80ed00da 0x24c1a943dd8072 0x14fc15f443b8892))) (q (q (w 0x10ec17681450016 0x3a41b342bf80da 0x1b40a2800b06f6 0x101c15a83310f66) (w 0x1c443a38893101a 0x10ec15f823888bf 0xbb450887110e8e 0x1102234c03d00da)) (q (w 0x2c7c5df82b5073a 0x2411483eb128e 0xf3c6568b7301ce 0x1b40a2800b0e22) (w 0xcc4730803d1422 0x8a66c885068013 0x17fc20083330012 0x207440687b308d2))))) (q (q (q (q (w 0xe438887471126 0xf403682ed1422 0x29fc5d881908013 0x1b4566892f0832) (w 0x10ec3cc827a873b 0x15bc300444180da 0xf74004844088d3 0xe0c5e0893e8013)) (q (w 0x1d1409883fb081a 0x110422d83d88883 0x1b40a2800b072a 0xf465987110e8e) (w 0x274c1e583d88883 0x20343d98a870882 0x1c443a388931112 0x298401c806d028a))) (q (q (w 0xf6601e8cb30756 0xf661ec879913d5 0x2601583dd0012 0xdb417f808716b5) (w 0xee21b6c06d072a 0x1e3452543b9875e 0x284c3a380ed0a7e 0x290c17b8217139a)) (q (w 0x1b40a2800b0e22 0x1d1a076c0090072 0xafe3948711057e 0x18544e1879f01b5) (w 0x18440368261087a 0x98411c82bf0f32 0x2401c806d042e 0xf6407640db81da)))) (q (q (q (w 0xfac07d8946857f 0xf3c65680e701d6 0x224c4f9880d0f66 0xcc43a38799147a) (w 0x36c50883330472 0xf415f821704c2 0x514005871101da 0x2430a803900da)) (q (w 0xe61dc806c8013 0x3162004c0090055 0x332c0858da317da 0xb4c10083050652) (w 0x4b40918087126e 0x99c2108f870252 0x1c442a28449072a 0x1b4015855f0a82))) (q (q (w 0x118c0a540db8012 0x3d7c22482670842 0x1b42a080db0a8a 0x2746d640db8012) (w 0x7c450d80e70c32 0x24dc3a3854916e6 0x27dc29f83cf08aa 0x51400587110e96)) (q (w 0xd942af872d00da 0x15041da84070872 0x3d7a04ec0090056 0x28cc04e80ed8f32) (w 0xac2af854101b6 0x242af81470012 0x10841a58f86813b 0x188421184f500da))))))) (q (q (q (q (q (q (w 0x24da06dc6150a8a 0x7ec0f889bb04ba 0x3ee2af854100da 0x2a8c65680e71b59) (w 0x1e4c49589f708aa 0x101c21c83651b26 0x36c07d803d147a 0xac2a0855f013a)) (q (w 0x2450d800900da 0x24015854101da 0x27600485411b82 0xd3a06dc72f04b6) (w 0x514388834d0a4e 0x2a0c074412380da 0x2d145c98817009e 0xf347b185050746))) (q (q (w 0x514005871103be 0x101c397833100da 0x3a60fc8038809f 0x274094c5fd14ed) (w 0xf4591412d8c6a 0x77e31a809d0297 0x3d8c1de81a11225 0x15ac49b89e304fa)) (q (w 0x32940958be50b1e 0x1724790852d1596 0x34744aa803d0bfa 0x24c689803f15f6) (w 0x1b4242846504c2 0x2740968a7508a2 0x8fa01fc1df0c6a 0x12142328d13008a)))) (q (q (q (w 0x29d4130809308a2 0x1b401f83af025a 0xdb201fc635013a 0x154a022c06d03f2) (w 0xaa096c12b1c86 0x6242d641a18f32 0x1a0426785d30b9e 0xc547a28c311416)) (q (w 0x1b40a2800b0e22 0x6820c4c407079e 0x8c4db41a18ac6 0x18e464541df807e) (w 0x1fdc5418a9d16ae 0x2a8c6d680e7195a 0x19745f68a3308e6 0x27dc0c480fb0cb6))) (q (q (w 0x15142af8f5f0662 0x1d2c2b1809d0056 0x286c049803f1366 0xdf204ec1df00da) (w 0x68404e892b0ac6 0x364c7c3815c813b 0x19747578df301ce 0xdec20681cd0baa)) (q (w 0x39044dd8e7f079a 0xc7450d8093037a 0x37042af8f5f0ac6 0x2741ca803f0e22) (w 0x2760d081df00da 0x200a07dc2eb1169 0x1d2c388850902f2 0x2db20bcc3cf0662))))) (q (q (q (q (w 0x182c6dd85c70c6e 0x5e42cb85390a6a 0x24c28d803701f6 0x28fc18281fb1a8a) (w 0xea41e78407165a 0x1b40a2800b0e22 0x24541988a431366 0x8c525874b05de)) (q (w 0x17404e8a2f007e 0x229c3f740fb813a 0x10344a484590352 0x1b40a2800b0e22) (w 0x224c40e83cf0e96 0x307a0c4c889150e 0x26ec49c85a9039a 0x351404981bd1c82))) (q (q (w 0x1c441e7856b147e 0xfc0118a4b145e 0x27407d89cd072a 0x8e04e805d00da) (w 0x8c02ec43f1255 0x10340c48c308047 0x1c441e7876d099e 0x2224543874b124a)) (q (w 0x28cc5538b84813b 0x2b42d9821b1ca6 0xef401b85c90062 0x28ec489830502d2) (w 0x75c13e83490232 0x15ac06d8dcb0b9a 0x10943e681450016 0x117c1fa80931112)))) (q (q (q (w 0x1ecc40e83c90a82 0x2df41258b25056a 0x20342ee810f0626 0x221c54e84071126) (w 0xf465987110e8e 0x8c0368a75007e 0x28242648b868063 0x24dc5bb83bf1c86)) (q (w 0x51400589130246 0x95c164856b00da 0x29d424b8861111e 0xf242a0845f0662) (w 0xad42ee87b3103a 0x101c5928893101a 0x1c443a38887153a 0xfc011803d1966))) (q (q (w 0xfc0188f9b064e 0xc601e8b230742 0x5142b583cb1395 0xc40ab8b2300da) (w 0x224c3d9880d0a82 0x1c443a38889150e 0x8c01f803d1966 0x3f42de403186ea)) (q (w 0x146c6d68f8b06a2 0x8c036892103f6 0x43c22f8793015b 0xac449880d0bba) (w 0xf465987110e8e 0x8c2a08031007e 0x36e018802b0472 0xc406d8dcd13b1)))))) (q (q (q (q (q (w 0x3ee61b89e681b7 0xc4114803101b6 0x17941fd80d881b7 0x24b46018e690256) (w 0x27426781270b2e 0x272c4e78f450416 0xf2c1e78357124a 0x203403681450016)) (q (w 0x222454388930f66 0x1c443a38887153a 0x2401f803d1966 0x3663a580230a82) (w 0x27a410d84350c55 0x2b9c37586f70d22 0x2f41ce87dd06f2 0x14f42918e950bc6))) (q (q (w 0x18f45378dd9078e 0xad462585d70232 0x106458e836f16f6 0x203403681450016) (w 0x221c54e88930f66 0xcc44448a8702ae 0x32cc38887471ab6 0x328401f8023007a)) (q (w 0x16bc03a40bd8e96 0xabc09585e502de 0x242c72c80bd125e 0x278c4e189e7176e) (w 0xc4004806d01b2 0x2a1c06d81570a82 0x32cc38887471112 0x2f601f8023007a)))) (q (q (q (w 0x134417085e30621 0x1014069836f140a 0x207403681450016 0xf3c4448a87084a) (w 0x3ac40683311a66 0x224c3d98cad01ee 0xf465987110e8e 0xfec20440d3807e)) (q (w 0x17cc1fc812b0bca 0x102c07381fb01a6 0x17d42fb8ec3195a 0x36c05e8a3d0666) (w 0x20343d980310012 0x1c4403687471126 0x8c01e8cb30a82 0x3aec5044031807e))) (q (q (w 0x2a9c38f82110b92 0x24c51d89131466 0x29d432e802300da 0xef42b58a35017b) (w 0x2822069c03f04fa 0x28cc5bb8e430422 0x15ac49b8a3b1226 0x1b432e8a750126)) (q (w 0x8c2a0804f01a6 0x3f42de8afa81b3 0x390c7c58dad1c3e 0x79c5bb8a750126) (w 0x299449f891b0256 0x1b402780d301b2 0x196c0118541007e 0x4941c840d38062))))) (q (q (q (q (w 0xfc52a8c39015a 0x2b603680230062 0x1a6036809300d1 0x34c05680d98f26) (w 0x28ac3c98a2081b7 0x2433080db01d7 0xc4011854101a6 0xb43d0857a81b7)) (q (w 0x96408c8b9301ea 0xe9c67b81cd1722 0x2c38880db079a 0xf4659806d028a) (w 0x19842038331007e 0x8c2a080d30012 0x2ddc0fa402d8062 0x2b6448b893b0422))) (q (q (w 0x24c05687930cb6 0x1b40118031007e 0x1504004866101d6 0x1642056c0310046) (w 0xc1417c80cf016a 0x5c1dd83e11a76 0x2fb407a812b03e2 0xe446c1851b0b92)) (q (w 0x30e451d89450462 0xf401f871114aa 0xf340c180230cb6 0x3ac06c806d0126) (w 0x24330802d015a 0xc4011854101a6 0x27641d08dcc805b 0xdd4615402d805a)))) (q (q (q (w 0x48a016c02d13e2 0x18e469e8c4b114a 0x101c19883cf04b2 0xea40ee804f0bd6) (w 0x150403681450e22 0xfc011803d1966 0x13e01687650062 0x28cc0e981b7118d)) (q (w 0x1b40a281151226 0x8c446640ad8046 0x74c2a885a50ab6 0x10ac305854b0a9e) (w 0xf401f851b06a2 0x1b40fd83cf0046 0x7242ed860a816b 0x146c10881d9002e))) (q (q (w 0x165c05a89190b92 0x2b4596830502f2 0x514005809300d2 0x197420383cf0cb6) (w 0x1b401185410012 0x37c42098f1a815b 0x148414081790b2e 0x7640e988c5011a)) (q (w 0x7ec50e8b2d060a 0x2c0568ceb1442 0xf3c32d803f028a 0x150400486610cba) (w 0x145a046c06d0046 0x38141d388170c72 0xfc01e8cb3011a 0x15040048407079e))))))))) (q (q (q (q (q (q (q (q (w 0x784261408d8046 0x244c56882af1c86 0x2b62a084c5126e 0x30bc2ed8211002d) (w 0xfc28d84c319ae 0x8c6d5806d0126 0x2cb418281790b2e 0x5140058c03015a)) (q (w 0x8c2a080090cb6 0x2b6034806d0126 0x7c4261859701e5 0x2b41778937146e) (w 0x1b40a2800b00d2 0x8c2a080090e96 0x169c2cd8e6880d3 0x106c0018179115a))) (q (q (w 0x514005816b143a 0x24203803d1966 0x1840e08a270a82 0x17940f8803f055e) (w 0x1b449a812b1442 0xbbc50e40038046 0x2dfc00180ad99d6 0x4ac0f885e500c2)) (q (w 0x1a45108935055e 0x19743308ca1011a 0xfc036804f0012 0x196c011803d0a82) (w 0xe016874b0062 0xd5437a814d1211 0x4941a884670aae 0x360c28d8bed0bb6)))) (q (q (q (w 0x15ac29689cf0722 0x8442e489cb1c2e 0xc6238bff0126 0x196c01f802300da) (w 0x182a001c02d0062 0x2c4c28d85db106a 0x8ac485856b13ce 0x17244f1821105de)) (q (w 0x270c7848f0f0126 0x1b4016874b0006 0xc432d8023007e 0xb63c985068007) (w 0x1bd40a6840b06aa 0x25d41a884670aae 0x360c28d8bed0bb6 0x15ac2fb8d930722))) (q (q (w 0x8442e480170a5a 0x3b747898093147a 0xc432d80030bea 0x8c01e803f00da) (w 0x106414d8b7a8007 0x1d1c449880d075e 0xfc01e8cb30e22 0x23fa018c06d0126)) (q (w 0x24c5558adf0072 0xe6011806d075e 0x24c555803106b9 0x29d4011806d075e) (w 0x61405e404f8006 0x72408783bd035e 0x15ac0b0815d16e6 0x2aec40280e715fe))))) (q (q (q (q (w 0xa7c125821b16f6 0x32cc388817d053a 0xcc41d7803f007a 0x106403680930cb6) (w 0x3a403640698b9a 0x1a4193408d8046 0x1e544a24069807e 0x8c0498aab00d2)) (q (w 0x13c53a806d075e 0xe453a404f8006 0x2a1c54e8837150a 0x12e201cc889110e) (w 0x1b41d78b8b0496 0x1c443a3865b0662 0xfc01e8cb30072 0xebc0498aab126e))) (q (q (w 0x29d4011856b00da 0xe60a58003009e 0xc455587991275 0x8c03683af0126) (w 0x245c3cb89208063 0x10e461b8a54809f 0xc421c805308d2 0xf6c046856c80a7)) (q (w 0x175c341811914de 0x2c74557836f056a 0x1b40a2800b0832 0xcc44448a870f66) (w 0x1c443a38893101a 0xfc01e8cb30e96 0xd45de810c80d3 0x4ac2f28aa900c2)))) (q (q (q (w 0x23fc48b82af076e 0x2ad41d78023007e 0x14ea030c08d00da 0x8c03086bf01ce) (w 0x1a40368ab5075e 0x224c3d9803100a6 0xf465987110e8e 0x3adc5184031807e)) (q (w 0x24c3cc829f053a 0x5f432d806d075e 0x1863008bc680a7 0x14c034caab04e9) (w 0x13c03080930f32 0x23421c83af007e 0x150400480310cc2 0x245a027c06d0046))) (q (q (w 0x14e046879900a6 0x1984046803f0159 0x8c2a080090062 0x14a027c04f0e96) (w 0x13c049879900d2 0x8c03683af0062 0xc43cc85f68063 0xe84018c0030072)) (q (w 0xe43cc89ce8073 0x244a001c0030062 0x3d8c1ba40318ad6 0x144409b40398062) (w 0xd74027c745025a 0xc036803f007a 0x8b201cc0390046 0x3f40818ec90b7a)))))) (q (q (q (q (q (w 0x24c0ae8365028a 0x2482029c131072a 0x14c01c89170f26 0x18603680230006) (w 0xe4030837b01f5 0x8c036800300a6 0x1a6388894880c3 0x59404d82310565)) (q (w 0x2a740c5818f02ce 0x22fc26487c910c2 0x80c2ad88a31132 0x242c4f385a90376) (w 0x1d2c15d806913c6 0xf40a2800b00c2 0x1d141b28649007e 0x574073831f0392))) (q (q (w 0x2409883950126 0x1b400180530072 0x2ca030c0230a82 0xfec44983830f66) (w 0x2adc1e68a0b0e8e 0x14c01c80611806 0xc7c0ae81c901ce 0xf465987110126)) (q (w 0x4c43a28395007e 0xe6011806d0006 0xa540c68bdf0491 0x395418282650aba) (w 0x7ec0ae88e90206 0xdb40e4809f1626 0xfc01e85410e22 0xc0988745072a)))) (q (q (q (w 0xe453a802300da 0x10d41344061834a 0x2361bd856c80d3 0x1d1401f89410835) (w 0x8c03680030262 0x184046827a8137 0x1fe450540618072 0xc7c0ae81c901ce)) (q (w 0xfc01e8cb30e22 0xc0988745072a 0xaa046c02300da 0x23204fc03914ea) (w 0x300c1e6874715de 0x27c04d831f156e 0xfc01e8cb30e22 0x1b40018131072a))) (q (q (w 0x18401c8a750046 0x1860fd836c8073 0x1b40298a750bee 0x27e00180230a82) (w 0x1b41a2841b0119 0x1d1c44987b30006 0xfc01e8cb30e22 0x149446a408d879a)) (q (w 0x282c6e381db0bee 0xf34046838307f6 0x224c40e809f0816 0x1c4401c85f50e8e) (w 0xe5401f803d1966 0x1b400181310e8a 0x18451040398046 0x14c53a80090cc2))))) (q (q (q (q (w 0xc011854100da 0x8cc7bf40538072 0x147c5ec806180d2 0x3c2410885c90652) (w 0x69401882071ec6 0x63418f8053007e 0x4c41ca8a750126 0x196c011874500da)) (q (w 0x182034c0030072 0x30bc194851f0192 0x17240278bd9040e 0xc7c029803d007e) (w 0x4c41ca8093031a 0x196c011874500da 0x29d403480030072 0x1814653404f8056))) (q (q (w 0x12b42378043109a 0xcbc28d831f02ba 0x196c1ca80930ab6 0xc3a2806d0262) (w 0x15042fe80090cba 0x76451540618046 0x51400581cd0f26 0x1112034c3cd00da)) (q (w 0x26c50e80691c82 0x19840308f0f19d6 0x13c2fe80090cba 0xe541b28541007e) (w 0xe4011806d0006 0x1845d0400980a6 0x51401c800908c2 0x1b40018365007a)))) (q (q (q (w 0x11341c140098046 0x172414f8f530082 0x2aac3a2817d006e 0xe54049815d063e) (w 0x24c0ae89850262 0x1b40988395007a 0x8c2a08003008a 0xe60158a750012)) (q (w 0x81418f80930135 0x24001802300da 0x1c9438440038072 0x131c48d40098c26) (w 0x8e00189091216 0x272c4f18f7b118d 0x7dc01fc56b0073 0x9e4036815f0083))) (q (q (w 0x14144f140458006 0x8c2b5804f9396 0x224c406881d008a 0x1c4401e8a110e8e) (w 0x17cc0f3840a80a7 0xcc4160800f06ce 0x299c53683330bea 0x1ecc2a0814500a6)) (q (w 0xf450887471126 0x574073815f0e22 0x14e036800304f2 0x23042528221007d) (w 0x9e40ae8045021a 0x14b42428bdb0006 0x141a022c06d1596 0x32b4200821b1dee))))))) (q (q (q (q (q (q (w 0xccc2fa85c115ce 0x5740738053008a 0x1ecc40e827900da 0xf450887471126) (w 0x2fea022c0030e22 0xc13c806d0082 0x244a020c893103a 0x2074020856b009e)) (q (w 0xab42f940419126 0x29b419985f5009f 0x4ac03b80250082 0x2c0228125025e) (w 0x1d1c449806d028a 0xc388803d1422 0x224c40e803e8083 0x1c4401e8a110e8e))) (q (q (w 0x1b4020808f0006 0x17d41c588d4807f 0x2f6c01f8a670666 0x23c044807f00ee) (w 0x1f8c036804100d6 0xf450887471126 0x29d401580030e22 0x13bc0b1403f8056)) (q (w 0x15ac5a488c68083 0x1161ae8003081a 0xc61ae837b0061 0x1b40988045096e) (w 0x1ca43a38893103a 0x102022c03f0e22 0x15547a9807f0326 0x3f408185bd0b2a)))) (q (q (q (w 0x114018803d00da 0xd9403681310e8a 0x10cc2ca4031807e 0xd940f38f8b058a) (w 0x91448940418262 0x3c9c2b58003118e 0x1ca40988db90082 0x16cc3b7404580da)) (q (w 0x10b42b58a3b07ce 0xa2408986f10e0e 0x12403f8ced18de 0x3f408182d90b7a) (w 0x192409881450016 0x4b4721854106ca 0x39c529806d0e8a 0xc0c51940538006))) (q (q (w 0x1ecc036891310ea 0x1c4439487471126 0x18601e856b0006 0x21d451d80991465) (w 0x224c3d98913106e 0x1ca43a38889150e 0x10c2b580030e22 0x39c0298060811b)) (q (w 0x1b4018812d008a 0x1ecc40e803f0e8a 0x1d1c4438a9d1126 0xc82018c7110e52) (w 0x432030c06d007a 0x1140738053011a 0x2f6c559870300c2 0x2074036803f0062))))) (q (q (q (q (w 0x221c54e88930f66 0xdd438887290e8e 0xc1c791403194ea 0xc4015403f8006) (w 0xc401e8ba08063 0x1d6c13584368063 0x5fc3b783850706 0x1c4401f895e808b)) (q (w 0x294c03681450016 0xc3c6d140538006 0x1b42ee82b7125a 0xcca030c0030e22) (w 0x940308a6d009e 0x494095880d00ee 0x56c6b68893021e 0x1c4450882790e8e))) (q (q (w 0xf400181450016 0x1b401881fb0306 0x37c417e8016804b 0x1602027c06d03f6) (w 0xaac15884e10de2 0x16c763801d0ab2 0x25c00c8c73198a 0x36c40d1819d009e)) (q (w 0xef41e78f930b72 0x7ec0ac8b010006 0x15bc49b406180da 0xc0c004408d926a) (w 0x26001806d0ec6 0xd1429781710f26 0x1fc7c58ec917b6 0xd9401e81450ab6)))) (q (q (q (w 0x4c40fd81591602 0xc4012874500da 0xfc04e82388133 0x192404c8061011a) (w 0x224c40e854106ca 0x4c438887290e8e 0xc4012874500da 0x36c42dc8f9280c3)) (q (w 0x1b40fd83bd079e 0x2f3c146860a8137 0x27e2f2806d055e 0x1f8446983fb0975) (w 0x27c2cb85b71882 0x2c040fd80030e22 0x1b415781310e8a 0x1dc20a809b0f26))) (q (q (w 0x2b34020805b194e 0x2a1c03082af0bca 0x1d1c4498889103a 0x5643a287110e52) (w 0xc40fd80250262 0x15bc147402580da 0xf451e80990083 0x283c4694025804a)) (q (w 0xc38889d9128a 0x9e40af80790f26 0xfd4089812f03f6 0x1240a2800b0a82) (w 0x2a7440e8a5300ee 0x1d1c44987b3110e 0x40c00187110e52 0x94073806d01fa)))))) (q (q (q (q (q (w 0xd0c6f540618062 0x2f6419285a10302 0x28c0638055033e 0x10345a488d30886) (w 0x16dc0fd8003128a 0x4bc3a28b01003a 0x5543c9806d18e6 0x14c1de80610a1a)) (q (w 0x2a7452983f50226 0x224c443881d0f66 0x2c38887290e8e 0x7ec2a08003028a) (w 0x1dc018804901ce 0x1b401280fd0206 0x283c03c88d480c3 0x1c4413c833302be))) (q (q (w 0xc40fd803d0006 0x3f40818077025e 0x1842f9806d004a 0x1fcc2b488b68133) (w 0xc388830f03a6 0x13441a188528137 0x1545ec83050636 0x23542e580a3018e)) (q (w 0x39c28383cf0136 0x1842f9803d147a 0x740fd850d02aa 0x4bc04c87451602) (w 0x40c03b803118e6 0x3644036802501fa 0x15601885fd00c2 0x5bc00e85b7013d)))) (q (q (q (w 0x1dc639812f00aa 0x7ec01280fd0206 0x248200ec06d0062 0x254c01f837b013a) (w 0x1ca43a38893103a 0x2edc49b40258e22 0x7401288ff128a 0x221c54e83f51112)) (q (w 0x150438887290e8e 0x28f2012c0310f26 0x102c1e6809b1d42 0x23c67f403f807a) (w 0x49c2b78cb3145a 0xfc46a85cb147a 0x276c09887451602 0x102c1e68711129a))) (q (q (w 0xb4036803d0be6 0x9600e8031004a 0x117c4ec81271395 0x150413c85850046) (w 0x1b40188025003a 0x1ca43a38893101a 0x8c2016c0030e22 0x21d47c98a5d090a)) (q (w 0x31044908a3b01ea 0x2c0404f85970b86 0xf44a9802d0e8a 0x7c409582af003a) (w 0x1ecc0368031004a 0x1d1c4448a871126 0xb600187110e52 0x34400086e5169d))))) (q (q (q (q (w 0xe5c529836713a6 0xf3422f807700a6 0x3004011805b01ce 0x9e42c28aa902b6) (w 0x4ac00e81450016 0x94157847b03e2 0x203440e803100da 0xfd443088930f66)) (q (w 0x1ca43a38887153a 0x62a080030e22 0x36246f18e971add 0x20c2c980d505ba) (w 0x7c40018159198a 0x4ac3a28b01194e 0x1b42f284fd0e0e 0x1cec27b8bc28047))) (q (q (w 0x329c06a8d89038a 0x137c05b8020807f 0xd401f84110886 0x1c1c0118985021a) (w 0x1d1465384fd1602 0xabc00e802d0002 0x179403681f10256 0x56a000c031004a)) (q (w 0x1b413c83331aee 0x1cac253402d8006 0x8428381e50ade 0x172c26f8597016e) (w 0xd402180c30822 0x39c4c2810d007e 0x8c5808a3d0e0e 0xb43a28ca709fa)))) (q (q (q (w 0x1794000840b079a 0x94157812b03e2 0x1b4018803d003a 0x171c3bb86328003) (w 0x39c2bf88b515ce 0x4644f5815b1802 0x9441b78df5021e 0x9e44e183310832)) (q (w 0x27b403681450016 0x2a7444987b3101a 0x27cc3948747110e 0xc388803d0002) (w 0x6041d98388803b 0x20d42ac819d0e0e 0x64639805b00b2 0x2c4c0ac87451602))) (q (q (w 0x1d2010c1310bfa 0x8e03680010112 0x5c42ad8bdb0011 0x1dc04b83450a5e) (w 0x1d14580803d0006 0x26036813102b2 0x329c02785e11069 0x8401180770012)) (q (w 0x278c0ac8b01077a 0x24bc00e87450262 0xc403685fd1626 0xfdc7c440238002) (w 0x2a342ac82d50e0e 0x6402d80590042 0x4c40ac87451602 0x17f4589892f003a)))))))) (q (q (q (q (w 0x1db42cb806d0062 0x2a1c4f8874b0046 0x27cc39487471112 0x66388803d0002) (w 0x4e00980331519 0x13c6f881950141 0x1dc00484fb0886 0x1db42cb80190026)) (q (w 0x2a1c4f8874b0046 0x27cc39487471112 0x5645808711007a 0x24bc00e87450262) (w 0x403685fd1626 0x4e01887930062 0x119c111807b15b9 0x33b425289e90a46))) (q (q (w 0x1ecc28d84871b06 0x222421288391126 0x44f987290e8e 0xc40018711007a) (w 0x278c073807500da 0x24bc00e850d02aa 0xc400085fd1626 0x4c08180fd00ee)) (q (w 0x40188c3700da 0x5bc2d7827a8027 0x4c157812b0bca 0x1b401885fd1626) (w 0xf143f540138002 0xf5c08c86330ea6 0xcc420c825106de 0x222403681450016)))) (q (q (q (w 0x1ca43a38893101a 0x278a00cc0030e22 0x1ca43a38889176e 0x242c388803d13e6) (w 0x30aa009c0010026 0x4c4f880310bfa 0x16415440018002 0xc036805b00fe)) (q (w 0x761938a4e8027 0x12ac2778f530e82 0x196c01e84870aaa 0x1b409780030cc6) (w 0x1e7c7a940218026 0x301c4ad8741091e 0x4bc01e80030042 0x7ec0f3802180da))) (q (w 0x4c0af815d130a 0x299a011c06d025e 0x9600186630bd2 0x11cc016c8631499) (w 0x7424280318952 0xc33186670cb6 0x43348d610002 0x338006))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118210385739829),(1,434216),(2,100609676443681),(3,1491011),(4,343042014754858621132320343030295316955189),(5,548888),(7,589386673887635209275681810220122175168536),(9,968349245491716149),(10,127008962437172),(11,14631420108),(12,38387305950912704095182877),(13,571996610760657136103563141303),(14,15436873830),(15,12953264180),(16,8265109705812242931765),(17,968375084014968885),(18,76776087740470079108161589),(19,10920940888539839766533),(21,1835104),(22,15302656100),(24,70125962584325899892596836),(25,8265109724504007942197),(27,15638011944),(28,792339660297248309137942151209),(29,4686035990859498315801),(30,255),(32,13422805077),(34,23204159871774093241579207084272596192336356229255),(35,8449401510561984184360),(38,1026930676673093660),(43,8449572657244570042420),(46,1753212),(50,4787215709498381771905157950775337),(51,574473698805677192465142054952),(52,37388594177838485519752106015866478621),(54,1245237),(55,282116493951242171458068508748995358889949901894172696),(56,7646782895129943990399186967650326),(57,257513593465923039463133675537),(58,109964048375872),(59,9798992004),(61,7221300427746963705813745826824212),(62,84121834545192),(64,110510113611816),(67,84121834528808),(69,110510113595432),(70,13423067166),(72,110510650499112),(73,110511187370024),(74,933473892936837304670130462761),(83,1026938376207278166),(84,532374971318814406173913153682),(88,574474001996466381190242943048),(92,123703380049944),(93,62266800977612557794877584),(95,8560117987302747471911),(96,38388006850631809420746781),(98,118211392823431),(102,933444572242730808486924763156),(107,4564074536701151770123606389096500),(110,574473698252265853157117050920),(112,864776898751397949),(113,9076766458802043297844),(118,15101247552),(119,11806488200063668707345),(120,68010010358603671449108521),(124,114852638899398225093468189),(127,84122639949876),(128,86321663205428),(130,86321931657268),(131,84122639835188),(132,86321663090740),(133,14362476560),(136,74357461333496026236354600),(139,8191322743262508384308),(144,87421443301508),(148,1753185),(150,9076766470348660269209),(153,7748456757111532191891),(154,549710363109187390622689001606),(156,11437553313092724973609),(157,1040453574142976132),(159,968374534258720808),(160,62644372528648775822812339073657937951),(161,15385147560757058314260),(163,1032276),(164,8301940143016330559528),(165,1032289),(166,5071159541033579993124540886704262),(167,6936804518167793008680),(169,8302034746649542385821),(184,7748474770410060284051),(186,609136625549358437523426361487),(189,123705259196440),(190,12953460776),(198,609136623815170812868958421032),(200,1396149973036736534),(201,1144037465621373086),(203,711654513232584737),(204,8486502191232848289833),(205,314474553264276580078841200688),(211,569519521387268814209994252329),(213,8301863579623105798196),(216,8449572640197643255860),(217,707149264204210309),(218,67405731857672160349945996),(219,69219305176155120890683432),(220,124833028428544995624214550),(223,1387177408666705956),(227,110510717607976),(229,314473646569911869106960072736),(231,1835095),(234,1040455223410811081),(236,21104029981899695907156781032494333983),(241,1013431975707648145),(244,314473646569839811512922243104),(249,29232541873129128689795895545803451937535761391645),(254,1396146124611698710),(255,8301863581822665949236),(256,8560118003803140194344),(260,66499000599473590805667987),(262,574473698252265859756737200168),(263,14020088513049668362285),(264,125907840344200),(265,1139537714687353033),(266,9076667382909312073768),(268,8449437548705657290792),(271,113945538607230190308630566),(274,107598235323386772274356229),(275,8302003219252859297951),(279,95118829191208),(282,90718635196456),(283,125905154768936),(285,95118829854772),(286,125905692565556),(288,125905155432500),(289,774709854475821097),(291,1026915284114505769),(295,7748766872050815107021541919285289),(298,1416267478904535608512830372912762623734562845),(303,100617059360808),(305,1040432680737505320),(306,100616522227752),(307,127005875298344),(310,9076694401206528942132),(311,127008962355252),(312,819750800901324841),(313,1035923583015108649),(315,1035927981531652230),(316,864792845494951977),(317,13423345728),(325,860288144343277592),(327,13422805064),(328,1099004218328064201),(329,1026930676404658200),(331,8560118009300832780328),(332,63473212974265539158703144723340951583),(335,8560118009300698333224),(336,38388006918185803495940137),(337,8523409190180961378344),(338,307041168638452088749129302044),(339,1031444174925267077),(343,1013428126947205273),(346,1396149973036736519),(348,12483674284),(353,70126220951342271513641092),(354,7933005263191407755399),(355,4021840609816753848364),(357,604170356326697856801511579709),(358,4685803659968707539512150907592735),(363,609140250887782074881311670324),(364,923324245542609030),(367,11363757363134139375636),(369,4095636594410358448172),(370,8560118008750942519336),(371,37783285749468853134860329),(372,70125113953016125653721128),(374,1040449723704746024),(376,314469716896838773715000213548),(377,4686036008454570442844),(378,968376734759198867),(379,117656066457686),(382,66498484090637877402304657),(383,824242854582845526),(384,8560329705974398378119),(385,628943061641133155020072984617),(388,4686036004056255078429),(390,7895895596213285339188),(394,4686036008454570442812),(395,11879702568),(396,12953534641),(397,12483698833),(400,628943363688165653938558976153),(401,8302034745000006516893),(404,11879456808),(405,9002857885867223064628),(406,126457259802709),(409,12214845494),(410,4990047223805073543605530114949160),(413,14646976032994075500562),(414,12282388532),(415,12550823988),(416,12013690932),(419,74357940935334443680751763),(420,14093884494344469569567),(424,936859236700463144),(425,8560329705424642711688),(426,4612068861783472250909),(428,846777896022474804),(429,69823399088004176815374468),(430,10603995166),(431,9002839868169239298100),(432,9002857882567748780084),(433,828757449729155124),(436,1753281),(437,1396149973036613654),(440,123155503554584),(441,1139537714687320260),(442,12885696576),(447,1835093),(448,574460400068223070638363279400),(451,1062975419294580776),(454,101717106917416),(455,101717107744820),(456,8449622213886123122834),(460,69219305176157872622583941),(461,101715093651496),(463,93696436957029485011869727),(464,12214607926),(466,4949482416687618717235582602485812),(469,15436071014),(472,1072164286016540534145626316841),(474,15101247612),(475,7932969247588931018900),(480,138548733771828),(488,11806208965891655467037),(495,4685968447310448222249),(496,68010157882999076662984851),(497,103916399468596),(498,139100906020916),(500,6288175926842787762340842975961129),(502,9002839860471919697972),(503,945882908765635709908103430191),(504,139100905914420),(505,689131016531525672),(506,1720444883825246273),(511,11806479192865621934111),(512,15301853284),(517,10470015004),(519,11363757328498583478292),(523,1638552),(526,115463853326531619520241686),(527,74357940935341591244529716),(530,3416421),(531,609140250887782074881512988724),(532,1031410636598706216),(533,515036253764817218455659315232),(535,7932816108158431928453),(536,968374535332282392),(538,15638241320),(541,8523409190180961329192),(543,2072790),(547,128108474212392),(553,869278850789572744),(555,8560118002702890442792),(558,8449572640197643239464),(565,1022575349041176426090508771347),(566,11953868503918762827780),(570,1031444175261311109),(571,11806479192864413949969),(572,125358017388676),(574,12027664488512367419398),(577,4095636603756207259692),(580,74355727132373220223869078),(585,1004420928229703839),(588,109963377287222),(591,533622236840718681041137433640780383715374),(592,74357535124984168784773257),(593,819690320177823768),(599,9076766462650870865972),(600,604184865318429929678664278057),(601,106113073414168),(602,1108012515819331782),(603,7416298266895443984529),(606,12483698728),(607,123160135065756),(608,206715166171191),(609,8302025743298309914783),(610,1013432517476909086),(613,14020088513050675093573),(614,1031427681042202664),(617,139103656788064),(618,63473212966837597392507728418763554860),(620,1026875694917255192),(625,8707800064226497757277),(627,9408870925616027345049),(628,37783285762968656699187229),(630,689131016531509288),(639,8781663611061588770958),(640,115457101809206639326666783),(643,16912466044),(645,314473646569839811512787795999),(649,15100018713),(652,968380035038945433),(654,8560329699926144655505),(660,702645113142878232),(661,10201579544),(665,64986551926765506207490088),(674,14362787894),(675,206716105719909),(678,8560320694376492990597),(682,122060220711062),(685,9076811512392449597590),(694,13423050780),(696,103915527053364),(700,106115557081140),(702,981902929958609095),(703,1040453574142902404),(707,74357940935342691024519315),(708,105015642783903),(709,8560302678328783478967),(710,623996137740767002339090776239),(713,950370032562618505),(716,2576175538225075449395465035399212),(719,12819341489),(721,74356280539203979342659716),(730,574474001627545014367587590276),(733,574472188238806583025547534468),(734,968384434159108228),(735,68009493773199620575379496),(736,11363649243207575085076),(738,62871669679760696973426833),(759,14020097521898190446637),(761,10604232734),(762,12885934144),(763,15033417824),(764,2810193378061855516080963661631723765637455925),(771,2072672),(774,107602773289986198843457572),(782,16912679036),(783,1032217),(785,14362329174),(786,123708480487488),(787,7708197100479039342841568797958221),(790,37388614460255644994742652736863698969),(793,421971238626495623837783361260723659489286),(803,108206203191135883687157798),(804,7181353014),(807,71939794170730649237241908),(836,11806353092076256960529),(852,138554371768461),(856,2576175536713955090868480648921148),(860,9076843046387410395302),(870,38387748672791914205339686),(875,314468205850141137079292583977),(913,16443547700),(925,7932955736241568268447),(938,67402300447992233511542822),(975,127008962699471),(977,1787965337157812228),(982,212949263467218831024366600196),(983,7748326147773932134452),(984,15385147558008749203476),(985,3547445),(989,1744450650623841049373604325670916),(992,262470492037476332793191841836),(993,3350807),(1006,1711437685778645084),(1009,3547433),(1010,1769972931565568044),(1012,1783483730447679532),(1014,1819512527466643500),(1018,14499618272979467206722),(1022,1108005919286091926),(1027,3137847),(1030,3547447),(1038,3547457),(1042,3318085),(1051,14020097521897922011165),(1052,3416405),(1072,3383655),(1073,15301640289),(1098,9076811514592210657427),(1104,7674552683927042113669),(1107,940931148534693700615275003949),(1114,468407350286786580),(1115,35667591791666760671166496),(1121,126034354072493372836585513),(1139,572025879132659762),(1140,38387674885799675508817951),(1155,7416419867934277705863),(1159,1040455222470844551),(1167,1040455223410761924),(1170,14020088513050138124341),(1173,16913186940),(1176,8080498149338322731155),(1190,35062685984358542472372253),(1194,8560316181430479790216),(1197,125357748199465),(1199,419247152002633912475140212974033521770502),(1200,126459138875433),(1202,1108003719121903763),(1210,9371914347487110922366),(1215,1139511321576022068),(1216,62871559003799853940744332),(1218,85771907293237),(1219,35667591791657413547163656),(1237,314474553190408538990240464925),(1238,1031448023215964293),(1242,1753113),(1244,17047404670),(1245,14362574876),(1247,855785096552194183),(1250,933445176853336177676560818217),(1281,7932928701997742448692),(1285,35667591791666760805482528),(1286,689132665597231156),(1287,35062685984355792753778705),(1288,17047142519),(1290,7932928714642998607924),(1315,1013398437112299536),(1338,1638497),(1339,1835222),(1340,15034138709),(1345,3383607),(1346,14093884498192760234015),(1347,3416445),(1348,7564052382712138514580),(1353,8302025743298779676831),(1358,3383679),(1361,689133764974641182),(1362,1013428127551529110),(1363,130300450209876),(1365,7932969247588931018888),(1367,572025879535616062),(1372,4095636594410358423596),(1377,1581182),(1381,1040449725517078678),(1382,9076811512392851906713),(1384,999917328266420359),(1390,12544200348022960848916),(1395,1387138925356941332),(1396,89464347848994209547993124),(1404,1245281),(1405,1044947826982305928),(1408,1108009218089869462),(1419,139646433140800),(1421,57730561840674674288590880),(1424,707149264137011284),(1432,138546787024920),(1437,689133764974657566),(1439,1040455223679312073),(1444,11806208975237504294929),(1448,7416311777694326096017),(1449,7416460413524660895889),(1451,11437553318590417354790),(1452,314474553190408538990710325280),(1458,522476387559612454),(1460,49186385326458575875424773454640259110),(1463,1040457423105220809),(1465,11363716799950899028004),(1476,8560302670631463493777),(1479,15100510292),(1482,833265998501306502),(1483,309521886338974364513270726688),(1485,9002857885867558862900),(1488,17047486590),(1490,1139538264443338916),(1494,11437373174605322436639),(1498,1835033),(1499,1878069769794920477),(1509,19647332212727234408218646),(1513,11806479192864883712025),(1515,14093884498192089227295),(1517,1040449724912705683),(1519,1144019871287582878),(1522,9371954918371362455710),(1523,118210789040275),(1527,1071983720276877513),(1530,828754151395762311),(1532,1026930676807311390),(1534,1581081),(1536,828750302635278469),(1539,126457259827241),(1540,2064501),(1542,9076843046387410083975),(1543,1022420481855488052),(1544,1022418281489924148),(1551,314474553190408538990575878175),(1552,9371810785588952809630),(1554,1135012671898640540),(1560,572025879132880958),(1563,15100510272),(1566,968361341596360756),(1569,1040455222471213192),(1573,14093884498194169970750),(1574,1026930678417924150),(1575,9297978754048064987190),(1576,9298194926832661831741),(1577,9298059818841827450941),(1578,134698496589876),(1579,1720444884831944766),(1580,125357748199508),(1582,1013431426018943109),(1589,13423018069),(1592,13208332683068297371689),(1598,1099005318041018569),(1599,1031424930250530868),(1601,886400735277397602011667947561),(1604,10201260056),(1612,14020088509750529499195),(1615,14093884496544902029359),(1618,1040453574143393993),(1619,122060220588179),(1620,11806488200064071442464),(1621,933445176853336168330711982121),(1623,11363649242107862130708),(1624,108203214755541699262603271),(1625,17047535735),(1626,38388006841624609830600733),(1634,8191322730618124664967),(1636,11806488233050628382752),(1637,108312969494662),(1639,7416419867933874888756),(1643,68010268698597895616839708),(1644,314465182133594509408584589334),(1652,981902380337037398),(1655,125907840344228),(1656,127007486189734),(1658,7896071240446439505981),(1664,314474553190408538990576066592),(1666,968358592548855860),(1672,1040453574143320214),(1673,8560316181430479683716),(1676,1044945627757289607),(1677,1044949476249747589),(1678,8560316185279173566662),(1679,89464348038150891925479460),(1682,999917328266616967),(1691,7674638256168252850309),(1693,68010157747890537482051728),(1696,4686036001306804994089),(1698,1753288),(1705,17047404663),(1712,15034024008),(1717,14362001433),(1724,9076870068535266394247),(1729,8449622213886123122823),(1730,981897982155882520),(1731,8302025738900263403679),(1737,1031448023216103557),(1738,11806488200064943972400),(1740,1108012517094449353),(1742,8560329705424642711685),(1744,5608481308422950846488),(1755,8117414155483744403489),(1756,7416307274094698725521),(1760,15436791910),(1762,14093884498192558989367),(1769,8560257636834548449415),(1774,1013428127148531847),(1775,1099005318041018564),(1776,7933032307332046069895),(1780,8301863581822666064020),(1782,999917328065290393),(1783,74659729681887830950051892),(1785,15301640279),(1786,11437445230550093045801),(1790,8301827550826086908040),(1801,8560320698774203703348),(1804,73753035317191153793925269),(1806,68009493773190275196436625),(1814,114852638899398224623665181),(1821,38387674885799675508809753),(1825,968387732828315801),(1842,1013398437112283152),(1846,117660696969302),(1857,1013431426018943123),(1858,1720444885033402462),(1866,2535563671855448907461402672087084),(1870,307041168638452088749129244700),(1874,8302034753246343667857),(1877,9002853371271070253108),(1890,4949482416688578006461015777263749),(1904,1035953268822188056),(1905,15100182592),(1906,126459139653737),(1915,139103724937380),(1921,1720514703551979614),(1922,1004372544281444414),(1931,2576158208575719649096349497352233),(1945,8560329705973458854023),(1948,544755279439118145865691381904),(1950,119861130412236),(1951,995365345026703420),(1952,8781690632659889864870),(1954,572025879132864572),(1955,1445725307562344510),(1959,17046683673),(1960,17046896766),(1961,628947897159989211547749826710),(1967,14362869824),(1973,574474001627504458328219648134),(1975,4686036001856560750623),(1984,8301958157964865118341),(1985,13423386765),(1986,7379368705414207340568),(1987,824242854582845524),(1989,7416311779893550694533),(1998,16913268860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753414 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22403b8bdb0039 0xd6001866300da 0xfe00186691ac2 0x27243c982a11455) (w 0x2f6c03b404f851e 0xd6c6b040538112 0x19a401f801d0066 0xc13c80230cc6)) (q (w 0xd6a019c06d0002 0x134c012403f9b3a 0xfa012c0030cc6 0x94027803f80a6) (w 0xf403680330bfa 0x8c33186690cb6 0x8e000800304f2 0xc00ec6630039))) (q (q (w 0x12ac2778f52804b 0xd401284851a22 0x8632d803d0042 0x4e32d80131ba5) (w 0xfc012c30312c1 0x196c01e855b0026 0x1b409887450006 0xc012806c8067)) (q (w 0x14c2428afa804b 0x840968013004a 0x1d1432d803d0066 0x22009c06d0262) (w 0x3e042db82d90bf2 0x1454034891103f6 0x2c043c98017143a 0x199c49a8a751442)))) (q (q (q (w 0xa3c03681310e8a 0x1844180879f0cd2 0x4c603865b12b6 0x2601180010006) (w 0x15fc37884751bbd 0x29d451085e5159a 0x1e7c00487fd002e 0x19a40098c0712b6)) (q (w 0x4c43a280030002 0x270a004c06d0046 0x1b44978321059a 0x199c4f4803d13e6) (w 0x3c44f3866313d6 0xc000866913c2 0x1bc414840138012 0x4c095812d1596))) (q (q (w 0x27a44f586110e82 0x199c331800913c2 0xc03680010cd2 0x1a44168862a8003) (w 0xef4179819f1e72 0xb7c207895f0b32 0x51400587111d0a 0x224c3d9800300da)) (q (w 0xfa2004c887153a 0xb1407380090f2a 0x224c406800103f2 0x19dc68c8f030092) (w 0x221c4308a9d049e 0x284400187110e8e 0x4bc2aa85c7007a 0x114a004c06d090e))))) (q (q (q (q (w 0x3a72009c06d130a 0x22d409c8ae7150a 0x2449f89d30692 0x7e416280e70296) (w 0x421c80130306 0x64c44987b3101a 0x221c54e85c71e06 0x284400187110e8e)) (q (w 0x3d4c37b86eb17ca 0x12ac27785fb0b1e 0x155401e807f0cee 0x260368487025e) (w 0x293c4e7839f1275 0x24009c0030bee 0x1c443a38893101a 0x1292004c03d1422))) (q (q (w 0x4468984790d96 0x4bc2aa819300fe 0x2401e806d090e 0x37d420c835c8013) (w 0x28443a38893101a 0xe840018711007a 0x8745748b728043 0x17cc199800f04a6)) (q (w 0x1b40a2802114da 0x224c3d987e30a82 0x1c4401e8a110e8e 0x1ac4c3400f8006) (w 0x3f41528159057a 0x3e2c319807716e6 0xad4087811903f2 0x106409c841d1236)))) (q (q (q (w 0x17341a48a850032 0x24fc53389d314c2 0x2c0098009001e 0x1b40008439028a) (w 0x2a7444987b3101a 0xf45088747110e 0x11e2004c0030e22 0x64c27c8de117de)) (q (w 0x44097857f1ea6 0x1832007c4850e82 0x92c49e86550446 0x43c0c881fd0832) (w 0x12a47a9846708e6 0xc3888671096a 0x22242128893101a 0x2f6c03b84850e82))) (q (q (w 0x1b401e800f00a6 0x273a008c7110e8e 0x284400880138742 0xf45d0803d0012) (w 0x2004c0010f32 0x20dc48940118f32 0x2edc48b40198ad6 0x2a1c7ce80191462)) (q (w 0x428c87951112 0x32cc3a3800900da 0x141a00cc711007a 0x102c07a81430f2a) (w 0x222400c8a57147a 0xf43888cb30e8e 0x4403680010a32 0x2400883210012)))))) (q (q (q (q (q (w 0x74004c03d00da 0x14c01840198006 0x2f6c242800f00ee 0x196c036803d0032) (w 0x2600180090cce 0x2200cc90f007d 0x2972004c0010f32 0x224c0018a650762)) (q (w 0x221c4308889084a 0x70c0bb8076803b 0x1bdc2f68ec515a2 0xfec09680170dd6) (w 0x746fa83030cee 0x4ac01e800314ca 0x24721800103de 0x76449880d00da))) (q (q (w 0x218a010c7950001 0x221c43088930762 0x1c443a38889084a 0x112c55540238006) (w 0x12c40bb849d0386 0x3b14568855500ee 0x5c37586f70bda 0xc1818677025a)) (q (w 0x40f7812b007a 0x9603680091c86 0xc2b58caf1465 0xc619888930f66) (w 0x113c35484dd0369 0x128435585110da2 0x17b437d8e85002e 0x4d407283190b8e)))) (q (q (q (w 0x1dc297816b02e2 0xedc0128e431f16 0x7bc0ac82c51b72 0x1b4004812b0002) (w 0xcc011891a8067 0x7441b803101ce 0x2a744448a870042 0x943888747110e)) (q (w 0x7601e8a110742 0x273c52783b11499 0x10944498025003a 0x1d1c44388611112) (w 0xf450880030e22 0xec40128400803b 0x224c00e8a670666 0x221c4308889084a))) (q (q (w 0x284400187110e8e 0x1704016401d807a 0x39c44987b30006 0x19b400081ef02b2) (w 0x4ac565859315f6 0x1d04096848517b6 0x74009806d0012 0xf450887110e8e)) (q (w 0x2582009c0010f32 0x2bea00ec003004a 0x1214565812d0b26 0x196c00e874117b6) (w 0x7603680090256 0x4c1c98b530175 0x4ac0f78e43003a 0x29d4000806d0012))))) (q (q (q (q (w 0x4008802a8003 0xbda004ca770003 0x402e40118002 0x760008a2e8027) (w 0x72008c5fd0021 0x46008800114f2 0xfbc17385390199 0x3d142d38893103a)) (q (w 0x221c54e8a2f079e 0xc3888d530e8e 0x17f473689e50022 0x401e80091372) (w 0x1da00ec1cf0013 0x3324163402180f2 0x16ac066818707a2 0x20741848f4507de))) (q (q (w 0x1d1c4438a9d1126 0xc38880090e5a 0x157c5c7402387b6 0x3cf2012c01d0012) (w 0x335c032802d8bbe 0x1a4450e851b1b0e 0x1d2c3b68597124a 0x7c44448a87079e)) (q (w 0x28f40128bd7126e 0x1d1c4438a9d007a 0x157c00187110e5a 0x44dd806d0012) (w 0x18540118565003a 0x157c01e8a3d004a 0x1594236401d8012 0x6fc3f6802f104a)))) (q (q (q (w 0x88c2f788c300f6 0xfbc51b84250f66 0x221c54e8893103a 0x24941e7876d099e) (w 0x157c01e8a3d0e96 0x1cb43a38889150e 0x9400187110012 0x8c00e8a328047)) (q (w 0x3d7a004c0090abe 0x26000800906d2 0x19200ec0010251 0x3b2011c69d0a22) (w 0xac2a289b90542 0x198c0008013003a 0x4e01e80030012 0x2902012c0011a89))) (q (q (w 0x1dba017ca330abe 0xb3c1a287590b0e 0x11cc1218ccb1e7a 0x2a9c1b98ef71b32) (w 0x84c38f86670abe 0x184479987431256 0x46e080250026 0x2432d80030cc6)) (q (w 0x3f45a840118022 0x7340e989150216 0x51400581d90392 0xf3c01e89b90cce) (w 0x28bc00887991ebe 0x3ccc6c9807705fe 0x370401280130c22 0x4036801d0056))))))) (q (q (q (q (q (q (w 0x2432d80030cc6 0x1bc463e8ce88063 0x366407e81331262 0x364c03b82ff0e86) (w 0x9400986111e66 0x1b400e802b1b82 0x2432d80030cc6 0xc600080311272)) (q (w 0x119c23b8b890215 0x26ec5db83551032 0x9432d8a2f0062 0xac3cc8f5f0022) (w 0xc004806d003a 0x8c79e40318002 0x36645908e831262 0x364c03b8f870e86))) (q (q (w 0x184479980310abe 0xac6e080250026 0x198c000806d003a 0x8e004865b0006) (w 0x90c3b682d109c5 0x1a742378cef150e 0x34ec23b8f3d1032 0x146c3a587110216)) (q (w 0x1dc7c387431b32 0x943088f331b26 0x7c432d86631b82 0x8c4dd80c1126e) (w 0x3d7c1e7803d1372 0xc00480130f32 0xac018855f0022 0xce0368001003a)))) (q (q (q (w 0x1ec435588a91895 0xfec1bb85970ca2 0x5c2ef83e11d4a 0x38746dc821101ce) (w 0x24dc0f88033011e 0x1dc01189bb0182 0x157c6c98d991f0e 0x1d0c1e78f330062)) (q (w 0x37043cc8f5f0c22 0x4400e802b1372 0x24331865b00da 0x401e8d530006) (w 0x199c0178013004a 0x600180010012 0x107a001c5c70129 0x117447740098002))) (q (q (w 0x13546e240118002 0x4e3a58ca91992 0x23ba00ecc4f1e7d 0x26fa011c0010362) (w 0xe3414b82010b3e 0x9621a800104ca 0x2be2017c5cd0a15 0x2be2018c0010736)) (q (w 0xc5c1c0807701fe 0x30441f883e50086 0x1a6c5d28387181e 0xce0008435046e) (w 0xd603b808701b9 0xcc2fe84390f35 0x30c2018c03d0062 0x101c33187470006))))) (q (q (q (q (w 0x4b400780768007 0x1d0463e8bdb1c26 0x433b87230c22 0xfe3318d1e8067) (w 0x17342aa812b126d 0x1b5c23d86cd0b8e 0x28d4203866304a6 0x1d5404a4043947a)) (q (w 0x126203866304a6 0x17f4019856b0085 0x20b2019ca110742 0x32c423e811f0f86) (w 0xdac356863b0672 0xf7c2ba8cab16ae 0x2184449880d04a6 0x29d2027c887080e))) (q (q (w 0x29dc01e80310066 0xdd2018caf90bfa 0xce57c8001003e 0x4477801f13c9) (w 0xc6018803280a7 0x303c03e82e507e1 0x10d477b8ba5006a 0x411b872307da)) (q (w 0x2b4406284928067 0x1c8c1488e1300ee 0x1c0c2ab40558002 0x1c8c1d2835880b3) (w 0xc517405b8002 0x30243318747138a 0x1cdc3c984291662 0x23b400f89e3028e)))) (q (q (q (w 0x150c2bd405d8002 0x2f2c0f488410cc2 0x16ac0ed87f51416 0x26ac46386ad0b3a) (w 0xc14194824b0336 0x1d2c070829f0402 0xd45988c0900fa 0x10d41cd803307da)) (q (w 0x28dc0038723046e 0x51c20387370c6a 0x244c476801f13c6 0x40188a3100ba) (w 0x13a478b825480c3 0x198c20387370e16 0x17448980610172 0x28c451b8007028e))) (q (q (w 0x23b400f89e30062 0x115c463405d8002 0x1a443a58b9703b6 0x2cc4604891301c2) (w 0xe6c01984290c56 0x7c4f18723046e 0xce000814711da 0x822030c0010171)) (q (w 0x33c46ca8f3d077a 0x1960fd824b04fe 0x2eb449b8d870059 0x22b440e880d00ca) (w 0x1dc2e38c571862 0x243c63e8a2f0c16 0x28745b78d930a36 0x7c4f184070e46)))))) (q (q (q (q (q (w 0x28c40fd81470e96 0x3e0c5b4402d8002 0x2ae40d187e3049a 0xf0c1e9889305c6) (w 0x30c43a384eb077a 0x125c3348aaf0d62 0x28dc0038723005a 0x51c203803d1422)) (q (w 0x19ac308801f13c6 0x28c40fd870b146a 0xb600081050062 0x9c417d860309fd) (w 0x1adc487848119e2 0x5c3cf8d4500d3 0x28c401685b70b62 0x361a016ca350062))) (q (q (w 0x36e469d80170b86 0x30449b8aa303e2 0x31f45178a0d00ee 0x28745b78d93121e) (w 0x244c07086b10cd2 0xcc0308765005a 0x101c51a86110cd6 0x7c4f1814700ba)) (q (w 0x1c8c4768a371462 0xb60008031000e 0xd7a019c0010475 0x41b1405d8002) (w 0x1e6000836080db 0x3fa03dc00106b1 0x4083407f8002 0x21e00083408107)))) (q (q (q (w 0xcf2044c0010e45 0x419f40958002 0x26600083e2812f 0x90204dc0010479) (w 0x45cd409d8002 0x2860008570813f 0xfc2056c0010af1 0x461e40b38002)) (q (w 0x2de000833a816b 0x333a05cc00118a9 0x419540bb8002 0x3060008d04817b) (w 0x280a061c0010f5d 0x463f40c58002 0x326000897e818f 0x37ba066c0011b41))) (q (q (w 0x47c240cf8002 0x34e00082d681a3 0x193a00ac0010029 0x450a40d58002) (w 0x36e00083c081b3 0x2cc206ec00104d9 0x418640e18002 0x39e000826e81cb)) (q (w 0x2832074c0010201 0x41c740eb8002 0x3c6000810481db 0x35a079c0010211) (w 0x40d540d78002 0x3de0008eaa81eb 0x45a02bc00100ad 0x411b40fb8002))))) (q (q (q (q (w 0x7e000801e81fb 0x8d207fc0010735 0x400241018002 0x40e000838c800b) (w 0x38a082c001045d 0x41f640e38002 0x4260008428820f 0x862086c0010999)) (q (w 0x40a741138002 0x45e0008148822b 0x109a08fc00103fd 0x409f41238002) (w 0x4a60008214824f 0x128a097c00109b1 0x408841338002 0x11e00080468223))) (q (q (w 0xd2000c001095d 0x3fc08384471b06 0x181a09ac0fd0112 0x4e607081378062) (w 0x1c3c33180490e8d 0x1c0c2ac40498e6e 0x19c09a80cf1c32 0xd403e820100c6)) (q (w 0x3f407f8089020e 0x4d62af801080c7 0x25c02e802b00c6 0xd403e829f097a) (w 0xc404480ff020e 0xd621a80fd0c6a 0x3a42de80810955 0x1760c180f3019a)))) (q (q (q (w 0x1c14043805501ad 0x1dc2d882a680ab 0x2d46ee84c3038e 0x10ac0e481d311b2) (w 0x12f402a8079077a 0x33bc457805d01ee 0x23f407e81b70a36 0xc44788089007a)) (q (w 0x9dc0234055886a 0x22bc6ee80910b8a 0xc140e481db032e 0x14a41ea8cb51a02) (w 0x146c677805511ae 0x1c5431a8407082e 0x23c401e88fd01fa 0xb409c80350062))) (q (q (w 0xb401a88f102f6 0x157c47740478062 0xb401a804700ab 0x11e018802a806b) (w 0x12dc2f98a0f11a9 0x176092807f016a 0x253446a8a4716a1 0x17449183d508ee)) (q (w 0x2074092807f0092 0x1c5439b87471126 0x171c7b7405d8cc6 0x3a0c497860b00c7) (w 0x7c2fa81fb016a 0x12ac355864680fb 0xa14182806b0da2 0xef403c821b007e)))))))) (q (q (q (q (q (q (q (w 0x16a4179876d0d22 0x17d43a5807d1216 0x1f8c543886100ba 0x1d1c4498889110e) (w 0x94c38a87370cc6 0x1fc043851b003e 0x19dc1c88125154a 0x8201fc08909ce)) (q (w 0x8607881590366 0x50202ec0490081 0x18e331873700c6 0xfc00f805d00e9) (w 0x132c0138adc807f 0x3a543f482990f46 0x1b9c19b805100de 0x2d5c1b588a708d6))) (q (q (w 0x20e45438a9d0c76 0x1ab440e880d0fc6 0x22244438cab0d5e 0x1d2c20383df1126) (w 0x157c4dc8f5f0e8e 0x1cdc01e866316ca 0x7c013c2530e2a 0xd4023803f000e)) (q (w 0x239201fc02d0272 0xf447e80490966 0xd4018803f005a 0xd6016803f00aa) (w 0x48403b807f02b5 0x32d201fc9070176 0x246c533820d060a 0x33c02d8111184a)))) (q (q (q (w 0x3fc08481070722 0x1d9404480fd086a 0xf4c2414049803e 0x1ac46188aaf0786) (w 0x171c7a38b4880a3 0x12dc49f860b119e 0x1fc0fd80b51d06 0x233a02ac125154a)) (q (w 0x340418781c916a2 0x246c62885a9196a 0xe4403f812500aa 0x1c543b28b6f0a36) (w 0x36da02ac4070e96 0x136c2b680d1077a 0x66c0e58ddf09ae 0x19a413f8017196a))) (q (q (w 0x1aac15c8aaf0012 0x22412586510d72 0x39c30884070e96 0x16e3a0879f0cd6) (w 0x35e402882db04e1 0x2abc35586830ca2 0x225400b405d800e 0x34dc60680a300ee)) (q (w 0x7ec3a08dfd0196 0x10bc09d406b8a42 0x231403581750bca 0x3c43a08305061e) (w 0x35434e801680df 0x72c08786ab1602 0x101c01e8a111796 0xbf203ec7410f3e))))) (q (q (q (q (w 0x26400b8ddf09ae 0x2314035831b0012 0x2240ba893503a6 0x1d043cf866b0c22) (w 0x2742a6400981e2 0x4ac2f287fd0276 0x2063a0879f0cd6 0x1844037800900f9)) (q (w 0x26040879f0cd6 0x16a4037c1cd1a01 0x24d40048c531222 0x16c02e86690102) (w 0xcb4308866b0e82 0x1d943a5840700aa 0xf40248a110e2a 0xb401a804700c2))) (q (q (w 0x25d417a80208013 0x148403588a10636 0x283c20588d51cca 0x5d4334840509d2) (w 0x1d04040828f0be6 0x18443358b6f0f3e 0x1c5402480090756 0xf4508803500c2)) (q (w 0x1d2004c047005a 0xd400489eb16de 0x26023802d003e 0x1f8c141821b00f1) (w 0x224c183824d077a 0x101c3a380510d62 0x171c54181b88043 0x182c40b810f1676)))) (q (q (q (w 0x5cc0fd80650186 0x5c4dd85310b62 0x92c13f8cf1196a 0x7c7af803d1372) (w 0x1dc2af80e50a36 0x201c62b4049921e 0x53408785c706d6 0x101c62180b102b2)) (q (w 0x1560fd890f092e 0x68c5ca83bd0855 0x3cf40e9806919e2 0x30c0b581731272) (w 0x23c0a8810b0156 0x1d2c37a86f900aa 0x3d7c01e89b9080e 0x1dc072851b003e))) (q (q (w 0x182a02ac1fb121e 0x3a0c15c85310b1a 0x1546cc8347002e 0x184402b876503f6) (w 0x22463e866b01ce 0x364c03b80870a36 0x26044644055921e 0x3404182830f0392)) (q (w 0x33d405785a9196a 0x8402480551376 0x146c0728077010e 0x2244878c7d1b26) (w 0x28440308715000e 0x7c7af803d1372 0x290c0738011148a 0x11c016855f0012)))))) (q (q (q (q (q (w 0x3c40104049806a 0x17435886fb19ea 0x101c0248a1f0cd2 0x3d7c52286110cd6) (w 0x240088a431372 0x22401e8a110abe 0x11c0308715000e 0x1e00f802d006a)) (q (w 0x1c542d483d500dd 0x23bc5b784168013 0xb400388f50abe 0x2e3a003c047006a) (w 0x15cc01d40118ae6 0xb607980768043 0x1c02380210021 0x16c42be8d1a8043))) (q (q (w 0x3774261832300ee 0x2d42f286770a36 0x187c003403583d6 0x144c00340218042) (w 0x1262003c0470042 0x3f407f81070722 0xc44e789cb0112 0x22f2010c00711c6)) (q (w 0xd425b892d01de 0x238c1c8812500fe 0x198c3a38893103a 0x1dc45088b6f13a6) (w 0x273c4e5870f0042 0x38b201ac0070062 0x242409b80e1189e 0x1d1c4448a87006a)))) (q (q (q (w 0x28445b789d30cc6 0x844e5870f0ee2 0x12640188007139e 0x272c2b980071396) (w 0x15cc0994021800e 0x151400389cb0042 0x1e0038333000e 0x3aa010c1f1007d)) (q (w 0x43407e88ed004a 0x9600381030226 0x8c3a284350669 0x2cc12f80250abe) (w 0x3f404a836501c2 0xc6003810d0206 0x2cc37b825f0669 0x25451d8435174a))) (q (q (w 0x1c086810301fa 0xd42b98030806b 0x31c08380768063 0x1c08180fd0112) (w 0xe0c60f8430806b 0x40c04a852b0516 0x1d14002810d077a 0x16a40038127006a)) (q (w 0x44c0938035019a 0x9438a80070206 0x9601281350062 0x33bc2dd808b1359) (w 0x3f400384170a36 0x26d40a28bb5086a 0x97c14b4025804a 0x10d4018c17d015a))))) (q (q (q (q (w 0x43408180fd13c6 0x2392023c025000e 0x49c09480350ae6 0x94003810d0e8a) (w 0x40c0184035808e 0x43407e84351ebe 0x9601a8025000e 0x122402284bf1ea5)) (q (w 0x168c059809f0136 0xbfc09180e300ee 0x22406380ed0192 0x1d142a08439012a) (w 0x1e1c5188af9000e 0x28ec30a8aa70f26 0x41658b1a8063 0x1404a808901da))) (q (q (w 0x302401e8cb30e8a 0x9433180310eca 0xd60038015146a 0x1162e385010989) (w 0x21449b80ef118d 0x1dc1cc89ad027a 0x19dc2c58d25194e 0x114449881d082e)) (q (w 0x2a7401a88ed176a 0x1d946048747110e 0x32cc0128a350cc6 0x51c01e8007002a) (w 0xdfc018c5410062 0x1e4c06d861c806b 0x168c6f64047806a 0x1d1404a80c701da)))) (q (q (q (w 0x19dc3684049800e 0x1a440248c6b0a36 0x2a1c74a8ca70fba 0xc1c35584eb0b8e) (w 0x22241e983c3060a 0x282c4748aaf1862 0x150432480050e8e 0x32cc018871506ca)) (q (w 0x9401e8007002a 0x156206800b006a 0x23d41c880ed0245 0x540448663180e) (w 0x15e0038745004a 0x48c1fd8f050091 0x1d1404480ed0002 0x1641484049800e))) (q (q (w 0x31ac46c82270bca 0x1d1404480550862 0x15c0248031000e 0x239a01ac439006a) (w 0xd2006c00d016e 0x102a01ac0310ae6 0xfec0788a0b07aa 0x3b417f800101a6)) (q (w 0x1421c8089018e 0x32cc01887150e8a 0xd41d58663007a 0x9400380150a82) (w 0x11c01a803d1ea2 0xd62b38a2e8063 0xd940188d6b0045 0xc421f4047800e))))))) (q (q (q (q (q (q (w 0xc1c18582f080ab 0x22dc18a8a0b1e8a 0x1544958c090596 0x23b40a3866301da) (w 0x2540448615146a 0x1cb40188005004a 0x157c0238007002a 0xc401a4055808e)) (q (w 0x158402a403180aa 0x3512018c0470062 0x7c4764035807e 0x15601889e3008f) (w 0xc400f856b13cd 0x15e02a837100aa 0x1e4c331804913e1 0x1c00a801f13d6))) (q (q (w 0x15c0bd80250062 0x1c1b280230062 0x5600f8f5e800f 0x14aa011c55f00a9) (w 0x1c01885f5003e 0x2ff44f140078046 0x1c2b980070062 0x8e38980f8800f)) (q (w 0x28d408a800f06b5 0x19741de80ff0126 0x1d2c618802f0cce 0x17340eb8a330ee2) (w 0x960038a31126e 0x10c46386710a39 0x28cc3868667141e 0x2fc366402f800e)))) (q (q (q (w 0x1ea018c40711d2 0x98c0758f6b0166 0xc432e8a35001e 0xbc07f8093006e) (w 0x173453a80251476 0x23b4386840703ae 0x28bc51889cb126e 0x1ca43b88a3313c6)) (q (w 0x3e0158577000e 0x1214338808f15f5 0xe453a8741025a 0x224c027881d146a) (w 0x28cc0d286670982 0xbe00389cb11da 0x5744aa848701d5 0x1c07f8093006e))) (q (q (w 0xbc01cca750063 0x28bc39488ed0256 0xac007857713c6 0x27c05e8246801f) (w 0x29d401280310172 0x24dc2068729012a 0xae41d6813101da 0x1c3a2800101c6)) (q (w 0x1d143b8800117be 0xfc53a402595f2 0x207434488c703da 0xe433385471126) (w 0x1d14076800107f6 0x1c519813d0e52 0x28bc007802515f2 0x2a2007c9e30056))))) (q (q (q (q (w 0x9609580b501e2 0x1fc04185bd12a9 0x1c01b809302ba 0x3e1bf800e805f) (w 0x1da012c1e70049 0x24c0ae807f0106 0xc609381030262 0x1ec1d981050571)) (q (w 0x45403b807f0182 0x34440d380d88073 0x10e3a280ed01c6 0xe0c03b806d0b11) (w 0x1d1404a813d016a 0x1da024c1270206 0x2ed4023404f8202 0x3a4016400f801e))) (q (q (w 0x158c1bf800e805b 0x1560808f86801f 0x1c479802311ad 0x3e007802a8047) (w 0x15cc519402b8f26 0xac52e4057800e 0x494027402b800e 0x24c017848700ce)) (q (w 0x3fc28d8351006e 0x288c2b78a32805f 0xd9431a8003005e 0x23cc015870b0e6a) (w 0x1c097800f1482 0x166299811e809f 0x288a00cc6710031 0x17600c805b8ade)))) (q (q (q (w 0x23cc0278a591466 0x13e0038a41001e 0x1dc68e847f18b9 0x7ac05a81530986) (w 0x1960038ddd0a36 0x3502027c057009d 0x4c401880430b8e 0x19e3a2800107f6)) (q (w 0x16e0038a3300b6 0x28cc02d805d14b1 0x2744015800f11e6 0x15c0038a41009e) (w 0x1ccc3318f168057 0x1c6f9802a809f 0x197438686268057 0x57c60084ec80af))) (q (q (w 0x3fc0f8812b018a 0x176030800e80b7 0xfca030cbf500ed 0x7ec08f8cc5018a) (w 0xba034c0ff01e2 0x13a42b6402f8876 0x30c42e380690e52 0x16c046800f080e)) (q (w 0x7ec02c406b801e 0x2fe400480d1009a 0xbc0358c590cca 0x16c07f802b06ca) (w 0x3ea026c007001e 0x24243a28ded01ba 0x13a461885c700d2 0x1660078729081a)))))) (q (q (q (q (q (w 0x16449680310119 0x313202cc00f00b6 0x3b92034c007005e 0x1c034803105da) (w 0x174007804d00b2 0x26ec08b8d448063 0x101c394800f09d2 0x1660f88034809b)) (q (w 0x3c02680699272 0x7245ac404d81fe 0x33d407285a902c2 0x45c049890f1376) (w 0x13432e80a71b82 0x1c3421c800f080e 0x1c51780ff0056 0x14402b87c0809b))) (q (q (w 0x30c464f84eb0ba2 0x109420688e9155e 0x20746648887153a 0x2224543820f1126) (w 0x1d2c394870d0e8e 0x1a6034806b8056 0x1452280ff001e 0x63408082fe80db)) (q (w 0x24c3a1826705d2 0x196c32e80a71b82 0xc4026854500da 0x3fc02e800b0056) (w 0x12c3dd4031800e 0xa1c1418b570052 0x1c4183824d035a 0x4e6e280510026)))) (q (q (q (w 0x207400584070006 0x83c44987e3101a 0x1743a58889150e 0x1d1c4438a9d07ea) (w 0x1ca4015870d0cce 0x122c1388f408007 0xa643e089d305b6 0xbcc64c80170d26)) (q (w 0x331430585970b62 0x22f4078852103c6 0x1aac2e384eb0ba2 0x30c473280051212) (w 0x2d2403584e9155e 0x2a74449881d081a 0x2224543820f110e 0x1ca438686670e8e))) (q (q (w 0x5e007802b0e96 0x146c54980250039 0x126400781f10eca 0x66200ec9cb125a) (w 0x30c402885c70c6a 0x4071838507f6 0x1d1409880ed1952 0x224c40e8095000a)) (q (w 0xac38686670e8e 0x5c00e40258e52 0x1740058003004a 0x1d1c4438a9d07ea) (w 0xac38680310cce 0x9c00940178e52 0x207421c800b080e 0x83c44987e3101a))))) (q (q (q (q (w 0x1743a58889150e 0x1d1c4438a9d07ea 0xac38680310cce 0x4e00b8a2f0e52) (w 0x151400280ed00d1 0x2a741fa80170026 0xc43338747110e 0x1c34394800b001e)) (q (w 0xa62009c05d0056 0x1c41b78057066e 0x224c406806b035a 0x2224543820f084a) (w 0x2a746e284070e96 0xac3868747110e 0x14a401140178e52 0x105c01b8064803b))) (q (q (w 0x37142e3801711b2 0x23dc477800b001e 0x2a1c00e8887153a 0xac38687471112) (w 0x5e02e80130e52 0x14024806b11b1 0x2a1c00e801711c6 0x1ca400587471112)) (q (w 0x23bc02e802b0e1a 0x2a2200bc01311ee 0x240f488d7077a 0x329447180df0b8e) (w 0x259420681d31596 0x2364457852f17ce 0xa8c04881c71b0a 0x247c59f8741090a)))) (q (q (q (w 0xa4c770835303aa 0x1ca400780170cb6 0x23b4477805d0e96 0x23ba004c0070026) (w 0xe00480130006 0x1bbc378801b18b9 0xcc05280790346 0x284139802d00ee)) (q (w 0x5b417d805f0572 0x70c39d81c50706 0x10c42f281eb016a 0x1d14145806b11b2) (w 0xc4718095000a 0x1d1c4448a87003a 0x23bc47b80090cce 0x1ca4386805d0026))) (q (q (w 0xe005802b001e 0x3a004c0f11bd1 0xbc13d400b986e 0x4e1b2800f003e) (w 0x5e4f5801904f5 0x1d1c005800f00c6 0x14c00f80130cce 0x1ca4015870d0006)) (q (w 0x11ec64180168037 0x218400d892f055e 0x4c3338747110e 0x14c015870d0e52) (w 0x4e001801f001e 0x189400c806713d5 0x4c4e189e30ade 0x14c007801f0016))))))))) (q (q (q (q (q (w 0x1e64007400b8006 0xe001800b11ca 0x2e0018011001d 0xc01d85730005) (w 0x51420b40118016 0x327c00687e88027 0x74471d83ff00d6 0x221c54e8893103a)) (q (w 0x1d1c4448a87041e 0xac3a587290e1a 0x2f4c18285be801b 0x18b40818127194e) (w 0x3c39489cb008a 0x224c40e80130ae6 0x1c343a38887153a 0x2c00687290056))) (q (q (w 0x5e00180110c92 0x18b449b83d503e5 0x1c0c161401b801e 0x367424285b517ce) (w 0x6a00ec51b0ce2 0x1d1c449881d0ae6 0xa00dc7290e1a 0x3400b801b0026)) (q (w 0x44324802b0006 0x7451a400b8016 0xc00785731396 0x44015800b0cba) (w 0x342b98c58801b 0x2e00380030016 0xc2b98ee3001d 0x26d4001400b8016)))) (q (q (q (w 0x308401c40038016 0x49c3a2800101c6 0x3fc476400b803e 0xed2006c0030abe) (w 0x157c2a0893717ae 0x1d1c4438a9d001e 0xc399802b0e1a 0x34007854100b2)) (q (w 0xc2af88ed0006 0x5ec2a080148023 0x46001800f0022 0x4e003811718b1) (w 0x47466c83d50769 0x26ec49b81cd0baa 0x3c2af80130a82 0xe1402a82e88027))) (q (q (w 0x15143a18267012a 0x15040098c591b82 0x4e003865b0abe 0x4c0f8803f18b1) (w 0x3d7c003800f0abe 0x4432e8c89003e 0xc2a0802b001a 0x342b38002801b)) (q (w 0xc2b3805c801b 0x37142a180708023 0x1d1c4438a9d009e 0xc399870d0cce) (w 0x3b401a40138056 0x24dc0f880130a8a 0x3c2af854111da 0x221c54e801117ae))))) (q (q (q (q (w 0x1c3400686670e8e 0x159c00187330056 0x11c7af400d8006 0x34001855f0a82) (w 0x1002001c0030ace 0x14aa006c003000e 0x14aa007c00301fe 0x1e4c1bf40118006)) (q (w 0x4e001814701c2 0x127a00ac05b06fd 0x187c00940178006 0xc0a540138006) (w 0x253401085f28037 0x3c08b840b07aa 0x51a007c0030022 0x17dc007828f0ade))) (q (q (w 0x1c4c32e83330036 0x187c001800d0026 0x1f9400b400d8006 0x4e2af8146801f) (w 0xf431180150015 0xc0818011028e 0x187c001800d0026 0x10ec1bf400b8006)) (q (w 0x51c0208003028e 0x292c0058a670022 0x2e0018f4f0006 0x157c006c003028d) (w 0xc58b803d0016 0x3a005c03d001a 0x2e82007c40307fa 0x46c3d640118006)))) (q (q (q (w 0xabc1b589470232 0x89410f847b001e 0x183c63882531906 0x2864536801914ce) (w 0x224c4068a5f0e32 0x221c4308889084a 0x1c006800b0006 0x157c1998623051e)) (q (w 0x297c3338a110a8e 0x34003800b0006 0x3c2b7800c801f 0x32cc2748a70801f) (w 0x297c333801d0f26 0x251c003800b0006 0xfec4f980430bca 0x2420587450002))) (q (q (w 0x2c00180ed0262 0x3d406280608013 0x28b403988d50406 0x3641fd824b0012) (w 0x1d1407681310002 0x188c4f9800f000a 0x4452f86670abe 0x1c006800b0006)) (w 0x2b0c01e80031ea2 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h106 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z820,Z4085,Z820,Z820⟩,Z1557,(R Z2459 u64 64)⟩,⟨⟨Z177,Z3837,Z177,Z177⟩,(R Z1010 u28 28),Z1797,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z491,Z3941,Z491,Z491⟩,(R u85 Z1170 85),Z2011,(R u121 Z2941 121)⟩,⟨⟨(R Z670 u69 69),Z4013,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1389,(R u37 Z2287 37),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4105,Z897,Z897⟩,Z1584,Z2565⟩,⟨⟨Z287,Z3878,Z287,Z287⟩,(R u21 Z1044 21),Z1854,(R u120 Z2793 120)⟩,⟨⟨Z539,Z3959,Z539,Z539⟩,(R u120 Z1221 120),(R u120 Z2057 120),(R u121 Z2979 121)⟩,⟨⟨Z722,Z4029,Z722,Z722⟩,(R Z1445 u124 124),Z2342,Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3726,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z929,Z4125,Z929,Z929⟩,(R (R Z1628 u28 28) u64 64),Z2615⟩,⟨⟨(R Z352 u69 69),Z3904,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1896 101),Z2851⟩,⟨⟨Z559,Z3975,Z559,Z559⟩,(R u121 Z1271 121),Z2170,(R u121 Z3039 121)⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,Z1503,(R Z2378 u106 106),Z3428⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z968,Z4148,Z968,Z968⟩,(R u101 (R u65 Z1698 65) 101),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z447 65),Z3923,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1132 21),(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨(R Z617 u108 108),Z3993,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1339,(R u44 Z2227 44),(R u121 Z3150 121)⟩,⟨⟨Z794,Z4067,Z794,Z794⟩,Z1527,Z2413,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z830,Z4089,Z830,Z830⟩,Z1561,(R u128 Z2477 128)⟩,⟨⟨Z182,Z3859,Z182,Z182⟩,(R Z1015 u28 28),Z1801,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z502,Z3945,Z502,Z502⟩,Z1190,(R u120 Z2045 120),(R u121 Z2945 121)⟩,⟨⟨Z687,Z4017,Z687,Z687⟩,Z1393,(R u101 Z2311 101),(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z903,Z4109,Z903,Z903⟩,Z1592,Z2588⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,(R u85 Z1061 85),(R Z1868 u108 108),Z2804⟩,⟨⟨Z544,Z3963,Z544,Z544⟩,(R u120 Z1227 120),(R u57 Z2074 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z728,Z4035,Z728,Z728⟩,(R u21 Z1456 21),Z2348,Z3325⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨Z934,Z4131,Z934,Z934⟩,Z1635,Z2620⟩,⟨⟨Z402,Z3908,Z402,Z402⟩,(R u85 Z1104 85),Z1905,(R u120 Z2901 120)⟩,⟨⟨Z592,Z3981,Z592,Z592⟩,Z1288,Z2196,Z3105⟩,⟨⟨Z777,Z4053,Z777,Z777⟩,Z1510,Z2385,Z3458⟩⟩,⟨⟨⟨Z139,Z3792,Z139,Z139⟩,⟨Z972,Z4158,Z972,Z972⟩,Z1726,(R u60 Z2667 60)⟩,⟨⟨Z465,Z3927,Z465,Z465⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u57 Z2929 57)⟩,⟨⟨(R Z643 u5 5),Z3997,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1358,(R u44 Z2234 44),(R Z3179 u64 64)⟩,⟨⟨Z805,Z4071,Z805,Z805⟩,Z1537,Z2418,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4093,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1566,(R u121 Z2516 121)⟩,⟨⟨Z186,Z3863,Z186,Z186⟩,Z1022,Z1813,Z2753⟩,⟨⟨Z515,Z3949,Z515,Z515⟩,(R Z1205 u56 56),(R u120 Z2049 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z702,Z4021,Z702,Z702⟩,Z1425,(R u101 Z2320 101),(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z921,(R Z4115 u106 106),Z921,Z921⟩,Z1598,Z2592⟩,⟨⟨Z309,Z3896,Z309,Z309⟩,(R u85 Z1066 85),(R u37 Z1875 37),(R Z2829 u56 56)⟩,⟨⟨Z548,Z3967,Z548,Z548⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R u57 Z3010 57)⟩,⟨⟨Z748,(R Z4039 u106 106),Z748,Z748⟩,(R u85 Z1482 85),Z2359,Z3331⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3757,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z944,Z4135,Z944,Z944⟩,(R u128 Z1648 128),Z2642⟩,⟨⟨Z406,Z3913,Z406,Z406⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R u120 Z2908 120)⟩,⟨⟨Z599,Z3985,Z599,Z599⟩,(R Z1312 u28 28),Z2214,(R u57 Z3117 57)⟩,⟨⟨Z783,Z4057,Z783,Z783⟩,Z1514,Z2398,Z3491⟩⟩,⟨⟨⟨Z158,Z3818,Z158,Z158⟩,⟨Z983,Z4167,Z983,Z983⟩,Z1751,(R u120 Z2679 120)⟩,⟨⟨Z475,Z3931,Z475,Z475⟩,(R u85 Z1156 85),(R u101 Z1988 101),(R u121 Z2933 121)⟩,⟨⟨Z650,Z4001,Z650,Z650⟩,(R Z1365 u28 28),(R u44 Z2238 44),Z3211⟩,⟨⟨Z810,Z4077,Z810,Z810⟩,Z1544,Z2425,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4101,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1572,Z2554⟩,⟨⟨Z191,Z3873,Z191,Z191⟩,Z1038,Z1822,(R Z2777 u56 56)⟩,⟨⟨Z524,Z3953,Z524,Z524⟩,(R u120 Z1217 120),(R u120 Z2053 120),(R u57 Z2954 57)⟩,⟨⟨Z718,Z4025,Z718,Z718⟩,Z1432,Z2332,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z925,(R Z4119 u106 106),Z925,Z925⟩,Z1606,Z2601⟩,⟨⟨Z344,Z3900,Z344,Z344⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),(R u120 Z2839 120)⟩,⟨⟨Z555,Z3971,Z555,Z555⟩,(R u57 Z1251 57),(R u44 Z2130 44),(R u57 Z3015 57)⟩,⟨⟨Z761,Z4043,Z761,Z761⟩,(R u85 Z1493 85),Z2371,Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3776,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z956,Z4141,Z956,Z956⟩,(R u37 (R u1 Z1672 1) 37),Z2646⟩,⟨⟨(R u65 Z437 65),Z3919,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R u57 Z2918 57)⟩,⟨⟨(R Z613 u108 108),Z3989,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1335,(R Z2220 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z789,Z4063,Z789,Z789⟩,Z1518,Z2404,Z3505⟩⟩,⟨⟨⟨Z172,Z3825,Z172,Z172⟩,Z989,(R Z1763 u106 106),(R u120 Z2686 120)⟩,⟨⟨Z480,Z3935,Z480,Z480⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R u121 Z2937 121)⟩,⟨⟨(R Z665 u69 69),Z4005,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1375,(R u60 (R u44 Z2243 44) 60),(R Z3235 u64 64)⟩,⟨⟨Z815,(R Z4081 u106 106),Z815,Z815⟩,Z1550,Z2430,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z821,Z4086,Z821,Z821⟩,Z1558,(R u128 Z2464 128)⟩,⟨⟨Z178,Z3841,Z178,Z178⟩,(R Z1011 u28 28),Z1798,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z496,Z3942,Z496,Z496⟩,(R u85 Z1171 85),Z2042,(R u121 Z2942 121)⟩,⟨⟨Z671,Z4014,Z671,Z671⟩,Z1390,Z2299,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3635,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4106,Z898,Z898⟩,Z1585,Z2583⟩,⟨⟨Z288,Z3879,Z288,Z288⟩,(R u21 Z1049 21),(R Z1865 u108 108),(R u120 Z2795 120)⟩,⟨⟨Z541,Z3960,Z541,Z541⟩,(R u120 Z1223 120),Z2064,(R u121 Z2981 121)⟩,⟨⟨Z723,Z4032,Z723,Z723⟩,(R Z1446 u124 124),Z2343,Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3730,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,Z4126,Z930,Z930⟩,(R (R Z1629 u28 28) u64 64),Z2616⟩,⟨⟨Z353,Z3905,Z353,Z353⟩,(R u21 Z1083 21),(R u101 Z1898 101),Z2858⟩,⟨⟨Z564,Z3976,Z564,Z564⟩,(R u121 Z1274 121),(R u44 Z2177 44),(R u121 Z3040 121)⟩,⟨⟨Z773,Z4050,Z773,Z773⟩,Z1504,(R Z2380 u106 106),Z3430⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3786,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,Z4149,Z969,Z969⟩,(R u101 (R u65 Z1703 65) 101),(R u60 Z2656 60)⟩,⟨⟨(R u65 Z450 65),Z3924,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1133 21),Z1957,(R u57 Z2925 57)⟩,⟨⟨Z618,Z3994,Z618,Z618⟩,Z1340,(R u60 (R u44 Z2229 44) 60),Z3155⟩,⟨⟨Z796,(R Z4068 u106 106),Z796,Z796⟩,Z1532,Z2414,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3578,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4090,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1562,(R Z2483 u108 108)⟩,⟨⟨Z183,Z3860,Z183,Z183⟩,Z1018,Z1808,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z507 u106 106),Z3946,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1193,Z2046,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z694,Z4018,Z694,Z694⟩,Z1421,(R u101 Z2313 101),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,Z4112,Z904,Z904⟩,Z1595,Z2589⟩,⟨⟨(R Z296 u69 69),Z3883,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),(R Z1869 u108 108),Z2806⟩,⟨⟨Z545,Z3964,Z545,Z545⟩,(R u120 Z1228 120),(R u57 Z2083 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z730,Z4036,Z730,Z730⟩,Z1470,Z2349,Z3326⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3753,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,Z4132,Z936,Z936⟩,(R u128 Z1639 128),Z2630⟩,⟨⟨Z403,Z3909,Z403,Z403⟩,(R u85 Z1105 85),(R u37 Z1910 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z594,Z3982,Z594,Z594⟩,(R Z1309 u28 28),Z2207,(R u57 Z3106 57)⟩,⟨⟨Z779,(R Z4054 u106 106),Z779,Z779⟩,Z1511,Z2390,Z3465⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z979,Z4159,Z979,Z979⟩,Z1732,(R u120 Z2674 120)⟩,⟨⟨Z469,Z3928,Z469,Z469⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u121 Z2930 121)⟩,⟨⟨Z645,Z3998,Z645,Z645⟩,(R Z1362 u28 28),(R u60 (R u44 Z2235 44) 60),(R Z3180 u64 64)⟩,⟨⟨Z807,Z4072,Z807,Z807⟩,Z1538,Z2420,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4094,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1569,Z2537⟩,⟨⟨Z187,Z3864,Z187,Z187⟩,Z1029,Z1814,Z2770⟩,⟨⟨Z516,(R Z3950 u106 106),Z516,Z516⟩,Z1213,Z2050,(R u57 Z2951 57)⟩,⟨⟨Z704,Z4022,Z704,Z704⟩,Z1426,(R u101 Z2322 101),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,(R Z4116 u106 106),Z922,Z922⟩,Z1600,Z2593⟩,⟨⟨Z331,Z3897,Z331,Z331⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R Z2830 u56 56)⟩,⟨⟨Z550,Z3968,Z550,Z550⟩,(R u57 Z1242 57),(R Z2112 u106 106),(R u57 Z3011 57)⟩,⟨⟨Z749,Z4040,Z749,Z749⟩,(R u85 Z1487 85),Z2365,Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z945,Z4136,Z945,Z945⟩,(R u128 Z1651 128),Z2643⟩,⟨⟨(R u1 Z408 1),Z3916,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1109 85),(R u101 Z1933 101),(R u57 Z2914 57)⟩,⟨⟨Z602,Z3986,Z602,Z602⟩,(R Z1314 u28 28),(R Z2217 u108 108),(R u57 Z3118 57)⟩,⟨⟨Z785,Z4058,Z785,Z785⟩,Z1515,Z2399,Z3495⟩⟩,⟨⟨⟨Z160,Z3820,Z160,Z160⟩,Z985,Z1754,(R u120 Z2680 120)⟩,⟨⟨Z476,Z3932,Z476,Z476⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R u121 Z2934 121)⟩,⟨⟨Z651,Z4002,Z651,Z651⟩,(R Z1366 u28 28),(R u60 (R u44 Z2239 44) 60),(R Z3232 u64 64)⟩,⟨⟨Z812,Z4078,Z812,Z812⟩,Z1545,Z2426,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4102,Z883,Z883⟩,Z1573,Z2557⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,Z1039,Z1845,(R u120 Z2790 120)⟩,⟨⟨Z529,Z3954,Z529,Z529⟩,(R u120 Z1218 120),(R u120 Z2054 120),(R u57 Z2955 57)⟩,⟨⟨Z719,Z4026,Z719,Z719⟩,Z1434,Z2335,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z4122 u106 106),Z926,Z926⟩,Z1608,Z2606⟩,⟨⟨(R Z348 u69 69),Z3901,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1892 101),(R u120 Z2841 120)⟩,⟨⟨Z556,Z3972,Z556,Z556⟩,Z1256,(R u44 Z2132 44),(R u121 Z3036 121)⟩,⟨⟨Z768,Z4044,Z768,Z768⟩,Z1496,Z2375,Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3778,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z957,Z4143,Z957,Z957⟩,(R u37 (R u1 Z1677 1) 37),Z2647⟩,⟨⟨(R u65 Z440 65),Z3920,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1129,(R u101 Z1938 101),(R u57 Z2919 57)⟩,⟨⟨(R Z614 u108 108),Z3990,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1336,(R Z2221 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z791,Z4064,Z791,Z791⟩,Z1519,Z2409,Z3508⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,Z990,Z1765,Z2689⟩,⟨⟨Z481,Z3938,Z481,Z481⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R u121 Z2938 121)⟩,⟨⟨(R Z666 u69 69),Z4006,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1384,(R u44 Z2245 44),(R Z3236 u64 64)⟩,⟨⟨Z816,(R Z4082 u106 106),Z816,Z816⟩,Z1553,Z2432,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z822,Z4087,Z822,Z822⟩,Z1559,(R u128 Z2471 128)⟩,⟨⟨Z180,Z3854,Z180,Z180⟩,(R Z1013 u28 28),Z1799,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z497,Z3943,Z497,Z497⟩,Z1182,(R u120 Z2043 120),(R u121 Z2943 121)⟩,⟨⟨Z677,Z4015,Z677,Z677⟩,Z1391,(R u101 Z2304 101),Z3263⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z899,Z4107,Z899,Z899⟩,Z1588,Z2586⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,(R u21 (R Z1059 u5 5) 21),(R Z1866 u108 108),Z2796⟩,⟨⟨Z542,Z3961,Z542,Z542⟩,(R u120 Z1224 120),(R u57 Z2067 57),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z724,Z4033,Z724,Z724⟩,(R u21 Z1449 21),Z2345,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z931,Z4127,Z931,Z931⟩,(R (R Z1631 u28 28) u64 64),Z2618⟩,⟨⟨Z400,Z3906,Z400,Z400⟩,(R u21 Z1085 21),(R u101 Z1901 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z565,Z3979,Z565,Z565⟩,(R u121 Z1277 121),Z2185,(R u121 Z3041 121)⟩,⟨⟨Z775,Z4051,Z775,Z775⟩,Z1506,(R Z2381 u106 106),Z3439⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,Z4152,Z970,Z970⟩,(R u101 (R u65 Z1704 65) 101),(R u60 Z2661 60)⟩,⟨⟨Z455,Z3925,Z455,Z455⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨⟨Z621,(R Z3995 u106 106),Z621,Z621⟩,Z1341,(R u60 (R u44 Z2231 44) 60),Z3158⟩,⟨⟨Z797,Z4069,Z797,Z797⟩,Z1533,Z2415,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4091,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1563,Z2488⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,Z1020,Z1809,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z510 u106 106),Z3947,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1194,(R u120 Z2047 120),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z695,Z4019,Z695,Z695⟩,Z1422,(R u101 Z2316 101),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,Z4113,Z906,Z906⟩,Z1596,Z2590⟩,⟨⟨(R Z297 u69 69),Z3886,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1064 85),(R Z1870 u108 108),Z2823⟩,⟨⟨Z546,Z3965,Z546,Z546⟩,Z1229,(R u121 Z2102 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z731,Z4037,Z731,Z731⟩,(R u85 Z1475 85),Z2351,Z3327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3755,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,Z4133,Z941,Z941⟩,(R u128 Z1642 128),Z2639⟩,⟨⟨Z404,Z3910,Z404,Z404⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z596,Z3983,Z596,Z596⟩,(R Z1310 u28 28),Z2211,(R u57 Z3111 57)⟩,⟨⟨Z780,Z4055,Z780,Z780⟩,Z1512,Z2392,Z3467⟩⟩,⟨⟨⟨Z149,Z3816,Z149,Z149⟩,⟨Z980,Z4160,Z980,Z980⟩,Z1734,Z2676⟩,⟨⟨Z471,(R Z3929 u106 106),Z471,Z471⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u121 Z2931 121)⟩,⟨⟨Z647,Z3999,Z647,Z647⟩,(R Z1363 u28 28),(R u44 Z2236 44),(R Z3181 u64 64)⟩,⟨⟨Z808,Z4073,Z808,Z808⟩,Z1539,Z2421,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4099,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1570,Z2541⟩,⟨⟨Z189,Z3866,Z189,Z189⟩,Z1036,Z1817,Z2771⟩,⟨⟨Z518,Z3951,Z518,Z518⟩,Z1214,(R u120 Z2051 120),(R u57 Z2952 57)⟩,⟨⟨Z705,(R Z4023 u106 106),Z705,Z705⟩,Z1428,Z2325,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,(R Z4117 u106 106),Z923,Z923⟩,Z1601,Z2594⟩,⟨⟨Z334,Z3898,Z334,Z334⟩,(R u85 Z1069 85),(R u101 Z1889 101),(R u120 Z2837 120)⟩,⟨⟨Z551,Z3969,Z551,Z551⟩,(R u57 Z1245 57),(R u44 Z2118 44),(R u57 Z3012 57)⟩,⟨⟨Z754,Z4041,Z754,Z754⟩,(R u85 Z1488 85),Z2369,Z3341⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z946,Z4139,Z946,Z946⟩,Z1659,Z2644⟩,⟨⟨(R u1 Z420 1),Z3917,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1110 85),(R u101 Z1934 101),(R u57 Z2915 57)⟩,⟨⟨Z605,Z3987,Z605,Z605⟩,Z1325,(R Z2218 u108 108),(R u57 Z3124 57)⟩,⟨⟨Z786,Z4059,Z786,Z786⟩,Z1516,Z2401,Z3500⟩⟩,⟨⟨⟨Z161,Z3821,Z161,Z161⟩,Z986,Z1757,Z2683⟩,⟨⟨Z478,Z3933,Z478,Z478⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨⟨Z654,Z4003,Z654,Z654⟩,Z1369,(R u60 (R u44 Z2240 44) 60),(R Z3233 u64 64)⟩,⟨⟨Z813,Z4079,Z813,Z813⟩,Z1546,Z2427,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,(R Z4103 u106 106),Z894,Z894⟩,Z1580,Z2562⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,Z1040,Z1848,(R u120 Z2791 120)⟩,⟨⟨Z531,Z3955,Z531,Z531⟩,Z1219,Z2055,(R u57 Z2956 57)⟩,⟨⟨Z720,Z4027,Z720,Z720⟩,Z1437,Z2339,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R Z4123 u106 106),Z927,Z927⟩,Z1614,Z2607⟩,⟨⟨(R Z349 u69 69),Z3902,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1894 101),Z2849⟩,⟨⟨Z557,Z3973,Z557,Z557⟩,(R u121 Z1265 121),Z2135,(R u121 Z3037 121)⟩,⟨⟨Z770,Z4045,Z770,Z770⟩,Z1500,(R Z2376 u106 106),Z3425⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z959,Z4146,Z959,Z959⟩,(R u37 (R u1 Z1678 1) 37),(R u60 Z2649 60)⟩,⟨⟨(R u65 Z441 65),Z3921,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1130 21),(R u101 Z1939 101),(R u57 Z2922 57)⟩,⟨⟨(R Z615 u108 108),Z3991,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1337,Z2222,(R u121 Z3143 121)⟩,⟨⟨Z792,Z4065,Z792,Z792⟩,Z1520,Z2411,Z3509⟩⟩,⟨⟨⟨Z175,Z3833,Z175,Z175⟩,Z993,Z1787,(R u120 Z2692 120)⟩,⟨⟨Z486,Z3939,Z486,Z486⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨(R Z668 u69 69),Z4007,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1385,Z2276,Z3237⟩,⟨⟨Z817,Z4083,Z817,Z817⟩,Z1554,Z2435,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z827,Z4088,Z827,Z827⟩,Z1560,Z2476⟩,⟨⟨Z181,Z3858,Z181,Z181⟩,(R Z1014 u28 28),Z1800,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z499,Z3944,Z499,Z499⟩,Z1187,Z2044,(R u121 Z2944 121)⟩,⟨⟨Z684,Z4016,Z684,Z684⟩,Z1392,(R u101 Z2310 101),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,Z4108,Z901,Z901⟩,Z1591,Z2587⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,(R u85 Z1060 85),Z1867,Z2797⟩,⟨⟨Z543,Z3962,Z543,Z543⟩,(R u120 Z1226 120),(R u57 Z2070 57),Z2999⟩,⟨⟨Z725,Z4034,Z725,Z725⟩,(R u21 Z1452 21),Z2346,Z3323⟩⟩,⟨⟨⟨Z87,Z3742,Z87,Z87⟩,⟨Z932,Z4128,Z932,Z932⟩,(R (R Z1632 u28 28) u64 64),Z2619⟩,⟨⟨Z401,(R Z3907 u106 106),Z401,Z401⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2895 120)⟩,⟨⟨(R Z586 u28 28),Z3980,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u121 Z1280 121),Z2188,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z776,Z4052,Z776,Z776⟩,Z1507,Z2382,Z3445⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z971,Z4153,Z971,Z971⟩,Z1712,(R u60 Z2662 60)⟩,⟨⟨Z459,Z3926,Z459,Z459⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨⟨Z622,(R Z3996 u106 106),Z622,Z622⟩,Z1352,(R u60 (R u44 Z2233 44) 60),Z3178⟩,⟨⟨Z804,Z4070,Z804,Z804⟩,Z1536,Z2417,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4092,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1565,(R u57 Z2490 57)⟩,⟨⟨Z185,Z3862,Z185,Z185⟩,Z1021,Z1811,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z512,Z3948,Z512,Z512⟩,Z1199,Z2048,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z697,Z4020,Z697,Z697⟩,Z1423,(R u101 Z2317 101),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z920,(R Z4114 u106 106),Z920,Z920⟩,Z1597,Z2591⟩,⟨⟨(R Z298 u69 69),Z3895,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1065 85),(R u37 Z1873 37),Z2824⟩,⟨⟨Z547,Z3966,Z547,Z547⟩,Z1235,(R u121 Z2106 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z747,Z4038,Z747,Z747⟩,(R u85 Z1481 85),Z2358,Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z943,Z4134,Z943,Z943⟩,(R u128 Z1645 128),Z2641⟩,⟨⟨Z405,Z3911,Z405,Z405⟩,(R u85 Z1107 85),(R u37 Z1913 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z597,Z3984,Z597,Z597⟩,(R Z1311 u28 28),Z2213,(R u57 Z3112 57)⟩,⟨⟨Z781,Z4056,Z781,Z781⟩,Z1513,Z2394,Z3488⟩⟩,⟨⟨⟨Z155,Z3817,Z155,Z155⟩,⟨Z982,Z4161,Z982,Z982⟩,Z1750,Z2677⟩,⟨⟨Z472,Z3930,Z472,Z472⟩,Z1154,(R u101 Z1986 101),(R u121 Z2932 121)⟩,⟨⟨Z648,Z4000,Z648,Z648⟩,(R Z1364 u28 28),(R u60 (R u44 Z2237 44) 60),Z3209⟩,⟨⟨Z809,Z4074,Z809,Z809⟩,Z1543,Z2424,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4100,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1571,Z2545⟩,⟨⟨Z190,Z3868,Z190,Z190⟩,Z1037,Z1818,(R Z2776 u56 56)⟩,⟨⟨Z522,Z3952,Z522,Z522⟩,(R u120 Z1215 120),Z2052,(R u57 Z2953 57)⟩,⟨⟨Z715,Z4024,Z715,Z715⟩,Z1431,Z2329,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,(R Z4118 u106 106),Z924,Z924⟩,Z1603,Z2598⟩,⟨⟨Z335,Z3899,Z335,Z335⟩,(R u85 Z1073 85),(R u101 Z1890 101),(R u120 Z2838 120)⟩,⟨⟨Z554,(R Z3970 u106 106),Z554,Z554⟩,(R u57 Z1248 57),(R u44 Z2121 44),(R u57 Z3014 57)⟩,⟨⟨Z760,Z4042,Z760,Z760⟩,(R u85 Z1490 85),Z2370,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z954,Z4140,Z954,Z954⟩,(R u37 (R u1 Z1666 1) 37),Z2645⟩,⟨⟨(R u65 Z434 65),Z3918,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),(R u101 Z1936 101),(R u57 Z2916 57)⟩,⟨⟨Z612,Z3988,Z612,Z612⟩,Z1328,(R Z2219 u108 108),(R u121 Z3132 121)⟩,⟨⟨Z787,Z4060,Z787,Z787⟩,Z1517,Z2402,Z3501⟩⟩,⟨⟨⟨Z163,Z3823,Z163,Z163⟩,Z988,(R Z1760 u106 106),(R u120 Z2685 120)⟩,⟨⟨Z479,Z3934,Z479,Z479⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨⟨Z657,Z4004,Z657,Z657⟩,Z1372,(R u60 (R u44 Z2242 44) 60),(R Z3234 u64 64)⟩,⟨⟨Z814,Z4080,Z814,Z814⟩,Z1548,Z2428,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z4104,Z896,Z896⟩,Z1583,Z2563⟩,⟨⟨Z284,Z3876,Z284,Z284⟩,Z1041,Z1851,(R u120 Z2792 120)⟩,⟨⟨Z534,Z3956,Z534,Z534⟩,Z1220,(R u120 Z2056 120),(R u121 Z2977 121)⟩,⟨⟨Z721,Z4028,Z721,Z721⟩,(R Z1442 u124 124),Z2341,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z4124,Z928,Z928⟩,(R Z1627 u28 28),Z2613⟩,⟨⟨(R Z350 u69 69),Z3903,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1895 101),Z2850⟩,⟨⟨Z558,Z3974,Z558,Z558⟩,(R u121 Z1268 121),Z2142,(R u121 Z3038 121)⟩,⟨⟨Z771,Z4048,Z771,Z771⟩,Z1501,(R Z2377 u106 106),Z3427⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z967,Z4147,Z967,Z967⟩,(R u101 (R u65 Z1692 65) 101),Z2651⟩,⟨⟨(R u65 Z443 65),Z3922,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨⟨(R Z616 u108 108),Z3992,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1338,(R u60 (R u44 Z2226 44) 60),(R u121 Z3144 121)⟩,⟨⟨Z793,Z4066,Z793,Z793⟩,Z1524,Z2412,Z3510⟩⟩,⟨⟨⟨Z176,Z3835,Z176,Z176⟩,Z996,Z1796,Z2700⟩,⟨⟨Z488,Z3940,Z488,Z488⟩,(R u85 Z1169 85),Z2009,(R u121 Z2940 121)⟩,⟨⟨(R Z669 u69 69),Z4008,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1388,(R u37 Z2278 37),(R u128 Z3240 128)⟩,⟨⟨Z818,Z4084,Z818,Z818⟩,Z1556,(R u44 Z2448 44),Z3569⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
