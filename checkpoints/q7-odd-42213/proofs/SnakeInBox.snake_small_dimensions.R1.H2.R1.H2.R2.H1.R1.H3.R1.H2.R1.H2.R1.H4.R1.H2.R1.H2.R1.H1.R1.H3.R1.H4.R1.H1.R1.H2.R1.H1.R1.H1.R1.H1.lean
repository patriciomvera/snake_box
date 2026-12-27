import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2755836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 88521223381137) (lf 125357211287616) (lf 88521223381137) (lf 88521223381137)) (lf 1035945575865450695) (lf 140202833862863)) (node (node (lf 7379454313395251101828) (lf 3408193) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 13893165199) (lf 108203214782563847118798918)) (node (node (lf 117108525670547) (lf 3178861) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 103367511432038939215052822) (lf 1007735)) (node (node (lf 120407194820755) (lf 86871887822876) (lf 120407194820755) (lf 120407194820755)) (lf 11732417495893935505438) (lf 1810525) (lf 136905708437720))) (node (node (node (lf 11074117765) (lf 3227925) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 126458065109076) (lf 95119098552453) (lf 95119098552453)) (lf 99135754527527676485861384) (lf 53332690051153)) (node (node (lf 87420906365063) (lf 3195211) (lf 87420906365063) (lf 87420906365063)) (lf 7449485359) (lf 15101206735) (lf 66527500738633)) (node (node (lf 47830433718291) (lf 3449251) (lf 47830433718291) (lf 47830433718291)) (lf 8120705049) (lf 53332287348761) (lf 2056439)) (node (node (lf 121508719763613) (lf 1294366) (lf 121508719763613) (lf 121508719763613)) (lf 8657575997) (lf 68725718491165) (lf 17114816699))) (node (node (node (lf 13355786375) (lf 3522847) (lf 13355786375) (lf 13355786375)) (node (lf 1324114368627269638) (lf 138553766936676) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1794255) (lf 1013431976714764496)) (node (node (lf 7674638256168252833928) (lf 3359063) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189333009) (lf 6107619411) (lf 15906480301)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (lf 68723839311925) (lf 136903762043093) (lf 8389566565)) (node (node (lf 105014166282395) (lf 117659019165736) (lf 105014166282395) (lf 105014166282395)) (lf 46734143692805) (lf 121510330736797) (lf 1139548161054703804))) (node (node (node (lf 92918464454791) (lf 3211569) (lf 92918464454791) (lf 92918464454791)) (lf 96768366002340) (lf 15906480269) (lf 107598678076773038304280644)) (node (node (lf 29139004465171) (lf 3490145) (lf 29139004465171) (lf 29139004465171)) (lf 106114751733905) (lf 121510599237829) (lf 140203773452463)) (node (node (lf 7969714099905612644488) (lf 139647641436176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472885) (lf 136904298930329) (lf 8523817079)) (node (node (lf 53328528777241) (lf 138550545711156) (lf 53328528777241) (lf 53328528777241)) (lf 1630279) (lf 69825498701903) (lf 1148555360443547838)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 139650862661696) (lf 123708011454621) (lf 123708011454621)) (lf 1035945575865442438) (lf 122610245099679)) (node (node (lf 42333143965709) (lf 3178821) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 8781650092566125265038) (lf 1108016365720846534)) (node (node (lf 117108525703317) (lf 3260783) (lf 117108525703317) (lf 117108525703317)) (lf 1098981675319574676) (lf 8191327264458147414166) (lf 1007715)) (node (node (lf 981886983952629915) (lf 105563585773596) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200686117051) (lf 68725718605909) (lf 16712122584))) (node (node (node (lf 13221798021) (lf 3293463) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 123159664394326) (lf 125905424130181) (lf 125905424130181)) (lf 119310502125705) (lf 106390194929471084095537184)) (node (node (lf 113811198713999) (lf 3342667) (lf 113811198713999) (lf 113811198713999)) (lf 91277957943850287122137102) (lf 14027432137) (lf 13282196222757368004648)) (node (node (lf 47830836371463) (lf 3219847) (lf 47830836371463) (lf 47830836371463)) (lf 12819341499) (lf 53332287332425) (lf 2056419)) (node (node (lf 8117414157133615939732) (lf 117658348077086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691323553) (lf 139103322218715) (lf 70926889607277))) (node (node (node (lf 13355901063) (lf 3211559) (lf 13355901063) (lf 13355901063)) (node (lf 127005338427527) (lf 139653412798566) (lf 127005338427527) (lf 127005338427527)) (lf 7315529805) (lf 1013431976446263456)) (node (node (lf 3422724115) (lf 3490135) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 14295916691) (lf 69826438291535)) (node (node (lf 2214797333) (lf 86871082516496) (lf 2214797333) (lf 2214797333)) (lf 68723570810925) (lf 123709622509721) (lf 7852433461)) (node (node (lf 8191210140627843104918) (lf 136350717116456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11953940561512800755716) (lf 8265136760400524181660) (lf 1139544861982818492))) (node (node (node (lf 110512261111943) (lf 3391797) (lf 110512261111943) (lf 110512261111943)) (lf 385069) (lf 7449747535) (lf 130307497435301)) (node (node (lf 46731190542357) (lf 3309923) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 9003002018649834406084) (lf 16040960177)) (node (node (lf 972865490711117960) (lf 98966247473176) (lf 972865490711117960) (lf 972865490711117960)) (lf 103915996946589) (lf 9150593986187843240088) (lf 8523800663)) (node (node (lf 53330676293657) (lf 1736788) (lf 53330676293657) (lf 53330676293657)) (lf 56630687948871) (lf 52232909938719) (lf 70927023841401)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 125357748158536) (lf 123708011454609) (lf 123708011454609)) (lf 40136939708425) (lf 140202699579551)) (node (node (lf 112710479126669) (lf 3293511) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 53331750395977) (lf 1108016365720617126)) (node (node (lf 99516339626117) (lf 3482023) (lf 99516339626117) (lf 99516339626117)) (lf 4362510377) (lf 9076798001593970114710) (lf 811059)) (node (node (lf 33537319477269) (lf 123155772080156) (lf 33537319477269) (lf 33537319477269)) (lf 140200551866527) (lf 68725987057749) (lf 8389615707))) (node (node (node (lf 4764803079) (lf 3522841) (lf 4764803079) (lf 4764803079)) (node (lf 810742502202318980) (lf 139652339056726) (lf 810742502202318980) (lf 810742502202318980)) (lf 7969930299079227113608) (lf 123710025212065)) (node (node (lf 44533509398543) (lf 3293521) (lf 44533509398543) (lf 44533509398543)) (lf 12819226791) (lf 15101206729) (lf 68726792429613)) (node (node (lf 118207768879251) (lf 3441021) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 48933972287513) (lf 1859763)) (node (node (lf 34636831121431) (lf 136350046027806) (lf 34636831121431) (lf 34636831121431)) (lf 106115624304800) (lf 139103053766813) (lf 114852675792889672658419772))) (node (node (node (lf 13745036271623) (lf 3522857) (lf 13745036271623) (lf 13745036271623)) (lf 1384489) (lf 14027432133) (lf 194620404039779)) (node (node (lf 10403094675) (lf 3440987) (lf 10403094675) (lf 10403094675)) (lf 12953460911) (lf 1744981) (lf 1648386740299874350)) (node (node (lf 88520954929289) (lf 105562780467216) (lf 88520954929289) (lf 88520954929289)) (lf 106115557187765) (lf 123709622493385) (lf 16712114357)) (node (node (lf 18144022470673) (lf 105565196386356) (lf 18144022470673) (lf 18144022470673)) (lf 117111478853765) (lf 9298167940976408625308) (lf 115457138711704186634747966))) (node (node (node (lf 110511187370117) (lf 3178813) (lf 110511187370117) (lf 110511187370117)) (lf 1532077) (lf 7449862223) (lf 1099004218327990436)) (node (node (lf 46731190509573) (lf 3457381) (lf 46731190509573) (lf 46731190509573)) (lf 12550824083) (lf 9003002017000365523092) (lf 130857723101360)) (node (node (lf 50029859676187) (lf 116558433779736) (lf 50029859676187) (lf 50029859676187)) (lf 9298023808194401632412) (lf 1794139) (lf 16712130775)) (node (node (lf 88521357631633) (lf 1884262) (lf 88521357631633) (lf 88521357631633)) (lf 127007486189767) (lf 105785658228184424664121374) (lf 70927023808577)))) (node (node (node (node (lf 9463472261) (lf 3244303) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 139651399532616) (lf 1351717) (lf 1351717)) (lf 99135754527527676485877828) (lf 9371954918371161129118)) (node (node (lf 918828892453732493) (lf 3424585) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 12396576851988690042896) (lf 57731273498665)) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120606761) (lf 66526426882133) (lf 2056437)) (node (node (lf 88521223397525) (lf 138548935098396) (lf 88521223397525) (lf 88521223397525)) (lf 1581121) (lf 68725987057693) (lf 17114833147))) (node (node (node (lf 2617434119) (lf 3440925) (lf 2617434119) (lf 2617434119)) (node (lf 25841275035655) (lf 138553498501216) (lf 25841275035655) (lf 25841275035655)) (lf 972891882211803272) (lf 123709890961617)) (node (node (lf 7674566190327676371080) (lf 3424597) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 1728595) (lf 15906676941)) (node (node (lf 118208171532435) (lf 3383707) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311931) (lf 66526963769369) (lf 8389599349)) (node (node (lf 86441664369572614550798350) (lf 1376296) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1613893) (lf 139103322218701) (lf 114852675792886373586534460))) (node (node (node (lf 40133852274697) (lf 3260715) (lf 40133852274697) (lf 40133852274697)) (lf 92919941079177) (lf 15906480325) (lf 59930162520133)) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (lf 11879686313) (lf 102762974726248130400632852) (lf 17114718415)) (node (node (lf 119307817394325) (lf 125353990062096) (lf 119307817394325) (lf 119307817394325)) (lf 139100906021045) (lf 119311307448473) (lf 16443547861)) (node (node (lf 53328528793625) (lf 123157382692916) (lf 53328528793625) (lf 53328528793625)) (lf 125908377182341) (lf 53332690034719) (lf 115457101795695841518534718))) (node (node (node (lf 110512261177481) (lf 3309887) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 16040730831) (lf 61029942616135)) (node (node (lf 86321931657363) (lf 3424615) (lf 86321931657363) (lf 86321931657363)) (lf 4094074901) (lf 103367511432038939215151174) (lf 974965)) (node (node (lf 120407194837147) (lf 126454038577176) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956079) (lf 14967087323) (lf 1144050661371723990)) (node (node (lf 106113677910169) (lf 109964048269376) (lf 106113677910169) (lf 106113677910169)) (lf 127007083520135) (lf 123710025195679) (lf 70926889394241))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 126456722931776) (lf 106113677893785) (lf 106113677893785)) (lf 963883583378350214) (lf 123710025097375)) (node (node (lf 1155085) (lf 3506497) (lf 1155085) (lf 1155085)) (lf 4094009357) (lf 16040845519) (lf 108203214782563847118798886)) (node (node (lf 117110136283283) (lf 3309933) (lf 117110136283283) (lf 117110136283283)) (lf 134702859460773) (lf 122610110881991) (lf 974947)) (node (node (lf 120409073901723) (lf 92369446043676) (lf 120409073901723) (lf 120409073901723)) (lf 11732696719620923932702) (lf 53332555817045) (lf 16712122612))) (node (node (node (lf 13221601413) (lf 3326229) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 136353669906516) (lf 125905692598437) (lf 125905692598437)) (lf 119310502125765) (lf 53332689952801)) (node (node (lf 113809185431687) (lf 3244363) (lf 113809185431687) (lf 113809185431687)) (lf 4228243495) (lf 123709085573265) (lf 66527500738601)) (node (node (lf 47830836387863) (lf 3506553) (lf 47830836387863) (lf 47830836387863)) (lf 8120508441) (lf 66526426882121) (lf 2023651)) (node (node (lf 103914386137229) (lf 105563719991326) (lf 103914386137229) (lf 103914386137229)) (lf 8657575969) (lf 105181121531399715726917660) (lf 16846119099))) (node (node (node (lf 11208351879) (lf 3244321) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 139653278580836) (lf 96218610196615) (lf 96218610196615)) (lf 14631420108) (lf 8302034753247350751392)) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 5839151123) (lf 139104127590573)) (node (node (lf 18143619768341) (lf 3539327) (lf 18143619768341) (lf 18143619768341)) (lf 35738221912093) (lf 119311441764505) (lf 8389566549)) (node (node (lf 87421577519247) (lf 123156577386536) (lf 87421577519247) (lf 87421577519247)) (lf 55530236715013) (lf 139103053717661) (lf 1139548161054572732))) (node (node (node (lf 110510650499207) (lf 3227955) (lf 110510650499207) (lf 110510650499207)) (lf 92919873962120) (lf 1695823) (lf 107598678076773038304280612)) (node (node (lf 46731190509587) (lf 3514795) (lf 46731190509587) (lf 46731190509587)) (lf 12953460905) (lf 121510599237781) (lf 140203773255855)) (node (node (lf 972865490711134356) (lf 85772107743256) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557073053) (lf 136903761928345) (lf 8121147495)) (node (node (lf 53328528777233) (lf 139650057355316) (lf 53328528777233) (lf 53328528777233)) (lf 47834058006599) (lf 53332689936415) (lf 1148555359906676926)))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 116561655005256) (lf 106113677861009) (lf 106113677861009)) (lf 1646665) (lf 140202699612319)) (node (node (lf 86321394720901) (lf 3227973) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 1712209) (lf 1108016365720846502)) (node (node (lf 99516071190661) (lf 3285391) (lf 99516071190661) (lf 99516071190661)) (lf 1098977826827436180) (lf 9076798002144061571222) (lf 1007699)) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (lf 106115691307167) (lf 51133398294557) (lf 16712106200))) (node (node (node (lf 7231862348606289805445) (lf 3326231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 126458199326806) (lf 99517413499013) (lf 99517413499013)) (lf 119311039013061) (lf 106390194929471084095471648)) (node (node (lf 783713206245908614) (lf 3391821) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879702695) (lf 114912724066449) (lf 13282196222757233557544)) (node (node (lf 10256524826167014998022) (lf 3375485) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12685107355) (lf 66526963769429) (lf 2056403)) (node (node (lf 8117414157133615890572) (lf 123155906297886) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557105825) (lf 123709890977949) (lf 68727732019293))) (node (node (node (lf 13356032135) (lf 3227943) (lf 13356032135) (lf 13356032135)) (node (lf 95668787273862) (lf 138555109113976) (lf 95668787273862) (lf 95668787273862)) (lf 6241755205) (lf 1013430876934635680)) (node (node (lf 1812127763) (lf 3539287) (lf 1812127763) (lf 1812127763)) (lf 97318524493969) (lf 14698602707) (lf 69826438291503)) (node (node (lf 84628054144109948558278664) (lf 92368640737296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570810909) (lf 136903762043081) (lf 16980582645)) (node (node (lf 8191210140077751713934) (lf 138549740404776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 117111747322053) (lf 9298167940976811344028) (lf 2089087))) (node (node (node (lf 84122371432581) (lf 3424565) (lf 84122371432581) (lf 84122371432581)) (lf 483375) (lf 6375989319) (lf 1099008066820260036)) (node (node (lf 46730922074117) (lf 3342691) (lf 46730922074117) (lf 46730922074117)) (lf 1378133375302656018) (lf 8117540287063797563540) (lf 15906513073)) (node (node (lf 1269787) (lf 1245208) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 9150562459341049888920) (lf 7986798679)) (node (node (lf 53330676293649) (lf 1753174) (lf 53330676293649) (lf 53330676293649)) (lf 56630687883271) (lf 69825364418639) (lf 70927023841377)))) (node (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 7084274890716363292816) (lf 126457259802696) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 57729796874311) (lf 140202699514015)) (node (node (lf 95118293049477) (lf 3342663) (lf 95118293049477) (lf 95118293049477)) (lf 15906218149) (lf 44535388905489) (lf 9076870067985174806694)) (node (node (lf 117108525670533) (lf 3359091) (lf 117108525670533) (lf 117108525670533)) (lf 4362510361) (lf 1777753) (lf 679987)) (node (node (lf 33537050976269) (lf 125354795368476) (lf 33537050976269) (lf 33537050976269)) (lf 140200551768223) (lf 53332555767837) (lf 8389615675))) (node (node (node (lf 1543626759) (lf 3244315) (lf 1543626759) (lf 1543626759)) (node (lf 1026915284316102788) (lf 125359358771296) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 936859236700815496) (lf 123710025179345)) (node (node (lf 82208726765350394861289480) (lf 3342673) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11745419407) (lf 14027399313) (lf 1639370194458083372)) (node (node (lf 87421443301511) (lf 3506557) (lf 87421443301511) (lf 87421443301511)) (lf 16845889723) (lf 66526426865689) (lf 1728691)) (node (node (lf 34636696870935) (lf 138549069316126) (lf 34636696870935) (lf 34636696870935)) (lf 869299194305052832) (lf 123709890928845) (lf 114852675792889672658288700))) (node (node (node (lf 40133852209159) (lf 3162411) (lf 40133852209159) (lf 40133852209159)) (lf 22542605918217) (lf 14832771277) (lf 15504023779)) (node (node (lf 12013707411) (lf 3178845) (lf 12013707411) (lf 12013707411)) (lf 11879702673) (lf 51132995510293) (lf 17114718439)) (node (node (lf 119307817394327) (lf 109960827043856) (lf 119307817394327) (lf 119307817394327)) (lf 106115557187741) (lf 136904298930389) (lf 16980549861)) (node (node (lf 35736342749213) (lf 109963242962996) (lf 35736342749213) (lf 35736342749213)) (lf 125907571875973) (lf 1826911) (lf 115457138711704186634616894))) (node (node (node (lf 110512261111941) (lf 3326269) (lf 110512261111941) (lf 110512261111941)) (lf 1532079) (lf 7449731087) (lf 9003074083391570215076)) (node (node (lf 46732801187861) (lf 3506533) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 9003002018649834291348) (lf 130857723101360)) (node (node (lf 10404369013426366930962) (lf 117657945423896) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9298010295745849426076) (lf 6376104027) (lf 17114783975)) (node (node (lf 106113677910173) (lf 2031736) (lf 106113677910173) (lf 106113677910173)) (lf 113812943986823) (lf 105785658223678075989245982) (lf 70927023611969)))) (node (node (node (node (lf 10000343173) (lf 3326223) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404677) (lf 117661971955796) (lf 55528357404677) (lf 55528357404677)) (lf 99135164195684672269221896) (lf 9371954918370892693662)) (node (node (lf 918828892453707908) (lf 3457353) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 12396644407632502292496) (lf 66527500755017)) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8120606745) (lf 48934106603545) (lf 2007267)) (node (node (lf 103914654638235) (lf 139648446742556) (lf 103914654638235) (lf 103914654638235)) (lf 35738356260897) (lf 68725718556749) (lf 16980599003))) (node (node (node (lf 4764917767) (lf 3522845) (lf 4764917767) (lf 4764917767)) (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 181425459019852) (lf 123709890961569)) (node (node (lf 7674638247921714299016) (lf 3473749) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 5839167571) (lf 15906676909)) (node (node (lf 118208171532423) (lf 3408255) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860085) (lf 66526426767385) (lf 8121131109)) (node (node (lf 86441664369572614550765582) (lf 105564391079976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 46734412161093) (lf 123709890863261) (lf 139105067180253))) (node (node (node (lf 40134926016521) (lf 3309867) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824393) (lf 13758931085) (lf 59930162520101)) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 102762974708232082422267924) (lf 17114718383)) (node (node (lf 119307280490633) (lf 126453501706256) (lf 119307280490633) (lf 119307280490633)) (lf 139100906021021) (lf 136903762026649) (lf 16443547829)) (node (node (lf 53328528793617) (lf 125356405981236) (lf 53328528793617) (lf 53328528793617)) (lf 954875284611965060) (lf 53332690001999) (lf 140203773386943))) (node (node (node (lf 110512261243017) (lf 3326271) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 14027448463) (lf 61029942616103)) (node (node (lf 99516071190675) (lf 3457383) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 103366625961301253300994070) (lf 1007733)) (node (node (lf 102814874558611) (lf 136349643374616) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956063) (lf 16846135515) (lf 2039929)) (node (node (lf 123705863954585) (lf 116561118134336) (lf 123705863954585) (lf 123705863954585)) (lf 127008023109831) (lf 123710025162959) (lf 70926620958785))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 123705863938201) (lf 136352327729216) (lf 123705863938201) (lf 123705863938201)) (lf 1035941177416278150) (lf 140202833862815)) (node (node (lf 15944059559941) (lf 3522881) (lf 15944059559941) (lf 15944059559941)) (lf 7315365933) (lf 14966972559) (lf 108203214755541699262988326)) (node (node (lf 86321931657349) (lf 3211631) (lf 86321931657349) (lf 86321931657349)) (lf 846776247694688404) (lf 135804653068439) (lf 974931)) (node (node (lf 837756402579759250) (lf 98966515908636) (lf 837756402579759250) (lf 837756402579759250)) (lf 11732696719620923834398) (lf 68725987057755) (lf 136905708437720))) (node (node (node (lf 11074183301) (lf 3211543) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 138552693194836) (lf 99517145063557) (lf 99517145063557)) (lf 119311039013063) (lf 106390194929471084095537232)) (node (node (lf 96217938927759) (lf 3260747) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 14027448465) (lf 57731139051561)) (node (node (lf 47830433718279) (lf 3539321) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 48934106505241) (lf 2023635)) (node (node (lf 6936696433977169445004) (lf 109961766567966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 96718788228421268288176160) (lf 105181121517887267174711324) (lf 1144052860663316666))) (node (node (node (lf 13355835527) (lf 3326241) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 5436448837) (lf 1013431976714764448)) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (lf 35737416605713) (lf 14430150867) (lf 1135037413527748780)) (node (node (lf 1677910037) (lf 83572547584016) (lf 1677910037) (lf 1677910037)) (lf 68723839311917) (lf 123709622509769) (lf 8389566517)) (node (node (lf 122608365592727) (lf 125355600674856) (lf 122608365592727) (lf 122608365592727)) (lf 55531042086981) (lf 139103053652125) (lf 1139548160517701820))) (node (node (node (lf 92919001325703) (lf 3309875) (lf 92919001325703) (lf 92919001325703)) (lf 96768366002312) (lf 5436465223) (lf 107598678058756990325784612)) (node (node (lf 46732801122323) (lf 3539297) (lf 46732801122323) (lf 46732801122323)) (lf 11879653521) (lf 119311307415701) (lf 1144045712428351662)) (node (node (lf 972861642219094152) (lf 86871619387416) (lf 972861642219094152) (lf 972861642219094152)) (lf 139101174472877) (lf 9150593986187843240136) (lf 8121147479)) (node (node (lf 53330676293661) (lf 1572928) (lf 53330676293661) (lf 53330676293661)) (lf 56630687899719) (lf 69825498701855) (lf 1148553160883421374)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 117661166649416) (lf 123705863905425) (lf 123705863905425)) (lf 44535120453701) (lf 140202699579599)) (node (node (lf 95117487743109) (lf 3211591) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 53331750412361) (lf 1071983720075411622)) (node (node (lf 117108257235077) (lf 3309935) (lf 117108257235077) (lf 117108257235077)) (lf 9002857884217955877012) (lf 9076770979996205891734) (lf 1007667)) (node (node (lf 33537319477275) (lf 116558702215196) (lf 33537319477275) (lf 33537319477275)) (lf 140200686117039) (lf 68725718605853) (lf 2056315))) (node (node (node (lf 1105927) (lf 3375385) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 136353804124246) (lf 125906229502117) (lf 125906229502117)) (lf 119311039013001) (lf 106390194929471083827036192)) (node (node (lf 927837190414786694) (lf 3178833) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 15101206733) (lf 1941613)) (node (node (lf 10256777027746147745798) (lf 3391869) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 16845873339) (lf 53332287332377) (lf 2056371)) (node (node (lf 1302559) (lf 125354929586206) (lf 1302559) (lf 1302559)) (lf 869299194305052832) (lf 139103053766869) (lf 70926889361469))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 126455515512999) (lf 139654620758136) (lf 126455515512999) (lf 126455515512999)) (lf 7315497029) (lf 1859683)) (node (node (lf 3422740499) (lf 3359067) (lf 3422740499) (lf 3422740499)) (lf 11879702697) (lf 14430134419) (lf 1648386740300070990)) (node (node (lf 88520954929301) (lf 98965710602256) (lf 88520954929301) (lf 88520954929301)) (lf 68723570745373) (lf 119311441666201) (lf 16712114405)) (node (node (lf 1318945) (lf 139649252048936) (lf 1318945) (lf 1318945)) (lf 125907840344261) (lf 9298167940976811278492) (lf 69827243663423))) (node (node (node (lf 92918464454789) (lf 3506485) (lf 92918464454789) (lf 92918464454789)) (lf 163831125229612) (lf 7449731143) (lf 1099008066820260004)) (node (node (lf 46732801155093) (lf 3375461) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 9003002018649834406036) (lf 15973843152)) (node (node (lf 17044376608787) (lf 105563317338136) (lf 17044376608787) (lf 17044376608787)) (lf 139100905971869) (lf 9150593986187843141784) (lf 17114800375)) (node (node (lf 87045020344130017658339344) (lf 1835104) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12027736546106405347334) (lf 52232641437727) (lf 70927023841345)))) (node (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 136352864600136) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 57729796874309) (lf 8265145767599913156766)) (node (node (lf 918820095555379332) (lf 3375433) (lf 918820095555379332) (lf 918820095555379332)) (lf 12684992653) (lf 53331750395921) (lf 66527500755045)) (node (node (lf 117110136348821) (lf 3391859) (lf 117110136348821) (lf 117110136348821)) (lf 8120705077) (lf 53332287348821) (lf 111830139851395718072385586)) (node (node (lf 85837127663781805736280084) (lf 126454307012636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 864796144299262110) (lf 68725987057741) (lf 8523833435))) (node (node (node (lf 2617368583) (lf 3277083) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682631049348) (lf 126458870415456) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 972888033719779464) (lf 123710025179297)) (node (node (lf 82209907429028706310520840) (lf 3375445) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16040452263) (lf 15101206673) (lf 1639378441399271468)) (node (node (lf 118208171548823) (lf 3539325) (lf 118208171548823) (lf 118208171548823)) (lf 9224227824150620029082) (lf 66526963769417) (lf 9224480056518695862450)) (node (node (lf 34636696838159) (lf 139648580960286) (lf 34636696838159) (lf 34636696838159)) (lf 106115624206496) (lf 139103322218709) (lf 114852675792889672121417788))) (node (node (node (lf 40134925950983) (lf 3195179) (lf 40134925950983) (lf 40134925950983)) (lf 89464347790445215167578120) (lf 15906513101) (lf 15436906723)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 102762974726248130400632900) (lf 16040911055)) (node (node (lf 119307280507017) (lf 116557896908816) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472891) (lf 123709622493337) (lf 16980549845)) (node (node (lf 53328528793629) (lf 116560312827956) (lf 53328528793629) (lf 53328528793629)) (lf 125908377247941) (lf 53332690034775) (lf 115457138711704186097745982))) (node (node (node (lf 92919001391241) (lf 3211583) (lf 92919001391241) (lf 92919001391241)) (lf 12483674284) (lf 14027448519) (lf 1099008066820014244)) (node (node (lf 46732801122309) (lf 3359079) (lf 46732801122309) (lf 46732801122309)) (lf 3557187621) (lf 1761367) (lf 15973613744)) (node (node (lf 87421711769747) (lf 123155503644696) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 6376087579) (lf 17114783959)) (node (node (lf 123705863954589) (lf 2064508) (lf 123705863954589) (lf 123705863954589)) (lf 127008023060679) (lf 123710025195735) (lf 70926889590881)))) (node (node (node (node (lf 11074084997) (lf 3522833) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599370608644) (lf 123159530176596) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 99135754527523827993837576) (lf 9371950412022486253726)) (node (node (lf 9961593105863934074886) (lf 3490121) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433647) (lf 123709085573321) (lf 66527500754985)) (node (node (lf 7822230220957683957892) (lf 3408249) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362412057) (lf 53332287348809) (lf 2007251)) (node (node (lf 121508719730843) (lf 92369580261406) (lf 121508719730843) (lf 121508719730843)) (lf 8657575999) (lf 51132995575837) (lf 16980598971))) (node (node (node (lf 10134560903) (lf 3359007) (lf 10134560903) (lf 10134560903)) (node (lf 56627600613383) (lf 126459138850916) (lf 56627600613383) (lf 56627600613383)) (lf 1695949) (lf 123709890896033)) (node (node (lf 7674638256168252850316) (lf 3490133) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 6107603027) (lf 16980484301)) (node (node (lf 711652314142883974) (lf 3441023) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570860061) (lf 123709622509781) (lf 8121131093)) (node (node (lf 88521357615255) (lf 109962437656616) (lf 88521357615255) (lf 88521357615255)) (lf 55530505183301) (lf 139103322218653) (lf 139104127525053))) (node (node (node (lf 40134926082057) (lf 3326251) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 15906611405) (lf 59930430971973)) (node (node (lf 1220629) (lf 3408225) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 102762974726246480931749908) (lf 16040714415)) (node (node (lf 119307817394313) (lf 136349106503696) (lf 119307817394313) (lf 119307817394313)) (lf 106115557138605) (lf 136904298930377) (lf 16443416757)) (node (node (lf 53330676293663) (lf 126455917625396) (lf 53330676293663) (lf 53330676293663)) (lf 1026932878649892996) (lf 69825498701911) (lf 1148555360443678942))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 14966972615) (lf 61029808365639)) (node (node (lf 117108257235091) (lf 3506535) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025196665124454420) (lf 103367511432038939215151126) (lf 958563)) (node (node (lf 120407060603027) (lf 138548666662936) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705567) (lf 14832853147) (lf 8658034793)) (node (node (lf 106113677910161) (lf 117660629778496) (lf 106113677910161) (lf 106113677910161)) (lf 118211393151111) (lf 140202833862871) (lf 3162371))))) (node (node (node (node (node (lf 141838207991812) (lf 3293443) (lf 141838207991812) (lf 141838207991812)) (node (lf 106113677893777) (lf 138551351017536) (lf 106113677893777) (lf 106113677893777)) (lf 1035945575462789254) (lf 140202699612375)) (node (node (lf 24740957921293) (lf 3547567) (lf 24740957921293) (lf 24740957921293)) (lf 11879686309) (lf 16040714383) (lf 131407143297191)) (node (node (lf 99516339658901) (lf 3244399) (lf 99516339658901) (lf 99516339658901)) (lf 1098981675319574692) (lf 9076798002144061571270) (lf 974899)) (node (node (lf 981871590655615122) (lf 1277980) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405471) (lf 53332555816989) (lf 136905708437720))) (node (node (node (lf 13221666949) (lf 3227927) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 139652204838996) (lf 125906229469349) (lf 125906229469349)) (lf 114912455614601) (lf 106389051217826615441096736)) (node (node (lf 113810124972175) (lf 3293515) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 123709085556937) (lf 66527500509225)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (lf 4228341811) (lf 66526426882073) (lf 2023603)) (node (node (lf 8117288054694580748428) (lf 116558836432926) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691421857) (lf 123709890978005) (lf 2072701))) (node (node (node (lf 11208417415) (lf 3326245) (lf 11208417415) (lf 11208417415)) (node (lf 127004935774343) (lf 138553901154406) (lf 127004935774343) (lf 127004935774343)) (lf 6241787981) (lf 1013431976714698912)) (node (node (lf 1812111379) (lf 3473751) (lf 1812111379) (lf 1812111379)) (lf 11215841098488869093392) (lf 14698586323) (lf 1957999)) (node (node (lf 1677910025) (lf 85771570872336) (lf 1677910025) (lf 1677910025)) (lf 68723839311901) (lf 136904298930391) (lf 7852564565)) (node (node (lf 8191075032088930599054) (lf 126455112319016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 55531042021381) (lf 9298167940976811344076) (lf 9335178535360133824700))) (node (node (node (lf 110511187370119) (lf 3326259) (lf 110511187370119) (lf 110511187370119)) (lf 96768365985928) (lf 6376005711) (lf 107598678076773038304034852)) (node (node (lf 29139004497941) (lf 3228003) (lf 29139004497941) (lf 29139004497941)) (lf 12953460881) (lf 121510330671253) (lf 16040960209)) (node (node (lf 972865490711134344) (lf 92369177608216) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472861) (lf 8265118743802991411352) (lf 8523800679)) (node (node (lf 53328528744465) (lf 1638472) (lf 53328528744465) (lf 53328528744465)) (lf 47833655336967) (lf 69825364451415) (lf 9408965512754617893054)))) (node (node (node (node (lf 9798992004) (lf 3416479) (lf 9798992004) (lf 9798992004)) (node (lf 123708011454617) (lf 123158724870216) (lf 123708011454617) (lf 123708011454617)) (lf 48933166964805) (lf 122609976598687)) (node (node (lf 95118293082253) (lf 3227975) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 53331750412305) (lf 1108012517094375590)) (node (node (lf 117110136316053) (lf 3342703) (lf 117110136316053) (lf 117110136316053)) (lf 1098981675319459988) (lf 9076798002144061472918) (lf 811091)) (node (node (lf 51129237069845) (lf 117658213859356) (lf 51129237069845) (lf 51129237069845)) (lf 140200686117023) (lf 53332555767885) (lf 8523849851))) (node (node (node (lf 1543577607) (lf 3408153) (lf 1543577607) (lf 1543577607)) (node (lf 125906229436549) (lf 138552827412566) (lf 125906229436549) (lf 125906229436549)) (lf 972891882211819716) (lf 106390194929469984315408416)) (node (node (lf 927837191354310790) (lf 3211601) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 14027432081) (lf 68726792429645)) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (lf 12819325107) (lf 66526426865737) (lf 1859795)) (node (node (lf 34636831121435) (lf 126454441230366) (lf 34636831121435) (lf 34636831121435)) (lf 106115624304816) (lf 121510733455517) (lf 114852675792889672658419804))) (node (node (node (lf 1122313) (lf 3326247) (lf 1122313) (lf 1122313)) (node (lf 126455515504774) (lf 139654889193596) (lf 126455515504774) (lf 126455515504774)) (lf 100344827939109294114897932) (lf 6913040483)) (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 14698569875) (lf 1648378493358686254)) (node (node (lf 84122774184073) (lf 1179664) (lf 84122774184073) (lf 84122774184073)) (lf 95507501207548606221221916) (lf 136903762043033) (lf 16712114389)) (node (node (lf 18144022470681) (lf 1474612) (lf 18144022470681) (lf 18144022470681)) (lf 125908377215173) (lf 9298154428528259072156) (lf 115457138711704186634747998))) (node (node (node (lf 92919001325701) (lf 3522869) (lf 92919001325701) (lf 92919001325701)) (lf 1433773) (lf 5302181903) (lf 1062975421309026468)) (node (node (lf 29139004465157) (lf 3391845) (lf 29139004465157) (lf 29139004465157)) (lf 12148170899) (lf 9002984002601856041108) (lf 15973843120)) (node (node (lf 32437673631771) (lf 109961363914776) (lf 32437673631771) (lf 32437673631771)) (lf 139100905906333) (lf 9150593986187708924056) (lf 16712130791)) (node (node (lf 88521357631641) (lf 1867876) (lf 88521357631641) (lf 88521357631641)) (lf 118211393167559) (lf 69825364418591) (lf 70927023808609)))) (node (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 138551887888456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 57729259970569) (lf 9371954918371161194654)) (node (node (lf 918828891648401540) (lf 3408201) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 53331750363153) (lf 57731273498697)) (node (node (lf 117110136283269) (lf 3506547) (lf 117110136283269) (lf 117110136283269)) (lf 3557105689) (lf 48934106603593) (lf 2023669)) (node (node (lf 85837127663781805736230924) (lf 136349911810076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1144019321196232862) (lf 53332555702301) (lf 8523833403))) (node (node (node (lf 4764852231) (lf 3326235) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (lf 972891882211819656) (lf 123710025113761)) (node (node (lf 6493974569610265067656) (lf 3391829) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 8265082710607389065360) (lf 16980484325)) (node (node (lf 118207768879239) (lf 3359103) (lf 118207768879239) (lf 118207768879239)) (lf 1548349) (lf 53332287234073) (lf 2007157)) (node (node (lf 86441664369572614550798358) (lf 98967321215016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115489988768) (lf 123709890928797) (lf 114852565098911132447113276))) (node (node (node (lf 40133852209157) (lf 3244331) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824421) (lf 14832738501) (lf 1876069)) (node (node (lf 14161207443) (lf 3211615) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 102762089264516544363790356) (lf 16040911023)) (node (node (lf 88520954912905) (lf 123154966773776) (lf 88520954912905) (lf 88520954912905)) (lf 103916399665309) (lf 136903762026697) (lf 16980549813)) (node (node (lf 18144022437905) (lf 117659824472116) (lf 18144022437905) (lf 18144022437905)) (lf 125907840311429) (lf 69825498701915) (lf 115457138711701987074490430))) (node (node (node (lf 110511187435657) (lf 3244351) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 14966989007) (lf 1892455)) (node (node (lf 83417800140907063963435012) (lf 3408231) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 29140480991253) (lf 52232641372183) (lf 15839396016)) (node (node (lf 102815008792731) (lf 125354526933016) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956091) (lf 104576584825608357357961242) (lf 16577781975)) (node (node (lf 88521357598865) (lf 2080894) (lf 88521357598865) (lf 88521357598865)) (lf 118210990497927) (lf 140202833862875) (lf 70926889590849)))) (node (node (node (node (lf 13221568645) (lf 3178773) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 125358553464916) (lf 99517413531813) (lf 99517413531813)) (lf 99135754527527676485877768) (lf 1843297)) (node (node (lf 9961593105864873598982) (lf 3162443) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228259887) (lf 14027448521) (lf 57731273269289)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (lf 8120705065) (lf 66526963769431) (lf 2007219)) (node (node (lf 121506840682645) (lf 98966650126366) (lf 121506840682645) (lf 121506840682645)) (lf 4362575905) (lf 68725718556701) (lf 17114816731))) (node (node (node (lf 11208302727) (lf 3440927) (lf 11208302727) (lf 11208302727)) (node (lf 1324083581899038726) (lf 136354743648356) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 1794253) (lf 123709622460577)) (node (node (lf 7674638256168252850312) (lf 3539285) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 5704933395) (lf 16980484269)) (node (node (lf 963857191810515078) (lf 3473791) (lf 963857191810515078) (lf 963857191810515078)) (lf 35738221977645) (lf 119311441764553) (lf 8121131061)) (node (node (lf 88521357615247) (lf 116559507521576) (lf 88521357615247) (lf 88521357615247)) (lf 55531042054213) (lf 139103053717709) (lf 1139548161054703836))) (node (node (node (lf 84122371432583) (lf 3522863) (lf 84122371432583) (lf 84122371432583)) (lf 792726454291169416) (lf 14832738445) (lf 59930162274341)) (node (node (lf 46730922074131) (lf 3440993) (lf 46730922074131) (lf 46730922074131)) (lf 11879686289) (lf 102762974726248130400518164) (lf 140203773452495)) (node (node (lf 720660063086346376) (lf 138548129792016) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557138589) (lf 123709622395033) (lf 2023543)) (node (node (lf 18143888220177) (lf 136351522422836) (lf 18143888220177) (lf 18143888220177)) (lf 1026937276964839556) (lf 53332690001951) (lf 1148555360443678910))) (node (node (node (lf 7379382255801213173892) (lf 3375425) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009381) (lf 16040714439) (lf 61029808136231)) (node (node (lf 99516339626131) (lf 3260777) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995749) (lf 103367511405016791359471638) (lf 958547)) (node (node (lf 102815008776339) (lf 139648178307096) (lf 102815008776339) (lf 102815008776339)) (lf 69823216607263) (lf 9224371956933029675162) (lf 113643749955258445950943320)) (node (node (lf 123708011454623) (lf 123158187999296) (lf 123708011454623) (lf 123708011454623)) (lf 127008023044231) (lf 123710025162911) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x282a528c31f1371 0x13e2529c5350a56 0x27b252ac3e50a3a 0x13e252bc9eb0a3e) (w 0x287252cc3e90bb6 0x28a252dca1b0a3e 0x296e52d852b0a32 0xc3a52ec06b001d)) (q (w 0x894182c3050e3e 0x1e3c3e94a5f8222 0x298e25d84fc94c3 0x29961c4838d04e9) (w 0x299e382870b0fa5 0x29a60338071001d 0x13ea535c92f11dd 0x1f1227dc5010e0a))) (q (q (w 0x13ea280c7c90e32 0xc223e2c5df0a42 0x183428347c986be 0x24e44604a6d8eea) (w 0x24b2538c89514df 0x29d646e8a73925e 0x165453bc6290f5e 0x1c6c33a4a798d5e)) (q (w 0x28c05d466f8cde 0x1f72051c4430136 0xf7233ac7250e56 0x13a427686b7004e) (w 0x131c3aa879b0f7e 0x664068818494f7 0x29f6537882c8333 0x13ae279871d09d5)))) (q (q (q (w 0x1d543df872b09d9 0x1d543cc87be89e7 0x12ec28b84d894ff 0x2a0e3ba850a9503) (w 0x42c0074a85826a 0x24e449b4a8781f6 0x1f4c545c92b1513 0x1e3c3b485ef0f66)) (q (w 0x4bc099800e951b 0x1424392850e951f 0x143e2fd83ef0a13 0x13ba548c7170611) (w 0x2a5608b8a9387a2 0x276a3e2c1230f89 0x1efa54bc9e10d6e 0x7ec0b34a998e42))) (q (q (w 0xe1c1c582749537 0x2a7e0fc8166953b 0x282a550c64f0d01 0x288a551c55b0ac6) (w 0x2a8e5518a150ab2 0x25ec4b7855712e1 0x15845074aa39546 0x157c50a4aa58ac6)) (q (w 0x25d2552caa5146e 0x2a944bd896f0aba 0x24dc49c891a954b 0x2aa63cc87c2954f) (w 0x22d2555c10f09d9 0x1e22556c8c11272 0x22823c5c78b0e2e 0x7e44d54aaf9252))))) (q (q (q (q (w 0x2ace0b38ab1841e 0x2aa255ac4b10c81 0x2ae61b08ab78eae 0x24dc55dc93911b5) (w 0x136a55fc62d157b 0x146427c8ac1955a 0x1c52561c4bb0e7a 0x1e02489c8171226)) (q (w 0x147c3164ac58e9e 0x1fc43e94ac78ff6 0x2ace55989fe9593 0x2acc10781fb1345) (w 0xfdc0264ab382ce 0x23ec48888c69597 0x2b3e3878664959b 0x2374568c92f116d))) (q (q (w 0x2b5635b866a95a7 0x2b5e4fc855913f5 0x13e455dcabb1181 0x238647188e095b3) (w 0x1e1256dc3f50a19 0x248445c4add8e96 0x65c26e883915bf 0x2b8640989409073)) (q (w 0x14ac26f8ad30c4d 0xf2c2744ae38e7a 0x2b9e3cc87c095cb 0x9d2555c75d1555) (w 0xfdc2844ae9843e 0x279c2ac89e895d7 0x2b0e3b28ac295db 0x4aa577c2031301)))) (q (q (q (w 0x43c4c64af1904a 0xb5413a4af3930a 0x274c2b189de95eb 0x2be61e584ea95ef) (w 0x71a57dc2e3076d 0x12c43254afd83de 0x262c2af899095ff 0x1db43b88a309603)) (q (w 0x273c08789e89607 0x277c0878a22960b 0x2c263848664960f 0x20a2585c6b70a01) (w 0x1cb43e048099012 0x1d5451148298e3e 0xb8c3774b0d8e96 0x216c46c88a6961f))) (q (q (w 0x9d2588c26d0876 0x2c4e1aa83650db6 0x283458ac7710f09 0x1d444e94b17942a) (w 0xbbc1844b19942a 0x3a58ec1031637 0xb8c1d74b1f8206 0x2c8e1fb800e9643)) (q (w 0x1bba592c21f0609 0x2ca635b8b278db6 0x1d5c595c3610f85 0x135c37f84de965b) (w 0x7e41c783b489af 0x9b4406885c965f 0x2cc626284ec90bb 0x1f0a599c04b04c5)))))) (q (q (q (q (q (w 0x293259ac36d0eae 0x1e7413a4b378ed2 0x2a163088a849673 0x2752413c919104d) (w 0x275657981070212 0x2bce21a8451086d 0x9d2415c80d1055 0x24bc4344b3b850e)) (q (w 0x2cf635e850090d3 0x158c51645c58b8a 0x153c5064b3f8a9a 0x22ea506cb3f142a) (w 0x136c59fc8f11222 0x2b4c3174b418cca 0x170408084ea9687 0xdb41844b458796))) (q (q (w 0x2d0e5a184de968f 0x27425a4c8e31179 0x99a5a5c9d9041e 0x80c4ff4b4d85c6) (w 0x7bc4d54b4f840a 0x1ab42804b51840a 0x2d56490891e96a7 0x2baa5abcad11239)) (q (w 0x17fc2844b598bea 0x23d649c88f496b7 0x1bb25aec7950fa5 0x1e6c2bf4b5f8d6e) (w 0x2d8e2dc864096c3 0x9b25b2c6b70ddd 0x1db43c2485b90b6 0xca4158839696cf)))) (q (q (q (w 0x2dae123826496d3 0x1b925b6c5bd1669 0x115c2214b6f88fe 0x192c23e857916e3) (w 0x5f42bf4b738c92 0x2d5c3bf417d899e 0xb5410f826696eb 0x2de617183b496ef)) (q (w 0x2dee35f82d90ded 0x24dc5beca6709f9 0x18b446d88171182 0x4c400749378a3e) (w 0x5a25c0c13716ff 0x1bba5c1c203020e 0x24da5c2c2670526 0xb8c13249378bba))) (q (q (w 0x80c1b383b6970f 0x2e2e49089309713 0x1eca58fc117163d 0x15ec39a4b8d8b32) (w 0x2e462e08af8971f 0x1eca5c9c3d909dd 0x14a44f44b958e02 0x14a44b84b9793ce)) (q (w 0x144c3c54b9992de 0x2e7608281689737 0x1cd25cfc3cf0ce1 0x12a421c4ba18f46) (w 0x1e1a5d2c3cb1747 0x24125d3c74f0aae 0x2ea6367843b155e 0x24f45d5c9211189))))) (q (q (q (q (w 0x2ebe4908898975b 0x2ece20f8bb191be 0x1e643ee4bb58c5a 0x2ee648c8802976f) (w 0x9d25ddc00710ae 0x228a5dec35906d6 0x2ee621d80071772 0x1eca5dfc6ad0f61)) (q (w 0x1eca5e0c80f125a 0x2f163178bc394ea 0x228a5e3c92b0f61 0x177427c4bc99232) (w 0x225a5e6c7691797 0x9d25e7c8b7125e 0x1f4a1adc35b06de 0x2034405436f957a))) (q (q (w 0x203617780da9017 0x23bc26a870f0cc1 0x19aa477c80f116e 0x29bc4954bd18772) (w 0x232647188c897a7 0x1f4a58dc0ff1635 0x29825eac3750f1a 0x24f431487b30736)) (q (w 0x205c40888db1256 0x1da427c88c1118a 0x16443a1878f0976 0x2f5e3cd87348737) (w 0x1d242c980f309b1 0x2f6e3b7878297b3 0x18ba5eec7510f05 0x1ab45874bdf94ea)))) (q (q (q (w 0x140e281878a961f 0x2f863c187190fba 0x18a25f1c74b0f05 0x1d444e74ad995b2) (w 0x1dbc5f3c78317cb 0x28041df89f897d3 0x2fb6569862897d7 0x27940f487f90c51)) (q (w 0x27ac3e289a1071e 0x205c40788c111ba 0x1f162c888b5116e 0x13645f7c4bb13d5) (w 0x16443a183e10f8a 0x2fa428180ed0ba6 0x1c643c145039736 0x140c5f4c7df0f8b))) (q (q (w 0x140e4b586870ede 0x1bbc23a86c10885 0x1f143ee4bf18dea 0x140e343876f0a06) (w 0x18a25f9c6c10dd9 0xa343764bc39786 0x2aec3144bf58dea 0x1d3c2a0878097ef)) (q (w 0x1bb45fa86c48f03 0x1e2c3a6842517f3 0x1854201843f0f06 0x1f1402587dd08fa) (w 0x9d45f9844297f7 0x182c201878b084a 0xe443e287dd08fa 0x12c30f82b117f6))))))) (q (q (q (q (q (q (w 0x1dbc5f484f50f4e 0x1d3c50d47c58d0e 0x9d25f4c78317c2 0x1f145f44bf38f42) (w 0x140e343876f0a06 0x22723e2c4750de9 0x2054418489d91c6 0xed41b18a9c91c7)) (q (w 0x27a25f4c1f3076e 0x2fee3b787830e9e 0xefc4f583f513cd 0x2ff626c84d70976) (w 0x20444988b0f0f5d 0x1fac3c78bfd1172 0xc4c4fb89ef13ca 0x2c3e2c8874301da))) (q (q (w 0xefc4eb83f51631 0x2ff626c84d70976 0x1d443a68b0f139d 0x2e6c343876f0f06) (w 0x2ffe1df84d4961f 0x18ba600c0e91309 0x2b7c4984c038916 0xee43d784d7180b)) (q (w 0x1d0c33686710d5a 0x1ecc38584d8980f 0x20444098931117a 0x1a409c86b10da) (w 0x204a401c8051006 0x22e426c48058e86 0x1d3433548139022 0x2c3c18b89cc90d7)))) (q (q (q (w 0x30265fd896b0a06 0x1da426c8aad1795 0xaac1d74c0b8976 0xc5c4b54c0d8562) (w 0x304624586ec981f 0x122c4a581e70c5d 0x26ec37786ed05ce 0x1ecc3d783410d5a)) (q (w 0x203c40888dd1262 0xefc26b88b71172 0x22e607685910e86 0x27144ddc74d0f05) (w 0x27041fa89bd1172 0x1fac3c78c0b181e 0x1dbc1f080ed1812 0x16443a18b9b0d0e))) (q (q (w 0x25ac2818bfb161e 0x27063b789ba9173 0x1a945fe8bcf0839 0x26dc4ed805d077e) (w 0x2ff61f0877b0ea2 0x1bbc37a84550d89 0x27045fe87829813 0x16443a18b9b0ede)) (q (w 0x25ac2818bfb161e 0x5246014bfd9172 0x237c3d786ad0dda 0x22644078811125a) (w 0x1e3c1df841d112e 0x276c02e86a50fd6 0x1d443a689b713c6 0x1dbc1f08bfd0f06))))) (q (q (q (q (w 0x16443a18b9b0d0e 0x25ac2818bfb161e 0x52431448119172 0x2f2c460881711b6) (w 0x12ec3b485dd1816 0x278c1fa87eb13ae 0xf843bd87511632 0x1e0c2c887431736)) (q (w 0x140c5fd88b91022 0x276a0a4c96b0ede 0x243a281c9d3077e 0xefc4f3481190ba) (w 0x11343d7481793de 0x22e624586f09133 0x2142587c0ed139d 0xc4c4e74851902a))) (q (q (w 0x2f2e177800e9633 0x21ba5fdc24504e9 0x2eec136486f902a 0x2ff65d8862e9777) (w 0x136242bc85704d9 0x304e3d78c03980a 0x10ea60ac7090cc1 0xd4413a48a39146)) (q (w 0x199410c8304982f 0xda41ab82749833 0x306e38587b286d3 0x203c45b892d09aa) (w 0x30663878c18925b 0x1e7c30581790afd 0x30763b78be282f3 0x19b260fc5931685)))) (q (q (q (w 0x29ac44b4c218d6e 0x309614783089847 0x226a58ccb1913c9 0x3b4600489b9222) (w 0x203c45b84d69803 0x309e361866c901f 0x30a60f481e11311 0x20ba615c70d0fa5)) (q (w 0x1ff4003482f95a2 0x30744fa47fd8ffe 0x13620a4c1490fff 0x164c3144c2d8b26) (w 0x30c60f08628985f 0x13621cdc5dd0735 0xc744dc482f905e 0x2fdc5e64c3393ca))) (q (q (w 0x205445f4c358bba 0x30de3cc87de902b 0x261a61cc4bb1799 0x48c4d04c3b8b26) (w 0x1b3c1bb8810987b 0x30fe3e787d3054e 0x19c2620c01f001d 0x5d40d44c4387b2)) (q (w 0x311e2e98a82988b 0x312627d8abb0c59 0x36a625c3d909d5 0xe443f34c4d82ea) (w 0x1d242c98c0a989f 0x156c5624c5181e6 0x314e03a80be958b 0x1e2a62ac5c309d9)))))) (q (q (q (q (q (w 0x1d2c4fa4c578ac6 0x198c59f84d898b3 0xd2c0ea8bc298b7 0x20443674c5d8e8a) (w 0x317e23482a71023 0x1f3c53082850676 0x24f43d787b30c4a 0x24e4490892b11b6)) (q (w 0x1da461c88c1118a 0x31862c8878f0e8a 0x3182631c4c50a15 0x13c0af4c618bba) (w 0x2abc46b4c65823e 0x313a2f9c5f30876 0x1ec0b44aaf8f42 0x319e08f84fe989f))) (q (q (w 0x305a634c7510f0d 0xa3c1b84c1786ba 0x314e1728c5298d7 0x100c21e847517f1) (w 0x1e243a6854f0ac6 0x1a1c025876f0f06 0x5263ff87a70292 0x27b23ffc5610f15)) (q (w 0x1f7423e84030aba 0x1e0c3c48be10e32 0x524343804b0ede 0x301426a468793ee) (w 0x2f861df87898f72 0x23b2636c4c509dd 0xdec3e94c6f9272 0x30143d94c718bde)))) (q (q (q (w 0xd2c079859f1502 0x11543774c738e8a 0xacc0574c758dea 0x31e6143823298ef) (w 0xedc1d781ff072d 0x8cc143826f04e2 0x1e2a63dc309004a 0x1c243ec4c7d8aba)) (q (w 0x17bc27d4c7f8d02 0x1a02640c52507ca 0x110a641c4ff0e1e 0x16cc2d38c858942) (w 0xb3c60b4c878c8a 0x261a644c3b50762 0x8240a58c8b81d2 0x167c5404c8d839a))) (q (q (w 0x2992648c0e9191f 0xd7c1d883b705b6 0x32563b687829927 0x151c58a4c9793ee) (w 0x7fc61e8c8c962b 0x20c440a8c90991b 0x14941048c8d130e 0xa1c18348158e86)) (q (w 0x20c614687c10e5a 0x73c6408a7d0295 0xec454e89a10246 0xa4c4c3878b0c76) (w 0xc2418385bd01ba 0x14941b087c10f86 0x27dc3a88b1513d6 0x26840eb894e94fb))))) (q (q (q (q (w 0xa4c54e82e70296 0xec41db886b01ba 0x261c1af8309060e 0x107464883b9102e) (w 0x24e44168895116a 0x14943b584ff1182 0x20543a184bb07ca 0x279c3a88b1513d6)) (q (w 0x31ec1168a9c912b 0xed2646c3070762 0xe2e1c58c9985a2 0x48c4d08c8d182e) (w 0x2c544f58815112a 0x52a40ac9e70ea2 0x29405f489581ba 0x326e2cf84d8991b))) (q (q (w 0x5be0b781711621 0x32763a785530f09 0x1082570cae114c1 0x2b3c26d4bcf979e) (w 0xc1264fc747077e 0x1432650c3b7050e 0x1362651c5110c6a 0x3242652ca63155a)) (q (w 0xd8c13a4c918e86 0xb741db435386a6 0x20be417814a994f 0x1eca654c74709b5) (w 0x8cc1834c039806 0xeda655c27105da 0x1d4464a4cad8412 0x273c658c9f7195f)))) (q (q (q (w 0x32ce191831713e6 0xedc65ac2dd14c9 0x31ee63d8306996f 0x1a7c53e881513e9) (w 0x27c44f489e700ba 0x1c9c3b785530aba 0x1e0c3c587210e46 0x23da40ac75104a2)) (q (w 0x20544e74a7d925e 0x1f2c191831713e6 0x1b243658b10902b 0x32ee25884389973) (w 0x107240ac8151965 0x20546194a7194e2 0xfc0b3481584a2 0x2a0455684fe9867))) (q (q (w 0x12ec3b583e50a2e 0x5a400e830a9967 0x15844b54cbd8216 0xb4460b4cbf8f16) (w 0x330e1da83b11983 0x192a653c35d194d 0x30143db4cc5894e 0x1982664c4dd198f)) (q (w 0x1ab43e04ccb967e 0xedc16e8a9c999b 0x244447d4ccf8762 0x29f653e88b691f7) (w 0x1e12668c4a10c91 0x17ec3244cd397ca 0x16ac3224cd58942 0x205465f4cd78bea)))))))) (q (q (q (q (q (q (q (w 0x293c2f789b299b3 0x24444784a2f945e 0x59c00d816291e3 0x336e3a687869223) (w 0xc2c184832918d5 0x3376083830498d7 0x2a7466fc2ab0769 0x2a72670c35d182e)) (q (w 0x338e1d883b705b6 0x2a7416780a50579 0x338c1ae8c1719c2 0x305c16d83b6814b) (w 0x3386644838d14ca 0x1cb41844ce58422 0x374674c7c319cf 0x33ae26a84db0b02))) (q (q (w 0x8643968ccd0ccd 0xd4a666c30f0612 0x2e2c48f4ced85a2 0x1fa448fc77f0f66) (w 0x246a5c5c7390f1e 0x1dfc27d8cef94de 0x2e2a678c52307ca 0x33ce3b085190b3e)) (q (w 0x13f2553caa70efd 0x12ec677c77f19de 0x5dc19a4cf58a32 0x1fa45538a6099ef) (w 0x14f46314cf98ec2 0x6c00e830498c7 0x205640a896a99f7 0x2d5e3bf8b5709b1)))) (q (q (q (w 0x33f6353869d1425 0x33fe39c873d1449 0x15545c5859f13d1 0x279a680c7610a26) (w 0x2e2c5c0852f00e2 0x1d84679859f13d6 0xbbc62084ee9a07 0x11c1254c418e66)) (q (w 0x32d44fb4d058562 0x24bc48e877f0fd2 0x1cf42cf8a81116e 0x1adc3e04cb58eca) (w 0x34261998cab1a0f 0x27a2685c5ef19f1 0x2fbe2aa854917de 0x1994637cc6f1181))) (q (q (w 0x193c1f283bf09fe 0xa1c06e83049a1b 0x29941ae83b7196a 0x205c116830e996b) (w 0x22dc64d84d501ba 0x24744d0892f153a 0x33e419b877f0bde 0x32d44fb8d010fd2)) (q (w 0xdd4289820f0b3e 0x1cf42af89e70eca 0x31ea687c55513d2 0x9d417683331a0e) (w 0xedc65b82ad1062 0x261c68789f506c2 0xab459d4333841e 0xbb463dc3b71677))))) (q (q (q (q (w 0x41c65bc309061e 0x279c353833306be 0xcce2af820f04a2 0xc3a687c0410d1d) (w 0xc3e1ae83b7050e 0x330a199c33313e5 0xcce5f78333041e 0x27aa5f7c20f0769)) (q (w 0x33d2199c5490666 0x43c2774cf58eca 0x344e35b82329a23 0x1f041db8307051a) (w 0x2b8268ac20f06c2 0x27dc45e85ef0fd2 0xa1c4c38a651936 0xc1c1db80dd020e))) (q (q (w 0x1d7c393873d196e 0x22f61ba85190976 0x167c4fb87e91519 0xd7c1ae898714ca) (w 0x22f41ba873d066e 0x34544fa8cc3041e 0x2a3c5c089a113d6 0x1c9c65e872104a2)) (q (w 0x342413a48bd841e 0xedc08582ad1062 0x27d41b083b1196e 0x2f2a570c251041e) (w 0x34261848bcb99f6 0xd7c0838b83007a 0xc2c65e82329a2b 0x27a43ae8c419882)))) (q (q (q (w 0xd7c1ae89871a06 0x32f601e814f066e 0x173a64cca651931 0x192c218857908ae) (w 0xc1a681c4b10c92 0x1a3a68bc71b0e62 0x31e41824d198ee6 0x347636987dc9a37)) (q (w 0x347e38d87310615 0x34863ae84c51a21 0x1f7a691c45d0d89 0x33ec68d4d25855e) (w 0x347c3384d1b876e 0x1d6c00e801f1a4f 0x34ae25886f49a53 0x2f437984610135))) (q (q (w 0xae46958081096a 0x34b616883b5056e 0x5ba405c80b000d 0x7440ca8197010e) (w 0x5be2fa8508810f 0xb441da82b90de5 0x34c62fe85089a5f 0x34ce32987770d1d)) (q (w 0x108269accd913e5 0x340c4f3881700b6 0x34de3d389ef0d46 0x279c3f086a71969) (w 0x34dc3ad8d03117a 0x173c672879f129e 0x19144fb848b08a6 0x298c2e985ef0c92)))))) (q (q (q (q (q (w 0x22dc49788971186 0x1d9428c84bb1936 0x2a3c02489eb1342 0x43c5828a871702) (w 0x47c4c380dd0216 0xbcc0b38b8302d2 0x22f639c87a7041e 0x305c65e8c9913ed)) (q (w 0x83c0b18d1b06ba 0x33e453289f6997b 0xec41db837505ba 0x173c22e8d2f182e) (w 0x192432585d30af2 0x24bc44b84210916 0x205c29784df116e 0x261c534859f13ce))) (q (q (w 0x32f406e810701f6 0x1ce43d3820f09a2 0xf462044df809e 0x2c143ae8163061e) (w 0x27bc35184df13d2 0x22f410782f304a2 0x34246968c1689bf 0xc3c01e8d151a52)) (q (w 0x22f4107825102c6 0xec2187c4df0eb6 0x2e2c67c833706ea 0x34c42e989f70ec2) (w 0x330a26fc7390a12 0x1dfc3f489f7196a 0x2a0445b892f123a 0x14bc26f89eb0eca)))) (q (q (q (w 0x167c02089e70d4e 0x2a1c0a7898714d2 0x37408380fb160a 0x83c17988bd061e) (w 0xabc5f7430f8e72 0x34044fb8cb50fbe 0xcdc1af8c17130e 0x15544f48513041e)) (q (w 0x157c4f3854913d6 0x27dc68589a089bf 0xdd439c8a65153a 0x137c1d883b705ba) (w 0x279c38b87190d4e 0x15242af833313d6 0x83c69a830f0a26 0x1d5c4fa430f99b2))) (q (q (w 0x31c2187c30f15c2 0xdec54643338ed2 0x167c3d944df8fda 0x13540c781b6916f) (w 0x248445a883f09b6 0x13f446088c51272 0x1d1c25d8517077e 0x22f63278682907f)) (q (w 0x12ec28c8b751935 0x309418548c18e7a 0x2a062fe8a82918b 0x2a0e4f9831f13c9) (w 0x2409f4a8d861e 0x1e2c5464ae18016 0x23063b288c0951b 0xd1c2cf874309bd))))) (q (q (q (q (w 0x22164438884984b 0xf94620c64f0d09 0x31c45d684fc996b 0x1da43c787ed0bde) (w 0x32d63b58cb4975b 0x32f63c787ed0f65 0xc3c54685611505 0x2a365f987de861f)) (q (w 0xc2c27783cf0465 0x340654e83b499cb 0xc3c40a4d0383fe 0x34004811a861f) (w 0x23e649088f8902b 0x1ce428c84bb1935 0x33d639e8cf49243 0x9d2684c2af17e5))) (q (q (w 0x33e2685c36506aa 0x3cc64d4cf98e72 0x9cc1b94d158e92 0x194c3444d1b84de) (w 0x329625d8ca49a53 0x13e2696c01f09dd 0x221c4204d2f87ca 0x273c18c89f29083)) (q (w 0xc3e1878cd91a63 0x33664b4832313bd 0x336418c831712f5 0x2cde3b28b3699b3) (w 0x261a638c78f18e1 0x2fca69ac9f5068e 0x34de3f287e10db6 0xf2421d8bc91115)))) (q (q (q (w 0x2f2639486729117 0x2fcc13a83910fc1 0xd8465b83b09a73 0x1f8c39087e4996f) (w 0x1f96177813e8fc7 0x8ca69dc5ef14c1 0x31da010c0210522 0x151428742918086)) (q (w 0x1e063b887808a1f 0x1f2263bc5431a41 0x1c9c54847c9820e 0x34860348b6a9523) (w 0x309a5cfc759173d 0x145461c4c278ea6 0x310e3ac8c429873 0x32d2688c75d1a21))) (q (q (w 0x1dac52a4cb58d2e 0x29663b58a5894ab 0x3202564c7611591 0x1d0c64d4c818246) (w 0x31c63b48c709937 0x2e2a418c36b1061 0x1da469d4b8b8ec2 0x2e1616c8b849a77)) (q (w 0xe6a605c5151815 0x7f4671439b8a2a 0x29e63a08a7899c7 0x318249bc765126d) (w 0x166462e4c618a2a 0x304e3a18c1298bb 0x31fa678c76b19e1 0x7f40524c7f8ece))))))) (q (q (q (q (q (q (w 0x33ae3ab8cea814b 0x3432666c7571999 0x201c0034d0d8ed6 0x1e4008006900f) (w 0x9b2400c85304d9 0x2164136485390aa 0xaa642f82a884db 0xbaa42ac86305d5)) (q (w 0x219c175485990ca 0x217e44f843a85d7 0x10ea431c8a10875 0x229c21d4865914a) (w 0x10ee454843a90cf 0x15da227c8ab089d 0x233c2bb489f919a 0x15de46885769143))) (q (q (w 0x1942452c8e70ca1 0x23a432848a791d6 0x22a648a87148ca3 0x20f238ac9170e29) (w 0x24e444f483d9272 0x113e497844e913f 0x22a2450c92f1141 0x221c41d48a9925e)) (q (w 0x2076443881c9077 0x2002154c8870551 0x249c42f4801924e 0x1e494800690bf) (w 0x218a429c92910a5 0x246441048639252 0x212e48c884a9043 0x2152443c919111d)))) (q (q (q (w 0x246445248559232 0x22964858908911f 0x9b2455c90b11fd 0x242c432426d9216) (w 0x224646c889090cb 0x201a458c8d91161 0x2364433480791b2 0x21ee43e887a90cf)) (q (w 0x211a40dc87d1035 0x21f441b484790fa 0x213e43e884e906f 0x21ca411c87d1045) (w 0x21f4422487390fa 0xbae43e82ea908b 0x20c243ec7ed18e1 0x1fcc1cd48318eae))) (q (q (w 0x233628a8c508737 0x24da467c43f14f5 0x1fac63048d18fde 0x239e34d8cf091b3) (w 0x3432051c0090145 0x1b6422148e98d2e 0x1ab433948eb8cea 0x180422148ff8f72)) (q (w 0x131c35e88eb1213 0x1d542da84ed09e6 0x242e1e8800e91d7 0x16d427684eb0992) (w 0x1a8c50849158eaa 0xf3c21c49178d4e 0x8ca493c4b11233 0x24a618588c5003a))))) (q (q (q (q (w 0x24be25883d30871 0x19b417686bb06e1 0x1d6c68f83050616 0x17dc4844937844e) (w 0x23141b883089273 0xc2a53dc72d0f42 0x3a628c22705de 0x31c607e8c61821a)) (q (w 0x287a678c4b1086d 0x273a686c73d0e76 0x1b4c3774d3d862a 0x1f8415c83949a7f) (w 0x200a6a0c799176e 0x13f427d84c307ce 0x224249844e9a87 0x124e35785a1077a))) (q (q (w 0x168652183bf1431 0xc2a6a2c37b13ed 0x1a845214d47844a 0x1a844d24d499432) (w 0x1a844f34d4b935a 0x1a845054d4d93de 0x14645314d4f943e 0x1c6453d4d518eca)) (q (w 0x1ce439d8a4094f7 0x355625086409aa7 0x13240074d578c02 0x1cec39f89da9ab3) (w 0x274c35089da9ab7 0xf1c04288389abb 0xa2468448398e8e 0x357e1c683b49a13)))) (q (q (q (w 0x13c26b0c52d1445 0x941834d638772 0x32ae65582ed1acb 0xec441882ad04ea) (w 0x6aa418ccb7076e 0x2ee2010c3050042 0x135a6b3c4bf097a 0x2ff42104d6981d2)) (q (w 0x135406e8c1897fb 0x2b44535874709ae 0x35ae2e985109833 0x14043e1828d1671) (w 0x35b63cc87e09673 0x20c61b087571061 0xc2401282930465 0x14043e1872d060e))) (q (q (w 0xbb465583089adf 0xb6c16782749957 0x35c61ba83ac859f 0x14325aec5d716b9) (w 0x17643144d738e56 0x35de013811a9aeb 0x1f726bcc2ed19ed 0x36a6bdc6c70ba6)) (q (w 0xbbc6bec4cd0272 0x261a6bfc0ff02ea 0x18a26c0c94f040e 0x160c2eb8b5d157a) (w 0x36162c184d49b07 0x361e2c185d70c51 0xe126c4c7751ad9 0x2682135c38304d6)))))) (q (q (q (q (q (w 0x35d21c1c9f7071e 0x299c26c43858b06 0x237446d8ad11512 0x181c2214d8b8c52) (w 0x363e32c89129b1b 0x36226c8c79d0f85 0x13b26c9c611071e 0xfbc5364d95822a)) (q (w 0x36662d684429b2f 0x13b26cdc5bf15c9 0x24fc3e74d9d822e 0x28404780b6927f) (w 0x36861be87d29b3f 0x18ba575c13b15d5 0x21c41a74da38b22 0x183e307850890e3))) (q (q (w 0xcf46d2c7930f65 0x36a61e884389b4f 0x1f5a54ac75d1529 0x1bca14fc29f0542) (w 0x29946c44dab8d8e 0x36be35f8a649b5b 0x1ad642f89010d69 0x1264456c85f1159)) (q (w 0x1ddc1fa85069b63 0x131429f850a9b67 0xc9c42a88569b6b 0x36de15a8bbc90ab) (w 0x23ba13cc2790f71 0x36926dcc6af078a 0x30543d74dbb8672 0x1a126dec6af088a)))) (q (q (q (w 0xf146b34dbf8076 0x1a026b3c4d909ae 0x3706235847188e2 0x370e1b0835f1331) (w 0x1bd201cc0391b7d 0x193c3304dbf8da6 0x371e35f8a9c9b8b 0x3726186872d0f85)) (q (w 0x372e1bb87971591 0x1a226e4c7571b91 0x373e3698dcd87ea 0x37463b1864f0071) (w 0x10ca6e9c6111341 0x1d8c6204dd58966 0x375e35687be9883 0x27da60acc150f61))) (q (q (w 0xa40074dd39ba6 0x376e24b84209bb3 0x9e26eec6bf0465 0x14fc56d427984fa) (w 0x1b4c3484ddf898a 0x8643334de18eea 0x111422488ee9bc7 0x1fec3fa8a069bcb)) (q (w 0x37a6173894e9bcf 0x17326f5c7970fa1 0x2eda6f6c4ef08ae 0x1afc5734def8db2) (w 0x37ce3ab836b1be3 0x37d643389030d65 0x2eea6fbc6ad0ded 0xdb455b4df9868a))))) (q (q (q (q (w 0x18b45d884209bf7 0x144439786889763 0x1f9a6fec3f50da6 0x37f43448d050e52) (w 0xfd43bb86d31bc2 0x40c4628ce48fcf 0x339654a875d05de 0x13525d9cbb30c5d)) (q (w 0x1c043ea4d05897a 0x299469b47d58fae 0xb445328a8c8faf 0xf0c20e4a8d85ba) (w 0x378648686ce8787 0x36ca6fec6ad1b55 0xeba6d9c53f098a 0x380619b8dff86ea))) (q (q (w 0x110a701c3f5086d 0x32aa702c49f0952 0x115c1ee4e07865a 0x40c704c4ed09de) (w 0x1e743e04e0b8016 0x2edc15c8d389c1b 0x1a42707cdf31b12 0x1afc3e04e118dae)) (q (w 0x4f2709c275177a 0x142c70ac5070092 0x38661dc841c9c2f 0x1fac70dc78f1785) (w 0x2dc42774e1d8bca 0x1ca43444b7189da 0xe4c69b4e1f8fba 0x17842eb88a29c43)))) (q (q (q (w 0x164c0748d8a9c47 0x361625e8d849c4b 0x29464482b9182d 0x18a2052c1fd19c6) (w 0x16643144e278b22 0xb7416882749c53 0x38b66f98a649c57 0x46a717c72d0615)) (q (w 0x16444fa4e31833e 0x38d61ff850c9c67 0x38de60c83371259 0x26d44c08c931291) (w 0x38e617383b69927 0x2a5271dc3ef0885 0xf7c21a4e3d898a 0xad41254e3f95e6))) (q (q (w 0x10da125c68f0d12 0x10ba031c0630966 0x10ba720c437003e 0x40c2774e4387be) (w 0x391e56984d89c8b 0x35941844e498c52 0x392e01e84309acb 0x261a726c6c71179)) (q (w 0x393e2c08593166a 0x1f3a728c4cd001d 0x1f3a729c629157a 0x1b645fc4e558f1e) (w 0x396636d87de9caf 0x29fe35e85bf14fd 0x396e36d83930fbd 0x397608a83690611))))))))) (q (q (q (q (q (q (q (q (w 0x1f046b28ddd060d 0x376a6eec7210e4e 0x1abc3304ddb80b2 0x9d21dec741077a) (w 0x2abc72fc2d9059a 0x11641ee4e618de2 0x37066e0862c9cc7 0x1352730c6d31cc1)) (q (w 0x1a02732c8f31692 0x3704733c46908ca 0x284045800e9b83 0x1b42050c0bf0182) (w 0x1d0471b4e69920a 0x39ae36986f09c6f 0x141a2f1c5e30c59 0x1dd46e74e6d8c0e))) (q (q (w 0xf1c07584d69b9f 0x39c639e8ca49cdf 0x247e382870b123d 0x237c3808b550efd) (w 0x1a2a739c6291786 0x1db43e586890d0e 0x39d623f84048d0f 0x1e163b8854f0f09)) (q (w 0x172e2e8843f0b95 0x18a42e8c8e11245 0x39e608783089cef 0x18b273dc5570f15) (w 0x6404d4e7d892e 0x2d1a00cc0bd017e 0x2d1e3938717020e 0x2b2617c52b185d)))) (q (q (q (w 0x2b60e481c7056e 0x10220e3c4810811 0x12ec5ab4e7f88fa 0x19c0074b578a32) (w 0x1c408581689d03 0x29941ae8ca09d07 0x32de3ab8cb69943 0x344a742c6b70f7d)) (q (w 0x1dfa689c7c10526 0x16d42754e878d36 0x3a2e3a98e849d13 0x2d243bf89331729) (w 0x33225cacad1123a 0x1372664c7090e1e 0x198438588f31692 0x1ede3a08cc90f6e))) (q (q (w 0x2a32746c52f0efd 0x1072546c7730da6 0x12b42214e8f877e 0x343e01f8d0e9d23) (w 0x13f253aca750c55 0x198255dc6291576 0xd2c7394e938d5a 0x2b9a74ac73f0b32)) (q (w 0x1b6c68583af0dd2 0x1e3c62e46e9986e 0x2f0449d4c5d8bca 0xd2c530878f1783) (w 0x1afc2804e978b32 0x3a6e2e8877e9d33 0x31a274ec06b02d1 0x11f42024e9f8ee2))))) (q (q (q (q (w 0x4cc0b34ea18a16 0x3a963a887849d47 0x329c753ca650761 0x3aae74d8c2e9d53) (w 0x3ab64de869b138d 0x3abe0b1803d02d1 0x3ac65e1870b1575 0xf22674c36d19d1)) (q (w 0x1ee21e4c7fd1112 0x2314119488997be 0x1d741844bdf8616 0x1aec116866c9d67) (w 0x1a240a4868a9d6b 0x2ffe3a38bfe9d6f 0x19b275cca55155a 0x1da45304ebb8ca6))) (q (q (w 0x389e2968e269d7b 0x298a75fc4c50a19 0x38b43744ec18ed6 0x3b1635688b89d87) (w 0x13ea6b4c3bf1ad1 0x1db44dd4ec787ca 0x3b2e1b786289d93 0x202a766c2810d69)) (q (w 0x350c767c121024a 0x1e0a6a1c8a30876 0x2a663a686b71532 0x232420f814709f5) (w 0x1da46524ed1913a 0x3b562a587869da7 0xec43f182af06a5 0x3b5e5f481f3071e)))) (q (q (q (w 0x1a5c76cc3bf1681 0xeba76dc7470c9e 0xf3c2744edd85a2 0x23d46414edf8aa2) (w 0x17bc6524c8394de 0x3b8e2da85009dc3 0x136a772c4b10ded 0x51c27f4ccb9996)) (q (w 0x22ec537889b083a 0x51e25d84db116a 0x135a6b4c5311ad1 0x1922773c529077e) (w 0x3bae2a28ee98962 0xedc1d883311675 0x3bb632987349677 0x3bbe274802709d9))) (q (q (w 0x2e72778c20f0c89 0xbbc6ec4ef380de 0x191a77ac3050612 0x7943144ef78916) (w 0x14542ee87f30b26 0x3bee36d87e29df3 0x190277ec5551555 0x13aa77fc4b10a8a)) (q (w 0x24ba780c11307a2 0x12c4321492f80e2 0x1b7c1f886889e07 0x89c1824f058ee6) (w 0x34763b98d1c9e0f 0x3c2626285431509 0x39826e6c7771b99 0x18043f14e618ee6)))))) (q (q (q (q (q (w 0x32f2786c6d91e17 0x1d4c6834f0f868e 0x2cee59d83049e23 0x2ff2789c75b18a1) (w 0x1ddc2864bfd892e 0x3c5e14982309e2b 0x2e2278cc3670a01 0xb8c5974f1b85c6)) (q (w 0x3c7e0fc81629e3b 0x2b6a790c07b02c9 0xd9c3e14adb8eee 0x2b9a792c7531e47) (w 0xf3c2774f278d6e 0x1b6430987e29e53 0x390e7208e429e57 0x3b9425885450d7a))) (q (q (w 0x1e641b287c09e5b 0x1432361c6c30ea6 0x1862797c50b08fa 0x3cc6285850d08fa) (w 0x3cce0fb807502bd 0x3cd6276845709dd 0x13b279bc2e504c9 0xb940604ded9bda)) (q (w 0x3cee1fd8a6c9e73 0x1e1a79ec7510611 0x1242854f3f8ede 0x7340dc4f418a0e) (w 0xff61fe85089e87 0x14327a2c13b0a21 0x12b43254f47808e 0x3d2e1b68cea9e93)))) (q (q (q (w 0x1e0c38d86d30d0d 0x1af41ee46878ede 0x158c3c34f4d8d6e 0x3d4603282649e9f) (w 0x366a794c7591e51 0x131429f8d9b8eaa 0x1d540848c549ea7 0x3d56262854318ab)) (q (w 0x3b0a7abca9d0759 0x127c21c4ec38eae 0x18a27adc3df1eb3 0x18927aec581039a) (w 0x7643144f5f8916 0x3d8e1fc84349ec3 0xfe432982471a31 0x1c843958f409a33))) (q (q (w 0x3d9e2ff8aea9ecb 0x3da625383cd0861 0x3c1a775c5fd1dd5 0xb8c37b4f6b86be) (w 0x3dbe1b08afa9edb 0x3ec17784cd01b5 0x2d642214f718262 0x17f43204b598a1e)) (q (w 0x3dd626484ec9ee7 0xb3413082b10769 0x383635b8e0c9eef 0xff27bcc2ad0de5) (w 0x3dee2fd83fd826e 0x4dc1fb8f6916b1 0x13247944b5980ce 0x3df632986709ed3))))) (q (q (q (q (w 0xeda5b0c5f516c1 0x1e7c2bf4f7f85c2 0x11e43f14f818bee 0x1cac3df4f8388ee) (w 0x1ddc1fa86909f0b 0x3e2610786489f0f 0x2b6a7c5c4cb1e81 0x152c74f4adb899a)) (q (w 0x24a603d89289d3f 0x1e2a7c6c7991e21 0x2440604f8f8ace 0xdb478844af895e) (w 0x127c37a4f918f32 0x3e5636e86ee9f27 0x10c27cbc3f1086d 0x4345c94f9988ee))) (q (q (w 0x3e6e2ef86289727 0x10142834f9d83aa 0x173422085791f3f 0x177c56c4fa19e6a) (w 0x3e967c186f29f47 0x3e9e10181070351 0x2cc25bacb7509a9 0x142a598c10f0a86)) (q (w 0x1cbc3354fa98996 0x1d6c07d8c509f57 0x19c478b866a98a3 0x3da278bc71d0e5e) (w 0x1cf47464f6981fa 0x3eb635d866e9d1b 0x3ebe3a987991d09 0x375a7d8c2a50da1)))) (q (q (q (w 0x22a26ebc6610b02 0x1ec21c4fb385ee 0x16d43aa84e89f6b 0x43c3ae830a9f6f) (w 0x7c01381649f73 0x3ef621f86189f77 0x157c7dfc07b02cd 0x24a649481649f83)) (q (w 0x19b26f7c6011bdd 0x13943384fc38d76 0x390422c83de89cb 0x128472b4fc5885e) (w 0xe446bc4e57887a 0x35e613a8bf306d2 0x39427e3c2df05a6 0x1ddc284850b07fe))) (q (q (w 0x3e4082800e9ca3 0x89c17683069f93 0x3f361f48c389f97 0x99257ac2c915e9) (w 0x2b727e7c245059a 0x10227e8c76f0ac6 0x10bc21c847f0082 0x9c27383de9fa7)) (q (w 0x2f640ea8bec9fab 0x1dcc3444bed8b26 0xf94129841c9faf 0x1ddc6ef4fd9996a) (w 0x1b4c3b986909bbf 0x16443c78a769fb7 0x8c27eec7430fd6 0xdb44c44fdf8052))))))) (q (q (q (q (q (q (w 0x99c15582629fc3 0x1a14152823e9fc7 0x1e3c7294fe58d02 0xc4c4b54fe78b22) (w 0x39407a880a9fd3 0x3fb62c8892c9fd7 0x203626481031019 0x2d862d484cb16c1)) (q (w 0xa5c7f7c32904e9 0x18a27f8c7c30f7e 0x97a7f9c7fb0a3e 0x39b27fac0250036) (w 0x2e32736c7750996 0x1eca5c6c78f0696 0x15640b44ff78692 0x18b27fdc07b1ff3))) (q (q (w 0x15927fec49703b6 0x3ffe0af816300ee 0xfb2572c5b315c9 0x12ec474500188ca) (w 0x32d456684fa91d3 0xd1c5e1500387ca 0x179431450058b32 0x40262ad8d10a00f)) (q (w 0x351e3ae81171a8d 0x36a71ec53f1c79 0x156454a500b8e3a 0x403e1fa8d32a01b) (w 0x2cc2808c6bd15cd 0xc2a809c7570b6a 0x83c57d50158e66 0xd84590501786c2)))) (q (q (q (w 0x406e0fc83b0a033 0x3ca280ec76f1589 0x30da80fc4c50a7e 0x1062810c6d30ee6) (w 0x11641ed5023889a 0x409e06e8c06a04b 0x3ee2814c76d1589 0x1f3a815cac50e4e)) (q (w 0x3a32816c78f0bba 0xefc3508e37123a 0x40c624b862ea05f 0x1442708c2451c21) (w 0x13246725033823e 0x40d636b86ee99cb 0x3d5a81bc6d31811 0xd447e5503983f2))) (q (q (w 0x326460b503b8eb6 0x3e6a64ccea9194e 0x1b647c94ea983b2 0x40f617183ac9f27) (w 0x313a57fc55f15fd 0x1ec2b24c4f8abe 0x2ffa81fc16302be 0x16f43e15041967e)) (q (w 0x41161658c8ca087 0x192a823c07b02c1 0x111c2d2504988ee 0x12c42a8864a8b4b) (w 0x41360378168a097 0xf6a56dc13115b5 0x12b437b504f8052 0xd9c78850518d7a))))) (q (q (q (q (w 0x415625a8648a0a7 0xd9c2e25057841a 0x416619b83b68b8b 0x3f5245cc6c71171) (w 0x15147b34fd588ae 0x3da62ac8f689ecf 0x2b6a598c75d1661 0x15444934adb8a9a)) (q (w 0x310634a8c40924f 0x3ada6e8c6951ba1 0x1d6476f4eb78ede 0x416e3b687e09dbf) (w 0x24ba706c7531c19 0x1d44595492f8abe 0x36763ae8d9c9657 0x3f2a7d3c35f1f4d))) (q (q (w 0x16b44674fcb8eb6 0x24562a88914919f 0x382a53dc79914f5 0x1fac62e4e0b8eba) (w 0x376e29b8dda98bb 0x2e325acc54d16b1 0x1fac8164b8d8e8a 0x23a628b88e8a05b)) (q (w 0x23ba496c7431259 0x1d0c6dc48ef8e8e 0x37963a38de49b73 0x2d5a72ec75d1cb9) (w 0x1ce45ca4b578eca 0x247e37f891e972b 0x33226eec7171bb9 0x1d947384cc98dfa)))) (q (q (q (w 0x35be3ab8d6e9ce3 0x20e2641c76b1905 0x1d5c709483981e2 0x30563a08c149c27) (w 0x3a526dec7411b79 0x1fac74b4e958fea 0x2860f880a09d2f 0x3892768c5251da1)) (q (w 0x1ce47394e2583c2 0x40be297902e9ce7 0x186a0a3c525028d 0x1a4230bc6170882) (w 0x382a30dc68d0e46 0x1fac5c6468d8992 0x2e363b4902c8d23 0x36e2474c74711d1))) (q (q (w 0x111c6f24db98b36 0x2d5e39e8b569bcb 0x36f2705c5191ce1 0x1d1474b4dbd888e) (w 0x383e3ba8e0e9ce3 0x39ca712c52d1c49 0x9c71f4e738fea 0x1a8c51e4e97886a)) (q (w 0x1a544ad502d8d3a 0x1a4007495b92b2 0x240068e30a0bb 0x160c2c7843a9c63) (w 0x170c08a8ce8a0bf 0x33f47564ce98eaa 0x41867d984da9d5b 0x1e0a831cbcf09a9)))))) (q (q (q (q (q (w 0x16c459a50658e42 0x195439a50678f36 0x29f653e8cb4a0d3 0x226c4788fd90cc9) (w 0x2ffc45a88bb11ea 0x1d1c32785170976 0x41b622c8500a0d7 0x413a837c48b083d)) (q (w 0x19ac336904f88ae 0x13fa838c6b71532 0xf9429284c30242 0x12c42b544c38ed6) (w 0x3a839c6450c8e 0x1dac522507580ca 0xf9434050778eca 0x290a83cc64f0d03))) (q (q (w 0x140283dca330fde 0x19021b5c6bf06d6 0x273283ec4b10aa2 0x1744317507f8d46) (w 0x2408e45d18efe 0xfa45dc411d801a 0x3b0676084f90242 0x17c643188d70be1)) (q (w 0x235e3b583e509fd 0x2c7c278842309d9 0x1dd426585108847 0x166c44c84d4a103) (w 0x37e244cca7315a2 0x136426a87b3002e 0x3da6fcca7315a2 0x3a7240fc7fd103e)))) (q (q (q (w 0x3ec0b14e9d8216 0x83c0b450838262 0x9147d050858aaa 0xeac570825f182e) (w 0x5a4777816503f2 0x1c9c03780090eba 0x894182835f06c2 0x351c399900d021e)) (q (w 0x421e24b85d09f43 0xc1403783ab04cd 0x2de2844c10f044a 0xc141ae8ae1153a) (w 0x150c844815f044a 0x3e86087806f1f42 0x3c02382e304bd 0x42263ae830b05de))) (q (q (w 0x15ec845c3dd09e1 0x1d7464c87a5087e 0x28c23d2c35106c2 0x26d2846c5e50bbe) (w 0x26a684689a90bba 0x39ca846c76113ed 0x41a2847c1d50b32 0x305c64c8fcf0ef2)) (q (w 0x54c2a1875d0f4a 0x156c0aa908905fe 0xbfe0878fa10ab2 0x11c3bcc2e31ea1) (w 0x3e8417f84c9001e 0x11c57a825e85ff 0xbfc6288227001e 0xbfe1a88fa102aa))))) (q (q (q (q (w 0xeac12f8243182d 0x89c007806502be 0xbfc7d0810f18a2 0x41a62cc89868f4b) (w 0x422600782431ea1 0xaec36e84010099 0x2bd48448c16809b 0x422a844c3511f42)) (q (w 0x20340c4843f0afa 0x7e484490918992 0x3e84087875d02be 0xbfc1af83510ab2) (w 0x1d7484850898f4a 0x424e3b289eaa123 0x42564a3859912bd 0x1940078d012121))) (q (q (w 0x1e9457a908902ba 0xd741a8835f05fe 0xbfe2ac8fa1021e 0x1e963bf873b13dd) (w 0x18a4680c8df16aa 0x424684989f2a113 0x99284bc7ef13ed 0x9d457d8c0d02ba)) (q (w 0xc14176821f05c6 0x43c3ae82ff0612 0x4266121825e85ff 0x3a84dc12f001d) (w 0x5a284ecfa11ea2 0x1a3284fc3ab04ba 0x89c132909d00f6 0x427608782ff213e)))) (q (q (q (w 0x427e13a82b51811 0x19457a909904e9 0xd741a882ef001e 0x43c3ae83050616) (w 0xd4484f50999f42 0x95c10f822706c2 0x31dc3f24257a132 0x11c12b83091dea)) (q (w 0x9640b4816503f2 0x426417f810f0eba 0xbbc3bc800e84af 0x3e84087875d0612) (w 0x147c67742ff84ae 0x95c84e82fe8ef3 0x78c4c04257a132 0x76c4a342ff9292))) (q (q (w 0x191217fc2ff03aa 0x14f47db4cefa092 0x3ede1a287b29f43 0x6a415b82951fdd) (w 0x7260e48afd034e 0x2bf6023804b0a11 0x3fbe01e80410a11 0x26e2449c89307d9)) (q (w 0x3efe2af830f1f7e 0x412638d872f09e1 0x426631684470c51 0x30aa84ec48b0ded) (w 0x150c51647078e0e 0x156c4b94c2b92f6 0x1bd22a0cc2b0a82 0x1b1c615c62d0916)))))))) (q (q (q (q (q (q (q (w 0x1dbc4f8509f857e 0x291a851c7872143 0x428c38d874b1d6e 0x427c5cd89f2a14b) (w 0x21a44708881074a 0x17943ea81dd10da 0x25c2434c37b0fe6 0x5cc5ec8a1b0a9e)) (q (w 0x6e45e680cb0a82 0x21045688a6f0376 0x18b447288dd11b6 0x1b3c247846d08e6) (w 0x1f543638a67214a 0x1f4c3cb8b5d14c2 0x295450d486d8bca 0x417c6c54a1b9546))) (q (q (w 0x156c2a78a1aa13f 0x29542a089709437 0x427c3c58aa31436 0x32e484c88db14de) (w 0x774163886d0d92 0xc5437d8b5d14ce 0x218442e83110626 0x9b441a8853120a)) (q (w 0x1f4c3cb87d50542 0x2e6c1bd87f30bca 0xc5443482fd04ee 0x17943e986fb0e0e) (w 0x25aa13bc37b0fe6 0x1e2c4f482c78ab6 0x205a429c3130a83 0x27d454c8fe90ac6)))) (q (q (q (w 0x144c31484db0b02 0x220c470888115a2 0x299c3c587f3074a 0x1fcc3e986fb14c2) (w 0x17940ee827710a6 0x9de18a89f306f6 0x214e4f7869513e1 0x6dc0dc80331015)) (q (w 0x386077818f01c2 0x3be0db80330371 0x39442ecfeb02e6 0x20dc46980e10b4a) (w 0x4264234843b10be 0x21fc41e86290c5a 0x27ca070c88311c2 0xc444dc45a5862a))) (q (q (w 0x21a62bc861890c3 0x21b6403884d047d 0x21b243fc0c50072 0x6dc0dd80c7006a) (w 0x217201ac67b10fe 0x6da063c43b106e 0x1e2c2d2412d825a 0x5cc096467b8a26)) (q (w 0x200c0038833104a 0x426423480c6825b 0x29bc42088db0c5a 0x31e07280f31196) (w 0xf9c3678803120d 0x209652a8bcd08da 0x18a4316846920bd 0x3fac096883d11b6))))) (q (q (q (q (w 0x4b607a80e501e6 0x106c45583bf0d51 0x5cc0178835083e 0x21045d780ef0376) (w 0x1b2431688e511be 0x1794236847308d2 0xeec22788dc88e7 0x9f413d90990922)) (q (w 0x20dc136886520be 0x236c615426d906a 0x9b40b980ef107a 0x299c412812d08e6) (w 0xa8415f877b0d8e 0x31c07a80e501e6 0x2c42136c5e50faa 0x18b484c8db1058a))) (q (q (w 0x1a1401b81ba84f7 0xd41e286ab0072 0x219482f86cf09aa 0x20d441b88a51156) (w 0x2b4447a80ef02e6 0x239446e88db1082 0xd615081dd04f6 0x283401a86c92149)) (q (w 0x1dec38486fb025a 0x25ac07a80e501e6 0x7745ae87d30f2e 0x298453387d50d8e) (w 0xd61bd87f30bca 0x5cc162809d0371 0x206441988571082 0xec13d880311ca)))) (q (q (q (w 0xd45e684fd08da 0x3cc1508a6704da 0x1e5c06380f501ca 0x7743ea8b5d0fa6) (w 0x15041bd87f30bca 0xc4c18880e1074a 0x2d7453087d503ba 0x1fcc2f287d30f2e)) (q (w 0x19ec2d2827706f6 0x3adc38d90a2806b 0x25ac4f589f10a9e 0x1d9c3b487d50d8e) (w 0x1fcc2f280350626 0xd43b089f306f6 0xde03d8266806b 0x1474063c78113d5))) (q (q (w 0xdc070c9e7172e 0x1d413340ef857e 0x279c0778ffd129e 0xafc2f287f3006e) (w 0x4b62ad878a81df 0xad4390835b0f85 0x261c3a586f517c6 0x27a42c8859313ea)) (q (w 0x253c03a8265025a 0x122c2c085e51ffa 0x1dc461c89ea8377 0x1d341e78f4f13d2) (w 0x12c127826f046a 0x99401483e10292 0x158c03d8439086e 0x18b424581bb13ce)))))) (q (q (q (q (q (w 0x6ee2f282f30c52 0x27a43b8851513d5 0x8d43a683cf1e9e 0x524025824f04de) (w 0x144c21c84370052 0x1dc47a7414980f6 0x14542c889eb18b2 0x9de09689e884db)) (q (w 0x524245862b04da 0x384179807b04ca 0x17947f480ef0376 0x2504470893d1756) (w 0x221443083a5057e 0x7741bd80351286 0xd618a89f30fe6 0x38614982870de1))) (q (q (w 0x3be2ee85151b15 0x5262ea85831c91 0x29220ddc64f1db1 0x1bb2136c76d0ede) (w 0x106213ec6bd0952 0x38a2143c48d07c6 0x2f2c18342a183ca 0x11ce1a98cac889f)) (q (w 0x169617e865b1991 0x22fc45a886f1226 0x169226ec74509ba 0x259a2d2c7450e22) (w 0x3774761462b9642 0xd84716862b04a2 0x18ae1b087991e22 0x1bda32dc2070765)))) (q (q (q (w 0x41b233dc4b10d6e 0x1e6c2e446a988ae 0x30da355c7c10a02 0x1abc58846cf9626) (w 0x99400e82608e23 0x209629184f89033 0x1e6461b87170f7d 0x20d666c89b89067)) (q (w 0x20f629d85311445 0x21763b087631491 0x39e07680e71319 0x218610785490c95) (w 0x6aa436c74117c1 0x186a440c299052e 0x3fbc565488397f6 0x2da452c13715fa))) (q (q (w 0x22ae03582cf011a 0x1d842f583e31049 0xf9c7f588a691a7 0x1c57848a787ca) (w 0x241e062881e800f 0x250e2ed85d51145 0x2ee214cc2990131 0x15642754a0d8776)) (q (w 0x100a50dc3d1021a 0x1ccc6884aa38082 0x43c75783091dea 0x221c1f64af18eba) (w 0xffc7a248879146 0x2f2e3fa8b5696bb 0x2f863b8874d1da9 0x1f7a615c10d2109))))) (q (q (q (q (w 0x202c4494cad8ee6 0x1e3c3f487ae9127 0x336601383da9993 0x26e2714c10502bd) (w 0x3f40074ed5861e 0x30ce0238c329db3 0x3d1609880fd02c9 0x41b601380d1001d)) (q (w 0x3bba7d0c4c51f41 0x427e2da8755098a 0x198a851c0490811 0x57a13fc27f050a) (w 0xbbc18350a5826a 0x42a63b68be2a14f 0x3e7a855c077086d 0x153485550ad9e82))) (q (q (w 0x42be09a8508a157 0x42c638b8727060d 0x93c7a3c04b1e8d 0x42d60258404a167) (w 0x42de2c885150c51 0x1ec285cc69f20d5 0x86413350bb8f1e 0x3f94403884ca17b)) (q (w 0x42fe2c28cb8909b 0x23e452a870f0d01 0x17745c6893d1756 0x177431250c18ece) (w 0x19846118418a187 0x431608481629847 0x1ebc863cc0517fd 0x4d44888e50a193)))) (q (q (q (w 0x17c0b350cb83f6 0x433e0228404a19b 0x42f2868c591205d 0x42f62108665009e) (w 0x434e2f086c90f9d 0x16dc2ff853d0c85 0xefc2c48d048c87 0x435640089009a0b)) (q (w 0x310224dc8ad0935 0x2d5a11ec23d07d6 0x30c2456ccf50286 0x163c3174c318b32) (w 0xde41bb885aa1af 0x436e25d8898a1b3 0x312a86ec5bd1e31 0x1ec6784c4b8226))) (q (q (w 0x4386083903ea1bf 0x1a0a871c06f1c51 0x3c82151c2a3054e 0x80c86250e58a9a) (w 0x2b3e1df8acea18b 0x200a873c7330a21 0xec48350e981ea 0x202c1f584fea1d7)) (q (w 0xfa423850ed9d9e 0x11b472a44719d82 0x228a877c5eb09f2 0x29bc25d880308e2) (w 0x23542d1447191ea 0x160c45145a390ca 0x13e484c8ff308ca 0x146425d8765158e))))))) (q (q (q (q (q (q (w 0xd847f048658ff6 0x3f86193885891ab 0x2a42878c7e91ca9 0x16f483950f386be) (w 0xc8c4dc50738412 0x43de3c687cea1eb 0x27bc4c38f9113ed 0x1ec63c987b0a1f3)) (q (w 0x26aa87dc6b713dd 0x27da87ec1f30412 0x44064fa90ff9572 0x33e419282a70701) (w 0x10ea881cb8b21e2 0x179c2f5878f21b6 0x22464488de0a20b 0x157c6f0c4b1085d))) (q (q (w 0x41c1af8020a20f 0x44262fb84428043 0x442e1e083e31771 0x2c42886c361076d) (w 0x4aa11dc3e90476 0x417c445882b0006 0x25fa001c5830896 0x18ae4b4897d0c56)) (q (w 0x2664010c2030041 0x251a887cdc31ade 0x3c92888c2030416 0x278c4ed89850f32) (w 0x2794887896a9e4b 0x164c2c885810cae 0x27b487a877b1a62 0x27da887c30f14a2)))) (q (q (q (w 0x27d41b08ddd1d86 0x445669891139506 0x443c5ab87f50fde 0xc3c4f6877b0cae) (w 0x445e0108992a21f 0x3642b2822f1d01 0x1f240b1830502be 0x261c0838fa70406)) (q (w 0x445c4fa84f50eae 0x1fbc67a811f12d6 0x160487a84d10ef6 0x44042c885931b86) (w 0x16442c0910f13ca 0x3661878a5113da 0x445e3e18bd50761 0x1fbc3bf891b1512))) (q (q (w 0xd9c1018aa913c6 0x27844ed89850ea6 0x164c06c883513a2 0x1cf43bd85810b22) (w 0x29444f685190eca 0x27da06cd10f061e 0x444c3ab83611e4e 0x1fbc6988a8313ea)) (q (w 0x27b406c8b570fea 0x378a06cc77b061e 0x27862808dc90d5a 0x3c42c5859d1771) (w 0x27b45b689868b3b 0x2cd44b14bb98f32 0xc3c4f64b358f32 0x378e1dd843a9b93))))) (q (q (q (q (w 0x25ac4f6820f196d 0x443e107910c9e4f 0x10ea6d0c7971b41 0x1f543e9846d0f2a) (w 0x1e5423685a2a227 0x168e3f88ac90faa 0x442c45387951225 0x39425d83bf0776)) (q (w 0x3c40ea8006914f 0x219a88cc0c5185e 0x1c1c3e78fe108da 0x6c431647078e1a) (w 0x1f4a7f0d11308ca 0x417a88dc797064a 0x417a7f0c58f1fc2 0x1f3c095846d1056))) (q (q (w 0x1e5e01d87971b42 0xe040f6829f0169 0x202441388791086 0x1194237812b0c5a) (w 0xec82f8fe12226 0x253a237c7970b1e 0x952404c96b1ffe 0x202214fc29f054a)) (q (w 0x95204ec09d1e86 0x3ff416183ed0cfe 0x1f5414f885b013a 0x4444404409d8c3e) (w 0xb0c059429f92d6 0xdfc0d881b510b6 0x219c431888d013a 0x18b204ec03b023e)))) (q (q (q (w 0xa7c04e81db08ca 0x20dc41581730256 0x27943cb846f1036 0x5426a8d850b1e) (w 0x207c00880170026 0x36488c80dd018a 0x13e401d8a510632 0x2b445378a8911c2)) (q (w 0x47c4288841103a 0x249448e891b1246 0x187c3f7877f19ea 0x1cf4268877b1b92) (w 0x146425d876509ea 0x3ebc40b4013a1ea 0x194c7eb409d93ee 0x219c32841b18da6))) (q (q (w 0x27920dac3e307ca 0x228a14fc98706ce 0x262a161c59b0b12 0x19ba1f6ca0f0b7a) (w 0x441c4fc446f8d6e 0x140a33fc9ff12da 0x1e5e1dc89d9220e 0x3c92404cde309a9)) (q (w 0x29444f289f521fe 0x4c2c085910b26 0x2612421c3191b92 0x278c3cc89db20a6) (w 0x43aa446c9f521f2 0x29bc26a84f9002e 0x33d448e891b15a2 0x12ec3b2873d0efe)))))) (q (q (q (q (q (w 0x22344f24de38a32 0x3c42446cde30fea 0x34c4792c9ef06c2 0x2a0c4fa89f70f32) (w 0x13e401d91189e87 0x246c4918a6f11c2 0x1d9439e877f19ea 0x3d0a7f0c5190976)) (q (w 0x29444468fe10fea 0x1dec18c80d91086 0x210e6e4801321ea 0x4452446c1dd000d) (w 0x3f846f150538cae 0x4c3bd90529fc3 0x1fd47f040139086 0xc6406c80130b22))) (q (q (w 0x442a009d0f51b92 0x3ba206cc3bb07ce 0x7ec4c048438abe 0x414e3698cac9dd3) (w 0x1a2a875c44d0d65 0x43e63b986530da6 0x3d0a87fc1f91341 0x4c3bd8dc90bba)) (q (w 0x441e394866a9e87 0x224a2cec0e30b39 0x1082449c01701b2 0x32841d851118022) (w 0x194c3354ca1841e 0x44462239110a22b 0x177c54183830761 0x1ee40e683370bba)))) (q (q (q (w 0x1dec222844d0c5e 0x29cc26982510026 0x1dfc49188e1123a 0x1d9428c873d0fea) (w 0xa0c04f80b4a233 0x27e1a7826904f2 0x1aca05ac2810439 0x9a4359421d84f2)) (q (w 0x2d410e82550482 0x18bc0f6809f0f72 0x244c20684110f26 0x31407180c909fe) (w 0x177c18c84bb1016 0x29bc492881d10a2 0x222c49188e11236 0x213c423881b002e))) (q (q (w 0x223c21d884510e6 0x446443389031286 0x1fd43bf891d14e6 0x134c3b285191e86) (w 0x4c2ed85d50e7a 0x58a04fc25121ea 0x2a0c4b5894f0416 0x13fc20f811f092e)) (q (w 0x159404f83e700aa 0x227488c888b0816 0x1dfc48d892314de 0x134400b8f430fea) (w 0x1cf43bd84bb09ea 0x37487a85190eca 0x4c2ea85db0c3e 0x1fd45ba405584a2))))) (q (q (q (q (w 0x3d0c04fc73d0b22 0x14643b284bb00aa 0x314003405584a2 0x15602a8dc8816b) (w 0x1ebc3d9834d0d65 0x235c48080390e12 0x10ec445885f1016 0x18bc0c887b883db)) (q (w 0x38c0f68445089a 0x94400985d50bb6 0x12ec04f80170b22 0x23d4537891d14e6) (w 0x1dfc49188e11236 0x1d9428c873d0fea 0x235c06280f683db 0x5c21d888b1046))) (q (q (w 0x2a0c64c89f6843b 0x111431781cd1a62 0x29bc47081ed043a 0x27c3bf891b1246) (w 0x12ec7a185910fea 0x14643b2873d0ef6 0x176c02a831921ea 0x94400985d50bba)) (q (w 0x7fc4b240559b92 0x26420f6cab112ea 0x2f2a10ec203041e 0x1544f682418b22) (w 0x9447a182511daa 0x9a63ad87c880ab 0x1561288a5100a9 0x3ffa13cc2c11b61)))) (q (q (q (w 0x27444cf894d03f2 0x2cc10c830512d2 0x47c019802f04aa 0x273a059c81d10a2) (w 0xa0e10c8281860a 0x2cc27f803104aa 0x2c44317823904f2 0xcdc1a681910326)) (q (w 0x187c42880dd09ea 0x64e1c183b48167 0x9e431781cd1506 0x9ac01982a9057e) (w 0x2434366843b10f6 0xeb2019c23910ce 0x273c4f28383182e 0xafc13c862f039a))) (q (q (w 0xcc27f803104aa 0x1ac4588829d0472 0x214405987b90cbe 0x250c401823d1b4e) (w 0x1dec2ef85db0baa 0x246c47a8a6f124a 0x2474539892311c2 0x13446e487650efe)) (q (w 0x94400990f50632 0x2ffc6dc80f101c6 0x12ec56884d500aa 0x1d9428c877f123a) (w 0xbac6c740318e7a 0xc43c791051992 0x2b4453984d51b4e 0x12ec3bf891d1236)))))))))) (q (q (q (q (q (q (w 0x4c28c87650e7a 0x38c02a82510632 0xce76a89ec8063 0xc612880310fea) (w 0x27da059c27f069d 0x174c54183830fc6 0x1ac411d88bd0d8e 0x244c3c980b30f72)) (q (w 0x32427f88870c9e 0x21cc07b8005018a 0x29cc53788f51042 0x246c4a1843b14d6) (w 0xf1c1df83c5123a 0x17543fa809f0efe 0x12ec2ef85db0bba 0x14643b2873d0ef6))) (q (q (w 0x94400990f50632 0x166e4803100aa 0x94400282410065 0x27fc0108990800b) (w 0x363a010c97513b2 0x200443840318f56 0x2ce1af83b08067 0x16442cf8ed50041)) (q (w 0x43d418c80050b02 0x294402a865704a2 0x35b44d4400584a2 0xd841d88ddd03f2) (w 0x273c54183830c56 0x13d42ef85dd13ea 0x43d43bd85d304a2 0x195c12880130632)))) (q (q (q (w 0xc3c4f6800500aa 0x4e2ce84da800b 0x26e2010c55f1569 0x43b421d4055800a) (w 0x136426a80df078a 0x1d9439e84bb1cde 0x1fd44fa42398a32 0x1d9439e877f0477)) (q (w 0x1b4c70f423d8a32 0x13fc1f089f10ee6 0x8e41e2843b1d9e 0x2b445378e6f09aa) (w 0x12ec11e891d1236 0x174c28c87650e7a 0x27dc4b585d50bb6 0x7d41c780b28473))) (q (q (w 0x26840ff8b788167 0x1544f689e50706 0x1b1c37a42398472 0x116436242558962) (w 0x12c437b843316ee 0x82457d426b85c6 0x84482a427986be 0x15ac02c894f0553)) (q (w 0x13fc1f0826b13ce 0x20bc45a804f14de 0x261c07481cf09b2 0x13d426889ed04f2) (w 0x1d9439e877b0976 0x195c135c1230a32 0x174c4f2805512d6 0x25b211cc2390bbe))))) (q (q (q (q (w 0xc6c4e742bf8636 0x8e4175c96b0583 0x26740fc8c988473 0x39344d7434f800a) (w 0x2ddc81b82371812 0x2cbc4d2807b170e 0x434448d88f505c6 0x1d9439e87f50efe)) (q (w 0x26ca1e2c6570a32 0xd3c1e284119e3a 0x7b464c434f8472 0xd3e11c834f0282) (w 0x26dc0798ed71305 0x64a1e2c005133a 0x15ae07989810406 0xf141718b2f133e))) (q (q (w 0xd3e1a782390ba6 0xd3c12084111395 0x2ffa1a7c239000a 0xb8c0c943c595a2) (w 0x197e78e899e8327 0x64e00281931371 0x8e40a0834f03da 0x11ac2338418869f)) (q (w 0xd3e1a789e48d9b 0x20061718ca71a05 0x27b21a7c34f13ed 0xd74532481b841e) (w 0x3a9a40ec3b5076e 0x207416482d5182e 0x27b4422c20f103b 0x177c40d484780aa)))) (q (q (q (w 0xedc1b18a6490a3 0x235a42fc2e3076a 0x3cc4c34871955a 0xb8c23989cf10e7) (w 0x27b417183b5071a 0x199417a84dc90f7 0x205c3db85a50f52 0x210c1db8337139e)) (q (w 0x21bc478893305c6 0x2d5c45f88bb1692 0x21444f6887b09b2 0x14643b2873d0976) (w 0x27d42ef86570ba6 0xd3c2ef884700aa 0xac412f42398472 0x2bec1da8c170602))) (q (q (w 0x42c007806505c6 0x8e44fb42f581f6 0xd3e03d8cba8473 0x33c40b283e118cd) (w 0x190226ec55f00f6 0x1ea62588cbb1faa 0x349a11cc23913c9 0x264a3dbc2270eb6)) (q (w 0x26b4074881d03e6 0x27c1dc87b712ee 0x15428c87650976 0x370a423c0dd0bbe) (w 0x29044be8f0701d2 0x211e02a80dd108e 0x1364568891d0479 0x146439e84bb108e)))))) (w 0x47b 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,136129065544298844013302790103892060463110),(2,544992735355641897),(3,1106912743459221716996),(9,56494542810656395003609061501729742854),(12,515044718053547161499015979150),(16,1013431976714641561),(24,68623930875785650539425724779484192818),(25,19345063877848428137775132),(26,4685909879624235917343),(27,905320293467455641),(28,108203214755541699262603271),(38,4848065412375731341483195644313735),(42,756671264831758421),(49,972888033719361671),(67,47189460025189667374672626098035130385),(78,9335043403174673817669),(79,2535600817613114903316372310868036),(80,62870636590033325060661384),(81,4422080338314117699579800034803847),(82,106115020087441),(86,549707643026093256057979797638),(89,9408852893623049773213),(90,1106912743459423043588),(99,16711852118),(108,27204041057644087159070738),(112,130855843766437),(115,954848886466486293),(119,21270224085809726688531402263026204692),(142,954862087519248519),(150,16711852185),(163,19608465954859358163311341174744358932),(164,21270000932260551491008913864999043092),(183,8302021240249378193558),(188,9408830389920510238877),(190,9224371956933029240979),(201,477893216846065870588212846622),(204,837758051981418645),(216,140203236565190),(218,30226798351064124178899015),(221,19275915564526236647572706930163220500),(227,1035945575395221638),(228,4503239673990855957787666187206804),(246,869283245211238424),(270,869283249036984348),(284,41873237750447835411985542073926983744),(285,138547123134561),(286,23295492501584344246982060717589822054385148682325),(288,37783396443450692820705300),(293,9076838540037124849798),(298,123708548448367),(299,8265100717857529208985),(308,8449478080004806123673),(309,188589616128959828586270275796594608560491668277813273),(310,136905774579814),(315,16711360596),(316,1013416031178530973),(317,32154463401017748780271486543298314825434107592736),(318,139104194502857),(319,107598678058756990325727277),(320,103365100077108),(321,103364025548837),(323,812120101421584155593287475268),(328,113260906135695),(332,1067465272343003277),(335,139100905013276),(336,871548477895258300936769511453),(337,108203214755541699262930991),(340,1013431976446140561),(351,864774699459543093),(352,12080586777),(353,1783494178157273166),(355,136903762026520),(359,106115355779217),(373,12080840825),(378,7121258456903912202389),(383,711654512695975969),(386,103366241058964),(391,1843241),(409,115457138711704184554004511),(423,8302007721202883567769),(425,106115557081245),(429,139100905914525),(436,103915996954781),(437,139102986346669),(439,106692426519498125117997118),(449,106115690905630),(450,871548476862213607912533917727),(453,106114617442463),(461,38388006895679902000398401),(478,107599010100150317097787465),(481,812120101569158100485777981445),(482,126034243351507530727178313),(484,30225949719762040749342724),(502,9335047906772287815708),(510,8191327264457945718919),(520,77078319028733406585258014),(529,604181237950603220591672991878),(541,224306412503116),(551,9002857884217016131718),(567,139103590449316),(568,309054069957797685824332545302592165809729676377112580),(569,1013416030843027613),(585,126035128835749417312296977),(589,3542180230654153293840),(599,7563957791726800871560),(609,12618036865012607426579),(619,12544200349672429617172),(622,56829060859668953746455012727669317714),(623,314474553190408551085539557407),(626,73752924623210965724594325),(629,990910679573102740),(633,9335115471769868869780),(637,12617996333166656798742),(640,139104060407996),(641,8412616116498780954676),(644,999917878962077846),(647,1013428127551529110),(672,16710795288),(693,3914940856156815991643277363494933),(699,126941712488478997090025498),(718,3431477246561202905094),(720,9371972920119111884869),(721,4259615216967233200713900197497386322564202524),(722,51177813389013529809865595747207389204),(738,139101979811997),(741,1135030266232471708),(744,21270102396309607776060446783033704480),(753,871548476862200092715202641951),(760,38084705520614419095715870),(761,38084668604606074516504606),(775,7969961827575153287318),(779,1144037465621446814),(781,130857387475110),(789,7121127828872801714200),(801,68010010412655666762342557),(808,222108194734179),(813,7121298999746992775313),(815,77076142254385913701761054),(823,129757741613220),(826,140203706269907),(829,1139536614907257008),(831,59849060059344948137820184),(832,886400735498763035597200875593),(835,17114800359),(838,8412688192242479177875),(840,14020097521897922011165),(852,139101979844796),(853,626471413061271037147977580700),(858,4575283472122610548780),(865,1148557008569901229),(870,99135754559057272326660164),(871,9408979023550479843517),(884,9408979023553902420158),(899,519972726879284732752113871844544577167378),(904,309517956776577237110430744620),(906,129359564235807841105625138),(956,21270102396309607776060447882478239766),(960,16711868629),(962,136905573982361),(964,21270183520993843931198998199723917372),(965,2040024),(971,564560506383721299558837821492),(978,113647439335600034654519384),(980,68917073752784910278631560),(984,114852675792886373586272315),(987,1031432078955454612),(994,130855776870576),(996,9002880402216092672153),(1002,14093889002892771967038),(1003,1148553159809441964),(1009,140203706269886),(1010,7896021713497137275014),(1011,9408879931166014644392),(1022,213856219611140),(1023,16711950489),(1024,8301904127414525755551),(1025,218254266122244),(1026,765085634516693075998571724820),(1027,222652312633348),(1028,67797524091525848814907959157025521737),(1029,224851335888900),(1030,959366236768223379),(1031,15384998937023700566036),(1032,4095636594410358423596),(1033,127243722573444371188432916),(1034,954848893111279751),(1035,125357748035653),(1036,96768366002309),(1037,106113677860960),(1038,1148524019999645856),(1039,15717068780756244143063044),(1040,3252501),(1041,3350805),(1042,846787561231098438158222172230),(1043,3252503),(1044,139104060145843),(1045,3350807),(1047,19275672138467955724088101795205906440),(1048,9335079428127093751968),(1049,9408979019155319259326),(1050,136351522816152),(1051,3350811),(1052,2048751176628746425861783922286597),(1053,3547421),(1054,1117009261793714201),(1055,160630060596891669320068071977207424327702),(1056,3547423),(1057,1013431975439237273),(1058,9408852893623049855129),(1061,3252519),(1062,59485346393230877836646678015892307972),(1063,3350823),(1065,126459139006569),(1066,2324523968508660645906),(1067,217707194990636),(1068,1819486138784964626),(1069,222105241501740),(1070,139653412757623),(1071,1148524019194265757),(1072,8302025743298779947161),(1073,216060075294796),(1074,65803926046321381553062865978951999520),(1075,222657145061452),(1076,9371954918371362455710),(1077,1121526064957112516),(1078,21270183501184687682448588200282234940),(1079,3547445),(1080,103064726547790922779271190),(1081,85767611654165),(1086,14093884498192089227295),(1087,487303957653347351236924142602197741510660),(1088,8744747577974843482260),(1089,8781690619463803961513),(1090,3547457),(1091,30830929165428868883472390),(1092,21270183520993844115684454984462073888),(1093,30226466255621554296102916),(1094,240180013883525718955998101508),(1096,1472738107891236910),(1097,16949482578549265417196542980394205190),(1098,84630304899092368748363784),(1100,8458081755156237015113465793757261),(1101,3481929),(1102,3514697),(1103,124826092304153396034289690),(1104,126035018123768025208995866),(1105,217709342736460),(1106,67103352950436192794558599),(1107,37726427271556591028104045687359086459100659359750),(1108,126035018231867610875183154),(1109,477901076598062975933941399685),(1110,2596448042192460588536989869154329),(1112,3318097),(1115,940873120095352198416231268381),(1116,129754184147025),(1118,108203214782563847118823462),(1120,316950433453500795569303691284),(1122,1098977826827509908),(1124,3514711),(1126,38386973832974677473402909),(1127,1139531116745236680),(1128,314473343563590139808772784150),(1129,103367843595028905834700873),(1130,1139514621720789020),(1131,103366958002694580072947734),(1132,314474552673922235021151223861),(1136,3514721),(1137,3547417),(1139,316949224343209240451831373846),(1140,31133566489239492302766102),(1141,9408979012007151444116),(1143,1032474637598514425730978979908),(1144,3481957),(1146,3383655),(1148,3449191),(1149,3481959),(1151,517269743818929311775858758082287039643708),(1155,15717068780757343856017412),(1156,1148541615004664012),(1157,959377234770149510),(1160,972865490711134341),(1161,124826092412252981700476978),(1162,9335065928324669931654),(1163,1026930674324283433),(1164,8449581680390435315848),(1167,316950433453500798318284529724),(1168,102763306898245296610058260),(1171,1031448024021803144),(1172,4949472509238332382405489346134164),(1174,1032480683002335215376782622780),(1175,1031448023216103557),(1179,76170776109298042581254292),(1180,140202833862860),(1183,128150859817657792969162846),(1185,1783478785128718412),(1197,8486529173794392449040),(1236,1144031963700273247),(1245,16712122597),(1248,16711999717),(1258,689132662241525788),(1264,59155777806808923694313832570239623236),(1286,222854899623056136557652131844),(1293,990909029500002437),(1303,9372081014208897974367),(1320,11275280449),(1321,954873080286290009),(1322,103366958043230825345597513),(1323,123159664599129),(1324,103366958043227526810714191),(1325,1008923978503233625),(1326,689131017068421254),(1327,846776247090651269),(1328,115457138711705835902058558),(1329,103367511432038939215175702),(1330,140200686117036),(1331,14093889002891698135102),(1332,110511187443849),(1333,3416421),(1334,9408812373322977894598),(1335,3383639),(1336,103669226351078687398985736),(1337,3416445),(1338,115154907121677145612091424),(1339,21270183535851542844599138460688384032),(1340,2596457951153199336783898911285280),(1341,9408969986663605567636),(1342,12581143384562709635110),(1343,140204712829133),(1344,9408852906269715611798),(1345,16644571177),(1346,9408812373322977501337),(1347,99516071190662),(1348,3383679),(1349,3137917),(1350,140203236270257),(1351,87421443301508),(1352,135802303979668),(1353,73752444949314405024301189),(1354,7969952822025367494789),(1355,1067452076055625780),(1356,139104932896988),(1357,8302007698110253547656),(1358,106115691282591),(1359,7969862721992052097160),(1360,108203214782563847118823494),(1361,963883583378350217),(1362,977347096280104984),(1363,115759370139584047006679128),(1364,1148557009576755388),(1365,8117540287063797440665),(1367,9408947493956987871391),(1368,869283249036984350),(1369,65287639638491247896166430),(1370,1013431976714764489),(1371,1148557007965880501),(1372,1148557007965921461),(1373,21270041497080665636292930020198055958),(1374,3137889),(1375,115759370031484459931009056),(1376,103669669072943054303297556),(1377,36573474423088291454156820),(1378,136905708183705),(1379,871546361242042792560269205536),(1380,115457101795697489711996990),(1381,64987179143083960426365063),(1382,2941271),(1383,881448370657337257603008897060),(1384,3416405),(1385,2892117),(1386,1139544861513105604),(1387,8006751703236677795904),(1388,21270041497080665636292930020198367264),(1389,1040449724912705683),(1390,139104933036248),(1391,3449173),(1392,117658348609669),(1393,2454411750822624829774249354067988),(1394,73752777004220180550230217),(1395,1148557009576886460),(1396,837769048171552933),(1397,8191327264457543114887),(1398,119307279958088),(1399,7121168378863580069916),(1400,7969952809929397239961),(1401,972890232944377992),(1402,106115355779241),(1403,8006697660043565269044),(1404,8117540287063462060180),(1405,106115489931424),(1406,999917878961823879),(1407,1013430875927609497),(1408,8006589573650897764380),(1409,136905774579798),(1410,84122639433780),(1411,9150274193224595308596),(1412,107598936367218867256721444),(1413,139103590645948),(1414,139104663568468),(1415,98961750958101),(1416,3320765255823988736044),(1417,1148557009240989885),(1418,136905574064343),(1419,9002983995448989761608),(1420,12886376473),(1421,1098981675319402643),(1422,1098995419684708499),(1423,117110136283270),(1424,106115624304809),(1425,968384434159108228),(1426,846776247359185044),(1427,140203571675311),(1428,1148557008569761967),(1429,9335178538107838931125),(1430,1139548159443738805),(1431,1148524019664019609),(1432,990910129817165977),(1433,896309245586243719),(1434,77078356043825340945235992),(1435,139654620700759),(1436,9335151500565008490670),(1437,7121289988698373578900),(1438,139102986543292),(1439,2924885),(1440,19275915559573569796066474858350149652),(1441,21270000932260853722454807573319385108),(1442,7969952819276588228755),(1443,1139546507558756505),(1444,3514709),(1445,6641553030194527731764),(1446,106114214822024),(1447,725165861937872960),(1448,725165861937872926),(1449,139102986403949),(1450,3449209),(1451,38690090808158915922665492),(1452,8449622213886123122823),(1453,8302007728899599098006),(1454,74357461301979076927676551),(1455,139104194699472),(1456,1139534415481462938),(1457,9335065933273479381197),(1458,139104194699440),(1459,140204444647640),(1460,1144019321397502110),(1461,1040428282288341127),(1462,1139548159779184797),(1463,1144045712428294318),(1464,73752518749803148616515732),(1465,8302007725051375820960),(1469,139102180974761),(1470,63477573699765219608126880083576602646),(1471,968358042658717828),(1472,118207768879236),(1473,7969862734086948462728),(1474,130853494923400),(1475,106114214838408),(1476,1139516820409262233),(1477,38388007003775639376035900),(1478,14093884498193632993367),(1479,74357940935342691024781490),(1480,7969952819276588228756),(1481,73752924578172770226217093),(1482,844313797031088026777872433212),(1483,116561655111769),(1484,7822320290747717984280),(1485,2039897),(1486,7969714102104837128325),(1487,1031448573777617060),(1488,74357940935341590908985522),(1489,972890232944361608),(1490,972894631259349128),(1491,136905708183753),(1492,4095636601008770613294),(1493,3449175),(1494,314474552157368362210888507414),(1495,3449161),(1496,21269757543346214365297005674463756296),(1497,21269757543345609902387198360010620936),(1498,21269757543346214365297005674597974024),(1499,1148557009711120606),(1500,1148557005347880988),(1501,2140029502323630850052),(1502,139100905971886),(1503,114856697196610189892943932),(1504,115759370157600644539318332),(1505,21270183535851542438757256940415844384),(1506,21270183535851542438748247541600976928),(1507,124524082349806706056069180),(1508,9261364533069014925476),(1510,103367843486943064869191750),(1511,103064763441275221303656456),(1512,1099008066820259909),(1513,3121495),(1514,115461676898979994475085918),(1515,76473634987712128990462130),(1516,102762273731957281459183645),(1517,16712106215),(1518,16712122549),(1519,73752887527039391577047172),(1520,136904567349449),(1521,16980582646),(1522,16712114228),(1523,16712122420),(1524,106114684543133),(1525,8412616123095850721344),(1526,2596388618048038948790388941643805),(1527,1013416031782568089),(1528,1071976571437711533),(1529,140204578291884),(1530,15973613741),(1531,103670111835338168452448288),(1532,1135037963283595468),(1533,1040433780048076967),(1534,21269757543345609902355670411289698312),(1535,102762421323925919114084425),(1536,810733700538114069),(1537,21270183535851542254262790756862754836),(1538,3121493),(1539,332153643850445937005517072049050961485844),(1540,1135037963283333292),(1541,314471832406338143370275766292),(1542,106115489980583),(1543,10200981545),(1544,15973843025),(1545,2596457951153457568679633971986452),(1546,7708197101385844351988185782845500),(1547,106115557138606),(1548,8458230324885248585012813404741700),(1549,114852675792886372512718908),(1550,16980582631),(1551,21270000932259644685932203904264806420),(1552,1139544861513105572),(1553,19275996696640531701773554442528407620),(1554,38388006850642804872568861),(1555,1139536614974136484),(1556,864776896871931929),(1557,8301994206003068993669),(1558,841834289141892124979079913492),(1559,871548477747684348346891501597),(1560,871548477895258300936769216537),(1561,972869339471618183),(1562,2596462895357238023783994054197280),(1563,1148557009711120574),(1564,12618144956902162473030),(1565,85768417288277),(1566,86867257270295),(1567,63473233261632646914846908630484656172),(1568,13208413748962578186278),(1569,1031448573777313925),(1570,66497856775239681491239059),(1571,9408812373322977427551),(1572,2596388618048038957796489825615894),(1573,8449599696438547423365),(1574,63475173286816934754680979),(1575,8301940149613870915732),(1576,1031423831812808851),(1577,7674606730971398152334),(1578,9335025395928627650713),(1579,16711753881),(1580,16712114300),(1581,157908964938879235701076567981177285410836),(1582,38388006895680449608409117),(1583,4095636596059961507884),(1584,959350843269857414),(1585,9076811516241478590614),(1586,720660062951104521),(1588,136905708208309),(1589,623995531359238162279860240532),(1590,9002984003701568995476),(1591,2924887),(1592,117108257235078),(1593,316950433490317721422740758557),(1594,15973589168),(1595,968391031027835033),(1596,1026918033095172228),(1597,7121303503347291300000),(1598,16711950537),(1599,7748766872050519959116362566647870),(1600,103367843513964111937658905),(1601,1022571721747150195846537592854),(1602,123709689569484),(1603,8302034751048126177440),(1604,869299193835159697),(1605,85767611424789),(1606,62870636662092569238446216),(1607,841837009925958029095454613524),(1608,102763306745121808962527257),(1609,477899564961164089680644505616),(1610,17114800372),(1611,16712106110),(1612,140200686035104),(1613,102763306749625409193877524),(1614,136905708282069),(1615,7221379649562506678158902086107156),(1616,77077322904563873509220500),(1617,74357239909522245437104278),(1618,2393611563733162676467502080507924),(1619,106115020202144),(1620,102762421305909871135719444),(1621,9003038032051945513128),(1622,1148555359906750654),(1623,17114800309),(1624,16711590014),(1625,287233222348656069942127542292),(1626,13208332683068834390054),(1627,1139516820744831124),(1628,38387490413869084560539692),(1629,1013428676904648840),(1630,114852638899398225093468220),(1631,16711950360),(1632,106115557138609),(1633,106115624247456),(1634,8302025743848334500000),(1635,103065538357668497993728060),(1636,114852638899400975483502684),(1637,19275996696640531701773557191911440404),(1638,7221164273386064983183097988948036),(1639,106115489857695),(1640,1013431976446255264),(1641,136905708208180),(1642,1013428677844263072),(1643,8302021240249377882269),(1644,954875284611965077),(1645,136905708314840),(1646,846776246755106969),(1647,869299193432563872),(1648,1148524019999572113),(1649,106115489849489),(1650,7969952817076222886035),(1651,1130537659506532500),(1652,139102516584605),(1653,6896645719727638112269359454502980),(1654,106115557105821),(1655,1013430876934627488),(1656,1013428676904665224),(1657,314474553374930035019505696797),(1658,38690090808160015434293270),(1659,75564874335441879278280861),(1660,38388007003775639510253630),(1661,103366240837765),(1662,1035937873579024425),(1663,138552693170293),(1664,106696115872815916899958872),(1665,1013416030843011231),(1666,841837009926021082789779775561),(1667,1139548161054646460),(1668,1148555909729329329),(1669,139101174472878),(1670,125358553636981),(1671,1108012517093875847),(1672,7969952822025031950489),(1673,76473782561643824523026564),(1674,102763306749625409194074141),(1675,124807187701924),(1676,9408879935013365555335),(1677,1135011022027219100),(1678,140204511650014),(1679,124806717800596),(1680,1040442026653720711),(1681,1135037413527888044),(1682,9408965512751396298927),(1684,1108016365720871110),(1685,130856984846512),(1686,73752444949314401467441285),(1687,846786653983331405525146026057),(1688,16644472873),(1689,1040457422433992870),(1690,138548934615101),(1691,1148553159809417388),(1692,9408947485157673500831),(1693,115457138711705833821421599),(1694,12080586817),(1695,140203572125872),(1696,77078356160941473930887326),(1697,465525885967551004076928298734546093023236),(1698,139642339319839),(1699,959366238378991749),(1700,9371972920119112179817),(1701,8412616104406569263134),(1702,125357748330601),(1703,8412670170691841892436),(1704,12618117933655130808342),(1705,138553766912117),(1706,1013431976714764495),(1707,1148541614803321039),(1708,117112149426308),(1709,125356406153333),(1710,8412616116501197168692),(1711,1148524019664150688),(1712,9150539889658148102169),(1713,9003002017000365129797),(1714,1098981675319574661),(1715,56494542830464644668688735767208443908),(1716,102762421323924269040902169),(1717,9076766473646993752159),(1718,1148557009710989502),(1719,9335079442970970595496),(1720,869298093987987519),(1721,9261373529272213880982),(1722,871548476862218113161630056479),(1723,7822306782151550607506),(1724,9408654724793481027741),(1725,1148555360442638431),(1726,7932901679850289528979),(1727,968373436358566035),(1728,106113676836880),(1729,2596462901704283057712883156107296),(1730,102762974748767778006278212),(1731,871548477969045275582340440096),(1732,1148557008100319422),(1733,174245675710953281637096638110207630901268),(1734,1148540514956067020),(1736,1139544860908814523),(1737,1148557007630377119),(1738,73752592536779443454517405),(1739,9408812373322977894601),(1740,1139532216055480524),(1741,9335025395928628043977),(1742,8117540287063797440645),(1743,435807185773826451725500874887),(1744,115457138711701986000461855),(1745,871548477895258297638033424416),(1746,114852675792886372512530491),(1748,7969952820925855498373),(1749,129756332163183),(1750,9408979010357816729772),(1751,1148557009106772159),(1752,3320778767723590647824),(1753,1040453574143418569),(1754,9076798001594171465878),(1755,1139542110049312935),(1757,114852675792886372512571451),(1758,940942028977764200924333088845),(1759,140203236393136),(1760,487342838059039030530517150028707184369696),(1761,869298644079050780),(1762,107598678076773038438522948),(1763,1139541010806202527),(1764,786473),(1765,14093884495993535733819),(1766,1071983720075550921),(1767,1148544913740849353),(1768,13208413748962577801223),(1769,122609975935006),(1770,905332389907144840),(1771,59155777881102248614636357660047024196),(1772,108312969494662),(1773,99135754568056224505602065),(1774,9335165015761937146024),(1775,1040449725718405270),(1776,1013428676904665284),(1777,174244678546560099461488812108901221859349),(1778,126034354072504369630814285),(1779,1135012667871666273),(1780,12953460752),(1781,115457138711701987074228283),(1782,5111771402567281864138860839272596),(1783,1148557009711014095),(1784,1148557009576493229),(1785,140204712566957),(1786,4021840617514677665836),(1787,13960085613),(1788,312048138983758395850398658787027263178465492588445702),(1789,1148557007965823133),(1790,114361021358189),(1791,106115489988671),(1792,106114683756605),(1793,8523368657784785150088),(1794,14631444681),(1795,9261364528668149719208),(1796,604183655912936430039030988932),(1797,36573474445607390108893204),(1798,139103590383803),(1799,9408979010357816631455),(1800,1108012515215138985),(1801,1139548157161939118),(1802,4990022473165680938117542937026706),(1803,609133602681357536391301628050),(1804,99139185693987378546917384),(1805,21270224108098389977810386484313161760),(1806,2576175539736011340464119670374431),(1808,9408947485157740609695),(1809,1783495277937418316),(1810,2596462901099820161414716639649817),(1811,871548477895258300936567914521),(1812,5903665252851260653701),(1813,12953534641),(1814,1148557006153965749),(1815,1130537659036631188),(1816,8154415732221512163463),(1817,138544975421525),(1818,74357461274957479163379847),(1819,69289680713377433653755666482873409604),(1820,106115489857681),(1821,981902929958609095),(1822,968391031363379333),(1823,68916741666347340694356100),(1824,972891882211819653),(1825,68916741666351189388239046),(1826,73752444949314404689027219),(1827,106691983639995675218427924),(1828,21270000932261458332952081026183856148),(1829,65289669010057028514799751),(1831,9335178500716188377173),(1832,8523395679932774531204),(1833,21270224100671354684636769964616515616),(1834,115457138711705835902189662),(1835,1148556458747240655),(1836,1148555360443285679),(1837,1148555360443162783),(1838,959366238379032733),(1839,12483698857),(1840,77077728904088974469177503),(1841,1067478469435760772),(1842,107900909459610304393134148),(1843,108203214755541699263078479),(1844,1765480330611507246),(1845,1148547662855405744),(1846,1148538315999994054),(1847,102762421323925919113617413),(1848,314474553264218049226603929629),(1849,2535600813381616266739538607964192),(1850,1076486768202145926),(1851,113945981302062516437450784),(1852,9002970478057132277913),(1853,16711852233),(1854,871548476862227118710610722833),(1855,1035950524204638342),(1856,905307647540011140),(1857,7969898762884168753285),(1858,1139548161054646492),(1859,930969599633477189230060568649),(1860,9335065929974743072916),(1861,139105000005852),(1862,113643749955258445145481289),(1863,812120101569158107083049582600),(1864,123709689569486),(1865,107603142224867673034735684),(1866,2535600813381616266737337235669021),(1867,68916741666347340694462600),(1868,139102986404013),(1869,106692426492474328196382808),(1870,7969808679346279424133),(1871,136903627710645),(1872,4990042280206309504225034221305990),(1873,7969714103204348756103),(1874,136903627546777),(1875,1148524020469432480),(1876,871548476862218111512295497753),(1877,174244678830568306901487189053811697385501),(1878,1035937876733272169),(1879,972865490711117959),(1880,1427417853497886287820331148575534319357132822),(1881,959370086871089300),(1882,1099004218327867565),(1883,1121527164602957921),(1884,17115859209289541455071325853751853129),(1885,1099008066954502308),(1886,115457138711705834291388478),(1887,9076770979996407218326),(1888,31240913382126718609381001687943051324623807365124),(1889,1148557009710751925),(1890,130853695758417),(1891,103366958029716727928528918),(1892,17114800357),(1893,21270224100671354205007912149505785888),(1894,4575283472122610548773),(1895,1842020078028251140),(1896,1062183989246545999232332513305),(1897,2576153250166027710283027342082068),(1898,1843368),(1900,959350843269759108),(1901,255046176716743414041964478484),(1902,106115624304815),(1903,8449622216635707965641),(1904,21103888044648668034536139977004335124),(1905,1139540463198052540),(1906,129757473218736),(1907,102762421346446116274118676),(1908,8301759998481479745564),(1909,1148541614467653792),(1910,75566940623003906559590578),(1911,9003002018649834406021),(1912,8302034753247350628505),(1913,7969754636151019479173),(1914,9002898420463094104198),(1915,1013431976714305617),(1916,106390158035979087915786269),(1917,140202632265903),(1918,8302025742199402438809),(1919,1013431976714756297),(1920,8117540287063193264261),(1921,8302034753247350694048),(1922,1148544913740783817),(1923,1031427680908943508),(1924,1148536116774953113),(1925,1148548761964372158),(1926,140202833731774),(1927,114852638899398225093468189),(1928,139105000005820),(1929,1031423831812767891),(1930,8523368657784919343254),(1931,8449559153044570308740),(1932,1139540462862344349),(1933,1139516819939500185),(1935,7969862721992052097172),(1936,7969898756286629200020),(1937,9335178535359059861661),(1938,1139548157631701092),(1939,9334921795540850835480),(1940,8449581680390569533588),(1941,140201625632927),(1942,626466576952123676612821041328),(1943,9076770979996205965462),(1944,5152341173534742346508954449985686),(1945,6235715653377287422097),(1946,9002984002601856114836),(1947,92919873806472),(1948,7674606730970861240456),(1949,9408879927867479834831),(1950,1121499673456427156),(1951,136905574113496),(1952,9076798002144061571207),(1954,7969961830870668173448),(1955,9076770979996205637767),(1956,1013430876934611104),(1957,6896645717611132484228220340289604),(1958,1139541011276013700),(1959,1121531563521679513),(1960,792726454291079303),(1961,1139528917520589001),(1962,1139528917520195737),(1963,7121289985950399856799),(1964,972891332455989384),(1965,564565947730744439868826386564),(1966,106393626312117862257115224),(1967,106393183441624262893076568),(1968,871548476862227120910640603161),(1969,8523368650087397916807),(1970,1130525566757953671),(1971,1013428127148531847),(1972,1031441426146336915),(1973,8449478080004202143892),(1974,129756332302505),(1975,1139516820744904864),(1976,968373436022988947),(1977,9408852908468806017232),(1978,9003002018649833898131),(1979,869290946692677792),(1980,1071986467646464175),(1981,8302007728900203028615),(1982,1099005318040944804),(1983,869298093518225553),(1984,9408852908469007302810),(1985,140201759989950),(1986,1139544861982818515),(1987,1071983719337238694),(1988,8302034751047790502041),(1989,9076798003793396162695),(1990,140204712960188),(1991,9187487472685860585624),(1992,1148557008569802909),(1993,140201625723056),(1994,129756265054383),(1995,8523368653936427344008),(1996,67405584369311056089612424),(1997,871548476862218111512295505951),(1998,871548476862218111512295497757),(1999,4990042282019735149658621567631494),(2000,1139534415213011140),(2001,21270041497080061025804663766722543647),(2002,9408911464059450671280),(2003,8117436686676624883865),(2004,9076798003793396162710),(2005,1099008066820137156),(2006,125907236135076),(2007,140204712960220),(2008,1648386740299874343),(2009,8458066897759923964227587458506773),(2010,7969930299079092674713),(2011,940873120095352198416701071405),(2012,959366238378950809),(2013,972885831676248197),(2014,9371954918370355814558),(2015,1013420427815624854),(2016,8301940149613870915734),(2017,1099004218327802020),(2018,71637267500358471861739718),(2019,9408654726441876037777),(2020,86321931657350),(2021,1031427681311695017),(2022,103367843513969610435764303),(2023,127005338443912),(2024,1139547610426187929),(2025,72241804197143180798927044),(2026,125359158239381),(2027,1148548762367180998),(2028,487338849888236706186831970438570788069413),(2029,140203236311206),(2030,314474552895283167754157989920),(2031,887308094182588581),(2032,174244678546567527706371910663945106685973),(2033,96218610172040),(2034,7261830582517546880698291272876038),(2035,21270224108098994920349051613742800928),(2036,10201079861),(2037,1842018980395655174),(2038,8458081755156015568616188358983740),(2039,999917878961578119),(2040,9335178535359059845294),(2041,871546361242042795309518037024),(2042,792726454291046533),(2043,940873120095352198416700973101),(2044,7859218286896569548936),(2045,7859218291844841676948),(2046,871548476862227118710610714641),(2047,5030592243528567605032049909596305),(2048,12027736547755672788998),(2049,255046176938117856474140295190),(2050,21270183535851542438757254739848855581),(2051,871548477969045276132095819807),(2052,9187437930889862357145),(2053,9039706321523815121043),(2054,7859258841835083341957),(2055,1040457422434017446),(2056,1148557009576632508),(2057,9335065929424987136153),(2058,1098994319703179412),(2059,9335065917328211648665),(2060,1139516821348982953),(2061,869299194304913561),(2062,136904701550745),(2063,1031442526463664276),(2064,140204712976574),(2065,812121612837113087063264665670),(2066,1067469673342738564),(2067,332153643850445943352488319017588210991189),(2068,140204444393625),(2069,1121513417351659673),(2070,1035953266741813289),(2071,3671433088694405910588113621262409),(2072,871548476862218111511355981841),(2073,9076798001593970114583),(2074,129757875667119),(2075,9408974511706863960236),(2076,7121289985950399848601),(2077,1031430430090764457),(2078,869299194304995488),(2079,5030592243528567645568295047970964),(2080,107900356057288093106585673),(2081,9335178535359395365021),(2082,62870599741582824055120008),(2083,65289410611503914898604180),(2084,1022438075987951764),(2085,1013430876733251744),(2086,7969754636150751002757),(2087,995412079304810661),(2088,139103322087600),(2089,140204511649982),(2091,1013431976445812881),(2092,106114684551229),(2093,1148555360644874430),(2094,905316443633033348),(2095,1837521980522930254),(2096,4650168178185767948605416452004964240816775205),(2097,19275915537287626663686616996913905672),(2098,16846364916),(2099,139102919237789),(2100,85770296369245),(2101,2109625644956638050465994297081897),(2102,108312298430598),(2103,99139628415845147576156168),(2104,76473745668178220984991944),(2105,5132063715993626837453504102244504),(2106,761192459464155268),(2107,136354877857879),(2108,886400735498763035597402202185),(2109,9371972933313453039716),(2110,1013431976714739913),(2111,9371702663459204046949),(2112,9408839397120100843670),(2113,7969961813278951940243),(2114,8301994206003069091976),(2115,174244678830568306901487180046611637338129),(2116,37885594327916526447673092731059240992),(2117,4949472510447701054496573549084804),(2118,17046642807),(2119,2535600813381616266737337705422877),(2120,16644751479),(2121,14362288247),(2122,9297861653862831333392),(2123,139646634762337),(2124,106390194929471083827011616),(2125,716156463525970052),(2126,15839133777),(2127,9335065929974877429893),(2128,16712130662),(2129,1035945575865442455),(2130,7932820615056929751176),(2131,1098981675319459987),(2132,17114833145),(2133,7933036810931807658129),(2134,609136020754362200886062203080),(2135,8191327264457341788313),(2136,135802303979684),(2137,74357424381469331744473255),(2138,1035941177416278183),(2139,871548477895258300936702566432),(2140,255046176864326375480163336233),(2141,114852675801898521180602428),(2142,3969979125050295112182113048403669411424706628),(2143,2576175538225075449395465706487852),(2144,314474552969101674194794111049),(2145,871548477969045276132096270416),(2146,7969952812676565639318),(2147,115153910974975868154822729),(2148,174245343525695838983103707213150439489609),(2149,69823768117495883099267225),(2150,7969714099905612619911),(2151,1035941177416278159),(2152,3671433088694405910588113956806729),(2153,945824880326280696911385862223),(2154,200664764760108),(2155,871548476862200095464049188896),(2156,1819524072808636460),(2157,8458081755156237015113465927999565),(2158,1139540463197888669),(2159,8302007721203017785497),(2160,41210611658986026595257867047414210710),(2161,6235720159176139391109),(2162,7933005268139210096788),(2163,9076798001593164652694),(2164,14647097629632178044934),(2165,1639370194458026028),(2166,67963718160773255231715762716331360260),(2167,63477573699765219866489383506567381071),(2168,115457101809208290205089886),(2169,1112495222980583572),(2170,11275280409),(2171,115461676615252667590885470),(2172,140203236565158),(2173,16980484196),(2174,869283249305419806),(2175,106113677860894),(2176,990898033041326204),(2177,4259875193194102487662000199814235111410892830),(2178,69294284820358067820682516562981871701),(2179,1130537662728151236),(2180,1148541615004565708),(2181,1825632291587963895034968969199622),(2182,1139516820744962208),(2183,9335065917328211706009),(2184,6652887869636691537966286678171653),(2185,8276168943170207795639795449389118),(2186,1099008066954502340),(2187,519993498440013365382417626641998239678558),(2189,115457138711701986000478267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755836,get4 s2755836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9041dc80dd0f6d 0x8f45278a43013e 0x8e428c87650976 0x7fc4c0423d80aa) (w 0x2642423d0fd1322 0x25d40748a331ed6 0x1c9c3eb485181ba 0x1d6c783830b06ba)) (q (w 0x223e4bb887b844e 0x223c074887b1325 0x214406e85d304f2 0xd7c4cd485180aa) (w 0x25fc52180e91e0e 0x15411c885101ba 0x7fc4d04851847a 0x266e1c183b5121b))) (q (q (w 0xb8c4cd887b04d5 0x223e4fb888f13da 0x305c4e5c6db1a55 0x6c01f844f00fe) (w 0xb8c108826104ce 0x25d440e82270eb6 0x13c4174aad92ee 0x261c11381cf04ce)) (q (w 0x9e44cd812304d6 0x12ec55689ed05c6 0x27dc44785190e7a 0x8e42e9823d10a2) (w 0xb54532423d80aa 0x3f0a135c3b1076e 0x8f417548518446 0x27c1dc87b6847b)))) (q (q (q (w 0x12ec2ef89b3135a 0x28ca04fc5190eca 0x21ee64c820f10f6 0xb8c43d8b2f013d) (w 0x197a04fc0dd0ba6 0x15ae59785df0ad6 0x197e5a580f30439 0x98469f8065049d)) (q (w 0x21ee11186bb04ce 0xe3417189db14ca 0x299443d8992911f 0x3cc1c682e306a6) (w 0x197c1db83b5111e 0x15404f82e30ad6 0x3eb204fc239047a 0xcdc47f456b8446))) (q (q (w 0x27c4fb465f9a3e 0x177c1208410813f 0x299443d89ee8823 0x206c17183b5071a) (w 0x15404f89f70822 0xc1204fc239047a 0x279211cc75b0cbe 0x89c11c409f813e)) (q (w 0xf6c03782668473 0x273c1c19018847b 0x197e18d896a8823 0x27c02a85df0822) (w 0x3a45dc8b0e8823 0x258a40dc7a70c56 0x3b4079897520e6 0x1dec27a84d11036))))) (q (q (q (q (w 0x3f54666481b8ba6 0x1644f384310772 0x13fc41783e1009e 0x18f44a789a10246) (w 0x73431d821103fe 0x27b4880836104d6 0x1e9c3b2862b139e 0x22d4537865700aa)) (q (w 0x1cf426c88bb11e2 0x206c32f84bb0a32 0xeb2208c09f0822 0x27da315ca9d15ea) (w 0x42c46b644118822 0xd84361822714ca 0x25ac18d89cf13de 0x104402a809f0ba6))) (q (q (w 0x38b4590441193ee 0x43fc0c9481b86c2 0xed20c9c4110bbe 0xd54532882f95ea) (w 0x83c43dc26b06ca 0x64c02a89ed111f 0x2bba04fc09f0822 0x104643d819383f2)) (q (w 0x27e4f2809f13ed 0x3bea47fce5b1a71 0x26ce5de899b8726 0x37cc47f87270612) (w 0x198a47fc7570f32 0xbb46a04aad8c9e 0x3b44b54aef8e4e 0xc844b54b0f939e)))) (q (q (q (w 0x1ee43568e6096eb 0x3dc6e8834713e2 0xf8427f80c5016a 0x27bc40b807b0866) (w 0x1cf425d89a113ea 0x5c1dc85190eca 0x1fec4dc87b70282 0x208417983b901ba)) (q (w 0xe601c8fe49043 0x122c22288211285 0x2d5c2ef85d3000a 0x246c47a8a6f14e6) (w 0x1dfc48e8ad109aa 0x1cf425d87650ff6 0x302410cb750a32 0x3a7404585650966))) (q (q (w 0x4bc099800f00d6 0x260c4a58fff1f8e 0x1d46ea4943933a 0xf841dc894f102e) (w 0x1edc81f811f09fe 0x7340f281eb1286 0x13d426888210c5e 0x29bc06e85df000a)) (q (w 0xee449188e11236 0x1dfc48e8ad109aa 0x146439e84bb0eca 0x187c3bd87fb16ae) (w 0x27c69e809f16ea 0x250e5ba809e9043 0x8e64fa823913dd 0x278a410c82113ed)))))) (q (q (q (q (q (w 0x137440b494b862a 0x26e44f682390cae 0x29cc5ab80dd000a 0x13541dc891b14de) (w 0x1d943bf891d15a2 0x8e628c873d0976 0x27d226ec9431042 0x27c26e88218fee)) (q (w 0x26762af904689bb 0x137604f84dd1a79 0x437a5bbc205189d 0x3ec46204b798abe) (w 0x23fc4d04bcb9542 0x27dc3fd8b5701ba 0x27c2ef84dd0ba6 0x2ad431e84389883))) (q (q (w 0x205c2af807b189e 0xd3a633c3b913da 0x27b440b834f8abe 0x31044a183b900aa) (w 0x193c3324d278cae 0x1dcc10c89f11b1f 0xd645778d410616 0x23fe3ab8ccd11fe)) (q (w 0x200a3d4c55f0f51 0x15d445185f102da 0x83425a8f3882db 0x20e4044816c8aeb) (w 0x279c3668575129e 0x20c01680650f52 0x42c0ca8197001e 0x2ee447f80dd01f6)))) (q (q (q (w 0xe841d189f713da 0x23c448e877f14a2 0x22ec568883b1136 0x195c69384d5117e) (w 0x14643b2873d0976 0x137404f83990ba6 0x35b2041cc411286 0x2ef43938aef0726)) (q (w 0x89c3ab8f070616 0xe86121826282db 0x3c0328f11177a 0x89c628816d0216) (w 0x27dc4dc89ef0f32 0x174c0418399000a 0x20e4a184dd013e 0x30044b180f312d1))) (q (q (w 0x9d4049800e89bb 0x6ac0d4817702ea 0x2d4477489908127 0x20c69e809e8aeb) (w 0x7bc0fb89468107 0x26041008948813f 0x37ec4c4409f813e 0x37ec4c346cd9572)) (q (w 0x164c2c8858113ea 0x2dd44f247a98106 0x250e4d98ab69073 0x26844f680b313c9) (w 0x2794104881c8167 0x26ce02a89ed16ea 0x261a55bcb7512d9 0x167c4fa49b39366))))) (q (q (q (q (w 0x20e24d9c0831366 0x20c2c089b31572 0x319420f49b38f52 0x248c537889d09fe) (w 0x1dfc23584671236 0x313c3fb85f113ce 0x27d408380b30b36 0x1cf425d8bb9130e)) (q (w 0x20c2b985190eca 0x26840fd80051372 0x2ce3d489b313da 0x2cc2cf894313e9) (w 0x20c2c085d31342 0x3e9c1af8b3a8167 0x40fc4e14573820e 0x2cee3d489ec8be3))) (q (q (w 0x1f8c0d483310729 0x1dcc70886d306d2 0x13fc46b83e113e2 0x313c4f384bb023e) (w 0x29bc00289b9020e 0x27943fb877f1236 0x146439e82050ae6 0x3bdc21043958eca)) (q (w 0x1940078c51102e 0xe540af804f00de 0x1fdc3bf8923113a 0x15cc62789e513ce) (w 0x26e44c38107040a 0x1428c87650e7a 0x20c2c085d30b3e 0x2cec05981ad1366)))) (q (q (q (w 0x23a401089e6872b 0x5b418589ef0432 0xab47c140218eae 0x90c22a825f0886) (w 0x3c32085739f02 0x55c0ac83010332 0x2d020ccc0fb0216 0x864094864f0b3a)) (q (w 0xc2c01089ef18ce 0x146439e84bb02da 0x2ee400289b90bda 0x35043b989f115de) (w 0x16043ab8aa906b2 0x862e981ad0106 0x61432380650ae5 0x42c1808199001e))) (q (q (w 0x3504392802101f6 0x62c3df8359177a 0x1e643ab8bb91552 0x144dc89f52202) (w 0x1ea404185810ba6 0x2cec05981ad1366 0x157c0b24021872a 0xb2c05b40b380f6)) (q (w 0x69c0d581c306b6 0xc844e840b78116 0x8601089ce8253 0x840b6c31b12e9) (w 0x2d3a0ccc0830b22 0x217c4e141a7862a 0x26440cc81a7000a 0x20c01085910b3e))))))) (q (q (q (q (q (q (w 0x66418a89fe8333 0x66601080830b22 0x24a0d6c65f0041 0xc544f2409386b6) (w 0x27d44dc84110387 0x164c0d68199000a 0x27b401080830bbe 0x261c42f89e48333)) (q (w 0x261c5a782cb9372 0x6641adc0050c3e 0xe560108315035a 0x664208c20f13c9) (w 0x6660108315035a 0x27940d6c87b13e9 0x1ea600289b90ae7 0x66404183950b3e))) (q (q (w 0x864fb8021062a 0x42da041c22708dd 0x1d9439e87f51d36 0x206c4f241998a32) (w 0x66402a89f5072b 0x3a6a42fc9cf039a 0x73442f8ff30ff6 0x217e28c87650e7a)) (q (w 0x9040cc88ad1fc1 0x217c3d441998fea 0x22b444641998332 0x13e47f980170076) (w 0x2b4453788e109aa 0x247448d8923018a 0x1fec3bf8cf516ae 0x1d9439e84bb0332)))) (q (q (q (w 0x1b344fa47a98a32 0x273c2c985910b02 0x2cd44be46cd8f52 0x164c366832112d2) (w 0x843d485810b22 0x3d405a46cd8cbe 0x3fcc0f28de2816b 0x146439e84bb09b2)) (q (w 0x80c4c347a98ff6 0x273a446c9e510bf 0x22340d648ad9036 0x16442c989e5035b) (w 0x6b20ccc0550332 0x11fc3ee41ad8fea 0x3cc0d689e4911b 0x1467a8e0b1372))) (q (q (w 0x2cd60e6903e9367 0x248c06e88e10c52 0x13d4268877f16ae 0x14643b2873d0ef6) (w 0x19a41ef4b3b8c3e 0x99c37b84590052 0x125c4f3807b0866 0x189c245894f05c6)) (q (w 0xf842b981cd0416 0x2b4453788dd09f2 0x13440d68bd9116a 0x1fd428c87650976) (w 0x30dc2418614835b 0x6b44f24b4f9ada 0x26cc08f80551676 0x27d442f887a835b))))) (q (q (q (q (w 0x164c4f280051372 0x6660cc81ad0b22 0x6b667a811f1675 0x1f0437b82af1779) (w 0x1d5c35e84a904fa 0x182c309844284fb 0x397c36d86f2855f 0x1f042298359177a)) (q (w 0x1d5c3cc86bd0f7e 0x1b3401081988c27 0x103445984988333 0x7ac7f5844508ca) (w 0x2d5c31284d50f52 0x238448e8ad11fe6 0x29bc27c803b1246 0x146439e877f1236))) (q (q (w 0x1fec67a84bb0eca 0x261c6fd89ce888b 0x164c2c8858113ea 0x1b340a08199088a) (w 0x77443246cd8042 0x31407a80b51006 0x1d9428c84f90076 0xc5436647a98976)) (q (w 0x82416541998332 0x140c589ed13ca 0x25aa366c1990597 0x382c366885f9916) (w 0x48c48646cd8042 0x25ac4f289cf103a 0x1540cc86cd13da 0x273c2cf91008d9b)))) (q (q (q (w 0xb2c2c089e5130e 0x273a165c1990d9a 0x1544f689e5108a 0x207631b84388d9b) (w 0x21163b986e1186d 0xb2a0e4c1750391 0x2dd4165c1990d9a 0x3fc088800e8d9b)) (q (w 0x1e4445048b392c6 0x1fdc3d382389143 0x442c1e486570f2e 0x1ee43d9844d0f22) (w 0x3146f180f1068e 0x2b440a084d909aa 0xec1f0891d14e6 0x1dfc48d8a6f09f2))) (q (q (w 0x12ec3b285190e7a 0x1bd211cc7f719ea 0x57c3698fdb04b6 0x108410289f10916) (w 0xf844f3898707ca 0x444dc85190166 0x50406e84d3120e 0x47c002859f0076)) (q (w 0x1dcc370868884b7 0x3c1c4f88d1f06d2 0x205c4c383e5044e 0x26e41f080b313ce) (w 0x41c4c3444d800a 0x96c26d844d0d13 0x47c28c873d0976 0x3144007425b8b3e)))))) (q (q (q (q (q (w 0x19403a806f12b2 0x2b4412d89ec889b 0x13e4491889d123a 0x1cf43bf891b14de) (w 0x33d425d87650a32 0x2a6a11cc2390fee 0x8e44e7425b8abe 0x205c40e8c668473)) (q (w 0x5440a983b90f6e 0xee43db881682a3 0x313c0a880b28f2f 0x37456884d50f2e) (w 0x298c7058a511186 0x14643b2873d0976 0x34746f7910882a3 0xf9430989f10ee6))) (q (q (w 0x1fde4fa89e70f32 0x135445a8a6f09f2 0x1d9439e84bb0f2e 0x207608f80b30a32) (w 0x1fde1f08b790fed 0x136445a8a6f09f2 0x12ec02a881d01ba 0x54428c87650e7a)) (q (w 0x26945ff89ac82a3 0x8e40a889ec903b 0x840cc82cb0d9a 0x25661dc834e82a3) (w 0x26820a8c151139d 0x20fc4d9c8ff0c0a 0x27bc69589e70f2e 0x2ee472f86db1d16)))) (q (q (q (w 0x1d5c5548359177a 0x15439e89f50f32 0x1d9453188c314d6 0x397c133483f8a32) (w 0x1d5c55483590602 0x15441f814f13ea 0x6dc4d989ee907f 0x1e645dc818f1d16)) (q (w 0x2cc3cb84db13ea 0x210402a873d0976 0x230c5358ad11196 0x20fc28c876514c6) (w 0x397c4e5418f8b02 0x2aa41ac8bbd013a 0x37426d89f50eae 0xe8c4618ad1031e))) (q (q (w 0x12ec67a8a63073a 0xe6428c87650e7a 0x23fa04ec58100aa 0x230c4f78a6b1272) (w 0x1fdc41286131d16 0x1d9439e84bb0f2e 0x27d402a89e70f32 0x160402a83990166)) (q (w 0x5444f6809d023e 0x840cc82cb0472 0x1941d0409d8d9a 0x2aa41808bbd001e) (w 0x3ec08589f50eae 0x5442c08055013a 0x66416586cd0472 0x18144a1409d8042))))) (q (q (q (q (w 0xf8c06c801282a3 0x162c28c873d0976 0xb2c04e8d3c8027 0x63e0cc89ec813b) (w 0xd6a0ccc65f0139 0x63c0cc809d01e6 0xf8c5bc89f8836f 0x32c0b888031146)) (q (w 0x25444d18089010a 0x8340fd8197032a 0xec1f081cd041e 0x299414b8d3e8197) (w 0xb8c1f283b513e2 0x3efc4f2826b13ce 0x47c27c89b90196 0x22d4705883b14de))) (q (q (w 0x34542cf834b117e 0x14643b284bb06b6 0x63c04e8021000a 0x15ca010c1b70332) (w 0x8400289b90822 0x285a010c199031e 0xc5401040cb9f82 0x3a44904021813a)) (q (w 0x16443fa81ac813b 0x666190897e831f 0x10ea010c02113ed 0x361c84c8ecf08ca) (w 0x17740a180eb0c5a 0x177467a896b0287 0x29bc5e6892311c2 0x1cf43f7877f1236)))) (q (q (q (w 0x146425d80210eca 0xbb45fd868e836f 0x1d5c18489f10e62 0x87c1e38ec113ea) (w 0x3c1c1828a9113de 0x14643b284bb1b86 0x10d211cc96b13ca 0x297c07f800f00d2)) (q (w 0x198a165c3b9130e 0x370c16543018d5a 0x15a411c89e713ca 0x13443bd84f50c3e) (w 0x29bc5e6803b07c2 0x9042ee8cf51236 0x164c2c184db0896 0x2b4425d81b709b2))) (q (q (w 0x843f7877f123a 0x1543b285190e7a 0xf046a1896a8473 0x29bc2ee823911a6) (w 0x160c26d844b1236 0x2b4425d81b709b2 0x843f7877f123a 0x273c3b285190e7a)) (q (w 0x25940f68800836f 0x20044d041ed92ea 0x7b404e884713da 0x1dfc48e8ad100aa) (w 0x1d9428c873d0fd2 0x279401085ef036e 0x5de0bb862a813b 0x2744e742398352)))))))) (q (q (q (q (q (q (q (w 0x19b419b8bbe813b 0x117c17080968483 0x2a7411c81a5075a 0x24344f6417782ee) (w 0xb8c7e98d2a834b 0xb2e7b789f48473 0x17bc04e835b834a 0x279402a81b70042)) (q (w 0xb0c881409d939e 0x7b4075880310ee 0x11b467a803b018a 0x13e43c78a890f9e) (w 0x1fa43bf891b14de 0x1d9428c873d0042 0x48c4b541ed8976 0x843f48cf503da))) (q (q (w 0x261c10482ca83db 0x7b44b589ed01d2 0x7b602a809d036e 0xc4489867d0ca1) (w 0x1f3c88d87b1064e 0x221a018c78f1512 0x1c1c06c89130cfa 0xec39e8381024e)) (q (w 0x11b44338879054e 0x29bc27c8a890f9e 0xc425d87650a32 0x13e43e7846d10ce) (w 0x29cc5378a8909b6 0x246c2cd858915a2 0x1dfc5ab8cf5123a 0x12ec3f4878f19f2)))) (q (q (q (w 0x8428c87650e7a 0x1540db835a864f 0x6de04e81ed064e 0x1d5c1b08ce71659) (w 0x16043568c5a86b7 0x13c1588b86873b 0x1e740a583af04ea 0x2cb40e682e306d6)) (q (w 0x238c4fa82cb06c2 0x298c76988cb0b02 0x1cf40db896b0246 0x15401085190eca) (w 0x279404e81ed064e 0x2a3c4d5409d939e 0x2ac440041b78be2 0x167c13c898083db))) (q (q (w 0x6dc62781ed103a 0x13441828f07044a 0x143bd84bb09ea 0x1dfc48e8ad11562) (w 0x7b63b285190e7a 0x33cc4c088011321 0x2ac40f6833706be 0x842ee85ef0fd2)) (q (w 0xc9e4008a2e83db 0x8940db83a19ede 0x1dec27a84d1060a 0x17bc55887cb000a) (w 0x6de0f680210bba 0xe8e2ce880b1011 0x6dc1b083271471 0x1f2c27a80dd03da))))) (q (q (q (q (w 0x842ee85ef1562 0x6d60da8912836f 0x1fa4460868903d9 0x99a0dbc1b70042) (w 0x7b6113903b15ea 0x17bc5588ccf1355 0xe82193c0210bba 0x17bc55887cb09ea)) (q (w 0xe860db80210bba 0xe8451c8361064d 0x1540db80210bba 0x4cc0af41b7813a) (w 0x4bc0e4413380ca 0x3c407183a28393 0x273c0db89e4864f 0xe8616a8a9c836f))) (q (q (w 0x340a1d1d01b076e 0xf8e1b2835515ea 0x30ec0d644118746 0x83c4f682030fde) (w 0x6dc04e80550042 0x26643ab911688bf 0x47c6e18a8921c2 0x33d42c085931236)) (q (w 0x1fbc0d6818f0efe 0x1dec27a84d10c3e 0x8428c87650e7a 0xc1412e83ac831f) (w 0x16241f28ba88ad3 0xd7c6798b8b1602 0x11b41538569066e 0x57c0b184f921e2)))) (q (q (q (w 0x47c86d8a6f1512 0x33d41ba891d1236 0x1fa43c78cf90efe 0x14643b2873d0976) (w 0x6dc22f818f0042 0x117c1658055013a 0x19412f418f80aa 0xbd40c741b78486)) (q (w 0x279404e805508be 0xf04506409d939e 0xb2e5ba809c831f 0x196448980c910b1) (w 0x134c4458dbb1992 0x1e3c3f8873d002e 0x347c12040c990ce 0x1aca120c75b060a))) (q (q (w 0x3247db8cc9077e 0x29cc3b284bb09a6 0x1fc486d88671206 0x3263c7873d0a32) (w 0xbd64f68c4f13cd 0x1bc52f8fcf06d1 0x27c409981c9001e 0x15d42e989a1130e)) (q (w 0x15d453782f511ae 0x3da22fc5dd0bde 0x117c062812b0002 0x32426a85810b3e) (w 0x154568891b0976 0x208c2f585e70bde 0xb2c0a091051056 0x2743f8877f123a)))))) (q (q (q (q (q (w 0x1cf428c87650042 0x205c11382408003 0x15d417a873d0816 0x1e3c00084db1182) (w 0x24745398ad10976 0x1cf404e87f10efe 0x17bc2ee87650a32 0x616580550042)) (q (w 0x12ec4c38f4b13e9 0x1cf43bf891d15a2 0x1072064c7650a32 0x29bc1f384ff005e) (w 0xbe491889d1236 0x27b44d081fb05e9 0x3242ce802f01ef 0x1fc43bf84bb09a6))) (q (q (w 0x1d9428c873d013a 0x842f585ef0bba 0x600082cb00aa 0x154017c40b0f2d) (w 0x2474568800109aa 0x8404e87f10efe 0x146439e84bb0eca 0x842f785dd01ee)) (q (w 0x3da000c0550596 0x12ec00084db005e 0x1fc43bf891d15a2 0x1d9428c873d013a) (w 0xb2c01085ef0bba 0x23044c3400180aa 0x98a017c0210fe2 0x20c4fa40f7848e)))) (q (q (q (w 0x136c1dc840b102e 0x247456884bb01ba 0x14643b287f10efe 0x1ec12d40838e7a) (w 0x1ec2af8ea28483 0x26844f3800f03f6 0x42c017808313da 0x406e810701f6)) (q (w 0x842f785dd013a 0x37e2000c2cb00aa 0x4ac1bc88270586 0x247443e878f19f2) (w 0x13e401d8a891b96 0x1dfc48d8a6f0976 0x33d43b285190e7a 0x32212dc0210fe2))) (q (q (w 0xec00383c101e2 0x33d4062825b09f2 0x246c53784bb11a6 0x146439e87f10efe) (w 0x40a080210eca 0x44442d140c9813a 0x63c19384d5120e 0x324199837b0f2a)) (q (w 0x2274544891d15a2 0x96c27c803b1246 0x12ec4698cf5018a 0x1fc43bf891b14de) (w 0x843b285190e7a 0x32604e80010282 0x125c1998b090899 0x4400a8bb10256))))) (q (q (q (q (w 0x134c4158165039a 0x417c2b2903f120e 0x32430f8ef9088a 0x1dec27a84d1018a) (w 0x2384544891d14d6 0x13e401d811f1246 0x1540a0800119ea 0x29bc25d88d30816)) (q (w 0x2743f8877f1236 0x843b285190e7a 0x1e3c2c481b48023 0x3263b2873d0976) (w 0x57c099806f001d 0x1c06189a103f6 0x168a003c141023e 0x21f41bd81270026))) (q (q (w 0x1e01d89ed000e 0x1c30f8b35158d 0x136c22583c1081a 0x13d4268801116ae) (w 0x2a2448e8ad10ef6 0x12ec27c892311c2 0x1cf43bf891b14de 0x33d408f87650a32)) (q (w 0x8404e87f10002 0xbc041400780aa 0x4601080dd020e 0x1a009cef9130d) (w 0x1e02a809d0022 0x464f680b313cd 0x33d4003811f00aa 0x8404e87f10002)))) (q (q (q (w 0xcdc78389ee805f 0x19940588083874a 0x5cc24c87090372 0x20dc457833306f6) (w 0x209c82f88630256 0x54563886508ca 0x40fc48384d3039a 0x3be4222858f0b06)) (q (w 0x1344062802f0c3e 0x2104442877b09ea 0x238448e8a6b124a 0x47c5448dcb1246) (w 0x29bc25d84f90076 0x146439e877f1236 0x1fc40008cf50eca 0x1540a08021013a))) (q (q (w 0x47c0084015800e 0x9ec13f83a48023 0x193c3ea86cb1972 0x1f3411f88bc805f) (w 0x193c454802f06f2 0x29ac0958003019a 0x20a001c5830896 0x1f5401786cb04f6)) (q (w 0x212c443800306f6 0x2b1c4328465104e 0x187c2c1903f039a 0x2d5c26d844b0022) (w 0x1dec27a84d1002a 0x2b444928885000a 0x238447a891d14d6 0x47c5448dcb1246))))))) (q (q (q (q (q (q (w 0x29bc25d84f90076 0x146439e877f1236 0x1fc40008cf50eca 0x1540a08021013a) (w 0x3f044f34003800e 0x27b44d081fb0023 0x28443ab8e84802b 0xbe0b3855f0196)) (q (w 0xbc1068b7912a5 0xb144f6844d07c2 0xf1c65c8343074a 0x11b40e9880b110e) (w 0x1e543ea85a32226 0xccc1bd81270f1a 0x2494442801510fa 0xec08f8a891b96))) (q (q (w 0x246c53784bb09f2 0x1d9428c873d0efe 0x160401087f119ea 0x2d5c26d80130896) (w 0x1c00180dd020e 0x248c470891d15a2 0x1dfc25d800100aa 0x1cf4010809d0fe2)) (q (w 0x273c16587650a32 0xe20889e48003 0x191a003c3150001 0xba406440138942) (w 0x2fa200ac3bf01b2 0xc544f2802f85c6 0x34544c385ef1342 0x1fa43bf891d15a2)))) (q (q (q (w 0x14643b2873d0042 0xa02ac4bb0002 0x1544fa800703f6 0x17bc2ee89a113da) (w 0x26e4000865f0042 0x200c1614003800a 0x136c26a80e501ea 0x87400889ec800f)) (q (w 0xe04091867f12d6 0x5443a8031062a 0x16242c8886310ce 0x1e3c86d8a73023e) (w 0xee415383e11a2a 0x2a24878846d000e 0x2b4453784f90076 0x1cf428c87650fd2))) (q (q (w 0x3d45dd40078976 0x13647fb911b01ca 0xec15380071716 0x29bc54484f921e2) (w 0x247448d8ad114e6 0x1e3c67c877f19ea 0x1d9439e84bb0fd2 0xc00080210a32)) (q (w 0xf9453884f8800f 0x560d389908023 0x6ac2308881012d 0x1d44f2829f21ba) (w 0x16040af831500de 0x3740798987040a 0x247408f8ad109b6 0x1cf425d877f19ea))))) (q (q (q (q (w 0xc00085190eca 0x27c2018c00713ea 0x2b0c1f083e50c36 0x342c15880f30572) (w 0xedc1da89e7130e 0x83c1718aff1712 0x8401887f113ca 0x27d42c080030002)) (q (w 0x80c81f4031800e 0x136c3d480dd13ca 0x47c5688a6f11c2 0x261c48e891b1246) (w 0x1fbc2c9877f19ea 0x13440a0803113da 0x1cf43bd84bb09ea 0x401085190eca))) (q (q (w 0xc6000865f0006 0x3a2c35b8753220d 0x20e4be897700ab 0x262a04bc23504c1) (w 0x2764fc8a171e36 0x16042058055102d 0x1c4fa80310772 0x2ce42588a28163)) (q (w 0x2c44f389590061 0x279478d89f48063 0x164c4c383150163 0x1c000803113da) (w 0x227a018c0010cbe 0x63c889870d0366 0x13541dd88d3114e 0xec7f58a8901ca)))) (q (q (q (w 0x13643b28a6f09f2 0x32625d85190e7a 0x3740798015207d 0x33d45ab81ad023e) (w 0x43bd84f509a2 0x54102899c802b 0xec05a80c913ce 0x2b44537898709f2)) (q (w 0x246c08f80dd01e6 0x1dfc67a8b57123a 0x25ac00180210e7a 0x146400080310636) (w 0x27c200ac4bb0eca 0x13e41f283e11106 0x22d46958a6f13ce 0xd5468584d90572))) (q (q (w 0xedc1da80f306ca 0x27b410782e3130e 0x1fc43f789e50162 0xc6c4fa896b002a) (w 0x1cf425d80070062 0x401085190eca 0x600289b90006 0x2002001c4470831)) (q (w 0x41c5bb400583fe 0x167c1a58cc6800f 0x3a44bd40159a2a 0x15840b14021932e) (w 0x50c27c4031840a 0x12ec46488e114c6 0xa1401940c98ed2 0xc94065c2a70067)))))) (q (q (q (q (q (w 0x298472a87b30f5e 0x391a066c78f0b22 0x36625d8ef90b26 0x301a07ac2cd1031) (w 0x49e34287090c9a 0x2d2454489330199 0x4ae2c884d9116a 0x32f20a1c223184d)) (q (w 0x5ce1a3859f218e 0x5da0d3c0791e6d 0x5de1af8a5f164a 0x40c20d6c6d70d15) (w 0x402c18441b583d6 0x6e617780ff02ea 0x110a0e9ce83151d 0x1af4221421d8c06))) (q (q (w 0x1bca12dc79b047f 0x1ef4166827b8dba 0x21c45ff42c5977a 0x1846cf42cb8976) (w 0x19cc1778d7685eb 0xcdc1828d17060e 0x134460987b30d5a 0xdb466e43278eb6)) (q (w 0xe9661382748687 0x2de21f3c00113e5 0x3c206c07b1666 0x107621f861c8823) (w 0x12c432083df08fa 0xf7a222c34f16f2 0x11161a784450b72 0xf7a223c3f91d2d)))) (q (q (q (w 0xe9222fc34f0c26 0xaac5de8fcb1a2e 0x1ec1d2c26304ce 0x4cc84d44d3844e) (w 0x13fe0fd81070062 0x13fa2b4d0c70f65 0x13fe2b081fb1de6 0xc41858eaf0fc9)) (q (w 0x1d4408384ff040a 0x2a7480d40318ac2 0x15ce3ff83e689ff 0x1e443c986b10e21) (w 0xda42b4886d053a 0x15d60838305066e 0xcdc1ba81cd2079 0x15a475e862913ca))) (q (q (w 0x12ec3c785dd02e6 0x30fc06641738b22 0x27c434389f70bba 0x1c0c384864f0d62) (w 0x15d410c86650cce 0xa1c49d83e70316 0x2d244998e37112e 0x12ec5ff88bb11e2)) (q (w 0x5cc64b40cd8b22 0x237449d80cd130e 0x205c4f685911c6e 0xf9c3a889f513ce) (w 0x41d2066c5730cae 0x1ab43c4417380de 0x19c433685910772 0xc468f833713da))))) (q (q (q (q (w 0x13d44f782271e0e 0xc608387510976 0xa1e18587270f05 0xc6066803107cd) (w 0xa1e1138751050d 0x8dc3b583e5024d 0x23d407b826313e2 0x326c00788b500ca)) (q (w 0x167c14380dd0216 0x27bc4c3822718a2 0xc43a884bb13ce 0xc12018c0cd07ce) (w 0x293a093c10706d2 0x28e42c98c0b192a 0x3dc52383e50ffe 0xa1c06e810b001e))) (q (q (w 0x98c15581271332 0x89c628817304ce 0x3340188a171482 0x27d2018c3e70ea2) (w 0x3d6a018c0310e86 0x12c12740cd887a 0xc2c1558e9701ef 0x158c03d803704c6)) (q (w 0x1d447a7876f0e4e 0xf9c62b8030806f 0x15ce2b08adc8063 0x1d44185872717c5) (w 0x56c7f18bbc8aeb 0x15d45f190b10f16 0x333459f8cea82b7 0x399433245758e8e)))) (q (q (q (w 0x2f8c01845838e8e 0x2b4c5ff458b87ce 0x23d443f8cb48b3b 0x23a433280f111da) (w 0x27c44c3864f0376 0x9441df87470976 0xf9c3b7875f0432 0x2a445de829d06da)) (q (w 0x56c2c589e70062 0x27c22c5c3e70062 0x1dbc3a384bb0376 0x162c06e8be313ce) (w 0xf9c018815b0432 0x89c1d2415b93de 0x162e6288173074b 0xf9c62b803102b6))) (q (q (w 0xf9a018c3e71736 0x1d1c665415b97ba 0x17c656690788b47 0x3042302c3e51845) (w 0xf9483c84190d8e 0x1ab4315c9f10c27 0xcdc3b7875f182a 0x23c449989f5077e)) (q (w 0x22ec5a488f51136 0x12ec1df84db116a 0x37485889e70e8e 0x56c3a887270616) (w 0x11c2326c9ef07ce 0x3ac476859b0b12 0x19942c18125018a 0x27c432788e90376))))))))) (q (q (q (q (q (q (q (q (w 0xefc3a384bb12d6 0x27d43b7875f0432 0x56c326803113ce 0x51a075c9ef07ce) (w 0x2f8c3908b6d10be 0x1dac4b583bf0e8e 0x1d445ed89f107ca 0x6ee1b6857482b7)) (q (w 0x13d4268815b1f1d 0x279c075803107ce 0x9c81240eb93de 0x1e0a238c6710cda) (w 0x1d4414384710e46 0x160e2688575844e 0x1c8c39384710615 0xf9c2c180ea8c9b))) (q (q (w 0x160e1f38c7d01d7 0xdb4328ca9117c5 0x199e018896a8cb3 0x2a246fc83791d79) (w 0x236c09281210672 0x389c55d8bc311ba 0x1d0c3b484bb03d2 0x19fe2ee878f0b22)) (q (w 0x1a1606e90f310bd 0x3f9c15388551225 0x389445a81210d62 0x13646528c1303c2) (w 0x27c432786850256 0x19fc4f28bdd17b6 0x1d0c2c8878f0bba 0x12ec4fa89ef13da)))) (q (q (q (w 0x2ba2095c7690ea2 0x1a16184830505da 0xc4095468986d2 0x4ae333858307ce) (w 0x32c217ac2d705e9 0x2aea095c3e70256 0x196442f46cd83b2 0xf847f2465981ba)) (q (w 0x122c82f8433109e 0x136c3168dc10772 0x29bc56888fb11b6 0x1ad2383c8c3118e) (w 0xf1c5a085a30436 0x163c3838fcd1d82 0x1d1c0a485dd0ed2 0x392432781e90976))) (q (q (w 0xb40348c1d13e2 0xdb452f8b1b001e 0x27bc3a380d9130e 0x1e9c3a882510976) (w 0x19644f681e90bba 0xe720a4ccaf13ee 0x1f04595821901ba 0x1c848588a910c9e)) (q (w 0x2f6c3c18361146a 0x1d4451989ff0e8e 0x3a446a86508437 0xdd4077439d81ba) (w 0x2bec2c083af039a 0x1e0c39087c305c6 0x27bc4f2874706c2 0x419459540ef8ea2))))) (q (q (q (q (w 0xe7407743c78ea2 0x32bc0a4821b13ee 0x12ec2c186670256 0x3be1f380eb0062) (w 0x19fc095cec913ed 0x25ac63e89ed13ea 0x24cc07f83268293 0x25fc5a4800f0f1e)) (q (w 0x32bc26c806900e6 0x25b43a1859103da 0x31f4113897d12ea 0x417210dc28701ba) (w 0x26640f68a5f1636 0x16442c98a071b86 0x23740f390b6864f 0x27dc568894f0bba))) (q (q (w 0x7b465784d900f2 0x12ec4fa89e50e86 0xa1c4f6832701ba 0x52410d875118fa) (w 0xf9c07580310976 0x3c4c007414981de 0x3c07f89868437 0x22404283c8850f)) (q (w 0x20ec568819709ae 0x2aec47288dd024a 0x253c3b485dd1df2 0x164c0f484bb13ee) (w 0x30c1778307066e 0x1344143818b0236 0xd84853408581ba 0x86c04289e5001e)))) (q (q (q (w 0x1e463e896b13da 0xe94657806900e6 0x3bc32b82270292 0xf9c3a880eb0816) (w 0x31f44b740858062 0x146c28a851712ea 0xc61f38031010a 0x7fc681828f076d)) (q (w 0x3ae1c7905a810b 0x1352077c5df0d99 0x273a0a4c7471bae 0x226c20f40318062) (w 0xa1e7108d388437 0x232447d894118fd 0x17ac36484f9118e 0x1ffc4f6432787d2))) (q (q (w 0x27cc1e4c96b073b 0x128416243e98002 0x160e3f68c96858b 0x48c4d081a51001) (w 0x217c4c3859f1966 0x27b43a1814104f2 0x31f44f3858313ca 0x1d445ed89ed13e2)) (q (w 0x19345ee458387ce 0x279c0ad89ef044e 0x160c4f689f518fa 0xfa40a083e70ea2) (w 0x325a0adc03109a2 0x1fcc64b45838fd6 0x26840918ca48b1f 0x27bc4b58a9d0e8e)))))) (q (q (q (q (q (w 0x3c4406e8159043e 0x1c8454890b10b02 0x2f8c57d83c7075e 0x14542ee82e30f16) (w 0xd845ed89f10ed6 0x160c4fa858f13ca 0xf9c3a88c970ea2 0x3eea0adc03102b6)) (q (w 0xf34337458395c2 0x194c610458f8d72 0x6ee08381ba8ca3 0x11c2333c5790b91) (w 0x2a4233fcf071a2e 0x27941b08afb02b2 0x375235ac78b17c6 0x110410a840900f2))) (q (q (w 0x38c47ea85c9153a 0x3c440cf845d0d7e 0xedc1d787c11522 0xf1c2b3872106c2) (w 0x1e2c5f189e505c6 0x273a0cfc75117b6 0x2fec0d646cd82b6 0x10ac435470784ea)) (q (w 0x16e4221442b8dee 0x2b4483047118b52 0x12ec46b88e91186 0x193c1df85170e92) (w 0x136c17b86648ea3 0x1d245688a6b1152 0x10e423a840885ef 0x1c8c3384789886a)))) (q (q (q (w 0x7ac24c47938e2e 0x1e5e3808bc28933 0x1ea665e8bd314c5 0x27bc4fb878f0ad1) (w 0x16441a087490976 0x16442ee87a88ad3 0x24c405a88128f53 0xe6c01a8cbd0076)) (q (w 0x16441a087490976 0x2d61a087490f52 0x3ae22f8c5f114a9 0x2b0452a47a98976) (w 0x93a3d8c4bb077e 0x2d44fb47cd8556 0x1fde19b8d70816b 0x2e32359d0d50d65))) (q (q (w 0x1eac33048018d8e 0x193c1df87510596 0x235c4618a6b0e92 0x2dcc1a747518976) (w 0x2a8a404c4b116f2 0x1b1c762480b8942 0x17745c687af0c4a 0x1bda409c7eb0f1e)) (q (w 0x2c644b5481d8952 0x1b3417983e70ffe 0x20967e28ee49047 0x193c30986ad0b45) (w 0x184e3b589f08b47 0x175401c83bd0165 0x23dc31540b38bb6 0x21b47f686ad112e))))) (q (q (q (q (w 0xd043a484bb077e 0x16443fc86130d9a 0x25aa315c9ed13ce 0xf9c315882798ae) (w 0x1b3434385688c57 0x27b44f387f90cae 0x15a61f3862b104e 0x2d4315cec913dd)) (q (w 0x1b341f3861313da 0x27044f740b58ad2 0x2c641f38569016a 0x279441186cd05e6) (w 0xae460440b593ea 0x9ae1a9826a8ad3 0x27da411c78b07cd 0xeda415c9f10d0e))) (q (q (w 0x427241bc20306a6 0x210685e883f8d5a 0x24cc17188131055 0x2a2456888dd1692) (w 0x1d242c88bff116a 0x80c13548478976 0x2d442386cc84d7 0x1ea2423c3e907ce)) (q (w 0x193c1f287510166 0x23d436682510ed6 0x2ffc45d88f1116a 0xfa442385910976) (w 0x1d4662b89e68167 0x9ac1c682c90769 0x30242168b8484d7 0x1d444b548478dea)))) (q (q (q (w 0x2ce1f380b31097 0xd2c00a85a51081 0x226c45f886f0b3e 0xefc26d88bb11e2) (w 0x9bc2b445a58e92 0x21061048473076a 0x12ec3c785a5130d 0x169641582e301da)) (q (w 0x21042d2876b0b45 0x1344171878b0ace 0x102c0a0865709ea 0x22ec44d88b511ea) (w 0x1d2425d83bf09b6 0x2cc1f380b501da 0x31f44f644db8d9a 0xf9c2d2c9e70b47))) (q (q (w 0xa4c37b44db89b6 0x99411a842d1083 0x1a0c11b82611032 0x1b1c415876b0c9e) (w 0x204c3c58567108e 0xbcc27a84d105c6 0x50432b83e7016a 0x22d454488f50c3e)) (q (w 0x2d244998ad111ba 0x3b426d859109b2 0x1b343a484bb0166 0x13c245821a8167) (w 0x86e13286f5118e 0x29cc46d89411025 0x136e4618a6f1192 0x177425d8a5513e1))))))) (q (q (q (q (q (q (w 0x1d345ed84db1096 0xb8c2c8874913de 0x4ae09589ee89b7 0xf2426d83e70166) (w 0x2cc1f380b50d9a 0x28cc3ff897689b7 0xae410d8c808d07 0x11cc1da89a10562)) (q (w 0xf941718209005e 0x19b404289a08437 0x5465986ad0246 0x27c410d89870b3e) (w 0x1e3c07687490976 0x159c39186cd05c6 0x1d343c58bdb0f06 0x13d4268840b13de))) (q (q (w 0x50405983e7016a 0x31f44f3421b89b6 0xf9c10d85a4908f 0x86e05983e70256) (w 0x22d454482e31025 0x2d244998ad111ba 0x12ec076859109b2 0x136c10d812b0e92)) (q (w 0xf9c05a86cd0166 0x80c13540b393ea 0x2cc2898822816b 0x4ae38487d28167) (w 0x9d210dc0a7017d 0xe4c61b426b8d7e 0x20ba1c9c7730dc2 0xe8c1b28355153a)))) (q (q (q (w 0x1ca461043a383f2 0x2ce226dc7531d16 0x32e463f48138592 0xe146d09099067e) (w 0xcfe0ee803506f6 0x1d45478105016d 0x1e2c2b08a34816f 0x3b41e4438597b6)) (q (w 0x208e1f386cd0bba 0x20be36680ed07d1 0x125c0499045129d 0x106402785810916) (w 0x2b441f2801109aa 0x2954463889b1186 0x2b5440b40938976 0x7bc09980930772))) (q (q (w 0x2f8c4c389a10e46 0xcfc20587690e96 0x232447d88db1282 0xf9452a88c714de) (w 0x1da43a484bb13e2 0xf9c3a58bdb0fe6 0x1b3407980dd0166 0x102c7c7882f1046)) (q (w 0x187c1f384f509a2 0x1d441f34093905e 0x1b34076896b0126 0x1b3418983e88127) (w 0x27bc2c08e8a8267 0x1c841f287b11816 0x1d2c5ed878313e2 0x24c36687490bba))))) (q (q (q (q (w 0x24e09980b307ce 0xf9c04983131095 0x1e340a440938d9a 0x4ce5688a6b05ee) (w 0xf9c0a4c74b192d 0x4ca049c0930166 0x261a059c64f077e 0x1e9c1f288cd0162)) (q (w 0x325c3a58bdb13e2 0x1b341e4874b12d6 0x3c6c4c940b19096 0xae468541339402) (w 0x122c1db83b50dea 0xbde7248625039a 0x2fa419fc3a10761 0x3d404b43a183e6))) (q (q (w 0xebc35b8d0b056a 0xb8c54e86f50dee 0x189c24589a116f6 0x3294568812311ba) (w 0x12ec2c98bd903c2 0x1774076874905e6 0x48c1d089a0812f 0x160483287c281eb)) (q (w 0x261c1b380f5194a 0x3b43a4874b012e 0x25e3b589e50bba 0x2f6c4f8874b192e) (w 0xcfc1db40f58e96 0x27ba19fc1ff07c6 0x2b4426c85811532 0x1da41f284f91186)))) (q (q (q (w 0x2cc07687490976 0x1da41f284f91186 0x26821f1c4bb0e96 0x16941f185ef067e) (w 0x2c436680f513da 0x2f6c4f840b193ca 0x52219fc74b01eb 0x3c42058c33f0162)) (q (w 0x167431243e38e52 0x16762b189e687d3 0x1d4452a80b31185 0x27ba059c74b0976) (w 0x1d2c390829f1a0e 0x177405988238f06 0xcfc4b587690e96 0xa7c82140b381e6))) (q (q (w 0x1d2c39089ed130e 0x20bc2b989ec905f 0x2ce4b580f30166 0xf943d888cd1045) (w 0x1d243a585dd0ea2 0xe74059833f12d6 0x1b0c53240b392d6 0x2ce05981488ae7)) (q (w 0x1e643ef84831ad9 0x16762ce8adc8d87 0xd843d8caf70f15 0x20be7888ddc9047) (w 0x25a41b08be30e42 0x1dec6ee87b090b3 0x208c2ce87211e22 0x2cc058877b10b2)))))) (q (q (q (q (q (w 0x1ec61b089ce8b3b 0x140c4db906b13b9 0x3c442058ddd13b6 0x1c843a587c30b02) (w 0x16743d88be30ede 0x2ce4f280b30162 0x16044a090f70f85 0x1da45318ed31192)) (q (w 0x167618b89b88a07 0x20ba059c0b30162 0x1c8405889cf06c2 0x2c64f280b317c6) (w 0x186a059c76b0d01 0xf7c21946818daa 0x27b42ae89e687bf 0x20be1b282349047))) (q (q (w 0x21663e08dc7075d 0x2c485086971095 0x1d2c838486597c6 0x25e451e8c5710e3) (w 0x21d63b7872309a2 0x19b41b283611fbd 0x25dc35b8f1110d6 0x21de39187210e96)) (q (w 0x21dc2b188711421 0x1e2c39182510d3e 0x27142b1887090ef 0xb8c215487f92ce) (w 0x159c4bb842b8d6e 0x187c39184f509a2 0x23344ed48818f16 0x290c09983e50d6a)))) (q (q (q (w 0x1e2c2b1876d1422 0x21fc440856310e2 0x134443a878b10ee 0x21945f187230162) (w 0x2a9420588708267 0x219409986830f16 0x2f8c391877b09a2 0x1db404b89f68267)) (q (w 0x25c0cf89ce812f 0x13d4268861f1372 0x4cc19f86990282 0x1e2c41180b117c6) (w 0x25e058833f0d2e 0x273a058c2510b39 0x67e39080b11e4a 0x27bc3c5842b10e1))) (q (q (w 0x67c39184d11372 0x27945f18133012e 0x40846d78ae6812f 0x67e36a86f48267) (w 0x3f7c1ed83650d51 0x1adc335866d0052 0xf9a19fc6530ea6 0x41c65b442b812e)) (q (w 0xf3435546838406 0x1ad635b87530cd6 0x27ca432c0711c51 0x36bc3774097812e) (w 0x21d654686d32042 0x257235ac6530d69 0x8bc33848779ffe 0x11c347487f87a6))))) (q (q (q (q (w 0x221635483da9103 0x127c37b4887845e 0x1e6c71583cd0886 0xcfc48b488b8cd6) (w 0x1a8c519489f937a 0xc644dc48a79386 0x83c35a88a69153 0x308235ac3b71712)) (q (w 0x22a404b48af8ea6 0x261c5f689a0917b 0x12ec2ee87ef1183 0x2e241db820f13da) (w 0x8d2466c2e30746 0x98440c86ef0d6e 0xd546858bfb0dae 0xbcc17188cd06ca))) (q (q (w 0x234e57a8264919b 0x25ac04b88cd1179 0x3834394888a917b 0x222e35b87531e22) (w 0x290a45ec8bd13e1 0x227c445887520fe 0x1bbc35b8a42913f 0x342c4e686d70d46)) (q (w 0x227c1aa8e2b10ea 0x233643a89f6913f 0x2c9a370c6e10d15 0x3c441aa8d0b1c56) (w 0x23563cc902d0d6e 0x22f4472c8cd13e1 0x222c3518976917b 0x26da474c96f12ce)))) (q (q (q (w 0x224a476c9db0d46 0x1f546c18ceb08da 0xec0628ad11512 0x30d472488dd11b6) (w 0x17743f78abb0c52 0x1f5639e87650976 0x1f5410786b5141d 0x38ac2c083af06ea)) (q (w 0x20c46558d6f039a 0x1ad626888ed0eae 0x19b4335888713a5 0x1d4c32986b71116) (w 0x10ac26888e90d6a 0x40d235ac8bd012e 0x23b468586b71c56 0x10ac35a835506c2))) (q (q (w 0xd6a35ac8bd012e 0x1f542c085931166 0x1e742d48b2c9127 0x1b5436b82750886) (w 0x12c48288d2b16f6 0x25bc690889312ea 0xebc1ba8afb039a 0x111c007489385c6)) (q (w 0x42c07d815902ae 0x16042c9835b013a 0x7343d384d10faa 0x3c07d8308888f) (w 0x99c1cb822505da 0x283c03d8d211f9e 0x224c88783a3088e 0x1d5c57d83af06ea)))))))) (q (q (q (q (q (w 0x1f2c45e8097139e 0x1942223c6b505c6 0x111c328c75b044e 0x111e35a88bd139e) (w 0x50c57a8bfb04c1 0x224e329903b044e 0x25a44e9807b11a5 0xd941aa836117f6)) (q (w 0x111e45e86b5088e 0x1f5235ac88b2059 0x164c0ea82e31bfe 0x405c1d18a35135e) (w 0xd844ca86b5138e 0x25e450989dd0d06 0x22f404b842b088e 0x222c3518a42888f))) (q (q (w 0x1ad643a8a19139a 0x235652488d5138d 0x235444f83610d69 0x292440d89dc913f) (w 0x22f4223889f119a 0x111e04b842b09a2 0x19b43358361110d 0x1d4c32986b7067e)) (q (w 0x19aa19fcead138a 0x308435b8229110a 0x28ca442c7530ca6 0x83c2f7907b1182) (w 0xe8c5c483b71a96 0x1344171888512ee 0x1f52443c7cb0976 0x264c0e683750b26)))) (q (q (q (w 0x1a0c57d83af1466 0x22144ed8977202e 0x1a0e44384d105c6 0x1a0c43a88851a91) (w 0x11e425b468389a2 0x1bbc107820b08a6 0x1adc58583b70dee 0x1a0c4bc8a3d05c6)) (q (w 0x102c35386a1067e 0x3d44201468389a2 0x220c35b847512ee 0x342c36b86f50dde) (w 0xd541b28bfb05c6 0x1a0c4f884f5110f 0x102c35386a1067e 0x25c21584d1088e))) (q (q (w 0xf4c1148f7c8857 0x25bc4458976888f 0x26f444589c48d07 0x1aac22986f6913f) (w 0x27bc3a986b71616 0xb8c5c483b7041e 0x1a54341889f09a2 0x10ac04b80010d3a)) (q (w 0x234c15a86ee917b 0x1ec68586b71183 0x260c04e899315ea 0x23361b383550f4e) (w 0x164c5ec8ad305ed 0x1cf425d87ef0bba 0x19ec4e142f781e6 0x28ca474c9bd138a))))) (q (q (q (w 0xad469586ef0d6e 0x279c476c07b11a6 0x342c71582f711d2 0x22f44b588cd06aa) (w 0x25c00086950d3a 0x2bd459442f78856 0x259c4bf89771a16 0x2ca44e648e986aa)) (q (w 0x43ec37748ff938a 0x21a469c8d3056a 0x254c4d281970112 0x234c03a807b05fe) (w 0x22d441d8a6f14b2 0x12ec2c98bd9117e 0xa7407980010d2a 0x283c4478a188113))) (q (q (w 0x23fc1d1808911da 0x434a869d1c56 0xd9c1aa83371a16 0x22f417b88e9119a) (w 0x25c00086950d3a 0x2bd446040898856 0x26dc54b807b1a16 0x1e9c04489d312d2)) (w 0x1a7445e836106aa 0x10ac04b80010d2a 0x113 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,812120101274010197505650245700),(2,1013416031178530975),(3,8301940156211544694937),(8,19608222563470349995623340293432573960),(9,1013431976714690720),(10,2535603292888878097688151082835997),(12,515044718053547161499015979150),(16,9150287705672744869909),(23,106114214781085),(24,6235576014846575681588),(25,32945590042491546430193692),(26,4685909879624235917343),(27,616563056158162221057818525849),(28,7261830582517546880698291272876055),(38,4848065412375731341483195644313735),(42,139103590645956),(49,972888033719361671),(65,8117450181530373357592),(66,1013416030842953887),(67,47189460025189667374672626098035130385),(68,626455993796217641831175290904),(73,6235467919659425767489),(75,9334592981636668366912),(78,60452526669347290104725532),(79,725163654659670032),(80,62870636590033325060661384),(81,4422080338314117699579800034803847),(82,106115020087441),(86,549707643026093256057979797638),(88,3557105689),(89,108202919607636519910301769),(90,1148524019194241177),(91,5131994374424177737559942561456273),(99,16711852118),(100,71282447736861470996277413896626839573),(101,274855634311405921422960656412),(102,68916741666350639430566020),(108,2576153251072574496536709065580564),(112,130855843766437),(115,954848886466486293),(117,9408965514402811355295),(119,21270041497080061025804663764105240598),(122,16712106086),(123,126457193283751),(142,954862087519248519),(147,815247201072816281),(148,864790092622233625),(149,115457138711701986336292926),(150,16711852185),(153,9408979022453518377148),(161,1139536614974136489),(163,19608465954859358163311341174744358932),(164,16980582526),(168,9408979012007419617439),(173,6678482520200327110708),(182,1008889887535661109),(183,8302021240249378193558),(185,92919001399433),(187,58337349278956849164689556),(188,9408830389920510238877),(190,9224371956933029240979),(199,27203967239142594794635270),(201,869283249036443676),(204,1143997876692525121),(207,127007553347760),(210,106113677393950),(211,110512261349521),(214,1108012517094187174),(216,140203236565190),(218,871548476862218111511356252177),(219,6494042136800291659911),(220,6936791010669057196179),(221,42040506871595643018516977896273887300),(225,12885893173),(227,1035945575395221638),(228,549711874266461908909560070291),(233,65289410665547110829727895),(246,1031430429688012936),(269,62871780364728738858016904),(270,1013432526336262303),(284,4665511347147453021144332090482857),(285,138547123134561),(286,524948239253386518023917306009),(287,139104127500494),(288,8301940149613803806870),(293,9076838540037124849798),(298,123708548448367),(299,8265100717857529208985),(301,139105067180238),(308,8449478080004806123673),(309,139104127238318),(310,136905774579814),(315,16711360596),(316,1013416031178530973),(317,1062963875161702575),(318,1139548158437171381),(319,107598678058756990325727277),(320,103365100077108),(321,103364025548837),(323,1148553159809269919),(328,113260906135695),(332,1067465272343003277),(335,139100905013276),(336,871548477895258300936769511453),(337,108203214755541699262930991),(340,1013431976446140561),(343,140202699489439),(351,864774699459543093),(352,12080586777),(353,1783494178157273166),(354,76472860120867794385805481),(355,136903762026520),(357,255046176864330880180107681814),(359,106115355779217),(373,12080840825),(378,52292277418492987725455495),(383,711654512695975969),(384,107603142224867673034735652),(386,103366241058964),(391,1843241),(403,2576158204948905229210321284620350),(409,115457138711704184554004511),(415,5131974576753941799110387325239336),(417,1139510222534189209),(423,1013420430231675033),(425,106115557081245),(429,1139531664957284500),(436,103915996954781),(437,139102986346669),(439,106692426519498125117997118),(449,106115690905630),(450,1121530457902334048),(453,106114617442463),(457,1148557008703971487),(458,1148557005348479040),(461,38388006895679902000398401),(462,16711360608),(464,869298093518217373),(465,1139516819939516569),(466,1139536611954204808),(478,107599010100150317097787465),(481,812120101569158100485777981445),(482,126034243351507530727178313),(483,1139547609687924917),(484,16710893592),(495,564564738657337360201624387716),(497,139103590703292),(499,136346421878869),(500,21269696696117403557895721817414959177),(502,9335047906772287815708),(510,8191327264457945718919),(518,8301940149614139351175),(520,68009493705639029564915844),(526,9371950409822926119070),(529,604181237950603220591672991878),(533,626455994312730980595054149656),(541,224306412503116),(546,2832539043856275085585767484291417324775481476),(547,9003051565391755419781),(550,6678482547141717557264),(551,9002857884217016131718),(559,42374274379842585135237647241185534084),(567,139103590449316),(568,73752924623208216073109653),(569,1013416030843027613),(585,126035128835749417312296977),(588,831925025839625061987854589985),(589,3542180230654153293840),(599,7563957791726800871560),(609,12618036865012607426579),(617,9335083936124767641753),(619,12544200349672429617172),(621,139103590645924),(622,810733705034899477),(623,314474553190408551085539557407),(626,73752924623210965724594325),(629,990910679573102740),(633,9335115471769868869780),(637,12617996333166656798742),(639,869298093719543961),(640,139104060407996),(641,23112715587122733278750571955184429767906222587924),(644,999917878962077846),(647,1013428127551529110),(672,16710795288),(692,9298185938879827533996),(693,125907236135081),(697,1148557008569901247),(698,9187509989583680348329),(699,126941712488478997090025498),(705,7969957318475283374213),(709,1139536611954204825),(711,125907840344228),(718,11274723353),(720,9371972920119111884869),(721,16711753824),(722,16710893640),(738,139101979811997),(741,1135030266232471708),(744,21270102396309607776060446783033704480),(753,871548476862200092715202641951),(760,19608344260406572546971165953113079881),(761,38084668604606074516504606),(770,157908964938884188368149435143232655269956),(775,7969961827575153287318),(777,15436013655),(779,1144037465621446814),(781,130857387475110),(789,17114800228),(801,68010010412655666762342557),(806,74660172403752198122938532),(808,1139537714687156393),(812,9335173997120251928597),(813,7121298999746992775313),(815,10201538613),(819,8265145769249046364316),(823,129757741613220),(826,140203706269907),(829,1139536614907257008),(831,604183957996758822215589634212),(832,127007486165158),(833,76471679380598046727929880),(834,9002857884217687482516),(835,17114800359),(836,9002826355171669549204),(838,8412688192242479177875),(840,14020097521897922011165),(852,139101979844796),(853,626471413061271037147977580700),(857,4021840609816753848364),(858,5132021616359629991797245193560136),(865,1148557009710866622),(870,761165517469425716),(871,9408979023550479843517),(880,9408947490108965511334),(884,9408979023553902420158),(899,9076838540036319576233),(904,139103322218702),(906,129359564235807841105625138),(936,16711360584),(956,21270102396309607776060447882478239766),(960,16711868629),(962,136905573982361),(964,69521204585161854402232454),(965,2040024),(969,135805055565988),(971,21270183528423902203044975291021099040),(978,113647439335600034654519384),(980,2089338282383977228402261456756809),(984,139101174472756),(987,1031432078955454612),(994,130855776870576),(996,9002880402216092672153),(998,126455716831366),(1002,23112091156729101872287734991521479714591671304224),(1003,1148553159809441964),(1009,140203706269886),(1010,7896021713497137275014),(1011,9408879931166014644392),(1019,869291495843684413),(1022,213856219611140),(1023,16711950489),(1024,14094388902452416749655),(1025,218254266122244),(1026,765085634516693075998571724820),(1027,222652312633348),(1028,8302007721201071554713),(1029,8301998718401944019081),(1030,959366236768223379),(1031,15384998937023700566036),(1032,4095636594410358423596),(1033,76473561092631299072860329),(1034,954848893111279751),(1035,125357748035653),(1036,96768366002309),(1037,1148557006153883817),(1038,129756131041456),(1039,15717068780756244143063044),(1040,138547123134529),(1041,136903761068104),(1042,564568667961435045571306504368),(1043,16711753752),(1044,139104060145843),(1045,16711139430),(1047,76472970675221550867980420),(1048,9335079428127093751968),(1049,9408979019155319259326),(1050,136351522816152),(1051,869291496783978649),(1052,12886147193),(1053,3547421),(1054,1117009261793714201),(1055,11812053073),(1056,114361021866149),(1057,1013431975439237273),(1058,1148557008704094383),(1059,16711950408),(1061,16710696984),(1062,59485346393230877836646678015892307972),(1063,3350823),(1064,1099004218327802025),(1065,126459139006569),(1066,2324523968508660645906),(1067,217707194990636),(1068,76473782561646574644363423),(1069,222105241501740),(1070,139653412757623),(1071,85772108210197),(1072,8302025743298779947161),(1073,216060075294796),(1074,7416311779893550694533),(1075,222657145061452),(1076,9371954918371362455710),(1077,1121526064957112516),(1078,21270183501184687682448588200282234940),(1079,3547445),(1080,9335174023513498091720),(1081,85767611654165),(1082,140204712976577),(1083,41210611658986025820422552859412725776),(1085,1148557006153785504),(1086,14093884498192089227295),(1087,9003042556543233335429),(1088,9076838540037124710535),(1089,8781690619463803961513),(1090,76473081517828225436713129),(1091,5132021622706933379256445911728152),(1092,21270183520993844115684454984462073888),(1093,1139536613296578748),(1094,9408965512753544028359),(1096,1472738107891236910),(1097,9335092958717990576297),(1098,84630304899092368748363784),(1100,8458081755156237015113465793757261),(1101,3481929),(1102,3514697),(1103,76471679380606842820952104),(1104,126035128804232467466305562),(1105,217709342736460),(1106,67103352950436192794558599),(1107,8412724196295184293984),(1108,11275280437),(1109,477901076598062975933941399685),(1110,1148557006153785396),(1111,139103590695076),(1112,3318097),(1113,6678405983748827086872),(1115,940873120095352198416231268381),(1116,129754184147025),(1122,1098977826827509908),(1124,3514711),(1127,1139531116745236680),(1128,314473343563590139808772784150),(1130,626467180234230146743141212262),(1131,103366958002694580072947734),(1132,314474552673922235021151223861),(1136,3514721),(1137,3547417),(1138,139101173956710),(1139,316949224343209240451831373846),(1141,9408979012007151444116),(1143,1032474637598514425730978979908),(1144,3481957),(1146,3383655),(1148,3449191),(1149,3481959),(1156,1148541615004664012),(1157,959377234770149510),(1160,972865490711134341),(1162,9335065928324669931654),(1163,1026930674324283433),(1164,8449581680390435315848),(1167,316950433453500798318284529724),(1171,1031448024021803144),(1172,4949472509238332382405489346134164),(1174,1032480683002335215376782622780),(1175,1031448023216103557),(1179,76170776109298042581254292),(1180,140202833862860),(1183,128150859817657792969162846),(1185,9408979010358152175775),(1189,1144013269855313985),(1197,8486529173794392449040),(1229,140202632143007),(1236,1144031963700273247),(1245,16712122597),(1248,16711999717),(1258,689132662241525788),(1264,59155777806808923694313832570239623236),(1293,990909029500002437),(1320,11275280449),(1321,954873080286290009),(1322,103366958043230825345597513),(1323,123159664599129),(1325,1008923978503233625),(1326,689131017068421254),(1328,115457138711705835902058558),(1329,103367511432038939215175702),(1330,140200686117036),(1331,14093889002891698135102),(1332,110511187443849),(1333,3416421),(1334,9408812373322977894598),(1335,3383639),(1337,3416445),(1338,115154907121677145612091424),(1339,21270183535851542844599138460688384032),(1340,2596457951153199336783898911285280),(1341,9408969986663605567636),(1342,12581143384562709635110),(1343,140204712829133),(1344,9408852906269715611798),(1345,16644571177),(1346,9408812373322977501337),(1347,99516071190662),(1348,3383679),(1349,3137917),(1350,140203236270257),(1351,87421443301508),(1352,135802303979668),(1353,73752444949314405024301189),(1354,7969952822025367494789),(1355,1067452076055625780),(1356,139104932896988),(1358,106115691282591),(1359,7969862721992052097160),(1360,108203214782563847118823494),(1361,963883583378350217),(1362,977347096280104984),(1363,115759370139584047006679128),(1364,1148557009576755388),(1365,8117540287063797440665),(1366,107598678076773038438522916),(1367,9408947493956987871391),(1368,869283249036984350),(1369,65287639638491247896166430),(1370,1013431976714764489),(1371,105563317805080),(1372,1148557007965921461),(1373,21270041497080665636292930020198055958),(1374,3137889),(1375,115759370031484459931009056),(1376,103669669072943054303297556),(1378,136905708183705),(1380,115457101795697489711996990),(1381,64987179143083960426365063),(1383,881448370657337257603008897060),(1384,3416405),(1387,8006751703236677795904),(1388,21270041497080665636292930020198367264),(1389,1040449724912705683),(1391,3449173),(1392,117658348609669),(1393,2454411750822624829774249354067988),(1394,73752777004220180550230217),(1395,1148557009576886460),(1397,8191327264457543114887),(1398,119307279958088),(1399,77078356052838589461323934),(1400,7969952809929397239961),(1401,972890232944377992),(1402,106115355779241),(1404,8117540287063462060180),(1405,106115489931424),(1406,999917878961823879),(1407,1013430875927609497),(1409,136905774579798),(1410,84122639433780),(1411,9150274193224595308596),(1413,139103590645948),(1414,139104663568468),(1415,98966247743509),(1416,3320765255823988736044),(1417,1148557009240989885),(1418,136905574064343),(1419,9002983995448989761608),(1420,12886376473),(1421,1098981675319402643),(1422,1098995419684708499),(1423,117110136283270),(1424,106115624304809),(1425,968384434159108228),(1430,1139548159443738805),(1431,1148524019664019609),(1432,990910129817165977),(1435,139654620700759),(1438,139102986543292),(1439,2924885),(1441,21270000932260853722454807573319385108),(1442,7969952819276588228755),(1443,1139546507558756505),(1444,3514709),(1445,6641553030194527731764),(1446,106114214822024),(1447,631425893670441575936614187166),(1449,139102986403949),(1450,3449209),(1452,8449622213886123122823),(1453,8302007728899599098006),(1454,74357461301979076927676551),(1455,139104194699472),(1456,1139534415481462938),(1457,9335065933273479381197),(1458,139104194699440),(1459,140204444647640),(1460,1144019321397502110),(1461,1040428282288341127),(1462,1139548159779184797),(1463,1144045712428294318),(1464,73752518749803148616515732),(1465,8302007725051375820960),(1466,10201538625),(1468,1013420430365892761),(1469,139102180974761),(1470,63477573699765219608126880083576602646),(1471,968358042658717828),(1472,118207768879236),(1473,7969862734086948462728),(1474,130853494923400),(1475,106114214838408),(1476,1139516820409262233),(1477,38388007003775639376035900),(1478,14093884498193632993367),(1479,74357940935342691024781490),(1480,7969952819276588228756),(1481,73752924578172770226217093),(1482,844313797031088026777872433212),(1483,116561655111769),(1484,7822320290747717984280),(1485,2039897),(1486,7969714102104837128325),(1487,1031448573777617060),(1488,74357940935341590908985522),(1489,972890232944361608),(1490,972894631259349128),(1491,136905708183753),(1492,4095636601008770613294),(1493,3449175),(1494,314474552157368362210888507414),(1495,3449161),(1497,21269757543345609902387198360010620936),(1498,21269757543346214365297005674597974024),(1499,1148557009711120606),(1502,139100905971886),(1504,115759370157600644539318332),(1505,21270183535851542438757256940415844384),(1506,21270183535851542438748247541600976928),(1507,124524082349806706056069180),(1508,9261364533069014925476),(1509,60819442221795472743220150319228502086),(1511,103064763441275221303656456),(1512,1099008066820259909),(1514,115461676898979994475085918),(1515,76473634987712128990462130),(1516,102762273731957281459183645),(1517,16712106215),(1518,16712122549),(1519,73752887527039391577047172),(1520,136904567349449),(1521,16980582646),(1522,16712114228),(1523,16712122420),(1524,106114684543133),(1525,8412616123095850721344),(1527,1013416031782568089),(1528,1071976571437711533),(1529,140204578291884),(1530,15973613741),(1531,103670111835338168452448288),(1532,1135037963283595468),(1533,1040433780048076967),(1534,21269757543345609902355670411289698312),(1535,102762421323925919114084425),(1537,21270183535851542254262790756862754836),(1538,3121493),(1539,332153643850445937005517072049050961485844),(1540,1135037963283333292),(1541,314471832406338143370275766292),(1542,106115489980583),(1543,10200981545),(1547,106115557138606),(1548,8458230324885248585012813404741700),(1549,114852675792886372512718908),(1550,16980582631),(1551,21270000932259644685932203904264806420),(1553,19275996696640531701773554442528407620),(1554,38388006850642804872568861),(1556,864776896871931929),(1557,8301994206003068993669),(1558,841834289141892124979079913492),(1559,871548477747684348346891501597),(1560,871548477895258300936769216537),(1561,972869339471618183),(1562,2596462895357238023783994054197280),(1564,12618144956902162473030),(1565,85768417288277),(1566,86867257270295),(1569,1031448573777313925),(1570,66497856775239681491239059),(1571,9408812373322977427551),(1572,2596388618048038957796489825615894),(1573,8449599696438547423365),(1574,63475173286816934754680979),(1575,8301940149613870915732),(1576,1031423831812808851),(1577,7674606730971398152334),(1578,9335025395928627650713),(1579,16711753881),(1580,16712114300),(1582,38388006895680449608409117),(1583,4095636596059961507884),(1584,959350843269857414),(1585,9076811516241478590614),(1588,136905708208309),(1589,623995531359238162279860240532),(1590,9002984003701568995476),(1591,2924887),(1592,117108257235078),(1593,316950433490317721422740758557),(1594,15973589168),(1595,968391031027835033),(1596,1026918033095172228),(1597,7121303503347291300000),(1598,16711950537),(1599,7748766872050519959116362566647870),(1600,103367843513964111937658905),(1601,1022571721747150195846537592854),(1602,123709689569484),(1603,8302034751048126177440),(1604,869299193835159697),(1606,62870636662092569238446216),(1607,841837009925958029095454613524),(1608,102763306745121808962527257),(1609,477899564961164089680644505616),(1610,17114800372),(1611,16712106110),(1612,140200686035104),(1613,102763306749625409193877524),(1614,136905708282069),(1615,7221379649562506678158902086107156),(1616,77077322904563873509220500),(1617,74357239909522245437104278),(1618,2393611563733162676467502080507924),(1619,106115020202144),(1620,102762421305909871135719444),(1621,9003038032051945513128),(1622,1148555359906750654),(1623,17114800309),(1625,287233222348656069942127542292),(1626,13208332683068834390054),(1627,1139516820744831124),(1628,38387490413869084560539692),(1629,1013428676904648840),(1630,114852638899398225093468220),(1631,16711950360),(1632,106115557138609),(1633,106115624247456),(1634,8302025743848334500000),(1636,114852638899400975483502684),(1639,106115489857695),(1640,1013431976446255264),(1641,136905708208180),(1642,1013428677844263072),(1643,8302021240249377882269),(1644,954875284611965077),(1645,136905708314840),(1647,869299193432563872),(1648,1148524019999572113),(1649,106115489849489),(1650,7969952817076222886035),(1652,139102516584605),(1653,6896645719727638112269359454502980),(1654,106115557105821),(1655,1013430876934627488),(1656,1013428676904665224),(1659,75564874335441879278280861),(1660,38388007003775639510253630),(1661,103366240837765),(1662,1035937873579024425),(1663,138552693170293),(1664,106696115872815916899958872),(1665,1013416030843011231),(1666,841837009926021082789779775561),(1668,1148555909729329329),(1669,139101174472878),(1670,125358553636981),(1671,1108012517093875847),(1672,7969952822025031950489),(1673,76473782561643824523026564),(1675,124807187701924),(1676,9408879935013365555335),(1677,1135011022027219100),(1678,140204511650014),(1679,124806717800596),(1680,1040442026653720711),(1681,1135037413527888044),(1682,9408965512751396298927),(1684,1108016365720871110),(1685,130856984846512),(1686,73752444949314401467441285),(1687,846786653983331405525146026057),(1688,16644472873),(1689,1040457422433992870),(1690,138548934615101),(1691,1148553159809417388),(1693,115457138711705833821421599),(1694,12080586817),(1696,77078356160941473930887326),(1698,139642339319839),(1699,959366238378991749),(1700,9371972920119112179817),(1701,8412616104406569263134),(1702,125357748330601),(1703,8412670170691841892436),(1704,12618117933655130808342),(1705,138553766912117),(1706,1013431976714764495),(1707,1148541614803321039),(1708,117112149426308),(1709,125356406153333),(1710,8412616116501197168692),(1711,1148524019664150688),(1712,9150539889658148102169),(1713,9003002017000365129797),(1714,1098981675319574661),(1715,56494542830464644668688735767208443908),(1716,102762421323924269040902169),(1717,9076766473646993752159),(1718,1148557009710989502),(1719,9335079442970970595496),(1721,9261373529272213880982),(1722,871548476862218113161630056479),(1724,9408654724793481027741),(1725,1148555360442638431),(1726,7932901679850289528979),(1727,968373436358566035),(1728,106113676836880),(1730,102762974748767778006278212),(1731,871548477969045275582340440096),(1732,1148557008100319422),(1733,174245675710953281637096638110207630901268),(1734,1148540514956067020),(1735,107598678058758090038738980),(1736,1139544860908814523),(1737,1148557007630377119),(1738,73752592536779443454517405),(1739,9408812373322977894601),(1740,1139532216055480524),(1741,9335025395928628043977),(1742,8117540287063797440645),(1744,115457138711701986000461855),(1745,871548477895258297638033424416),(1746,114852675792886372512530491),(1748,7969952820925855498373),(1749,129756332163183),(1750,9408979010357816729772),(1751,1148557009106772159),(1752,3320778767723590647824),(1753,1040453574143418569),(1754,9076798001594171465878),(1755,1139542110049312935),(1758,940942028977764200924333088845),(1759,140203236393136),(1762,107598678076773038438522948),(1764,786473),(1766,1071983720075550921),(1767,1148544913740849353),(1769,122609975935006),(1772,108312969494662),(1773,99135754568056224505602065),(1774,9335165015761937146024),(1775,1040449725718405270),(1776,1013428676904665284),(1778,126034354072504369630814285),(1779,1135012667871666273),(1780,12953460752),(1781,115457138711701987074228283),(1782,5111771402567281864138860839272596),(1784,1148557009576493229),(1785,140204712566957),(1786,4021840617514677665836),(1787,13960085613),(1790,114361021358189),(1792,106114683756605),(1793,8523368657784785150088),(1794,14631444681),(1795,9261364528668149719208),(1796,604183655912936430039030988932),(1798,139103590383803),(1799,9408979010357816631455),(1800,1108012515215138985),(1801,1139548157161939118),(1802,4990022473165680938117542937026706),(1803,609133602681357536391301628050),(1804,99139185693987378546917384),(1805,21270224108098389977810386484313161760),(1806,2576175539736011340464119670374431),(1809,1783495277937418316),(1811,871548477895258300936567914521),(1813,12953534641),(1814,1148557006153965749),(1815,1130537659036631188),(1817,138544975421525),(1818,74357461274957479163379847),(1820,106115489857681),(1821,981902929958609095),(1822,968391031363379333),(1823,68916741666347340694356100),(1824,972891882211819653),(1825,68916741666351189388239046),(1826,73752444949314404689027219),(1828,21270000932261458332952081026183856148),(1829,65289669010057028514799751),(1831,9335178500716188377173),(1832,8523395679932774531204),(1833,21270224100671354684636769964616515616),(1834,115457138711705835902189662),(1835,1148556458747240655),(1836,1148555360443285679),(1838,959366238379032733),(1839,12483698857),(1841,1067478469435760772),(1843,108203214755541699263078479),(1844,1765480330611507246),(1845,1148547662855405744),(1846,1148538315999994054),(1847,102762421323925919113617413),(1848,314474553264218049226603929629),(1849,2535600813381616266739538607964192),(1850,1076486768202145926),(1851,113945981302062516437450784),(1852,9002970478057132277913),(1853,16711852233),(1854,871548476862227118710610722833),(1855,1035950524204638342),(1856,905307647540011140),(1857,7969898762884168753285),(1859,930969599633477189230060568649),(1860,9335065929974743072916),(1861,139105000005852),(1862,113643749955258445145481289),(1863,812120101569158107083049582600),(1864,123709689569486),(1865,107603142224867673034735684),(1866,2535600813381616266737337235669021),(1867,68916741666347340694462600),(1868,139102986404013),(1869,106692426492474328196382808),(1870,7969808679346279424133),(1871,136903627710645),(1872,4990042280206309504225034221305990),(1873,7969714103204348756103),(1874,136903627546777),(1875,1148524020469432480),(1876,871548476862218111512295497753),(1877,174244678830568306901487189053811697385501),(1878,1035937876733272169),(1879,972865490711117959),(1880,1427417853497886287820331148575534319357132822),(1881,959370086871089300),(1882,1099004218327867565),(1883,1121527164602957921),(1885,1099008066954502308),(1886,115457138711705834291388478),(1887,9076770979996407218326),(1889,1148557009710751925),(1891,103366958029716727928528918),(1892,17114800357),(1893,21270224100671354205007912149505785888),(1894,4575283472122610548773),(1896,1062183989246545999232332513305),(1897,2576153250166027710283027342082068),(1898,1843368),(1900,959350843269759108),(1901,255046176716743414041964478484),(1902,106115624304815),(1903,8449622216635707965641),(1904,21103888044648668034536139977004335124),(1905,1139540463198052540),(1906,129757473218736),(1907,102762421346446116274118676),(1909,1148541614467653792),(1910,75566940623003906559590578),(1911,9003002018649834406021),(1912,8302034753247350628505),(1914,9002898420463094104198),(1917,140202632265903),(1918,8302025742199402438809),(1919,1013431976714756297),(1920,8117540287063193264261),(1921,8302034753247350694048),(1922,1148544913740783817),(1923,1031427680908943508),(1924,1148536116774953113),(1925,1148548761964372158),(1926,140202833731774),(1927,114852638899398225093468189),(1928,139105000005820),(1929,1031423831812767891),(1930,8523368657784919343254),(1931,8449559153044570308740),(1932,1139540462862344349),(1935,7969862721992052097172),(1936,7969898756286629200020),(1937,9335178535359059861661),(1939,9334921795540850835480),(1940,8449581680390569533588),(1941,140201625632927),(1942,626466576952123676612821041328),(1943,9076770979996205965462),(1944,5152341173534742346508954449985686),(1945,6235715653377287422097),(1946,9002984002601856114836),(1947,92919873806472),(1949,9408879927867479834831),(1950,1121499673456427156),(1951,136905574113496),(1952,9076798002144061571207),(1954,7969961830870668173448),(1955,9076770979996205637767),(1956,1013430876934611104),(1958,1139541011276013700),(1961,1139528917520589001),(1962,1139528917520195737),(1963,7121289985950399856799),(1964,972891332455989384),(1966,106393626312117862257115224),(1967,106393183441624262893076568),(1968,871548476862227120910640603161),(1969,8523368650087397916807),(1970,1130525566757953671),(1971,1013428127148531847),(1972,1031441426146336915),(1974,129756332302505),(1975,1139516820744904864),(1976,968373436022988947),(1977,9408852908468806017232),(1978,9003002018649833898131),(1979,869290946692677792),(1980,1071986467646464175),(1981,8302007728900203028615),(1983,869298093518225553),(1984,9408852908469007302810),(1985,140201759989950),(1986,1139544861982818515),(1987,1071983719337238694),(1988,8302034751047790502041),(1989,9076798003793396162695),(1990,140204712960188),(1991,9187487472685860585624),(1992,1148557008569802909),(1993,140201625723056),(1994,129756265054383),(1995,8523368653936427344008),(1996,67405584369311056089612424),(1997,871548476862218111512295505951),(1998,871548476862218111512295497757),(1999,4990042282019735149658621567631494),(2000,1139534415213011140),(2001,21270041497080061025804663766722543647),(2002,9408911464059450671280),(2004,9076798003793396162710),(2005,1099008066820137156),(2007,140204712960220),(2009,8458066897759923964227587458506773),(2010,7969930299079092674713),(2012,959366238378950809),(2013,972885831676248197),(2014,9371954918370355814558),(2018,71637267500358471861739718),(2020,86321931657350),(2023,127005338443912),(2024,1139547610426187929),(2025,72241804197143180798927044),(2026,125359158239381),(2027,1148548762367180998),(2028,487338849888236706186831970438570788069413),(2029,140203236311206),(2030,314474552895283167754157989920),(2033,96218610172040),(2035,21270224108098994920349051613742800928),(2036,10201079861),(2038,8458081755156015568616188358983740),(2039,999917878961578119),(2040,9335178535359059845294),(2041,871546361242042795309518037024),(2042,792726454291046533),(2043,940873120095352198416700973101),(2044,7859218286896569548936),(2045,7859218291844841676948),(2046,871548476862227118710610714641),(2048,12027736547755672788998),(2049,255046176938117856474140295190),(2050,21270183535851542438757254739848855581),(2051,871548477969045276132095819807),(2052,9187437930889862357145),(2054,7859258841835083341957),(2055,1040457422434017446),(2056,1148557009576632508),(2057,9335065929424987136153),(2058,1098994319703179412),(2062,136904701550745),(2063,1031442526463664276),(2064,140204712976574),(2065,812121612837113087063264665670),(2067,332153643850445943352488319017588210991189),(2068,140204444393625),(2069,1121513417351659673),(2070,1035953266741813289),(2071,3671433088694405910588113621262409),(2073,9076798001593970114583),(2075,9408974511706863960236),(2076,7121289985950399848601),(2077,1031430430090764457),(2079,5030592243528567645568295047970964),(2080,107900356057288093106585673),(2084,1022438075987951764),(2085,1013430876733251744),(2086,7969754636150751002757),(2087,995412079304810661),(2088,139103322087600),(2089,140204511649982),(2091,1013431976445812881),(2092,106114684551229),(2097,19275915537287626663686616996913905672),(2099,139102919237789),(2100,85770296369245),(2102,108312298430598),(2103,99139628415845147576156168),(2107,136354877857879),(2108,886400735498763035597402202185),(2109,9371972933313453039716),(2110,1013431976714739913),(2112,9408839397120100843670),(2113,7969961813278951940243),(2114,8301994206003069091976),(2115,174244678830568306901487180046611637338129),(2116,37885594327916526447673092731059240992),(2117,4949472510447701054496573549084804),(2118,17046642807),(2119,2535600813381616266737337705422877),(2120,16644751479),(2121,14362288247),(2122,9297861653862831333392),(2123,139646634762337),(2124,106390194929471083827011616),(2125,716156463525970052),(2127,9335065929974877429893),(2128,16712130662),(2129,1035945575865442455),(2130,7932820615056929751176),(2132,17114833145),(2133,7933036810931807658129),(2134,609136020754362200886062203080),(2135,8191327264457341788313),(2136,135802303979684),(2137,74357424381469331744473255),(2138,1035941177416278183),(2139,871548477895258300936702566432),(2140,255046176864326375480163336233),(2141,114852675801898521180602428),(2143,2576175538225075449395465706487852),(2144,314474552969101674194794111049),(2145,871548477969045276132096270416),(2146,7969952812676565639318),(2148,174245343525695838983103707213150439489609),(2149,69823768117495883099267225),(2150,7969714099905612619911),(2151,1035941177416278159),(2152,3671433088694405910588113956806729),(2153,945824880326280696911385862223),(2155,871548476862200095464049188896),(2156,1819524072808636460),(2161,6235720159176139391109),(2162,7933005268139210096788),(2163,9076798001593164652694),(2164,14647097629632178044934),(2165,1639370194458026028),(2166,67963718160773255231715762716331360260),(2167,63477573699765219866489383506567381071),(2168,115457101809208290205089886),(2170,11275280409),(2172,140203236565158),(2180,1148541615004565708),(2182,1139516820744962208),(2186,1099008066954502340),(2189,115457138711701986000478267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c0cbc69b0001 0x2112044c42b0112 0xbde685836514ca 0x10ae4f3888b13dd) (w 0xecc2588b7b1539 0xb8c0d289ed1342 0x204e40983b2908b 0xdd41ad85810fa9)) (q (w 0x30340d689f08fab 0x1ca43ce8a9d072e 0x1604596836b0e42 0x12ec3ea80dd1c92) (w 0x7343f787cb0e7a 0x1f5617183af15f6 0x26e43ea86950855 0x34ac51a47d58002))) (q (q (w 0x9d460682b9035a 0xfb410f873105da 0xd6c54883050612 0xebc3ab80dd01d2) (w 0x48c0d243ed85c6 0x27b412a8502834b 0x1a541f6877d1a9a 0x1d5c000873d0cae)) (q (w 0x10ac57d82e3034a 0xc8c16087d521ea 0x1ad434a88d4834b 0x21d44f14255913e) (w 0x434a831b13ba 0x206c4fb43ed8856 0x694000825507da 0x21144f341a58646)))) (q (q (q (w 0x17742f783231372 0x1a5447241a5834a 0x22404b81a50002 0xd8416041a58856) (w 0x22404b81a504ab 0x1bbc36b8d0a834b 0x2a5c171888507db 0xc6c3d38d5d13ba)) (q (w 0x1a9c350869b067e 0x22426880970002 0x38aa044c1a50816 0x89c33f442b9c1a) (w 0x134419f89ef0a07 0x1a9c1b087570816 0x22404b80010d42 0x1a02044c9e5034a))) (q (q (w 0x2fec370409787e2 0x67a0d2c77304ea 0x3f1437b419f893e 0x19fe1698c8c867f) (w 0x2ab2188c3110111 0x1b7437646818d32 0x1f3c1bb8cb88d33 0xc444e746b58fa6)) (q (w 0x1bec72943119372 0x1dac69746e19c92 0x21163c687be8fab 0x58a43bc11f10ed) (w 0x118414c48858aca 0x223e30390808533 0x229244fc53d213d 0x150c7a248a58a9a))))) (q (q (q (q (w 0x23063b090f0917b 0x190a466c7391991 0x1d6c43f41f583ea 0x21fe3088e0e8c87) (w 0x3aa2469c7451fed 0x1dac83c48d58a42 0xa863fc82a091cb 0x3412474c76721a5)) (q (w 0x145c16548ed8e8e 0x20262af88088597 0x108a47fc7431fd9 0x1d0c44c44238eba) (w 0x240e2ff90ca9133 0x5206cc51501b1 0x14543d440158e8a 0x193638b864c8f53))) (q (q (w 0x140a193c767064d 0x19ec79645038eb6 0x24363f58fe6920f 0x1323bcc7650ef1) (w 0x1fd4868404d8dae 0x3be29080ee9227 0x3f62490c7471acd 0x1dac87649598d2e)) (q (w 0x2de0f880b69307 0x422235ac7670d69 0x157c222499da126 0x1d5c1b68b1a888b) (w 0x26de2a9878a9367 0xbd2472c69711c9 0xefc85c42f583e2 0x22ae10588aa9397)))) (q (q (q (w 0x722481c5491205 0x7cc0bb41c981f2 0x13615a804c82ef 0x32a2077c12301dd) (w 0x1c8c43849e3877e 0xc744b548719376 0x384a506c9b90112 0xc740444a178722)) (q (w 0x12ec53e89e2945f 0x26e4517884a9483 0x3b6c1298a40945f 0x177435280110976) (w 0x27b44f7881713e2 0x12ec2688871183a 0x26e476a840b0ed2 0x9aa008c149145e))) (q (q (w 0x94e3e185010f3a 0x127c135c6dd0de9 0x273c1898088945f 0x19e461a4a419096) (w 0x1c843668e4f0dc2 0x1d2c25d8be301ea 0x1fcc2ee876905e6 0x27b404481e90112)) (q (w 0x290442588470292 0x89c45746e18022 0x1d2c34b80f4908f 0x290643889ee9097) (w 0x24c425840b09a2 0x4600886e10112 0x24c34b826d17c5 0x42136ca430112)))))) (q (q (q (q (q (w 0x10da008c9f31736 0x224480046e180ce 0xe6454189c89097 0x285c81048918112) (w 0xd3a1c9c7990726 0x111222fc45f0b06 0x117a222c34f0b06 0x14544ba445f89a6)) (q (w 0x315c2c1ca0d0a36 0x145428b8a0e9393 0x272c0dd8c3a941b 0x27c44f788170d3e) (w 0x21c44dc84bb13ce 0x27b450684d1183a 0x160c4e48a0d0622 0x28dc28a88908377))) (q (q (w 0xf1451e41bb8376 0x2b6431483e511ba 0x32aa188c5150976 0x1f8a1e2c75706b2) (w 0x1bbc2e482ad0af2 0x3e4474586b704fa 0x1e647888bbd0db6 0x6ee76a81ba84fb)) (q (w 0x315c2c1cb0f0021 0x24c34b8a409123 0x2243a584d101ea 0x22442c181bb0ea2) (w 0x196400845839736 0x428c71f46598b06 0x59401b8225019a 0x158c7e8807b09a6)))) (q (q (q (w 0x6ec26884f513ce 0x19642c1801101ba 0x7942c98310806f 0x264c34b8030819b) (w 0x1fcc2ee80cd132a 0x1a5c0ad40318ed2 0x2d1c01883851466 0xbcc3a58c1d17c6)) (q (w 0x9b4268840b0aea 0x160c2688caf0aea 0x102c32c80890376 0x2db442f4031806e) (w 0x443ff8bdd0e42 0x27cc5cd85830062 0xc65de86848023 0x26f201bc45f0889))) (q (q (w 0x1a544e340cd922e 0x28d20add02d138a 0x25e20ddc9c30d3a 0x2712136c9670d3a) (w 0x33648b80cd0d42 0xc464e6869d1491 0x12c45de86db0dd9 0x1adc3cc827d1e22)) (q (w 0x26e435189ee84fb 0x14645288088870b 0x2fc40d244458022 0x60c2bf41a59cbe) (w 0x276c34a89dc88bf 0x15d60fd880889a7 0x4428c8d3d0111 0x196633c84f88b07))))) (q (q (q (q (w 0x1a167e781070d11 0x2223a5c3931341 0x2246008851916ea 0x268472781dd1c91) (w 0x27b24b3c73d13da 0x12ec1c989670ff6 0x174c00885190112 0x27dc2c187991a3a)) (q (w 0xc63ab80308727 0x384403d847d1545 0x13d444880311f9e 0x347406e8583088a) (w 0xe4c4fb87730f32 0x25dc34a89788727 0x41c9885292cf 0x1ec34243938022))) (q (q (w 0x3645ba8d4d130e 0x11144f6873d0002 0x2241c985830eae 0x353206cc0110a32) (w 0x2dd40188fcf00f6 0x2242c184450002 0xe4e06e80110a32 0x1a1603d8fcf0061)) (q (w 0x4429839301b1 0x162c5ba40d98022 0x4428c808901b2 0x9d2044c583088a) (w 0x3663ab8bbd1b22 0xe4e35086951425 0xe4c508869b1479 0x110c1f88b788727)))) (q (q (q (w 0x26f62d485b91a9a 0x1b5c7e78aa31105 0x34ac40549c584e6 0x1b5c7e788830dea) (w 0xdac06c8273059a 0x160c04484f5137a 0x4400084451122 0x157c2ba80369017)) (q (w 0xdc4058392806f 0x426884f51122 0x2242c184450022 0x3c4416284428023) (w 0x22bc2d485b90e52 0x224008822709b6 0x3132008c4450b06 0xf8470c40378992))) (q (q (w 0xb162df84428113 0x170c78c44458b5a 0x160e36b86f48aeb 0x310c405c02509d5) (w 0x44c0d543d987b2 0x194c5cf41138116 0x206414982349107 0xab413a489184c2)) (q (w 0x26f61898a04855b 0x445868bdb13e5 0x272618a89fa938f 0x15da4e6c28f04e9) (w 0x15de2f384c10f2a 0x366a3cac45107b9 0x271a4edc6bd1f0a 0x3112160c96b0582))))))) (q (q (q (q (q (q (w 0xd5471549c78202 0x4ce17b813293bb 0x110a17bc43d0839 0xc6c4de43d587aa) (w 0x26f63b48b7c883b 0x192c67788cf1d21 0x285e2aa85b515fe 0x27cc50b820f0385)) (q (w 0x2d2a519c9ed0582 0x27644ef8a171a7a 0x3cfa4efc2c11466 0xb043aa89df0ab6) (w 0x28ce00889e893bf 0x28ca51ac7531d75 0x147c4f949df93be 0xedc1588d0a9483))) (q (q (w 0x39ec5204a59876a 0x3ca252fc51d13ce 0x1d5435b83cf1f56 0x16b426384e894e3) (w 0x36bc1d74a7d8eaa 0x2c4c3f14a9b95ce 0x110c222860b1552 0xe3c7958a7f0eaa)) (q (w 0x2b0e1718a9a955b 0x1852563cb6510a5 0x1f8c2d687bd1f4a 0x8d40ab8fe2959b) (w 0x2b347d78eef09da 0x342c36786db0e4a 0x21ec54d83a706ca 0x197c454875505c6)))) (q (q (q (w 0x2ab4179861f09ea 0x2a6e4f987fb13ca 0x2242569c07b170d 0x2b565fd86ef0d6e) (w 0x2a6e54d909713e5 0x2b7652687f31409 0x2b743fd87ef1411 0x193c24b860495bb)) (q (w 0x27c44f7894f15da 0x13c435683930772 0x1c9456688331f5e 0x4427a86e90db6) (w 0x156439f861f0eaa 0xd5457a8a651a16 0xd9443d81590416 0x22a43aa8ac30cbe))) (q (q (w 0x27cc55687550266 0x27cc84b8a9b14be 0x4cc3fd89e48267 0x2a444e7413393e6) (w 0x273c40d8ddc86ab 0x2d3a278c7991e22 0x16b435f84f114ca 0x13d43d88aa915ce)) (q (w 0x4cc278c61f0eaa 0x2c2c270866a8c0b 0x1ba63aa86b70ca6 0x27943f7860513ed) (w 0x87c18346058ff6 0x2c8442c8a9d0e5a 0x27da40dc36105c6 0x20ce30287ef155a))))) (q (q (q (q (w 0x384c22183911e55 0xabc4a1899b0b5a 0x274456e879914fe 0x4cc3fd86051066) (w 0xabe6ee86c28267 0x28a099c13313e5 0x9c41cb43918082 0x2994367460584de)) (q (w 0x42a409946c386ca 0x20ce73184e88d9f 0x273c096859d12d5 0x20bc3e048598266) (w 0x206644882611032 0x20be3aa85c31e45 0x253a163c2c70f15 0x30f476881fd092e))) (q (q (w 0xf9465a900311fa 0x177416389e70d2e 0x8dc52c89ef13ee 0xb8c73d87551032) (w 0x21aa11bcbe30e42 0x138635b8a9909c2 0x13845ed823713e1 0x1d545f1878b0e46)) (q (w 0x206636789f6846f 0x20643f98b1912d9 0x4b43678a5f046e 0xf5211bc13310b2) (w 0x15674580550f36 0xd841e384e31e79 0x5243f989e48d9f 0x1e2c5f187270d9e)))) (q (q (q (w 0x270a099c133046e 0x5264ec8a370632 0x283a11bc20f142d 0x4cc0a446cf8a46) (w 0x17dc68e41499daa 0x16b415784429033 0x29fc1b08ab91c5a 0x216618f89fe855f)) (q (w 0xabe51b89c3055e 0x25d4435c10f1e4d 0x28ec3f889ff0646 0x270c51b8149055e) (w 0xc8c4ba487b8266 0xd84788872d1cf2 0x270c43d88590eaa 0x5260a48133146e))) (q (q (w 0xd843aa8d6313c1 0x52242ccb2d0e56 0x342c12941499daa 0x4ce09989ec84a7) (w 0x9d243dc44500a9 0x1e740a18e5f1f2a 0x342a0a1c6b70e52 0x3b8a3cec2e31f2a)) (q (w 0x96e1b08b2d04b6 0x1efa47ec38d1e15 0x16d43aa879b1122 0x197a4a1c61d056a) (w 0x96c09989cf046e 0x25ba12dc1330b6a 0x9aa4e1c5270a46 0x1d54129825b0942)))))) (q (q (q (q (q (w 0x4cc0a482e30b6a 0x8fc279425b93e6 0x29fc221423f919e 0x1874256864093c3) (w 0x7ec46789e10886 0x27862da8555142e 0xd3c1e5893913ed 0x13d44b589e120fa)) (q (w 0xc6c09449e18b6a 0x4422507c9e10253 0x40c8454a5994fe 0x131c7c081850016) (w 0x1d5453f81510886 0xdac06c827319d2 0x43c11f41518b6a 0x28240cc85b50aaa))) (q (q (w 0x3bf40cc415182a2 0x1b6c2218a09098e 0xb340a88d2b20a2 0x283c2da836b01b2) (w 0x13b407e841082a3 0x286c30e8235098e 0x27920ccc55103f6 0x5460a8823f8fe2)) (q (w 0x355c208c94b1411 0x25aa4a5c5b50aaa 0xf724a5c94b0252 0x43c74487331a8e) (w 0x283e2da85551dfa 0xe462448391080d 0x128406c82cd04d5 0x9ae2da894b06d6)))) (q (q (q (w 0x4cc4f98151047e 0xe420a8c25b0292 0x2a6220843d0152 0x96e745814300a9) (w 0x52409985b502a2 0x54637188fc8293 0x4621c8c49d0c81 0x12e43ea4407819e)) (q (w 0x5244db8132893b 0xdac06c41339466 0x526107880881b3 0x2762371c31b12e1) (w 0x2ab427842af855e 0x1dec45482af09e3 0x1b3e28f86ce855f 0xabe52882af13c9))) (q (q (w 0x261c1d98bd5105d 0x37a44a7820b053e 0x20267ae88308767 0x20ca47ec10f10b2) (w 0x2164280872b022e 0x20ce1b08755165a 0x258a42cc8fd13c9 0x252e31488d503aa)) (q (w 0x20ca52fc1e1130d 0xc8c4b648099012 0x273c42c856d1012 0x2474535877b09ea) (w 0x1a8c3bf892311c2 0x1cec4fb85dd1372 0x1d9436782af1152 0x18ba157c9ed0266))))) (q (q (q (q (w 0xaba2cbc4910b2e 0x3a02157c9ef14a2 0x202627681610992 0x86e17380770435) (w 0x22a44fb84f113a1 0x27dc27889e49067 0x2022278c83305e6 0x2682404c5591436)) (q (w 0x26021d9c3b303aa 0x1114129483383c2 0x267c47e896490b3 0x286c547880893a3) (w 0x7e41c582529013 0x33a4419438b8eaa 0x2532419c99f13a2 0x110c24581e30436))) (q (q (w 0x16b42df8625130a 0x23f41c585810b86 0x23f44e7421b839a 0x20cc0ed83b28717) (w 0xece41981d912d6 0xe2c41a83611add 0x25a21c5c6290b02 0x7341d988310436)) (q (w 0x22a419189e50716 0x2a2447084f10bba 0x247448d892314d6 0x1cec4dc86a30efe) (w 0xabc3b2877b0266 0x1b8210dc9ed13de 0x7747cd42af8ab2 0x4242e188088717)))) (q (q (q (w 0x86e528821a8767 0x25d4454886b13b1 0x13c610d851f0a4e 0x147c2788a5113fd) (w 0xa5400c421b8436 0xd846984019817a 0xdba05ec9b90ef6 0xa561d7862906ea)) (q (w 0x25aa1b7cd311371 0x3c44396836f1cf2 0x26e41918755017a 0x1dec4dc8a830ef6) (w 0xb4c13a40bd8436 0x258c0f189448437 0xdbe0ea829e85a7 0xf94387803909f5))) (q (q (w 0x187c05e44f18faa 0x1bd436b82528dc3 0x18b4314848b0b02 0xed415b8d0a9013) (w 0x20c610580bf076e 0x2682419c2e100ea 0xdbe1cc836f0746 0xe8c1b78f7f05fd)) (q (w 0x434547436f839a 0x1ec7fd89a102ce 0x261c4f38aed03aa 0x1d541d94835839a) (w 0x13c627889f08767 0xece4c383b313cd 0xdba05bc0b71e65 0x253a1b7c2e31712)))))))) (q (q (q (q (q (q (q (w 0x3ed2435c9a1016e 0x3db44fc8ad7079e 0x122c00888fd8d6e 0x261612b8a0092d3) (w 0x253a4e8cd5b0e76 0x279424b848b1066 0x248c470862d0dc2 0x1d9409989d10efe)) (q (w 0x20ce370851f0c3e 0xc44278fcf09e1 0x273c582843b00ea 0x29bc1288011129e) (w 0x1b843b284f191ea 0x123484c8833062a 0x4cc28f862d092e 0x2cc19986d093b3))) (q (q (w 0x231c46488fb1282 0x3f3c4828a3d14aa 0xc4226829d10c6 0x1bfc6ad873b021e) (w 0x246c3bf86fb0dfa 0x20cc370876513b2 0x18b424b848d2132 0x261a059c1330a3e)) (q (w 0x2cc2c389cf19d2 0x147c3148833062a 0x21ac4c340b38266 0x44278858713aa) (w 0x246c3d244f18b02 0x125c05984f10b0f 0x18b43149099091a 0x1b8428f87650266)))) (q (q (q (w 0x4cc6808833062a 0x2792059c51f0eca 0x2cc370836f86de 0x267c05b894c89e3) (w 0x27544c385c319d2 0x7740f281eb062a 0x1b8400880b309e2 0x1bbc23c887a8167)) (q (w 0x279435b82e31eda 0x34f205bc0b30dc2 0x2cc37080b70b16 0x274c12b89f88167) (w 0x286c11a8fe2816f 0x94c13789e700f6 0x2cc37084f18eaa 0x2384314858105e6))) (q (q (w 0x1d9439f877f1246 0x25a44f281330a3e 0x1dfc49188e10c5a 0x95c27846d18e7e) (w 0x4cc31485810c3e 0x1dfc49188e113ca 0x187c3b2813313a2 0x13c637080b30a3e)) (q (w 0x1ec27883a5139d 0x2cc370861f016e 0x147c3b281330da2 0x3c82278c0b30dc2) (w 0x2844087811f0ab2 0x1bfc39d8d5b09fa 0x2cc4f344fd8eca 0x12e408f87788da3))))) (q (q (q (q (w 0x34f40878aab02ca 0x13f4368855900f6 0x1b8428f813314de 0x4cc2c384f10166) (w 0x1dfa2c3c51f0eca 0x237c5378b5509fa 0x161c2c08ff311b6 0x1b8428f87650266)) (q (w 0x34f227ec4f10166 0x13f44f3807b074a 0xe9605986e109e2 0x7347fd81091069) (w 0x7941d989a489e3 0x13c41b781cd03ba 0x1b8400880b3074a 0x218c1528e688167))) (q (q (w 0x2792152c8e5196a 0x177c37089a10746 0xc21b7c3150166 0x26844cd89cf160a) (w 0x174c2ef836f0022 0x17744fb86e10166 0x33a44c540318166 0xc44b540b393a6)) (q (w 0xe8e1e7843286df 0xe964e7831b06dd 0xdbc37083210729 0x69c05443b3874a) (w 0x303415c86bd0886 0x94c1b585010f36 0xd8459082e3165a 0x110c0a18f108153)))) (q (q (q (w 0x16042d685bf133a 0xdd4468848b0152 0x2c8430b8c3d042a 0xd8440d8afb19d2) (w 0x4cc27a89f713ca 0x1b8428f861f0eaa 0x19dc1d2836f0062 0xc61b783210766)) (q (w 0x1774190839513ed 0xdbc37083a50062 0x2a619089e48063 0x248c47082e31011) (w 0x224c4f7873b0efe 0x147c3b287550266 0xc44f883a50dc2 0x27da0d3c36f0152))) (q (q (w 0x69c2ee85df0e96 0xc601883a513e2 0x3c17a8a9d1025 0x253c2e18113138e) (w 0x27944c3829f1342 0x7a40e686e10eaa 0xc40f381d903c2 0xad407b403186de)) (q (w 0xf3c03d8b87086a 0x214c4f38aed158e 0x3de171869b0cee 0x44e01886e10022) (w 0x1e7404184a91b31 0x1a0c35b83cf1eda 0x1e9c089896712de 0xc434d86950cee)))))) (q (q (q (q (q (w 0x29f422140838dc2 0x23f41e7849f0952 0x25b456b8a0113f2 0x1a5437080110106) (w 0x25e2041c0310d36 0x50c16241138582 0x1ba47888b0b119e 0x102c3508d4d110e)) (q (w 0x67c7e788588287 0x27c40a189e700f6 0xc43aa84f505c6 0x279404186e10226) (w 0x12a46cc80548107 0x274c4458f6d0f3a 0x1a543d384d3152e 0xb04370831b0d36))) (q (q (w 0x27c404180310282 0x4a404181410582 0x19aa02acd3d0106 0x1b82041c45508a2) (w 0x26144bb4113872a 0x25b41b08d168253 0x4a42c58227108e 0x25bc1e7846e8253)) (q (w 0x1b844f7858b044e 0x50e018869b0d2a 0x214c4f383611115 0xc434d867713ca) (w 0x67c1908142833f 0x95c501419f80aa 0x2dc4b741a792f2 0xa7e0878684816f)))) (q (q (q (w 0x1a840d380b712d6 0xc4370861f0252 0x2de0cf805505e6 0x236c5378a891379) (w 0x177461e880906ea 0xd8440d82e31642 0x2dc4f289f713e2 0x147c3aa81330226)) (q (w 0x44e0cf80550dc2 0x27c42c5829f1a99 0x15401886e112d6 0x44e0898321033e) (w 0x4a650186951401 0x1adc4b5857514bd 0x27944f8885301ee 0x44c01886e10022))) (q (q (w 0x279440d89a081ef 0x2dc0a082c103b2 0x44c370875501ee 0x10dc02281c6816f) (w 0x156403d84b318a6 0x3de1c9896712b6 0x1540a1858b12f1 0xc437084f501ee)) (q (w 0x2dc0f581e9039a 0x1a844c940f78226 0xbcc14f8ce90166 0x3dc02a896b0ca2) (w 0x1b8405b81e903ca 0x160a018c1130062 0x286202ac0d9059a 0x25ba059ca490d36))))) (q (q (q (q (w 0x2f205bc9790d36 0x28bc30e40bd9daa 0x2ae416881ff0f36 0xfcc30e40f7965a) (w 0x245447584c7055e 0x15440878efd03f6 0x16d483e904b0962 0x17bc38587d48227)) (q (w 0x50e5448a6f0666 0x15442da875513b5 0x5e62638178833f 0x69e21c8041085d) (w 0x201a0e3c03113d9 0x279214fc85b07d6 0xabe0e3896b046e 0x239a162c395139d))) (q (q (w 0x26844f382f58bde 0x27dc4e78005187a 0xc6c099873b058a 0x27bc0e380bd055e) (w 0x94c52c8942855f 0xb8c2da875509ea 0xb1624181ff017a 0x34ac16280f701b1)) (q (w 0xb8c157907d2096 0x71c2da80bd09ea 0x9ac4f040f793ca 0x41f473f8b7884d7) (w 0xb161bd89a0855f 0x1af45bc8a0f13a5 0x1e3427c87bf07c2 0x50c1998a67062a)))) (q (q (q (w 0x1d943aa81330bde 0x246c5448a6f0b6a 0x7ec07b80bd1342 0x4cc16287a5142e) (w 0x285c0fd80f70eca 0xfcc08981988287 0x41f45bc82af16f6 0x285c2da87550962)) (q (w 0x50c29189e70227 0x25ac3e580bd09ea 0x3dc1cc80bd04d6 0x24e40894143838e) (w 0xe4c4b3819f20fa 0x13d40e385b50286 0x15c1e14113817a 0x3dc19081128287))) (q (q (w 0xf94261884c81ef 0x71c2da825a8227 0x3de4f880f7017a 0xc607b803113bd) (w 0x1520ccc27301b1 0x12844e2419f8962 0x16d41b580d900aa 0xc40e380f709ea)) (q (w 0x16d40cf4055817a 0x3dc01880bd00aa 0x147450a4031838e 0x23d40894055946e) (w 0x15c46d80bd94de 0x14745da862d00a6 0x251a07bc3e50ed6 0x25ba089c1e503d6))))))) (q (q (q (q (q (q (w 0x38120cfc51d0a42 0x14f428341c79cda 0x151c3c5425b898a 0xabe36a8d2884d7) (w 0x3a162c71d0a0d 0xd2c5e143339c82 0xdbe0f0859906d7 0x399c233870f09f1)) (q (w 0xe960f5862c872b 0x329c6678cc11a05 0xf0e1588cde8767 0x354195819b0309) (w 0x12c446743eb837a 0x120e2d48ab488a3 0x308a269c4511445 0xefc34b864f0d5a))) (q (q (w 0x28fc3df8a450e8e 0x3a2c38b877707c2 0x28547d48509107a 0x28b45b08483037a) (w 0x25ec26984d10022 0x7ec320848b0f36 0x134e3c585a90c8a 0xc44b8832113f5)) (q (w 0xc844b944f18022 0x42d415e827489fb 0x11047d485090eee 0x13f627e89fc8aeb) (w 0x120c37586e70aea 0x60c0de81c1037e 0x7fc0fd84d309e2 0x1f0c14b86410c8a)))) (q (q (q (w 0x60e3cd85a90f7e 0x13c40c18b6109f9 0x19140ff81fb09a6 0x142c27e41838b52) (w 0x1c5c38e857f037a 0x7ec26984f10306 0x16a4322879b03fe 0x142400684048307)) (q (w 0x6fe19583eb030a 0x42b20e0cf410809 0x6fe0df87c30e2e 0x34f44fc8beb0831) (w 0x1cf43bf8923113a 0x8fc20843eb9a9a 0x279c297908d07d6 0x3541f081850332))) (q (q (w 0x1ddc68e8fa90a0e 0x122c2658b61037e 0x3a2c1028ef10306 0x1e6c22086410c8a) (w 0x444f584830b52 0x1c5c70a8fa8830b 0x132c5b0819b0f86 0x1e6c0be81830c8a)) (q (w 0x4427e419b8b52 0x60c32282130336 0x16a432084b5030a 0x14cc297896e8337) (w 0x3d0406a813c8427 0x2d840df87771f52 0x11044b981bf8996 0x1e6c24180110306))))) (q (q (q (q (w 0x16a4322819b0412 0x11040df423f830a 0x191410481830f36 0xc6c4eb41838b52) (w 0x66c596823f0306 0x61400885a90f36 0x1e2c4f941838906 0x11444f441838306)) (q (w 0x60e0c185a90c82 0x141a0c2c3651d31 0x17ec1c8419b87de 0x8fe1df8dc4837f) (w 0x28c21c8c47f0de5 0x15140cd43eb8ec2 0x1cbc349419b8bf6 0x141a208c7770a0e))) (q (q (w 0x1dd45db44518e5e 0x134e23a84428907 0x10140b7c16f0885 0x99456a811d029e) (w 0x9bc7b78549046e 0xae45c483c304e6 0x83c76a82c9076a 0x53e2568860823b)) (q (w 0x2dfa08ec11d0b72 0x152408e81631d5e 0x3fd4826411d841e 0x83c16483c3023a) (w 0x60a08eced50a92 0x342c57d41838bea 0x47676a820f023a 0x47211bc7170589)))) (q (q (q (w 0x4762a4820f19aa 0x474139c1491da9 0xb163908d72823b 0x3292278c0090279) (w 0x292a27ec51b0b3e 0x1ee22bac1330fd6 0x5e22c1c7b50df6 0xfec7eb41798b5e)) (q (w 0x14e46b045878dbe 0x1dd42fe8d6c8b7f 0x8fc63787d48b87 0x252230bc4bb0a2e) (w 0x194603b80712136 0x26944a9812f14b9 0x5a40b18eaf0ca2 0xd961b28a9c8ca3))) (q (q (w 0x1a0e0d8804b21f1 0x1a1638f87331e69 0x1b461178d1f1885 0x141a21dc5850875) (w 0x3a3a36fc7270e66 0x28cc4f546e18a5e 0xd1c4ea83088dd3 0xd237ec2f3066e)) (q (w 0x35ec27d40358682 0xec23a5ca6f1906 0x1f523bcc20906a6 0x28723cec4c10bce) (w 0xcca3d2c0110062 0x1ddc56d854d1e8e 0x1adc51a433387ea 0x1ee62a486488f6b)))))) (q (q (q (q (q (w 0x120a001c44b0005 0x3cd41ee444b8bfa 0x1cf42958c2c87bb 0x20262358b10900f) (w 0x39f2072c0e521d1 0x11d4202481383c6 0x20d62d98cc49067 0x1ee2423c91f09b1)) (q (w 0x16dc27547b98bfa 0x21662fe8c62909b 0x211a42dc5a70c89 0x2d4c33048478e7a) (w 0x2d6a430c70f0b02 0xec2435c549026a 0x14f4274487b98f6 0x224e3ae84e8910f))) (q (q (w 0xec2468cd930279 0x158c5b348eb9a12 0x24162ab84e891fb 0x213248ac7432191) (w 0x17ec7a0484d8aaa 0x250e2fa8f409273 0x1e7c3d081a51fad 0x69668e86d30e52)) (q (w 0x253600887431495 0xca4137838d06e1 0x25a608684ee92b7 0x3d040988b93001d) (w 0x1c6c39185430a16 0x43c759450b8e5e 0x266e2cf902e930b 0xbf438687131805)))) (q (q (q (w 0xe2a386c743100a 0x2b3c26a438b8a2a 0x1c4e3a38ad114d6 0x156c3a783dd2011) (w 0x14c3b580bc87bb 0x20b40a540bd80ae 0xabe1fd82ae8ab7 0x3c5a402c0291015)) (q (w 0x3ea2405cf29079e 0x381421c482d8c12 0x1d7c71a885c933f 0x169c2d984d2937b) (w 0x2dba4e3c6450c92 0x220412549d18572 0x17042d784429103 0x275e3ae8e4493a7))) (q (q (w 0x17424ecc5b31e91 0x13244eb49db8fea 0x1ce42cc908693af 0x7260f781c893bf) (w 0x277e3fa81e313bd 0x3ea24f0ccab1c55 0xfd46f04a0f8bea 0x25a61e889689423)) (q (w 0x213250bc5af09d9 0x40c276484d8212 0x3a517c75d0992 0x3562069c02501a6) (w 0x3abc0b484ed003e 0x213610285b7109a 0x1432360c6c11039 0x11042e6481d8262))))) (q (q (q (q (w 0x177470d4a31887a 0x14b46d14a358fd6 0x16644ea84ec948b 0x110a4eac4d10b02) (w 0xaec0574a518b4e 0x296619483968577 0x110a52ec2b904e9 0x2408c4a67894a)) (q (w 0x2a5e2038e089523 0x3a42103c2071c71 0x192c2fa8a998942 0xa5c52e4a9b8c8a) (w 0x297619486f70dea 0x2a6c66a89d914a1 0xfc1274a518a7a 0x1e0c38d8eb69537))) (q (q (w 0x14547694aa98ede 0x3922556c5dd0e86 0x2ad62c887430976 0x2b0e1018d5f106d) (w 0x3922563c54b0f15 0x3022566ca770e16 0xd8e1a983630dae 0x2fa40f98ced199d)) (q (w 0xb44685842a959f 0x277e29a89de8857 0x4452157c777055d 0x3e2c2024ad58d72) (w 0x121c15d4ae99cda 0x15c02988028577 0x13142a1850680a7 0x6c4341840280af)))) (q (q (q (w 0x1a0e3bb8056890f 0x11d433ac67514d9 0x2e54423447988f2 0x29b621e8fbc908f) (w 0x196a57bc0a70885 0x18342414afb85ce 0x1c1474644838db2 0x237c5688b5517fe)) (q (w 0x14d4350862911ba 0x14440a985069603 0x178424686249613 0x1ebc06588c0961b) (w 0x246c1928a731512 0x1dfc67c8b8b123a 0x1f5a065c7610f1e 0xffc78a4b138eea))) (q (q (w 0x1a41f983a2964b 0x164425d80ee8747 0x4360868d2c81df 0x302593c0651da9) (w 0x35f2594c20b05ce 0x784065417f82fe 0x2cce2f28f609657 0x238431481e91655)) (q (w 0x14e439c877f1246 0xe02595c7ef0ec2 0xa9c88d8b11068a 0x21e43c787d31caa) (w 0x1664595438190ce 0x21e60068a9090cf 0x2a46274906d0afd 0x52a595c7190afd))))))))) (q (q (q (q (q (q (q (q (w 0x1ce485d4b35a066 0x24163a789049673 0x1f847f882b9176d 0x12342f14b3b8f32) (w 0x2d063aa8b3a8bc7 0x16643f5874506d5 0x116c1ed436b8f1e 0x4d454f40238046)) (q (w 0xe562328394968f 0xa2619482890559 0xfaa156c83d12e1 0x79480243eb966e) (w 0x20f6350877e88cb 0xe25a5c0751e6d 0x29bc27d84f90e1e 0x133c5c7403991ea))) (q (q (w 0x133e2678ba0969f 0x2f5a5a8c75b1d69 0xf5c3394b538996 0x28b21ebc75b045e) (w 0x21e2339ca230022 0x131c27784e90b5e 0x12f42c488a096af 0xce192803296b7)) (q (w 0x1adc88a904f0f69 0x1a2c122836896c3 0x11c43268f07126e 0x2db6329875b044e) (w 0x3bb25b7c7631795 0x1dd442c4b778eb2 0x2de6202850c90b3 0xc46684492045)))) (q (q (q (w 0x248c44e891d14e6 0x1fa439c87610efe 0x3af41538e548007 0x169c2d9844296f7) (w 0x253639e894c96fb 0x1521f5c77b07d5 0x1d7458e40558d9e 0x5fe178817e8d9f)) (q (w 0x1b42455c2711155 0x154457246d1822e 0x1ee610787b895cb 0x250a0dfc545037d) (w 0x133440e49438996 0x28462a28a10903b 0x11e258ec7191c0d 0x1fa459c44798c1a))) (q (q (w 0x1b8635086e09673 0x297211fc747047d 0x26f41f542898512 0x19d6306867487d7) (w 0xe5230bc7470c2d 0x43c1ee43958ed6 0x26f628a8ab487bb 0x1192389c3bf0e25)) (q (w 0x1dac2f844658ff2 0x271613789c48be3 0xdba4a5c5df1295 0x1d0c27e436f8e8a) (w 0x32628a80c889fb 0x10da05ec05d0179 0x1eda52ec07b0abe 0x814871810707b6))))) (q (q (q (q (w 0x2eb46a68987023e 0x26844fb8a5d184a 0x12ec268896b139e 0xc8476a80010a32) (w 0x11f4301843d062a 0x444fa84770c02 0x49c238893688fb 0x19344f88e110ca6)) (q (w 0x279c3ad82270d36 0x3532301c9cf1a9a 0x98c52ec9cf044e 0x10042018aa3048e) (w 0x74c12044018c06 0x74e2af8ed503f6 0xee427c892d1185 0x129c579843907c2))) (q (q (w 0x137c4fb85f70886 0x261c2cf81d31342 0x27d44e780071a6a 0x13d4200807b0abe) (w 0x253400884d10eca 0x3b5428c84bb0ef6 0xe6418a80010efa 0x9065ba847d0ba6)) (q (w 0x11c436b8689126d 0x1a6c4f8865316da 0x35344f38a5d0eb6 0xe6418a84d1139e) (w 0x3464223800e8803 0x100c206824e8807 0x89c13182670556 0x3b5403d8c510eb6)))) (q (q (q (w 0x100c0d288528807 0x261c4d08c2513ee 0x27d44e7800703a6 0x3b542008241062a) (w 0x26b2003c0010022 0x2dd20d2c9af0d2a 0x2a2c4604007800e 0x34ac35686c7119a)) (q (w 0x25bc2cf85ef1dca 0x14350896312ca 0x44bb827905c6 0x25ba0e9c01112fa) (w 0xad44bc869b1a56 0x2bd41ae8c1717f6 0xfc2274241a076 0x2bd413082670482))) (q (q (w 0x74c81d875b044e 0x1c76a800112da 0x9063ad844e83a7 0x27c434d8d2b13cd) (w 0xd7460b8bfb056a 0x984133803f0482 0x3b54113903b15ea 0x30f42f784fc8483)) (q (w 0x144c3885f1342 0x444fa876504f2 0x74c05481d31daa 0x74e2cf8986800b) (w 0x214c17184b11b7d 0x27944fb82411a9a 0x3b540008007000a 0x1c4f2400585d6)))))) (q (q (q (q (q (w 0x9061398d4c800f 0x8f6111823d0ad5 0x9ce4f3869b13e1 0x12b411e8275138a) (w 0xedc14483290942 0x3b5410782e3076a 0x1400381490482 0x426884f51daa)) (q (w 0x1e1f081b0800b 0x2b520a4c20f1085 0x1e7c40c423d879a 0x5242bc8afe8483) (w 0x196472a4279841e 0x10065468dbe85d7 0x1ca45f982ab0d15 0x128424444038ee6))) (q (q (w 0x288434e89be881b 0x113e0088a1e888f 0x27f223ec49121ad 0x13f650289fb000a) (w 0x23043128cb918bd 0x254a301c7f519f2 0x2994590465983c6 0x1df61e986708d13)) (q (w 0x3c4240cc10b0609 0x210e3a986b71792 0x24b63ba85fd1e81 0x355249bc1011ee9) (w 0x11b446049538bf6 0x119c460446b88d6 0x43c7fc446788d2 0x17e442d446980ee)))) (q (q (q (w 0x191422986488bf3 0x12ec56088d690b7 0x7060e082369183 0x26fe25d851713c5) (w 0x27f621784571c85 0x2a2e5688a6b193d 0x3b7a55acb731975 0x982560c4c70b4e)) (q (w 0x2b56113903b15ea 0x1f8257ac6fb1d95 0xaf257fc79f0c16 0x116124861b008a) (w 0x3bf215ec3f52155 0x40525b6c4c70b4e 0x1d74087810d003a 0x2dce38c8e2e821b))) (q (q (w 0x3a325c7c71d2029 0x63a5c9c7610fde 0x135c26c84bd097e 0x4c42668a809743) (w 0x166c24d4a818a92 0x1d3c5b3449b8b12 0x2eb608481688b13 0x29ac358827f1671)) (q (w 0x634065427f94e6 0x16142bb86291716 0x147c49188e116aa 0x17745bd40cb8bba) (w 0xf2c1a78ed4831b 0x15de48090ea869f 0x2452480c76921dd 0x86a2cdc6af0b36))))) (q (q (q (q (w 0x11fc5fc421b85be 0x2ec63a68b1485bf 0x3b2a0e0c71d0381 0x2ede1bd81dd0bca) (w 0x171e21e84410b8d 0x1cbc78b801d173d 0x17542608ad89773 0x2efe05e88da9777)) (q (w 0xce619c83451971 0x3a1a5e4c7591d75 0x2f2e39e87630a5e 0x1f1a5e6c48d0c59) (w 0x11243d74bd38e3e 0x2bda224c5950c4a 0x24606080bf0122 0x433a228c4511b99))) (q (q (w 0x10ac4f044818902 0x278617183610eae 0x334257bcb0b1add 0x10ac33d4bd58c02) (w 0x2f5e18d89728cf7 0x3bc25f6cc99139d 0x305c4e74bf18bee 0x1006258840097f3)) (q (w 0x110a11cc4b10471 0x2d4249cc9431272 0x13941824bfb8ca6 0x2892182c75d1a2e) (w 0x151422844e58b26 0x113a228c77707ea 0xcb413a444f8062 0x1d94291877e865b)))) (q (q (q (w 0x300e09b8b249803 0x2f1253dca7b139d 0x1d0c1a58bd90e16 0x164431788dd15a2) (w 0x304e0338ea29823 0x30561b089e1076d 0x27a44fb87eb01dd 0x32644f689a113d6)) (q (w 0x1d7c6538cc3153a 0x25ac60a89f517ba 0x1e2c2ae854b0aae 0x152e3a889cf13ce) (w 0x273260bc59109b1 0x10b45c38b4d0562 0xed41db83290512 0xe0a4e6c2e30f16))) (q (q (w 0x4cc4fa4c218bbe 0x1f3e2ee8b8d0f9e 0x279c2a589cd0b39 0x3b4a2a5c75112d6) (w 0x93a4e6c0ed0a36 0x3b44de4c238562 0x16944f487eb0bba 0x26f2613c1cd13d6)) (q (w 0x1b12616c7eb0bba 0x12a421686e7170a 0x2b1c73d8c26970b 0x1a411a8b4c984f) (w 0x2b1c3744c378012 0x309c4fa8e7b187f 0x289a613c9e70a96 0x2f8c8548b030022))))))) (q (q (q (q (q (q (w 0x3106034824e9607 0x30dc73f84590865 0x2d3414987d70d8a 0x224437a82b51882) (w 0x1e2c56382e3170a 0x10ce3438ec90eda 0x38141a98aff0429 0x22462598a65075e)) (q (w 0x16942c88c211949 0x30f4309874501da 0xebc1c789eb13d2 0x1b6c5a68891051e) (w 0x10cc37b86ef085a 0x27d44fb876d0d0e 0x1e2c2898c271606 0x31f41718e7b158e))) (q (q (w 0x152c3a889e70b3a 0x10b63a8896b05e6 0x28d406e83371e79 0x10ce2c88c2d0e86) (w 0x208a2cec6c71811 0x1e2c28981cd0866 0x27a44fa8bdd0e4e 0x1ba465789f71cf6)) (q (w 0x279c27a89cf1cf6 0x1b92219c42d0a96 0x3a7c4f5454b8572 0x10b44e7843313ce) (w 0x181c0be8b22885b 0x16dc322417d8f3e 0x181c7d444338412 0x16cc57c45a58eea)))) (q (q (q (w 0x19161f9842e8b6f 0x1a1e3ae8ef518d9 0x9d45328bf30669 0x3ec09890e4866b) (w 0x1db62958eaa8dcb 0x28aa448c07b03d9 0x1b02563c7650ec6 0x144c646c185ba)) (q (w 0x15442db498f931e 0x2be61a588468b6f 0x1a4257fc5e514c1 0x6bc5ad4b03980a) (w 0x446c31484490c06 0x2a243c785e519f2 0xa1449188e11236 0x1dfc48e8a73119a))) (q (q (w 0x164429587610e7a 0x2e1670989ce835f 0x180a5f9c73d0ed9 0x29cc54488e10892) (w 0x247448d89230196 0x2e2c3bf834d067a 0x1ce43f787610a3e 0x2062065c5990f1e)) (q (w 0x1fdc5c5422b8456 0x16644c6460399f2 0x14ac4b847f78b22 0x6c0074c058a72) (w 0x1e963d28a289843 0x110a514c595217d 0x2fdc27d44cf899e 0x27a404989ea97ef))))) (q (q (q (q (w 0x24e2898ac50a9e 0x5600a8473130d 0x268209dc13b1649 0x17742ef89f701d6) (w 0x38744fa40eb8ba6 0xfa21b0c33706c2 0x78c1b543e98a52 0x1c063808bc4984f)) (q (w 0x287a55ac4b11569 0x253a61bc7430e82 0xa244c384b503be 0x7341da83b706c6) (w 0x5ac2cf819483bf 0x110c239857f130e 0x12b431c8633138a 0x520b5c2e30942))) (q (q (w 0x1bd437b86d70d5a 0x18fc82c816a802b 0x2c6417181df002a 0x12ec4df88bf1076) (w 0x1c6438e89eb0f1e 0x2f6c415826b13ea 0x2c44dc8c1d0f16 0x27bc33b89cf161e)) (q (w 0x279c29881411382 0x27b464e89e90b46 0x32fc3b78bdd0ede 0x1b1c3e7401593da) (w 0x22d43568a890dda 0x12ec3b484d5122a 0x16442058b970e82 0x1e3c3f589e9077e)))) (q (q (q (w 0x25ac0588be682d7 0xfa2058c9eb0a9e 0x12ec2ee816b0916 0x27bc3b7878b0162) (w 0x1fac4f485911382 0x17741f440b1802a 0x2c4415416b8976 0x40744b540b18cee)) (q (w 0x1dbc5f380b1062e 0x5a42a789ea8163 0x1d40fb84bb01ba 0x2b7c4a78bff09ae) (w 0x268446e8931036a 0xd0401a88ff0f66 0x16443c787eb0e82 0x104c1cd4035877e))) (q (q (w 0x31a44f5809302d6 0x2e5c01a89cf1d4a 0x27a42c887eb0816 0x31cc4c34035958a) (w 0x273c36b89eb106e 0xb8c5ee8aa90a9e 0x1e3c01a89e50f16 0x2b1441589e90fd6)) (q (w 0x543b7867712d6 0x2c44dc89c113de 0x261c19b83a0806b 0x2ccc34887b31342) (w 0x2b445a488dd1266 0x16441df80ed09ae 0x273c4f487eb0f1e 0x2f6c5ee874f1056)))))) (q (q (q (q (q (w 0x27bc3a0876f0cee 0x14dc05889b91382 0x2f9a00ac015006a 0x27943b780938626) (w 0x261a00ac035002a 0x24c4b5403588ca 0x27944f3876f0ac6 0x563c58015085a)) (q (w 0x54049cbe313e9 0x145460b40158ede 0x444fa87430976 0x5ae14b86c48163) (w 0x65617781030619 0x273a0efc2270609 0x4d430742978d0e 0xe864708ffc86c7))) (q (q (w 0x273a1f4c4c7142d 0xcdc47f45319e7a 0x307a2d1c5911832 0xfc30d460f83ca) (w 0x38243998bde8c67 0x45c40290148c73 0xa2c04d463f9b3a 0x282a04dc0bf0172)) (q (w 0x133a05cc52d0a6e 0x10b44fc428b85e2 0x8dc44681c085e3 0x8142e744cf8e32) (w 0x110421e86410c92 0x29bc54482ea8a6f 0x164426a42eb8ece 0x27d2320c4bb0a2a)))) (q (q (q (w 0x117a343c011191e 0x273a22fc4cb0c12 0x13140cd460986be 0x7e4475471d8ee2) (w 0x33da3b7c38f165e 0xd7e1af82ed070e 0x394a1c3caf1139d 0x4d478f47cf8e16)) (q (w 0x20ae0848b90900b 0x2e2a41bcd65139d 0x14ac3f78591035e 0xd8e1f78362835f) (w 0xec2446cb5b1621 0x41ba45fc3b513ba 0x4544e7405380a6 0x23ae2568b62822b))) (q (q (w 0x1f7e36d8f790fbd 0x2eea143c611050d 0x176c5e649158b0a 0x41e08389ce937f) (w 0x2706220860715d1 0x1622177c2ef139d 0x16145e145898aae 0x11e43dc47918f22)) (q (w 0x277609b8dde938b 0x273a10fc21f139d 0xc1c4e747c98f92 0xc2e18589ce860f) (w 0x273a184c309139d 0xd744e7435186a2 0x43e08789ce86bb 0x462186c30d139d))))) (q (q (q (q (w 0x4444e7411985e6 0x3fe07f89ce8223 0x273a07dc0fb139d 0x42c4e741038206) (w 0x45e08b89ce8217 0x273a3abc757139d 0x1d6c4e7475d8eba 0x89611289ce8eb7)) (q (w 0x273a1b9c2f306e5 0xd5c4e742ed85da 0xd661ac89ce86af 0x273a113c227139d) (w 0x8bc4e7422d845a 0x8c61798230845f 0x273a11ac2f30469 0xdb44e743038606))) (q (q (w 0x285e55589ce86db 0x2c62554cb83139d 0xda44e74aab85e6 0x2ba665389ce86d3) (w 0x273a578ccfb139d 0x31dc4e74b0f9a22 0x2d6e67589ce9633 0x273a462c8c5139d)) (q (w 0x2ef44e74b6398d6 0x2e5e64489ce9707 0x273a5ddcd17139d 0xbcc68d4bbd9a3e) (w 0x2f6e6bf89ce979b 0x273a5eeccb7139d 0x1f944e74bdf9832 0x306678989ce8fcb)))) (q (q (q (w 0x273a60ecdf3139d 0x1a344e7487f90fe 0x307e67289ce8d1b 0x273a54aca95139d) (w 0x36dc4e74ab99572 0x311672e89ce9883 0x273a626cec3139d 0x324c4e740a5814a)) (q (w 0x316e74189ce98a7 0x273a62fce2d139d 0x3bd44e74c659e0e 0x2cb659689ce98cf) (w 0x273a634cf71139d 0x404c4e74c6b9d4a 0x2a1e54389ce98df 0x273a639cfb9139d))) (q (q (w 0x20344e749299252 0x31de1798f16901b 0x273a63dce3d139d 0x2cc44e74c83a01a) (w 0x314662889ce9663 0x273a211c423139d 0x40ac4e74c89a0ce 0x95e12b89ce9917)) (q (w 0x273a646d083139d 0x40bc4e74c8f9d3a 0x326667489ce9927 0x273a58fcb1f139d) (w 0x42c44e74c9d995e 0x244e48989ce993f 0x273a652d10d139d 0x2bbc4e74ca19942)))))))) (q (q (q (q (q (q (q (w 0x9a613489ce95df 0x13720f6c1ed139d 0x22cc4e744dd85e6 0x1ede3db89ce9167) (w 0x273a653cd79139d 0x11344e741b98372 0xd6e1ad89ce889b 0x273a0bbc177139d)) (q (w 0x49c4e743c7878e 0x193632689ce824f 0x273a1a1c343139d 0x162c4e74b1b9636) (w 0x140e28189ce8b17 0x273a4d9c9b3139d 0x190c4e743c5878a 0x26164c289ce8c87))) (q (q (w 0x273a160c2f30581 0x206c4e7427d84fa 0x6660cc89ce9037 0x273a06cc0d9139d) (w 0x1b444e746fd8dfa 0xece1d989ce8da3 0x273a203c2f3080d 0x28bc4e743dd87ba)) (q (w 0x224e44989ce945f 0x273a4ebc9d7139d 0xbcc54b46cf8d9e 0x2c7658e89ce952f) (w 0x273a1ebc3d7139d 0xbcc5ab4b5196a2 0x21e6179887896af 0x273a5b6cb6d139d)))) (q (q (q (w 0x2dcc4e7446988d2 0x2ee61798bb896e7 0x273a5c7cb8f139d 0x4344e748199032) (w 0x266e4cd89ce821b 0x273a60acc15139d 0xc144e74ca99986 0x6560ca89ce860b)) (q (w 0x273a115c22b139d 0x2bdc4e749e193c2 0x77e0ef89ce95ef 0x273a179c2f31015) (w 0x22444e746e58dca 0xd861b089ce9017 0x273a448cbfb139d 0x33844e74ad595aa))) (q (q (w 0x168e2d189ce97f7 0x273a31cc639139d 0x36544e7463f8c7e 0xd7e1af89ce9957) (w 0x1df24e7c5491381 0x167c57c477d8ca6 0x119c235841e95f3 0x11ae2cf884688cf)) (q (w 0x160411f8b3f1ad1 0x2cfe3e087c30d5a 0x1fa43b08aa71ca9 0x1e841768734954f) (w 0x32c62a28e02995f 0x32d617683570619 0x21322bec57d0311 0x1844857484d8aaa))))) (q (q (q (q (w 0x166453a8690996f 0x14fc6cb4a758fd6 0x1c2c2324cbf898a 0x392c75f4cc18dfe) (w 0x3b62662c3f71987 0x197c4494cc79436 0x2b9438b8cc5198e 0x151425383cb098a)) (q (w 0x131448289f30b6e 0x2cac22144a78796 0x318c20381bd1dde 0x129c26285450336) (w 0x143c5488442837b 0x1c5c3908eef080e 0x16de25384c50a8a 0x4f20dec1bd1e05))) (q (q (w 0x38ec2864905819e 0x151449c813d141e 0x1514287816e8a1b 0x141483e416f87ee) (w 0x3bbc007850582de 0x13142a2850d0e2e 0x16dc7d44a0f894e 0x33c28784430bea)) (q (w 0x129c2a2800d145e 0x1c5c777800e8b6f 0x283c7b384c50a8a 0x3d9c58f4a918b6e) (w 0x283c2ff8a91037a 0x5ba0dec5450b6e 0x286c07e800f026e 0x129c282416f894e)))) (q (q (q (w 0x4042a28f01001e 0x7d2282c16f037a 0x404282850d0962 0x129c262816f037a) (w 0x24e448584ea82df 0x13140b784ed0e2e 0x15fa0dec545094e 0x110c2fa8fa901aa)) (q (w 0x1c5c38c819b037a 0x1514253816f09da 0x197c4f9416f898a 0x5ac12e8ee48337) (w 0x3b54367830b19e2 0x407c11b819b0dbe 0x17ec2878131019e 0x169c71d84430e3a))) (q (q (w 0x15140b785b50b66 0x6f61718ee48337 0x139c2188fef1841 0x4f401e8cf083eb) (w 0x15141f7850f0336 0x7d4549800e827b 0x7d61f78237098a 0x5bc2a2813d1ece)) (q (w 0x4f62fd84b10336 0x17ec09e83fd03e9 0x12c40cd816f0a8a 0x5bc2d385b30886) (w 0x16a42dc8e3a827b 0x66e39d883c82df 0xd7414c83d70131 0xac5de82030416)))))) (q (q (q (q (q (w 0x316c03883d30502 0x82c5f641f5845e 0x1e7c30387dc8533 0x336418643d78eea) (w 0x222c42184570e5a 0x1d6c3d88b0b1e22 0x1ccc177850c8863 0x3d347d044a78e4e)) (q (w 0x141609e8ee3113e 0xc2a286c01113e9 0x323a11bc2370dbe 0x1c9c185420d841a) (w 0xd2c45b450f8e2e 0x263c4cb457f8e86 0x11042e78cee8b53 0x114c77845b3887a))) (q (q (w 0x19aa2dbc5fd0f72 0x5822ffc3cd0d72 0x586033854d026e 0x333a36fc2270cdd) (w 0x382238ec8bf06ca 0x86438647b98992 0x227e4788d8e9087 0x22de1b681070611)) (q (w 0xda45fc2ed10f5 0xbbc184403785de 0x24e608381689217 0xeca4c7ca650fc5) (w 0xd2c4fa43b383fe 0x156448c4a0f930e 0x173248ccf6914d2 0x11542694a9188a6)))) (q (q (q (w 0xf3c3ac866b086a 0x29a4263872f0ab2 0x27ca22ac9191ed2 0x2b4c0e144d398ae) (w 0x10d40258455161e 0x134c1e7855900ce 0x115458784d31152 0x25a400783cf0ab2)) (q (w 0x1d647b4855908aa 0xd2c169888888ab 0x258a48cc73f0636 0xc6c4be4a698636) (w 0x27da48cca691232 0x24643f78de7131e 0x27cc0b68bd70a3e 0x19ac35686e71cf6))) (q (q (w 0x12c424584550eb2 0x5b61e7856b0966 0x2aaa2b5ccdb13e5 0x115432f4919885a) (w 0x5b4391856b131f 0x6c03e84070a12 0x131c2bc85ad1e52 0x114c259849f0886)) (q (w 0x11541e78435085e 0x6c03e416d8b02 0x19245dc82111e52 0x11541e78e7f0472) (w 0x3ca203ec9270962 0xf3c039801b1772 0x8c612e82308473 0x101e4c7878113e5))))) (q (q (q (q (w 0x10be21e823d0811 0x1024518807d0839 0x25ec203816d00fb 0x2dda20ec98f08aa) (w 0x28d406989f70ee6 0x15ec29081e11e52 0x2df42218a37098e 0x1d141a5841d07e2)) (q (w 0x5b421785811496 0x265c22a897b0eb2 0x34e203898f145a 0x1e2407082310de1) (w 0xb04702802508fe 0x29f453886b7088a 0x11540b683cf01a6 0x96203898f145a))) (q (q (w 0x94441846f00f9 0x5b422a83cf12f6 0x28c2012c407131e 0x109c23f8c7d16be) (w 0x9400a87890812 0x961e7816d080e 0x1a42ff89270b99 0x3ca453882f30e5e)) (q (w 0x94004887916ae 0x9622a83cf0eb2 0x1cbc26483d90231 0x1d6401284e909d6) (w 0x110a012c455079e 0x3c2ff80691eb2 0x24dc39784c718ee 0xf3c3ac84e91896)))) (q (q (q (w 0x127c1d1407d804a 0x13242218c77001e 0x127c32240d3879e 0x40400740e18886) (w 0x16bc07080d31e52 0xf3c012807d0b82 0x34c11c899e81a7 0xf3c012807d0b5e)) (q (w 0x384321800e804b 0x2e4479483e90e5e 0x944eb8759022a 0x275c007407d879e) (w 0x69a069c3cf004a 0x2a52070c0e10952 0x34a080c6430e5e 0x9408083cf01c2))) (q (q (w 0x46687a896a81a7 0x276a0b6c45513e6 0x9b4169851f0e72 0x2b1c4b9897512fa) (w 0x28e43f48a3a8463 0x1fbc3fa8a4e8473 0x43d411842398472 0xb0661e89ea84db)) (q (w 0x5b436f86eb04c9 0x1c8c3c380410096 0x275c080800f034e 0x5b63ac83cf004a) (w 0x26e44f983230461 0x1e1c0b6843500d2 0x1d6439186531e82 0x29f4560807d08aa))))))) (q (q (q (q (q (q (w 0x131c44985790b02 0x3c0d384b30916 0x944eb810101a6 0x3fbc21a416d879e) (w 0x18cc7b1423187ee 0x8c44f9826d07f2 0x19ac11386e71cf6 0x122c259816d173e)) (q (w 0x224c2c08579034e 0x2b042638a7d001e 0x275c03e810101a6 0x11541e78759004a) (w 0x1f62638442804b 0x1eba069c2490359 0x90c00741018e72 0x77c56a810317f2))) (q (q (w 0x43d405486d10f6e 0x11544b58025079e 0x155c4f984550cbe 0x40c1854025804a) (w 0x69e34c8b8282db 0x7020efc5dd0195 0x125c1d241c18e2e 0x9262f28da08463)) (q (w 0x1062136c1d5200d 0x1432169c3bb0922 0x3945d042f3984a 0x7e438e40e58e92) (w 0x110c25483328747 0x3f6c6e7860d0e5e 0xfd42a687e71cda 0x38ec36c8674874b)))) (q (q (q (w 0x1c2474987c687b3 0x16e459e43f18f1a 0x34ac4e88fc4880f 0x27843d88b21037a) (w 0x19ec258865f0232 0x3b941d586a88233 0x110a0deca110d7a 0x13c21d5c5450306)) (q (w 0x17d422144098016 0x109e2fe8dac883b 0xab63bd852f0559 0x84e15682131415) (w 0x39e07384dd12e1 0x1a9c4dc85031a9d 0x1ec418442ad9416 0x11be177842f8eae))) (q (q (w 0xe5a254c2250501 0x21845ad44c78572 0x29ac56883bf17be 0x1a5c44f88ba89bb) (w 0x13a63a38ee7077e 0x31b2278c5a50311 0x148c0cd45038036 0x179429a8cf88ad7)) (q (w 0x8fe34b823e8af7 0x26622dcce3313d1 0x27a2272c7f709ca 0x23344fb45c19876) (w 0x78c60845f593ea 0x18ce00289ea8bff 0x19164f6864393d2 0x19ae2a4820f2099))))) (q (q (q (q (w 0x172621e84410b91 0x31a233ac7cf1c91 0x3c30483510afa 0x2c64598875d18ce) (w 0x19ee0878543100a 0x15e41aa87b10b99 0x83c0208fef1d7e 0x4dc7578165218a)) (q (w 0x2c6422b8543021e 0x99c4dc46999662 0x1b7e71583b48d53 0x42c4f6866b1da9) (w 0x167c5c5466b93d6 0x1c76646800e8dd7 0xa023a3c549041e 0x1d1c4f647898c12))) (q (q (w 0x2cb2335c9eb0cd6 0x14241628a6d0cce 0x2ae422e8ae68ccf 0x26e222ec7570f62) (w 0x1cc418447479642 0xb8c4dc47318e36 0x1f1e11389b88f6f 0x59a3e7c2d1076d)) (q (w 0x83c2a48137164e 0x19ae4f5866b13da 0x2fb23f3c10d0cf5 0x7e438e48618406) (w 0x41c3c4471d8a9a 0x7c33d83da90f3 0x343c75d86710d72 0x33f43ad86530eee)))) (q (q (q (w 0x2b6c00743db922e 0x3ec177830a9107 0x56c007875b113f 0xf6c03880671106) (w 0x13c418843db9372 0xc240e6836106a2 0x31a464689af04d2 0x1c7409880fb05de)) (q (w 0x3c29585910eb6 0x1f9c441844702b6 0x1a7439c854d00ce 0xc461ed801d1372) (w 0xc221edc6a713cd 0x2e2c4f783370eb6 0xbbc84689f71226 0x16e44f4829901f6))) (q (q (w 0x1e9c33d8081001e 0x279c29a89b907b6 0x277c0f18700888f 0x253c3fb8987092e) (w 0x1ac43c83371632 0x1fd400e8af1003e 0x279c22385350e72 0x3a223c9b907b6)) (q (w 0x1c1483144f181f6 0x1ce44f788171926 0x1ccc6b5470193ce 0x41c134862506aa) (w 0x277c491898711c2 0x125c3fa87631796 0x277c30489868e3b 0x34cc4f887630e3a)))))) (q (q (q (q (w 0x27a44a784970e02 0x10452989e70b72 0x4dc34c805f007e 0x1e9c4dc83db088e) (w 0x27da02fc04f0fea 0x261c0d7876d188e 0x73410189a10ec6 0x2b6c646880513e2)) (q (w 0xc442788131099a 0x1ce43fa800f13d2 0x19c038867b0a9a 0x17e33589eb00be) (w 0x1db4592869d13e1 0x174c72487050972 0x3c29583f70a12 0x37408580fb160a))) (q (q (w 0x8aa188c54d02ca 0x174c3eb822b86ba 0xe944f887630eda 0xe140d789f70eea) (w 0x42c63d81f513d2 0xc440988137001e 0x261c4d0859903aa 0x2aa439c87f51372)) (q (w 0x19ac4f5854d168e 0x1d8c4f841f580be 0x1c141ed877e8623 0x237c5688b5509b2) (w 0xb400743a591ba 0x7546e944479742 0x2b4448e8b93130e 0xf6c4f3848d088e)))) (q (q (q (w 0x2c141d286290c4a 0x1fd44dc89eb0ba6 0x3ec08580dd0e72 0x43c3fb81f514a6) (w 0x4021d2c66b020e 0x1c2c25f87fd0aee 0x135c26c8ee70782 0x1ce448e8ad114e6)) (q (w 0x4063fa8847069a 0x39441e0c15917d9 0x4043bf8311211a 0x27ac0168137130e) (w 0x3743fa810b0e72 0x19ac083810f0fee 0x294c1ed8a8713ce 0xe944f4866b021e))) (w 0x4060fa89b9021e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,314474553374930035568724746310),(2,123703179010133),(3,140203236565063),(8,16979255381),(9,1013431976714690720),(10,2040039),(12,515044718533180521813973803150),(16,9150287705672744869909),(17,116561655931021),(18,15369674953),(23,106114214781085),(24,139102516093015),(25,32945590051500394952376348),(26,386275075690429627804764799041),(27,64381166666242057993084980),(28,68627358603005040672876071147077681192),(34,8781690615065086386311),(38,72241213829253783685759111),(41,8052928764485695761756002632015890),(42,1117015866312695895),(43,9076798001594171441305),(47,477895635693901348968069775412),(49,972888033719361671),(62,117112150016204),(65,1099004218328096973),(66,1013416030842953887),(67,47189460025189667374672626098035130385),(68,99139259899807235830259720),(72,539804727765020337880956018824),(73,16712122492),(75,127007486189734),(77,515044717463179285298995593348),(78,60452526669347290104725532),(79,725163654659670032),(80,62870636590033325060661384),(81,4422080338314117699579800034803847),(82,106113543577652),(84,12885893145),(86,549707643026093256057979797638),(88,1531277205459083284),(89,9371981927318366920809),(90,1148524019194241177),(91,8486403077402872586264),(92,954873078675611673),(94,1022569908321504767206523871241),(99,16711852118),(100,8701470671003597533724720360529941),(101,21104030033898921098614673870168686621),(102,1026930677478531177),(105,1108012517094187143),(108,139102986289204),(112,981903479513055367),(114,8052958439684968077836288243703814),(115,954848893110493205),(117,9224493539271373480023),(119,316950433342788805929654804505),(122,16712106086),(123,1427389267286397353519817048842763530240524313),(125,84122639949876),(127,86321663205428),(128,477895635693955392163598221364),(129,117107988783156),(131,86321931657268),(133,84122639835188),(134,7969952790684990742580),(135,117108257234996),(136,86321663090740),(137,702640713217089569),(138,117108525670452),(139,117107988668468),(140,42208120885321230955889695640551358585),(142,1139534415212847257),(147,783716505653289012),(148,8486529200182671515712),(149,115457138711701986336292926),(150,16711852185),(153,16979599447),(157,8523368657784919023751),(158,123709488275657),(161,812120101569158100485778120709),(163,19608465954859358163311341174744358932),(164,1013431975439507609),(167,8302025743298578620569),(168,1148541613930717359),(173,1035953269896061033),(176,7933005263191407755399),(181,1135037413527748797),(182,9002970472558433034292),(183,9335065932723656401095),(185,92919001399433),(187,7121204408210624249908),(188,1148538315798208669),(190,631415919036265033522105000068),(191,968376734893375635),(193,1139534415481471191),(194,139102986444973),(198,945824880326294207709865238575),(199,27203967239142594794635270),(201,869283249036443676),(202,9002970478055991173172),(203,544992185599828041),(204,139102986395700),(205,113643749955258444944179273),(207,900803494868099159),(210,8486529181490973843486),(211,9335115465172194926644),(214,1108012517094187174),(215,38388007003775639711555615),(216,140203236565190),(218,871548476862218111511356252177),(219,6494042136800291659911),(220,6936691930377273630772),(221,8486511172590022500448),(222,626467483646488383736411332769),(223,1013430876867518665),(224,74055192953587822306640072),(225,12885893173),(227,9408812373322910736582),(228,8191345248066774179987),(233,85770296336469),(239,2576175541247426891916886722117661),(246,1031430428882436148),(250,497710232662314404604122153012),(259,106115489833105),(262,8302007694811181654068),(265,954873082366861401),(269,12483698833),(270,1013432526336262303),(271,95119098552372),(274,92919806599220),(275,125905424130100),(277,869289846107054132),(278,125905692565556),(279,125905155432500),(280,871548476862227118710610993169),(282,1026915284114505781),(283,67103352950434544265363508),(284,1144052858850648185),(285,138547123134561),(286,1099005318041018569),(287,13134568225872584286281),(288,140203236532443),(292,115457138711701986201788447),(293,9076838540037124849798),(297,1139544860908855470),(298,1139516821281382425),(299,8265100717856723771444),(301,9076811516241478590662),(308,8449478078354129362996),(309,16711950551),(310,871548477969045276132095811613),(313,126457259958377),(315,16711360596),(316,1013430326172065945),(317,1062963875161702575),(318,9408979014205906165812),(319,8458079279276121550873565743300653),(320,103365100077108),(321,103364025548837),(323,1148553159339507871),(324,13960208573),(325,74357940935334443680751763),(328,113260906135695),(330,2152277833243742049053784458566714406090768416),(331,65289927318511755197464628),(332,1148524018120400948),(335,255041944849063847350633644036),(336,106390084249006641569603613),(337,108203214755541699262930991),(338,7261414630130764430353781572075593),(340,1013431976446140561),(342,64080447983948087526326324),(343,127008962699471),(349,131402243891334),(350,8523364150336396927121),(351,864774699459543093),(352,117658347577367),(353,1783494178157273166),(354,1130522268155822230),(355,16711852056),(357,31133566511758590756855830),(359,106115355779217),(361,812120101421584154493641629766),(367,9298185948227756982471),(373,68623991745300102137103029644802318418),(374,12550823988),(375,12013690932),(376,136902620020800),(377,4685864854623413854237),(378,2596462902611678452741300967170070),(379,1144036915261579422),(383,711654512695975969),(384,107603142224867673034735652),(385,134702859329588),(386,8449586183988720205876),(387,1098981675118133300),(388,1098981675118002228),(389,1098976176620339252),(390,9002857882567748780084),(391,1843241),(392,15436030071),(403,314468205850222213968555532350),(406,138001394286764),(409,69823399128566814393819289),(410,77076142290419659933319322),(412,314474553005990651594350796861),(415,68916741666351189186887856),(417,1139500876215558196),(423,1013427027905683609),(424,106115557187636),(425,106115557081245),(426,135802303709236),(427,103916399468596),(428,139100906020916),(429,1139531664957014068),(430,106115557072948),(431,9224241334397867106356),(432,32071459088198018005852615277573046303),(433,7969961827575354613913),(434,1139516821416157343),(436,103915527053364),(437,314474552489441284032781615133),(438,139100905775156),(439,2596457951153051749317209468674073),(441,9298010295745312423989),(448,519972726879302071166366421863002574135326),(449,106115690905630),(450,125355600846953),(451,7969952809927987896372),(453,871548476862218110962405744671),(456,1062963875161890992),(457,1035953272043544681),(458,886468435123296014099766976591),(461,38388006895679902000398401),(462,16711360608),(464,1062191242912175681045075845137),(465,139101174227097),(469,9335065929424517562569),(473,123708011438132),(478,107599010100150317097787465),(480,9408816864824151679028),(481,106114617499808),(482,1139536062601035828),(483,1139547609687924788),(484,16710893592),(490,1031444175731146949),(491,140203706245335),(492,77077064753744478157242569),(493,109959283810345),(494,616563056195096252046170423348),(495,564564738657337360201624387716),(497,139103590703292),(499,136346421878869),(500,9002997515050206601364),(501,76774759484807189300715639),(502,9335115477815639122096),(504,59155777866239717244710829840044695620),(510,8191327264457945718919),(512,1148544913673625793),(513,9408970011955728621740),(515,139103322087612),(516,86871620378757),(518,8781663611061588770958),(520,71939609662750368669941926),(526,1013432526134952140),(529,66498779337646440899985460),(531,9408979012007084171436),(533,139103590424753),(534,16711688264),(535,1139516820543406132),(536,9335083942172886859828),(537,8302034751048126046365),(541,15053106167432971141196),(546,139103053717710),(547,56495151379512290357000186244283047956),(548,63145469524914422841368397206182887501),(549,1148557009174143191),(550,6235688622980073947152),(551,1139536058171293783),(552,8781690634309627207881),(554,125908377215129),(558,1148557006959288372),(559,9224362949183750496415),(562,309521886338924840862033125405),(563,63477289743554284053985877395667230728),(564,7859218286896569524276),(565,2596457950851078521807337546817556),(567,1139516818530132020),(568,73752924623208216073109653),(569,1013416030843027613),(572,1148536666665394383),(574,871548476862200095463847829536),(576,126457260597391),(577,140204712845519),(579,9408879935014238273736),(585,126035128835749417312296977),(588,831925025839625061987854589985),(589,37782474056700813969571856),(590,103370942566972344440119369),(595,557138004968402314038240018484),(596,846769648611401780),(599,7563957791726800871560),(609,12618036865012607426579),(611,1144045709810942110),(615,631423778013390785985061249224),(617,13490135160),(619,12544200349672429617172),(621,139103590645924),(622,69291141195418981205177688557993140276),(623,314474553190408551085539557407),(624,9335174023513498132693),(626,1135023664799686749),(628,255046177048816334215395442708),(629,990910679573102740),(633,9335115471769868869780),(637,12617996333166656798742),(638,9150598488138068787264),(639,869298093719543961),(640,139104060407996),(641,73752444958323253210849413),(642,1139534415213011132),(644,999917878962077846),(645,8449631224934608576665),(646,8322211925),(647,135800693096500),(664,1121499673254854708),(667,623989790068512244248981659801),(672,16710795288),(677,1144045712428351679),(685,124522606191392711323582472),(692,9298185938879827533996),(693,113643749955258444944171081),(697,1148557008569901247),(698,9150166094738910617687),(701,314474553374930040516258545695),(702,995397782834741403),(703,114852675792889670577594397),(705,14020102025498287898684),(707,1148544913740849359),(708,140204444393673),(709,1139536611148767284),(711,125907840344228),(715,871548476862200091065532547101),(717,2596457951153199296246554059972681),(718,1135032462235500655),(720,9371972920119111884869),(721,69288605738234452908259457786001784884),(722,1148538315999994006),(724,9150598488138068492316),(729,76170628643448888942133404),(731,77077323008161509956657305),(732,138552692973661),(735,1117009262330716185),(736,116558702321757),(737,1148557008301646014),(738,139101979811997),(739,1135030266232471759),(740,1008927826794635420),(741,1135030266232471708),(744,21270102396309607776060446783033704480),(753,871548476862200092165044174879),(760,2231322579063421640011813977997385),(761,38084668604606074516504606),(762,14020669548871197491292),(764,8302021240249243664543),(767,2596457943596933294795655661985809),(769,32071195498580538706124423652719689816),(770,139650795937950),(772,106115556941876),(775,21270000932259644685932203906479398932),(777,15436013655),(779,267426484357436314166170918985),(781,130857387475110),(789,17114800228),(793,123709420413013),(796,4949472509238775189826153401581620),(799,9003002018649833775156),(800,102763306875732796166021188),(801,123709421158521),(802,117661972242528),(806,9113723013288842002484),(808,65287897906425674170875920),(812,7379346201161308053533),(813,7121298999746992775313),(815,10201538613),(819,2832539043191478543530391624780261496653529140),(821,869278847165186100),(823,129757741613220),(825,1139547059529613432),(826,1427420575756821687515386645161983137542307860),(829,64987621986540568125145140),(831,7674633752569565028488),(832,107598678076772488547999780),(833,8523395679382884892825),(834,972894631259168916),(835,102762974703728482190598164),(836,1148524020469432489),(838,8412688192242478899252),(840,14020097521897922011165),(844,7933059324528877953076),(852,96768030212136),(853,626471413061271037147977580700),(857,4021840609816753848364),(858,63473233261632646361408555423021670444),(864,112713432309933),(865,1148557009710751933),(870,761165517469425716),(871,117110606028852),(872,125908376657972),(879,106115624288416),(880,99136381775375726545518600),(881,954846692007116853),(882,7933005268139210072116),(884,16980295892),(885,314474553374930035569261510685),(894,604168542015505107841442095156),(896,2542557199796211322277877981001044945657036808),(899,9076838540036319576233),(902,2596457942085776020266374077382676),(904,139103322218702),(905,1032473428561973812063675949092),(906,129359564235807841105625138),(920,124807187431476),(931,106115624304680),(933,68626567915889585532600269657413828630),(936,16711360584),(939,16980549684),(941,16443547700),(942,16443416628),(950,21270102396309607776060447882343612445),(951,9408970012502934151321),(956,1013416031782551709),(958,9003051565391755378821),(960,16711868629),(962,136905573982361),(964,869284898573287476),(965,2040024),(968,2596457949339663019896917323120672),(969,135805055565988),(970,1026935627428962436),(971,21270183528423902203044975291021099040),(974,103367843513966311968006217),(978,1139533865389334624),(980,255046177048825345263880806473),(984,139101174472756),(986,139103724937380),(987,12953460776),(988,604183655912936424537983180932),(994,130855776870576),(995,125905154768936),(996,9002880400565415911476),(998,126455716831366),(999,106115489980576),(1002,103366958029716727928602697),(1003,1148553159809441964),(1007,9408965512754483560623),(1009,140203706269886),(1010,7896012694752540540980),(1019,954848891298914397),(1023,16711950489),(1024,14094388902452416749655),(1025,218254266122244),(1026,7969961819875954598036),(1027,102763159216205216163799060),(1028,28715308972093318854197292),(1029,8449514115398290841652),(1030,959351393092788276),(1031,15384998937023700566036),(1032,4095636594410358423596),(1033,871548476862227118710610698257),(1034,954848893111279751),(1035,125357748035653),(1036,846766900167876660),(1037,9335151485720326299700),(1038,9076770979995400216723),(1039,15717068780756244143063044),(1040,138547123134529),(1041,136903761068104),(1042,564568667961435045571306504368),(1043,16711753752),(1044,139104060145843),(1045,7969952819276588228761),(1046,9076784491345179041942),(1047,1139548158973976733),(1048,76472232805451453848232072),(1049,1035942826683719814),(1050,8302007727800557576352),(1051,1098981675117879348),(1052,12886147193),(1053,3547421),(1054,930969599633477189229926350921),(1055,11812053073),(1056,114361021866149),(1057,3346914535034909137531895384809492),(1058,1139544861982818427),(1059,2596457950851078539823387001716756),(1061,274853519318478454370626551814),(1062,9003024534994945253524),(1063,3350823),(1064,1099004218327802025),(1065,126459139006569),(1066,2324523968508660645906),(1067,217707194990636),(1068,1148541614467752086),(1069,1013431976446238880),(1070,139653412757623),(1071,85772108210197),(1072,1148524018388901940),(1073,216060075294796),(1074,7416311779893550694533),(1075,2576175541247426891920734207320089),(1076,9371954918371362455710),(1077,1013428126947205273),(1078,21270183501184687682448588200282234940),(1079,3547445),(1080,1139547610292060360),(1081,85767611654165),(1082,140204712976577),(1083,41210611658986025820422551758021255184),(1084,869284898573328436),(1085,869298094659117216),(1086,14093884498192089227295),(1087,1148557007630098484),(1088,9076838540037124849815),(1089,8523364146484884848772),(1090,5030592243528567785179883496456340),(1091,73752777022235678772707524),(1092,21270183520993844115684454984462073888),(1093,1139536613296578748),(1094,69288544814247616271266619933816356890),(1095,1148538315932745878),(1096,127008962355252),(1097,8117540287063797563444),(1098,84630304899092368748363784),(1100,1032480683002470323365603852365),(1101,3481929),(1102,3514697),(1103,1098968479300739124),(1104,126035128804232467466305562),(1105,217709342736460),(1106,8191322753158112985223),(1107,8412724196295184293984),(1108,11275280437),(1109,7121222419309793493125),(1110,1148557006153785396),(1111,139103590695076),(1112,3318097),(1113,5608481308422950846488),(1115,9335151477473183735860),(1116,129754184147025),(1118,968391028141875336),(1119,7121289987599197536308),(1120,2353014556271264705351282738774036),(1122,1098976177224319028),(1124,3514711),(1126,14020097521899533074524),(1127,1139531116745236680),(1128,631425892526603795490061566086),(1129,114852675792889671047356461),(1130,106390194929469984247898137),(1131,103366958002694580072947734),(1132,314474552673922235021151223861),(1136,3514721),(1137,3547417),(1138,13208364209366677250121),(1139,316949224343209240451831373846),(1140,115457138711704185628008527),(1141,1139534415682797773),(1142,102763306808175503287689289),(1143,1032474637598514425730978979908),(1144,3481957),(1146,3383655),(1148,3449191),(1149,3481959),(1150,1148554810553344153),(1151,1032480683002357733374919475260),(1152,7748727258272121565717074581012559),(1153,1040455223410417817),(1154,711652314142908550),(1155,76472860093848946206097584),(1156,1148541615004664012),(1157,1098981673104728116),(1158,2576175540340953888138649257287712),(1160,972865490711134341),(1161,309521584181274929547153317940),(1162,2596457949944125916191783693893664),(1164,136894029930521),(1167,316950433453500798318284529724),(1168,6896269356938044451899889581867012),(1172,4949472509238332368880946367332404),(1174,9408852906269715611783),(1175,1031448023216103557),(1180,7969714102104837128244),(1183,128150859817657792969162846),(1185,9076811514592278274183),(1189,7139794463721548976613726559592479),(1190,136347294294101),(1193,1013430876934693071),(1196,59489605696771159777096836939048624165),(1197,9408974489714014150812),(1203,8486529178192438960152),(1204,73752444949314405024342149),(1217,8296352310013491277394380142559236),(1218,959370086669557812),(1229,2596457950851595089188197442682909),(1230,37887338632474507735689587015138607136),(1236,1144031963700273247),(1241,139098758209588),(1243,16711950549),(1245,16712122597),(1246,316950432568012044034971533332),(1247,871548476862200096563493675040),(1248,77078097834465200302645448),(1249,900803496478711895),(1250,77077323008161510090875033),(1251,8302034751048126095520),(1252,954868682239672373),(1253,31133566511758590756855849),(1254,2576153250166027705778326055624726),(1255,631423777459965944126303174809),(1257,121510330744989),(1258,4949442797771027083831316274978868),(1259,972894630654926900),(1260,1013428677710028960),(1262,8523364153085175996551),(1263,309521584181288440345229762577),(1264,139101174374452),(1265,102762421305909871135760404),(1278,68916926151808524284928198),(1286,1008916273667170389),(1287,138548934582325),(1291,8117540287063797211188),(1293,990909029500002437),(1300,314474553005990655443782287404),(1303,990910679572701236),(1305,16980279383),(1306,2576175539736011340464121482543136),(1312,136345952133207),(1314,871548477895258295988430045209),(1320,123709488275616),(1321,954873080286290009),(1322,103366958043230825345597513),(1323,123159664599129),(1324,1144019321397559454),(1325,1008923978503233625),(1326,7379458828538676584500),(1327,85768416796697),(1328,115457138711705835902058558),(1329,103367511432038939215175702),(1330,140200686117036),(1331,119860794851473),(1333,3416421),(1335,3383639),(1337,3416445),(1338,314474552489441279634735104029),(1339,21270183535851542844599138460688384032),(1340,2596457951153199336783898911285280),(1341,9408969986661927780404),(1343,140204712829133),(1344,1148541614467260563),(1345,16644571177),(1346,9408812373322977501337),(1348,3383679),(1349,1032473428561955796015093415956),(1350,140203236270257),(1351,87421443301508),(1352,9298167940976811319452),(1355,332153477494243710764112688966967449649205),(1356,15101280465),(1357,126455515504777),(1358,106115691282591),(1359,7969862721992052097160),(1360,108203214782563847118823494),(1361,963883583378350217),(1362,977347096280104984),(1363,314474553374984090860693209176),(1364,7969862720892540354612),(1365,12885336089),(1366,314474552489432276285918461972),(1367,9408947493956987871391),(1368,869283249036984350),(1369,65287639638491247896166430),(1370,8302007721203084820616),(1371,105563317805080),(1373,21270041497080665636292930020198055958),(1374,3137889),(1375,115759370031484459931009056),(1377,1148524019664003225),(1378,136905708183705),(1379,126458199482487),(1380,115457101795697489711996990),(1381,64987179143083960426365063),(1382,174245343403981570995760860227806381211668),(1383,12953313437),(1384,3416405),(1385,905329639316308121),(1387,8006751703236677795904),(1388,21270041497080665636292930020198367264),(1390,1144050657679908961),(1391,3449173),(1392,117658348609669),(1393,2454411750822624829774249354067988),(1396,106114483224628),(1397,8191327264457543114887),(1398,119307279958088),(1399,77078356052838589326934068),(1400,103363288014900),(1401,972890232944377992),(1402,21270224090767531659269966293019115552),(1403,1139531664621633588),(1404,2596457950851078521807337077055508),(1405,869299194304897169),(1406,999917878961823879),(1407,945824880326294207709865033759),(1408,2596448041285876913300408279572512),(1409,12581251484148576985117),(1410,84122639433780),(1411,9150274193224595308596),(1412,74357129229057803179794585),(1413,139103590645948),(1414,871548477969045276132096204873),(1416,3320765255823988736044),(1417,1148539965200146604),(1418,136905574064343),(1419,9002983995448989761608),(1420,968391031027605556),(1421,1098981673708707892),(1422,1130528863346294836),(1423,117107988676660),(1425,968384434159108228),(1428,7674714813513627435144),(1430,1139548159443738676),(1431,1148524019664019609),(1432,990910129816936500),(1433,871548477969045276132095811609),(1434,381157129215548774945545736780762153385992),(1435,139654620700759),(1436,14020097521899533074492),(1437,9408979023553902657756),(1439,344407298648231443827614027287913793036313),(1440,9408979023552426246357),(1441,21270000932260853722454807573319385108),(1442,7969952819276588228755),(1443,7969961819875954598024),(1444,3514709),(1445,92919873872017),(1446,106114214822024),(1447,74357940935342691024519315),(1448,125909249400884),(1449,76473634987712128990503090),(1450,3449209),(1452,8449622213886123122823),(1454,74357461301979076927676551),(1456,76473561142190688398115016),(1457,623995531359238160629116338228),(1458,139104194699440),(1459,140204444647640),(1460,1144019321397502110),(1461,1040428282288341127),(1462,1013430326977044532),(1463,7424248318090267605799171332358214),(1464,73752518749803148616515732),(1465,137999716352052),(1466,10201538625),(1468,4990042280206309504228332823298182),(1469,945824880326294207709663911983),(1470,123709890928846),(1471,968358042658717828),(1472,118207768879236),(1473,139100905914420),(1474,1139548157161881652),(1475,106114214838408),(1476,1139516820409262233),(1477,38388007003775639376035900),(1478,14093884498193632993367),(1479,116009483796532),(1481,113643713061762600675221577),(1482,844313797031088026777872433212),(1483,869299192425750580),(1484,7822320290747717984280),(1485,2039897),(1486,7969714102104837128325),(1489,972890232944361608),(1490,972894631259349128),(1491,136905708183753),(1492,4095636601008770613294),(1493,3449175),(1494,7969952794534623781000),(1495,3449161),(1496,136904567431383),(1497,21269757543345609902387198360010620936),(1498,21269757543346214365297005674597974024),(1499,2596462902913983667602405120811039),(1501,124807187562548),(1502,124805576818740),(1503,874017103607259134218628964361),(1504,115759370157600644539318332),(1505,21270183535851542438757256940415844384),(1506,21270183535851542438748247541600976928),(1507,124524082349806706056069180),(1508,1062976521022120100),(1509,13872528070709252628553),(1510,1135011021691519029),(1511,103064763441275221303656456),(1512,1099008066820259909),(1513,9335178530961013309619),(1514,1148541614534811808),(1516,102762273731957281459183645),(1517,968361341596360756),(1518,1139516819335446580),(1520,136904567349449),(1521,16980582646),(1522,16712114228),(1523,16712122420),(1524,106114684543133),(1525,8412616123095850721344),(1526,140200685862964),(1527,1013416031782568089),(1528,77077323026178108227592345),(1529,2596448046424069914591512599199773),(1530,15973613741),(1531,2596388618048186536256527420096534),(1532,106115557081140),(1533,1148524018590162996),(1534,21269757543345609902355670411289698312),(1535,102762421323925919114084425),(1536,113643749955257345633869897),(1537,8523368657784918974599),(1538,954846692007223385),(1539,332153643850445937005517072049050961485844),(1540,1135037963283333292),(1541,314471832406338143370275766292),(1542,106115489980583),(1543,10200981545),(1545,7969898751339229552775),(1546,139101174235188),(1547,841837009926003066741801500692),(1548,1031417233333706804),(1549,114852675792886372512718908),(1550,140204712501300),(1551,7969952817075350298676),(1553,126456656355462),(1555,314474552489441284032781590545),(1556,864776896871931929),(1557,8301994206003068993669),(1558,38388006895679902000087060),(1559,871548477747684348346891501597),(1560,871548477895258300936769216537),(1561,972869339471618183),(1562,2596462895357238023783994054197280),(1563,125358553669749),(1564,12618144956902162473030),(1565,85768417288277),(1566,86867257270295),(1567,139104932757705),(1568,1139542110049198132),(1569,1031448573777313925),(1570,959364588843016244),(1572,2596388618048038957796489825615894),(1574,1148557009710751796),(1575,8301940149613870915732),(1576,1031417233669251124),(1577,477893218026679980712633008144),(1578,9335025395928627650713),(1579,16711753881),(1580,16712114300),(1581,7969898751338826735668),(1582,38388006895680449608409117),(1583,1148557006153965620),(1584,959350843269857414),(1586,1031427680103465012),(1587,9002898420460879396916),(1588,968358592548855860),(1589,136903627317300),(1591,9335065929424986906676),(1592,117108257235078),(1593,959364588171894836),(1594,15973589168),(1596,1026918033095172228),(1597,968391031362986036),(1598,16711950537),(1599,7748766872050519959116362566647870),(1600,103367843513964111937658905),(1601,7859258841833204129844),(1602,123709689569484),(1603,8302034751048126177440),(1604,139102919041076),(1605,1121513416210718772),(1606,7969961801733610037300),(1608,102763306745121808962527257),(1609,2596457950851595089192046538858548),(1610,17114800372),(1611,16712106110),(1612,139102516387892),(1613,102763306749625409193877524),(1614,17114800180),(1615,135802303840308),(1616,77077322904563871630131252),(1617,74357239909522245437104278),(1618,1139516820409286708),(1619,9408623198495705374772),(1620,106115624075316),(1621,73752592536779443454320692),(1622,1148555359906750654),(1623,77078097897519442973646900),(1624,8523409190181431484552),(1625,287233222348656069942127542292),(1626,9002853371271070253108),(1627,9408812373322172194969),(1628,38387490413869084560539692),(1629,1013428676904648840),(1630,114852638899398225093468220),(1631,1148536116775346377),(1632,37782510954694210417598493),(1633,4990007617582904262690735348285575),(1639,106115489857695),(1641,136905708208180),(1642,1013428677844263072),(1643,8302021240249377882269),(1649,106115489849489),(1656,1013428676904665224),(1660,38388007003775639510253630),(1662,1035937873579024425),(1663,138552693170293),(1665,1013416030843011231),(1669,139101174472878),(1670,125358553636981),(1671,1108012517093875847),(1673,76473782561643824523026564),(1678,140204511650014),(1680,1040442026653720711),(1681,1135037413527888044),(1682,9408965512751396298927),(1685,130856984846512),(1690,138548934615101),(1691,1148553159809417388),(1693,115457138711705833821421599),(1696,77078356160941473930887326),(1698,139642339319839),(1700,9371972920119112179817),(1701,8412616104406569263134),(1702,125357748330601),(1703,8412670170691841892436),(1704,12618117933655130808342),(1705,138553766912117),(1722,871548476862218113161630056479),(1726,7932901679850289528979),(1728,106113676836880),(1730,102762974748767778006278212),(1731,871548477969045275582340440096),(1732,1148557008100319422),(1733,174245675710953281637096638110207630901268),(1734,1148540514956067020),(1735,107598678058758090038738980),(1737,1148557007630377119),(1740,1139532216055480524),(1746,114852675792886372512530491),(1748,7969952820925855498373),(1749,129756332163183),(1752,3320778767723590647824),(1753,1040453574143418569),(1754,9076798001594171465878),(1758,940942028977764200924333088845),(1759,140203236393136),(1764,786473),(1767,1148544913740849353),(1772,108312969494662),(1773,99135754568056224505602065),(1778,126034354072504369630814285),(1780,12953460752),(1781,115457138711701987074228283),(1782,5111771402567281864138860839272596),(1784,1148557009576493229),(1786,4021840617514677665836),(1787,13960085613),(1790,114361021358189),(1792,106114683756605),(1794,14631444681),(1796,604183655912936430039030988932),(1798,139103590383803),(1803,609133602681357536391301628050),(1806,2576175539736011340464119670374431),(1809,1783495277937418316),(1811,871548477895258300936567914521),(1813,12953534641),(1821,981902929958609095),(1823,68916741666347340694356100),(1833,21270224100671354684636769964616515616),(1834,115457138711705835902189662),(1835,1148556458747240655),(1836,1148555360443285679),(1841,1067478469435760772),(1845,1148547662855405744),(1846,1148538315999994054),(1847,102762421323925919113617413),(1848,314474553264218049226603929629),(1849,2535600813381616266739538607964192),(1850,1076486768202145926),(1851,113945981302062516437450784),(1853,16711852233),(1860,9335065929974743072916),(1861,139105000005852),(1862,113643749955258445145481289),(1864,123709689569486),(1866,2535600813381616266737337235669021),(1867,68916741666347340694462600),(1869,106692426492474328196382808),(1872,4990042280206309504225034221305990),(1875,1148524020469432480),(1878,1035937876733272169),(1879,972865490711117959),(1880,1427417853497886287820331148575534319357132822),(1886,115457138711705834291388478),(1887,9076770979996407218326),(1891,103366958029716727928528918),(1892,17114800357),(1893,21270224100671354205007912149505785888),(1894,4575283472122610548773),(1902,106115624304815),(1904,21103888044648668034536139977004335124),(1906,129757473218736),(1907,102762421346446116274118676),(1909,1148541614467653792),(1912,8302034753247350628505),(1917,140202632265903),(1919,1013431976714756297),(1920,8117540287063193264261),(1922,1148544913740783817),(1924,1148536116774953113),(1926,140202833731774),(1927,114852638899398225093468189),(1928,139105000005820),(1932,1139540462862344349),(1943,9076770979996205965462),(1944,5152341173534742346508954449985686),(1946,9002984002601856114836),(1949,9408879927867479834831),(1952,9076798002144061571207),(1961,1139528917520589001),(1962,1139528917520195737),(1963,7121289985950399856799),(1967,106393183441624262893076568),(1970,1130525566757953671),(1977,9408852908468806017232),(1979,869290946692677792),(1981,8302007728900203028615),(1985,140201759989950),(1987,1071983719337238694),(1988,8302034751047790502041),(1990,140204712960188),(1991,9187487472685860585624),(1993,140201625723056),(1995,8523368653936427344008),(1996,67405584369311056089612424),(1998,871548476862218111512295497757),(1999,4990042282019735149658621567631494),(2001,21270041497080061025804663766722543647),(2009,8458066897759923964227587458506773),(2013,972885831676248197),(2020,86321931657350),(2023,127005338443912),(2025,72241804197143180798927044),(2026,125359158239381),(2027,1148548762367180998),(2029,140203236311206),(2030,314474552895283167754157989920),(2036,10201079861),(2039,999917878961578119),(2041,871546361242042795309518037024),(2046,871548476862227118710610714641),(2055,1040457422434017446),(2056,1148557009576632508),(2067,332153643850445943352488319017588210991189),(2068,140204444393625),(2070,1035953266741813289),(2075,9408974511706863960236),(2076,7121289985950399848601),(2079,5030592243528567645568295047970964),(2080,107900356057288093106585673),(2084,1022438075987951764),(2088,139103322087600),(2089,140204511649982),(2091,1013431976445812881),(2100,85770296369245),(2107,136354877857879),(2109,9371972933313453039716),(2110,1013431976714739913),(2114,8301994206003069091976),(2118,17046642807),(2119,2535600813381616266737337705422877),(2120,16644751479),(2122,9297861653862831333392),(2128,16712130662),(2130,7932820615056929751176),(2137,74357424381469331744473255),(2138,1035941177416278183),(2139,871548477895258300936702566432),(2144,314474552969101674194794111049),(2145,871548477969045276132096270416),(2146,7969952812676565639318),(2150,7969714099905612619911),(2156,1819524072808636460),(2163,9076798001593164652694),(2172,140203236565158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27da1d2c69913d1 0x268429a87e106c2 0xe9c4f3850f16e6 0xe9414b867b0052) (w 0x15e40e685431632 0x2d1c0b48ded13aa 0x2cc42a184c51552 0x1e9c30f89e90eba)) (q (w 0x210414043a58e72 0x2c4c1d3c35d05ba 0x18a431785d30916 0x248c4708bed039a) (w 0x1c5d944bf8b22 0x253c24b805b0e02 0x27c45f68299039a 0x12fc3bf876313ce))) (q (q (w 0x164429587390fea 0x1e4dc83db074a 0x268225fc1f92149 0x2862278c9f7035e) (w 0x13c2287c9a5035e 0xe941ed8007097e 0x27ac02f81f50202 0x2c02003c9b90cd6)) (q (w 0x27bc2e087ef0bca 0x13444f389f71342 0x26b42c9826c80bf 0x187c83d8a431326) (w 0xbfc02f41018a56 0x1c4fa83a30cd6 0x41c1018bdc80bf 0x1c4fa805f03eb)))) (q (q (q (w 0x114c26386f480bf 0x2bdc35583af03f2 0x278435b8c151c1a 0x19ac30f805f03ea) (w 0x1c4fa87b10eae 0x9b44c5405f89a2 0x3ec23741f5934a 0x8be117881884db)) (q (w 0x27d402f820b1829 0x1a6414b405f800e 0x27a41d2c10f0a86 0x27ac00389f50f62) (w 0x1ec4445838487b7 0x1a042f289ae88df 0x29ac47081010c52 0x1fbc3bf891d1246))) (q (q (w 0x1ab44fb873d0a56 0x20dc10c872d0f82 0x22947c3800f1032 0x21a460682b70572) (w 0xf142c085c9072e 0x27844458af7075e 0x423413687571372 0x1ec41d2820308de)) (q (w 0x30540e681f90c3e 0x27d433583db00be 0x313202fc9eb000e 0x1c4fa805f0eea) (w 0xbfc739400793d6 0x38fa02fc5d30c22 0x2d340f682251646 0xe96372854d00f6))))) (q (q (q (q (w 0x2fe402f8fcf0725 0x1a2458987f7066e 0x87c1138299016a 0xe9452988ad13ea) (w 0x27ac5a6861f04ae 0x414a02fc66b000e 0x62420283890f42 0x57440e85a51e5e)) (q (w 0x13346348bed016a 0x17c032800f0262 0xe941718b2f0eea 0x1c335861f04ae) (w 0x1bc5a6405f93d6 0x17e003805f044a 0x290c5138bff1431 0x8945a64189923e))) (q (q (w 0x6265c58188878b 0x28621edcb4d000d 0x324c08041f583ea 0x40e40fa89e90fea) (w 0x2b444708189066e 0x294c3bf891d1246 0x4063fb87390fea 0xf6c10f8227211a)) (q (w 0x187c12b83a505c6 0x19ac003805f13d6 0x62452e82668313 0x95c4f583a505c6) (w 0x626335861f000e 0x41c1018b8102bd 0x27ac00383c50312 0x125c38989548313)))) (q (q (q (w 0x1a8441e85d1123a 0x1db45b5839283eb 0x3c4d683c58bca 0x343450f89931486) (w 0x26941e2800e87b7 0x7d45058a19013a 0x2766868a5307b6 0x564217835521cd)) (q (w 0x10642e983e10cce 0x125c44b88dd0c4e 0x2e042d0896109ba 0x41ec5138a191a92) (w 0x294c1cc809d0fde 0x2e2413687b1074a 0x34343ab881b05c6 0x423430f82570b16))) (q (q (w 0x27d460a820b039a 0x3cc204ec2250432 0x534390872b0f36 0xd6e1ad8b2d02b2) (w 0xac439682ed1709 0x160404e825f060e 0x206c60a83af06b6 0x6244fa87570f62)) (q (w 0x17c335861f13d6 0x3a04ec00705c6 0x179414a418984da 0x277c4a4429586c2) (w 0xa546a589a51302 0xa5639c87610f1e 0x35242d08bfd12c1 0x294c14a8a271432)))))) (q (q (q (q (q (w 0xa5460c800e852b 0x55c0c489f50472 0xb8c0e6820303f2 0x13c30f8257074a) (w 0x55e03a806f00ca 0xcc408087070725 0xa0439883ad043e 0x95c1d282e306aa)) (q (w 0x3ec60c8c690c3e 0x352c1b08d488313 0xb8c0c4835d0202 0x187c12b83a514a6) (w 0x3ec60c873902ae 0x11840d54295a11a 0x122c3788d230d8a 0xae41c983110ba2))) (q (q (w 0xeb410f82750e0e 0x21e40bd87170e36 0x306414a87c90c12 0x3c07d82ef18d2) (w 0x95c1d28a5305c6 0x2740ab806f00ca 0x17c11c89eb000e 0x27d439c866b0c3e)) (q (w 0x5de08381768357 0x6241ae8d4d0201 0x95c1d282e31832 0x42344fa861f02ae) (w 0x6ac00780fb02ee 0x1944f5866b00be 0x6ae003809d00de 0xa564c981e30899)))) (q (q (q (w 0xa5464986591315 0x6241ae81011a9e 0x423400780fb1832 0x95c1d282e302ee) (w 0x1d403780650c3e 0x143c505410182ae 0x289c2bd89a68313 0xdd41c9818909e2)) (q (w 0x1cc41d6821f0e0e 0x182443c817b06aa 0xbfc07d8c691832 0x8e40d58101001e) (w 0x95c1d282e313ea 0x1d403780650c3e 0x1c02f809d02ae 0x55c60a89eb0cd6))) (q (q (w 0x17c003866b13d6 0xd6c60a409d813a 0x15ea080c7571036 0x282c4d383ad06ea) (w 0x80c0bb8a27055a 0x27d427285910c12 0xe9404e85810202 0x1c12b89eb05c6)) (q (w 0x1e02f866b0c3e 0x3144113817304cd 0x1e00389f280bf 0x1a04ec0fb1215) (w 0x2de2003c9eb18d6 0x59400e8071171e 0x4332038c10b0012 0x17cc31441018416))))) (q (q (q (q (w 0x1904286415788fa 0x5ee08f8a6282ef 0x21da0c4c2c9036d 0x30b455681cd03c6) (w 0x13d42c884d10c3e 0x11b4153888c8357 0x2374142837d0366 0x2b6451a8a791362)) (q (w 0x3f747658e531576 0x16440e681f9216e 0x2cdc28a84bb0e86 0x6ce52685dd0f1e) (w 0x11b4153829f1021 0x2b6451a8285064a 0x16447ee8ecb1ca6 0x1e3c28a84bb0e86))) (q (q (w 0x2944ae41b78bba 0x6dc0ea81e31362 0x6ac07180f1166e 0x145451a40e3949a) (w 0x22fc4c242398e86 0xa5614081f904cf 0x57c0b180670ac9 0x7e4547800f052a)) (q (w 0x33e214fc00709ea 0x40e2156c51f0bba 0xac6140821f05c6 0xcc6367812f1109) (w 0x450e82ad144d 0xeb4125837502b6 0x57c0b18c790852 0x4bc19889f50eb6)))) (q (q (q (w 0x34367826d013a 0x1c27a81f9053e 0xac439883550502 0x4bc11584fe825f) (w 0x38ac58e835e825f 0x8bc81c80e3132e 0x29342ba82b10456 0x288c1d189f5000e)) (q (w 0x38e0978a37052a 0x6ac0dbc0f1036d 0x30c0dc899703c6 0x288c071829f151e) (w 0xe8c14a895d13ea 0x293451b8575014a 0x38e0038b37025e 0xc22097c1f917d9))) (q (q (w 0x1a220d5c7190e5a 0x1a8c4dc81b9843e 0x2672125c0010457 0x7e44d385df0456) (w 0x13d41258bed039a 0x13944f787f5000e 0x6e4453422b93ea 0x296c1158a1d0002)) (q (w 0x3284430800709ea 0x1d6c21789850502 0x34941d741b98612 0x27ca115ca6504ea) (w 0x122c1d3424b993a 0x56c39c81cd0ba2 0x8b410f851f0da6 0x2fb40d582ed0456))))))) (q (q (q (q (q (q (w 0x1fd400387650372 0xd5462689f50496 0x2fb410190690502 0x27b41aa8c4d13ea) (w 0x8ac14986ef1942 0xa040d583551c56 0x56e12581b905da 0x19120dcc3551589)) (q (w 0x27cc115c61f09ea 0x261414ac0070497 0xab44f9429f8a62 0xab64f389f10d3e) (w 0xa0427a82670ac9 0x35340004267800e 0x27cc198c9e90563 0x3abc007809d0eb6))) (q (q (w 0x740038267070e 0x22fc29842678502 0xdd444082ac86b7 0x37247158049075a) (w 0x27dc4dc82ed0fca 0x5a42b28257130a 0x333c1ad826702be 0x1c27a8c1513ea)) (q (w 0x56c140873106aa 0x394c25b8daa8093 0x1a144ea84410cd2 0x1ccc38f8ded09de) (w 0x27a43f5878f0f4e 0x31944dc8dc91352 0x7e410181cd09ea 0x15459b80490416)))) (q (q (q (w 0x27dc1768e2b000e 0x288a133c28102b6 0x2b841338e090662 0x1240fc84f502a6) (w 0x54e399871f000e 0x248c4c083a11315 0x26743bf8599212a 0x3363d38739019a)) (q (w 0xcc0228cfd0195 0x3b2c5e18a7706ea 0xa7439c87eb0f1e 0x3c13a804d20d2) (w 0x27cc066822f045a 0x26e46e489a90fd6 0x54c0b2856504ae 0x73427a839913ee))) (q (q (w 0x12410581f90406 0x1c02a815b166e 0xa041768e2b05de 0x1f940698274808b) (w 0x594632822d1d5a 0x27cc2b282b10002 0x1c27a804509a2 0x7e4140873106aa)) (q (w 0x282a022c2ed0092 0xc4686844f03ea 0x27cc09984f50f4a 0x14343e18f110b02) (w 0x6ac38f804513ea 0x82c0e682810432 0x1540ad8b370092 0x1fac0d94045800e))))) (q (q (q (q (w 0x28dc5268a23147e 0x27d43ad8331009b 0x11421789850612 0x116003815b0092) (w 0x32e3ae82570c71 0x99c0008d0f1d59 0x1d6c63283090102 0x82c3988355000e)) (q (w 0x11400e804902ba 0x32c19840cd8502 0xa0400e8007019a 0x27cc024804502ba) (w 0x9b40b98d128197 0x7406589f50eae 0x760d58281008a 0x1e3c022c7eb1d95))) (q (q (w 0x26a427280448197 0x27d44fb89ed0f1e 0x144c1d783751466 0xbb43098cd31c56) (w 0x7400a85310372 0x1240e6820303f2 0x56c1aa800709ea 0x2eac0bd903e803b)) (q (w 0x1f4c065893d039a 0x16443f5878f09ea 0x30c0db8192808b 0xf9c0d28d21001e) (w 0x73461687eb1362 0x19e44084049800e 0x2674142832508da 0x30d4024837f009a)))) (q (q (q (w 0x7347ee890d0472 0x16440228375075a 0xb8c12b89e90976 0x26a459b8c650952) (w 0x27b43f5800709ea 0x56c00e8c5701c6 0x41758810808b 0xa9c46d832508da)) (q (w 0x8e461a89f3050a 0x32c7ee890d216e 0x164425d87eb039a 0x215c07888028093) (w 0xa9c19280330076 0x30d455d80c5050a 0x30b47ee890d0472 0x164425d87eb0196))) (q (q (w 0x31e45708864809b 0xb9c17682ff04d2 0x30e00384f51c56 0x5c0c8803b103d) (w 0x1ecc5318c39018a 0x29cc5d580b10c82 0x1f4c49d893d15a2 0x13406183ad06ea)) (q (w 0xe644a685910092 0x1e3c62b80070282 0x1a8c4ce40178fd6 0x27544f981cd13de) (w 0x11542ac8733070e 0x5c4f4875d130a 0xa043f580451372 0x38c4f689a9166e)))))) (q (q (q (q (q (w 0x13d40ad801d18ae 0x5e0ad89f7000e 0x27b462b8a41000d 0x1ba200bc01d002e) (w 0x30345698d131906 0xebc39982ed072e 0x27d43ab89e1085e 0x7462b80e3002e)) (q (w 0xa040d5800709ea 0xbb414f401782b6 0xa0400b820f10f6 0x2fb42d9861c802f) (w 0x1c27a813f183e 0x157c10786090f62 0x58c1d982790292 0x83c6278eaf002e))) (q (q (w 0x128c00c401d8abe 0x8cc2778f3507aa 0x8345b68c730606 0x11600289f28033) (w 0x2e5c15b80190495 0x1f9406b8bf9059e 0x182400384f5027e 0x1ffc00b835106ba)) (q (w 0x6610781631d5e 0xaa417381c50769 0x6610781630032 0xa52024c045000d) (w 0x663ff80190aaa 0x15540868eaf0101 0x92a040c20f210a 0x6404080070ffe)))) (q (q (q (w 0x15a41da4019803a 0x1ec4113825d17f2 0x3ddc5fc401d86ba 0x641078169003a) (w 0x15544f44019802e 0x663ff80490032 0x31d437a8f83096d 0x2fe414c8e2b0db6)) (q (w 0x5c1a8835d14ca 0x2f9447e401d8032 0x1fd4444404993e6 0x1e7c65681bb0fee) (w 0x185440586ad0916 0x3bec60486ef0dea 0x182419b8bf90db6 0x13d452d87b113ea))) (q (q (w 0x7347c98b2f000e 0x38ac1ae8a65076a 0x1d0c00e80490002 0x27d41a8800709a2) (w 0x7600c80170f62 0x3e0c25b802513d1 0x1b6c6048c750dea 0xd745fc8a650532)) (q (w 0x7400c80170f62 0x7600b83511c56 0x26ac4c881d112ad 0x2f0475e404985fe) (w 0x1540968a0a8103 0x144c28e816900ee 0x1de67c89f280ab 0x279c03b86a713e5))))) (q (q (q (q (w 0x27a4096846913ee 0x26a402a8b4b1372 0x2e5c1e189ed06ea 0x1c27a8bf9014a) (w 0x6400b87b113ea 0x20202ac20b003a 0x13d42c889a90fd6 0x27dc4f6878f0e86)) (q (w 0xcdc17383b506ea 0x6400b87b113ea 0x1c02a820b003a 0x2a7436f4055814a) (w 0x7e400b835106ba 0xcdc8348a3480ef 0x1ec44fa87390c12 0x27b44fb80070a3e))) (q (q (w 0x15403b8049003a 0x27cc00b86090032 0x26a402689e88103 0x27b428e89f709ea) (w 0x542168613025a 0x15403b80490102 0x18240038399003a 0x6400b87b113ea)) (q (w 0x43c1158006802f 0x1145834019802e 0x6400b80070ffe 0x760fc8c128033) (w 0x1c269869d0001 0x5c08789e91372 0x1265828016808b 0x12426988530d99)))) (q (q (q (w 0x1144058677000e 0x1361e08b66808b 0x14343a187f71815 0x32a45748a9c80ab) (w 0x17bc4d58ab100ef 0x1a1c45a8a6f0faa 0x41c06e80551322 0x1d0c25d8017021e)) (q (w 0x1140248a0d0a1a 0x1c3a883e50032 0x5c0268a3a8103 0x26a2026cbe50032) (w 0x13d40fc815916ce 0x2965f28017000e 0x22d453787d517da 0x1d4400b80dd0162))) (q (q (w 0x1140248a0d0976 0x2040268019000e 0x30c03b89b48187 0x29bc3ea85df014a) (w 0x20402680b1116a 0x283425d801701ba 0x6400380450092 0x2cc000404d8ea2)) (q (w 0x450a4077949a 0x17743f583e505d6 0x22d425d850d00aa 0x1940f640558162) (w 0x3c00083931d5a 0x3ec0858007142a 0x1240228677002e 0xb8c02f4081809a)))))))) (q (q (q (q (q (q (q (w 0x1a6c34b89b9147e 0x17e040804d0d3e 0x17c000812f1361 0x15403b87d50bbe) (w 0x37405888b514de 0x19dc00b810f020e 0x1140248a0d0976 0x2040268019000e)) (q (w 0x1140cb8a36808b 0x64024804d0102 0x91c51e4019800e 0xb8c5a68265044e) (w 0x3c4dc80650032 0x3ec08586a10d4e 0x644f84045802e 0x1361238ad28093))) (q (q (w 0x430c3568de91171 0x17d461681e3171a 0xe144c381b113ee 0x2d2454488dd1266) (w 0x1fdc3fa88b515a2 0x146428680110162 0x3741fc804d13da 0x1400b810f020e)) (q (w 0x26e2024c049000e 0x1244f3404d80ca 0x3ec085800f008a 0x1c1f389f3002e) (w 0x1e00b810f13d2 0x1c00bc01513e1 0x1dbc3f140078032 0x6607589a10706)))) (q (q (q (w 0x272c4dc80b5130d 0x62022cec913de 0x29bc3ea85d30bbe 0x1140798c9b116a) (w 0x1f2c25d80070b22 0xe743a88517002e 0x234c0c686b28033 0x22644a082490f5e)) (q (w 0x230c46489a114e6 0x27c43d48a55159e 0x164428a84bb0e92 0x17743f5878f0ed2) (w 0x6400a800713ee 0x1164c38751073a 0x2d24499869113ed 0x1c0228bd90032))) (q (q (w 0x661ce85150976 0x1e2a022c5e514e9 0x644f580498a9e 0x30423d80ae8033) (w 0x82c13782db1156 0x16ec0a7405580d6 0x27ac62c878480bf 0x6613b80190a1a)) (q (w 0x1964f7845513cd 0x1ae4d08c5d130d 0x27d2040c1091099 0x279c3b189df14fe) (w 0x27c44f68987129e 0x110c59189f304e6 0x1dd42d28ebf1e5e 0x29600781370032))))) (q (q (q (q (w 0x279c4ef88cf13e9 0x9cc4f68987129e 0x2ce35d86f2815f 0x40486283eb015d) (w 0x18644f98167041e 0x3d0475f8f2f1646 0x431408080a50032 0x3c09b8167041e)) (q (w 0x3ff2057cb47117a 0x9cc4f385351d36 0x16b47ea80e0816b 0x20ec04340c384a6) (w 0xdfc49a848f092a 0x39c43488a750b32 0x17944c389f5141e 0x9bc11a8188810f))) (q (q (w 0x22a404380c3000e 0x1fbc2f280b508aa 0x27b44d0894f0e7e 0x27dc057875f13e6) (w 0x73410780dd014a 0x43140b3810102ca 0x64003800f026e 0x2d2043cb47117a)) (q (w 0x26844a7908d0fea 0x174c59189f313da 0x2947a08ebf13ea 0x83c38b87370eaa) (w 0x43140b38101010e 0x6400781371806 0x26e2043cb47117a 0x2e1c4dc40a584c6)))) (q (q (q (w 0x121c54687c4815f 0x1bca05ac1b10da6 0x1ca468e40c388a6 0xa6a062c60d0b0e) (w 0x15244e240cd85ba 0x35e074846a81a7 0x3860f281dd1301 0x1ba2071c321156d)) (q (w 0x51a075c9eb0062 0xe0c2f385eb031e 0x49409081230faa 0x167c45a8cb314de) (w 0x12ec1f289871922 0x3c607689f50e86 0x268418b802f1371 0x1bd41748052805f))) (q (q (w 0xb0c36382fd05c6 0x34ec1938c7f0f5a 0x1e4c64b82190bde 0x226c47d89410e9a) (w 0xee440b89bb10de 0x26e446588c71192 0xc5c46b8cb31182 0xdd4078802f0246)) (q (w 0x544f883e50c26 0x3b44fa87430976 0x253c25a86f4805f 0x52c3ec81d70d8e) (w 0x232420b88e31282 0x17bc64088c11196 0x1e3c68189a10582 0xb8c64b872310a2)))))) (q (q (q (q (q (w 0x27bc4dc874d1376 0x3b401786970d3e 0x27a430989f50e86 0x27c44b589eb0dd2) (w 0x151c411855d0aa6 0x187c28980150ac2 0x155432f402f86ea 0x187c01789f30c8a)) (q (w 0x2fc42fc8604805f 0x14e2d38555041e 0x2e62078c13313d5 0x1fbc2ba40b98172) (w 0x4863ae81948203 0x117a092c54d06c5 0xe6c286412f8f46 0x53e616850c8293))) (q (q (w 0x32aa0a9c5511069 0x1dd44e041598eba 0x5763ae863e82b7 0x22da0b9c55912d1) (w 0x15242db417b8eae 0x63e1c68edc8313 0x39620c8c7650ad5 0x23642864193871a)) (q (w 0x65e003896a832b 0x185a0d2c02504f9 0x26f428641b18d2e 0x6de3a98b608367) (w 0x11f20dcc76916f5 0x3bc28641bb8a52 0x6363b4818c81df 0x273a0e2c743182d)))) (q (q (q (w 0x14744df41d18eea 0x78e3ba828683af 0x2a9a0f6c52905a5 0x2402a41f58e72) (w 0x83609e890680ab 0x1bf2113c6970be1 0x1d744ea422b8682 0x8be28b88c0845b)) (q (w 0x9fa11cc7f3176d 0x1d244e642498e76 0x95e38b84ce8497 0x219a064c5dd0191) (w 0x1a545b7425d8636 0x99e2c8849a84c7 0xfc20d3c7bd034d 0x1dac01c42698df6))) (q (q (w 0x231419681aa8073 0x3eca0d5c72d0e32 0x1dac165823f0f56 0x25644dc86cd0c9e) (w 0x8bc46388fb1136 0x235c4618a6b1b1e 0x1d0c34b84bb0a2e 0x26e2117c3bf0a1a)) (q (w 0xb5c4dc426d85aa 0x9e616c89b884ef 0x26e2110c2211371 0xb244dc421f843e) (w 0x9fe17089b884fb 0x26e2142c2e51371 0x1d44dc4287859a 0x1e603c89b880eb))))) (q (q (q (q (w 0x26e203dc07b1371 0x1b44dc406f80de 0x18603089b880db 0x26e2034c0691371) (w 0x90c4dc4225844a 0x91612289b88487 0x26e2123c2471371 0x8a44dc42238446)) (q (w 0x1ce03989b88453 0x26e212cc2591371 0x97c4dc426184c2 0x99613289b884bf) (w 0x8ca126c2510499 0x1a5c59f423384a2 0xa562c28d7484a3 0xa663ad87c70ce1))) (q (q (w 0x10d214dc7711375 0x57a14fc54d00f6 0xca41b942a7951e 0xab62c090c28553) (w 0x1992158c70f0cc5 0x1a8438187052082 0x14ac39c8913077e 0xb0e5ca84d48583)) (q (w 0x1c4c47f82fb1dcd 0xb261df859115a2 0x10820f6c1ed0549 0x23c4027823f107e) (w 0x260c48742cb8d52 0x149c15282630982 0x29bc26183e511ea 0xb361f2803884c7)))) (q (q (q (w 0x302167c4b11961 0xb4e046827700da 0x2b4453582b109b1 0x25e400c8a028563) (w 0x9e435442d5802a 0x9e4143827485af 0xb6e03d843685b3 0x221a170c5fb0839)) (q (w 0xacc34942e3898a 0x27c476389e685cb 0x4543c442e793d6 0xbee0378c2a85d3) (w 0xbf64be803112e1 0x21a181c04d001d 0x274c7804325809a 0x39b42d7817c864f))) (q (q (w 0x186a0beccbf064e 0x2ea196c3f9048e 0x99421c829108b6 0x2ee255843d050a) (w 0x3afa198c2850d51 0x8a462143519d42 0x13455942298ca6 0x24262832486b7)) (q (w 0xd7e1e68ba2864b 0xa021b0c7c71915 0x2c8a1b1c10b044a 0x13141a84383899a) (w 0xe160208ebe86a3 0xe121c3c01f0a05 0x1f1c1854385807a 0xe5e3ae868d05de))))))) (q (q (q (q (q (q (w 0xe6e35487cd0149 0xcc202ac08d00a9 0xa8c404406d80da 0x32e43e88aa11caa) (w 0x2363c787670c9e 0x2e22151c4750721 0x1dd436143318f6e 0x2e0c22987de8723)) (q (w 0x1e6435e90110f7e 0x3e3432a439d8eae 0x2bbc6a087350652 0x110c26586071b12) (w 0xe8643f8757073a 0xe967c6839113c9 0x10142b78131111d 0x2c2432f43a782b6))) (q (q (w 0x1dd41d783b70fb6 0x95c584856e8783 0x1dd41d783b70fb6 0xf163db86f68787) (w 0x114c1e2831908b9 0x27941c886bd0a02 0x1694212888e879b 0x4c410a887a87b7)) (q (w 0x12cc04a80cd07b6 0x16c42d683a70dee 0xe240c282dd0d7e 0x181c6c48d1d1626) (w 0x364c1c883cd0886 0x1e643bd800f13ca 0x114c1e240958906 0xe2635e83910a02)))) (q (q (q (w 0x1cc589822104bd 0xe4c09482218f6e 0xc641c443a7a05a 0x234402b83c28713) (w 0x132c3ba8405111e 0x8821e1c3d70c0e 0xb746f883c30632 0xe2422186071626)) (q (w 0x27940c98391049e 0x120c3ba87990ef6 0x4cc4f580950016 0x2bba005c9ed0ff6) (w 0x110c3038b531626 0x21fc3ab8c1d073a 0x120c3ba86550016 0x1fec09989eb074a))) (q (q (w 0x30c280400b93da 0x1af44f28391151a 0x25636983d70886 0x4cc4f584830016) (w 0x252005c9ed0ff6 0x13a44f340958906 0x30e4f789f110e6 0x114c19a82dd0ded)) (q (w 0x17142808829030e 0x64c6c9843f0d7a 0x61e1c887750f32 0x104061821904bd) (w 0x341e08b230096 0x132c1c880950012 0xb746c48c5f07ae 0x2c4c0c285b10b02))))) (q (q (q (q (w 0x6142d689e90c0e 0x317c18c86071626 0x61c22186071b12 0xe94005800d0906) (w 0x27b43fd813313d6 0x36241978d408017 0x363459d404196a6 0x1dd43aa8a7f088a)) (q (w 0x2c4f240958906 0x2992005c9ed0ff6 0x1aec1ef40c3843e 0x181c4478b13007a) (w 0x340048b230886 0x2c11d400d8dce 0x1b4c196400b93da 0x9d410f86a8807b))) (q (q (w 0x8d20c3c243007e 0x11e437a4235851e 0x87c130423b8db2 0x2fe41d7824f14ca) (w 0x30c140428f8f6e 0x222c0db42dd875e 0x6de35b83ed1616 0x27b43f7800b13ed)) (q (w 0x6de21581b68017 0x90c271838504bd 0xbb400787c3170a 0xa0418381170e5a) (w 0x1d543d88121193e 0x9140d6432f8f6e 0x1b6c18a80d8835b 0x2c24187110896)))) (q (q (q (w 0x27da19ac13313d6 0xacc05543858fe2 0x415c1fe886b0822 0x17ec1fd840d0a92) (w 0xcd619a83848157 0x152415f8185084d 0x3bfc59d80d90382 0xae42418d1d0e22)) (q (w 0x17f43cc87750896 0xcd409989eb0b86 0x4744f241858016 0xcd409989eb0383) (w 0xcd44f242b98016 0x1b841f0840c857f 0x22741d78059056e 0x8fc10888f3129e))) (q (q (w 0x1ab42fd80130dba 0x101c28089ef0886 0x1ec43cd82d11616 0x27c432f8b2d01b2) (w 0xae415f896b13ce 0x2c4f4813313d6 0x69c5dd88ae8027 0xf8c45742b78f8e)) (q (w 0x1eec15185068573 0x18ec12887210e56 0x1ec415b8ca513de 0xc3c3db831b0eae) (w 0x25ac4f389f1130e 0x17ec25082bf023a 0x27ac00985bd0e22 0x4e00589e90266)))))) (q (q (q (q (q (w 0x12841fd82e50911 0x1b5c20384430bf6 0x3643d887290f36 0xafc08e865f165a) (w 0x27ac00987770016 0x2ac32f40d98266 0x4c06c87110daa 0x2ae005813313d6)) (q (w 0x2ac4f289e10de9 0x36438884a10daa 0x4e00583350026 0x4741d581bd0231) (w 0x15140df864b057e 0x4c258813313d6 0x1142055c1850016 0x46206cc5fb0daa))) (q (q (w 0x1c4406c82bf023a 0x61400985450156 0x4e09989eb0016 0x25ac00982550a09) (w 0x4cc4f582bf023a 0x9e437b40138016 0x4c41040ab8d76 0x466250853681b3)) (q (w 0x3e7a099c7c70cdd 0x6163ba85fd125a 0x3a06cc0d913c9 0xe6a0dec92f16b2) (w 0x1ec1fb8cbb1bb2 0x2a04258854505b6 0x107c1ca8262837f 0x2f444e83bd0286)))) (q (q (q (w 0x248c5358a6f11ea 0x1a6c1f2891d1236 0x1ae409940bd8c9e 0x2fd4201414387aa) (w 0x1fa128c6d31b7e 0x8445fd42558036 0x5440d587dc84c7 0x614496847f163e)) (q (w 0x1dd4262853d04b6 0x11fc0c241518bfa 0x131429e825b0fc6 0x83c1db41ab8bfa) (w 0x34c0e8844284f3 0x2c06c865f0547 0xadc0c4865e856f 0x2a15bc00b01b2))) (q (q (w 0x62415142bf8c86 0xa8e15b82be8313 0xade77d8bf9075d 0x93c12f8af100fd) (w 0x98c2398281102a 0x29941c6821f06ba 0x3643db80070016 0xa8c3db82b70546)) (q (w 0xc3c00585fd01b2 0x2c30f86450016 0x2cc54b81508547 0x1b6406983a90812) (w 0x271c532838f1066 0x95c49681850866 0x14f442c825b0356 0x2c2fe8775098a))))) (q (q (q (q (w 0x110a059c2a301b2 0xca41b9805317aa 0x2b0c13c8bef13b2 0x1edc2aa8007041e) (w 0x364151865f00a7 0x13aa069c00b0026 0x232c22c88e3112a 0x18d417384430de6)) (q (w 0x174c2fb86310c6e 0x2fe402c86db1df6 0x25ac4f3894f187a 0x8440ff81cd1e1a) (w 0x270c3db83af076a 0x27ac00582a300a6 0x36400980b301a6 0x1643a5855a82a3))) (q (q (w 0x27c44a78c3d07ca 0x270c139896b13ce 0x61e0c382608357 0x73406e872d0355) (w 0x98c64f82dd060e 0xe3c1ae821f15d2 0x34c3ae815114ca 0x4c00587b700a6)) (q (w 0x2cc4f582a301b2 0x169c2fb86468167 0x2c18780b281a7 0x36fc63a8c848167) (w 0x54636982410f6e 0x2c06c80b3061e 0x321c2aa8f888167 0x27da0d5c555041e)))) (q (q (q (w 0x7fe00989f50fd2 0x17e410e40b38166 0x335c02f8442843b 0x2fba02fc20f19aa) (w 0x1edc13c826116d2 0x15540d589d9043a 0x1aec5e441ab841e 0x2424324421d8446)) (q (w 0x15440a984b101a6 0x2c775864281a7 0x2cc00580d30166 0x93c130415383fe) (w 0x2c4c3608293001a 0x3e4c77284010bfa 0x12c43db86f50db6 0x54c107865e801b))) (q (q (w 0xa3a0a9c00b01b2 0x2fe423982dd102a 0x1edc0a886f50db6 0x1c059800b0962) (w 0x2c18780d902a6 0x61c14741ff83fe 0xf2c3628271043e 0x15440a886db1fa6)) (q (w 0x3b9425886f5004a 0x2c0ff813d0f6e 0x36405981530026 0x4c4fa87e913ee) (w 0x3a005c00b061e 0x2ce026801380de 0x36614682930d51 0x27aa0a9ca5313d9))))))))) (q (q (q (q (q (q (q (q (w 0x49a0ffc9e90002 0x39d4283425b843e 0x1f843f1872b1eca 0x120c1d0428d8eea) (w 0x1aa2147c7750f32 0x253c3e3828500ea 0x174424b829393de 0x164439e800b1226)) (q (w 0x44f5828f13ea 0xa8e4f38311062a 0xa8a15bc28f01d5 0x1d8c48942a382a6) (w 0x279c4fa89f10526 0xa8c0f58315056e 0xe74221429384e6 0xa8e3ba848302b6))) (q (q (w 0x1aa2149c29301c5 0x32d414381870026 0x1d6c44f8107024e 0xa4c4f440138f8e) (w 0x110a149c9ed13ca 0x74408c820510b6 0x27d215bc5fd0a92 0x11aa147c315051e)) (q (w 0x261c69a89e70a5e 0xa641c987a70016 0x2d8c7b980dd08ae 0x110c399872f095a) (w 0x95c1468119030a 0xc542a481d1056e 0xa3c3d382930bfa 0xa4c00289eb01c6)))) (q (q (q (w 0x96c653411993d2 0x46608c89e483a3 0x174212bc26d1d4d 0x3cc57c425b83aa) (w 0x3b9c4f740f38016 0xebc4fa88730ae6 0x27d2149cac3000e 0x2b0c2e082930722)) (q (w 0x27c2149c1190f6e 0xa4c5a489231796 0xa4e00589ed13ce 0x1c34d80f3130d) (w 0x27c44f387b71586 0x54e149811902a6 0x25ac18d82a313e9 0xe3c308828c8527))) (q (q (w 0x299405589ee8533 0x29142e9848b051a 0x314a146c00b1c4e 0x7340f381d903c2) (w 0x248c470896b051a 0x2c3b18bcb1226 0x27c414c865f0f96 0x54c3bd856f0526)) (q (w 0x54e4f689e70232 0x8243048257076d 0x308c12a825e83cf 0x98c1d782dd102a) (w 0x1c0f3835d043e 0x197a0f3c1190f6e 0x17f458981e70312 0x4664f4811902a6))))) (q (q (q (q (w 0x20a9c2031739 0xc6c05b418984e6 0x4640c489ea816f 0x9f453287788233) (w 0x27a20c4cac304da 0x14ac4f641198232 0x95617c80b083cf 0x110c3038aef16a5)) (q (w 0x120c0d2839d0caa 0x6963ba887f0eae 0x4c41cd8225001d 0x34d44234257826e) (w 0x95c0b280dd020e 0x1e9c005807b0a9a 0x1e9c4f685b901c6 0xa3610f82d684c7))) (q (q (w 0x70c08c8263051d 0xe0a131c9e503ce 0x4d465b8a8500e2 0x1c62a68775024a) (w 0x1ec2a6825702cd 0x413189ea851f 0x261c2cf858284c7 0x2d641cd42939a6a)) (q (w 0x46214cc07b0f8e 0x25aa0d2c1c3034a 0x110a151c119037e 0x15142dd85ab07b2) (w 0xa8a15bc5fd1dfe 0x24e2131c2630152 0x98c4f542a3840a 0x95c0b242638002)))) (q (q (q (w 0x2adc03d854d020e 0xb6a15fc1c30232 0x85c25980bb1c76 0x1c414782570b4a) (w 0xafc55b807b0a9a 0x712038c1c30232 0x16445688a731836 0x1c605480708177)) (q (w 0x250c2d289050619 0x34dc25385cf0512 0x1d6c055858f03c6 0x12c42a287750f8e) (w 0x2ae2fe8eff056e 0x1c408c81bf01c5 0x4a414c80aa837f 0x46403881a5037e))) (q (q (w 0x38a038c2630386 0x1aa2055c8530026 0x70c05541a5850e 0x72c4d040ab84c6) (w 0xcac0d985d30bbe 0xc2c18380dd0652 0xb64023811305da 0x1aa41cd8043050a)) (q (w 0x1ec4f689eb014a 0x38c3ad87c70016 0x70c08c80ab10a6 0x190c4f2807104c6) (w 0xa8a021c9e900e2 0xe6a038c55f00f6 0x196a025c0a50096 0x1e435440ab84fe)))))) (q (q (q (q (q (w 0x9f43bc407984fe 0x1f5a0dfc209076a 0xd7c11184430c0e 0x7163ba87b71f26) (w 0x24742458df70561 0x214c4f7877f0ba2 0x268410c81d5038a 0x1aa443989870b82)) (q (w 0x1ec5618b2f0a9a 0x464005896b13da 0x79c39f80430f6e 0x283c42141c58622) (w 0x1ec56186a910e6 0x78e4b589ed0b72 0x7144f5850d0022 0x10c3db81190016))) (q (q (w 0x1a412741c583ce 0x1edc0c786a904c2 0x71618d81c4831f 0x4640e2800d0c65) (w 0x33c2006c9e90086 0x1ec2af820f156a 0xebc061818e838b 0x182c10a40c38f6e)) (q (w 0x1bd469584430966 0x256c36d8efb18ea 0x1c7c98bed17f2 0x30c0c7c6090f62) (w 0x464021800d0f6e 0x1a3c1ff82ba801b 0x220a021c2910d16 0x91c1fa829f07a6)))) (q (q (q (w 0x247c16140c3a01e 0x35344f688170b72 0x4663d3873d0016 0x3e1c2a681c70665) (w 0x373c39783f50da6 0x9442c38e90838f 0x9042fe8d1d0e52 0xf5c06284428483)) (q (w 0x2d46a640c58da6 0x27ac000800b03c6 0x31d406289f50636 0x343db86d310ea) (w 0x70c0a881e70386 0xf5c22141e3801a 0xc2a127c483073a 0x6b4238827505da))) (q (q (w 0x194c44887c70eb6 0xb04083828284a3 0x4644f783371a6a 0x27b44f385b904a2) (w 0x27d40f381c713ca 0x78c3b986d3049e 0x3a08cc839001a 0x302039c06900e6)) (q (w 0x23e0f8808f04ee 0x3f5c12283690e61 0x9920e3c6d31fb6 0x27aa12bc287048a) (w 0x9de08c82638a1a 0x94413fcd4d03fd 0xa0e00681e30ee6 0x3c1413a828b001d))))) (q (q (q (q (w 0x1d6c11e877d035a 0x1dcc32988910f8e 0x3e8c4d0423d807a 0x71c0e8839f07c2) (w 0x197406e82930b06 0x2b4453981770162 0x5de25d85910f4e 0x7442e982a1130d)) (q (w 0x16441c589a1155e 0x71c0bb88dc838f 0x1ec146825704ea 0x1b4c39e87730016) (w 0x27ac071823d13de 0x1dec141909103fe 0x4640f381e3001a 0x4664f689e504ee))) (q (q (w 0x1edc3698c750189 0x5de0068119018b 0x2b4416e80dd0161 0x18bc44488dd066e) (w 0x27d424586ad0b22 0x27ac6df86ef039a 0x1b4c4f68bed189a 0x79c08c81770f6e)) (q (w 0x1cf400687730016 0x9044f540b183c6 0x27a40588005001a 0x46665782748163) (w 0xc8c0bbc1971505 0x27920e3c0b10ef6 0xe746c641d1832e 0x78e3ba8d890906)))) (q (q (q (w 0x2c60588319038d 0x2e0a0e3c33b1b49 0x1dd47c6824f0db6 0x9de25982bc847b) (w 0x29fc2418d991681 0xe1c0b442838eea 0x173414b800f0342 0x56c7a0839708ae)) (q (w 0x150c58c8b31021e 0x56e3ae84c50eea 0x2c41418315156e 0x11c288428b93ca) (w 0x2a4145428fa16a 0x15c19284048523 0xc6c14542938a86 0xa66784865e8517))) (q (q (w 0x5f45918b451c75 0x5f665f853f064e 0xa863db8ac30cbd 0x1d410580550135) (w 0x253c2408833087a 0x150c02b83250526 0x279c4c3865f13be 0x27d43ba87d70622)) (q (w 0xa6405882830542 0x4c432f40558162 0x141c85982211646 0x9bc02a853f1b6a) (w 0x1dd40e187d713da 0x70a02ac0b1098a 0x15602a8057818a 0x108c1778b4f1bd9))))))) (q (q (q (q (q (q (w 0x19545918b1f02fa 0x9463d8f410a0e 0xa0c26287750a7e 0x154148809b8eba) (w 0xa3c12f417d8162 0x3c3ee80610db2 0xc1c10a81170e5a 0x2ba436782dd05d2)) (q (w 0x1edc3eb835d043e 0x1d74262877502fa 0x154141809b02b6 0xd741d740618162) (w 0x5f43db87d7071e 0x18602a877500c2 0x1bc036821702d1 0x110c0078dd907d2))) (q (q (w 0x43c79d8f35072e 0x13142a18c031632 0x2ada036c0c50eba 0x2c46d9806d018a) (w 0x15403080c50152 0x2c47848ab680ab 0x18406280550152 0xa2c012885280ab)) (q (w 0x2da030c0b100aa 0x1aec111866d0a16 0x1f5c05883930eb2 0xc6c4b3406d8eea) (w 0x42cc1d3800f0262 0x14fc0128db51e82 0xe643eb826f00da 0x2c4262877500c2)))) (q (q (q (w 0x26c139406180aa 0x186058805500c2 0x91408c405780ae 0x353487c86531122) (w 0x1846d980570eba 0x2c4262877500aa 0x1e8416c823a80ab 0x13140c286d90fba)) (q (w 0x9043ba853d027a 0xc6402ac0b100aa 0x1dec541805480af 0x1541918057032e) (w 0x15e53f80b080ab 0x18645e8c6102d1 0x183430380570885 0x12ba02bc9f500aa))) (q (q (w 0x1d4030406d8402 0x1862a181cd05fe 0x2b0c0308e95130d 0x2c44b58543064a) (w 0x17f44f686110ba6 0x9cc29a831b00aa 0x102c02a85fd13da 0x70c06287b700ae)) (q (w 0x1542fe89ec8137 0x150c0878f34816f 0x20e408cc75d098a 0x183430384430136) (w 0x36020adc0b100aa 0x18b431484970b32 0x7343bf892311c2 0x3145f683930622))))) (q (q (q (q (w 0x174c00585350286 0x110c02b87390816 0x2c402a860d0c0e 0x15e05b809b02b6) (w 0x4644b5409b8632 0x183430384430136 0x15c19180b100aa 0x26e03d8ba480af)) (q (w 0x110c058854313ce 0x15c02a860d0c0e 0x268a05bc31912d6 0x316070898903aa) (w 0x2c7c5918a911985 0x3cd44eb8893022a 0x14fc63d8f530796 0x1d7408c896f01c3))) (q (q (w 0x2c42628775016e 0x183430384430bfa 0x2de18d805700aa 0x1d74070805713cd) (w 0x2c42628775016e 0x183430384430bfa 0x234c6fa405580aa 0xcc45044057919a)) (q (w 0x164405bca4f062a 0x15439f800b0ba2 0x50e02a908c81c3 0x3f240af40e181c2) (w 0x176445180e5005a 0x29c2b8844282b7 0x2e040ad89b502ae 0x1b406080bf0116)))) (q (q (q (w 0x258403a8201050a 0x122c24b848d0c42 0x2b4402a84f501c2 0x248c47081bb123a) (w 0x2c39f81430efe 0x123413380b680db 0x1b43168629092e 0x50c3bf892311c2)) (q (w 0x1540058a2712fe 0x27d2036ca530e7e 0xc544f280a78662 0x1cfc00585d10b22) (w 0x3e40bf40b78ec2 0x23c050867f04ea 0x268c4a88075050a 0x29a047c18b013e))) (q (q (w 0x3b9c26c870b00ae 0x1dfc48e8a7315a2 0x178439f800b0ec2 0x2e040458b288143) (w 0x27c25f815f1292 0x171c05640a78316 0x25245c081c902ea 0x29c03a806f0166)) (q (w 0x23c19880a101ba 0x388c072802d062a 0x361c48e8ad10c3e 0x1dfc49188e10376) (w 0x174c39f800b0ec2 0x27c310848b0bc2 0x17940c580b7092e 0xb6529806d0cbe)))))) (q (q (q (q (q (w 0x2e040af81a3076d 0x257c03a8b290116 0x22e3db82030662 0x2384316848b13ca) (w 0x2c3b0877f1246 0x4ac330408f8e7e 0x1ab44bb8375077e 0xd9c78c8b0b15f6)) (q (w 0x23c4b6894512fa 0x12342c08267062a 0xb43168629092e 0x246c544891d14d6) (w 0x1d843bf892311c2 0x294c39f800b00da 0x7c4048402d93d2 0x279c18d802c80db))) (q (q (w 0x23e02a89f6805b 0x248c4708c3b0c5d 0x2682048c00b1726 0x2860e1809f8746) (w 0x2c3c782c900ad 0x17845c9891d14e6 0x2844fa40578bae 0x188402b865f0bca)) (q (w 0x248c47081bb0122 0xb4047800b1726 0xa14418405794a6 0x251c4c4899900ea) (w 0x125c246826712c6 0x30bc31483150916 0x248c47080570c5a 0x294c005808f1726)))) (q (q (q (w 0x272202bc31b005a 0x28942f289a70746 0x1dfc48e8a730d22 0x289c39f800b0ec2) (w 0x27ea048c98d00aa 0x1d414283151062 0x18b4245849712aa 0x289449188e10122)) (q (w 0x1dfc48e8a730d22 0x289c39f800b0ec2 0x15c371898d00aa 0xb64f3802d14a6) (w 0xa142578a6700d9 0x3e4082844680af 0x16e2036c73f01ba 0xc54048c9e50662))) (q (q (w 0x36c39385108143 0x107c266817507c2 0x12fc09a804f0166 0x188c2f289e51342) (w 0x180c04540a78ba6 0x122c24b89e50f6e 0x73403680a70c4a 0x2c3444e891d15a2)) (q (w 0x2e4c49188e10016 0x294c01680a1011e 0xc6c4f3896b062a 0x27c4fa406d93d2) (w 0x25ac4f280f303aa 0x1b418a8a53130e 0x1b40168a5f005a 0x1a441d18a248117))))) (q (q (q (q (w 0x269c4fd891d14e6 0x7540f2877f12e2 0x289c4c6876103c2 0x2c016806d0116) (w 0xb6529873f00aa 0x88c06680230cdd 0x2684011d0390d76 0xeb41ba80cb0bca)) (q (w 0x80c4fa81ad06a6 0x1edc19887770ca6 0x294c6a6827313ca 0x25ac01680910ec2) (w 0x3d7a036c08f062a 0x250403a80bf11c2 0x17940ed8a61129e 0x1d8400589a10086))) (q (q (w 0x194c1578777039a 0xdd40118d4d04e6 0x27d40d68353075a 0x1edc19887770ca6) (w 0x294c6a6827313ca 0x23c18a8091039a 0xc6c4b5806d005a 0x27940db89f48047)) (q (w 0x1d42ff894e8087 0x2b7c26b86a9082a 0xd2c38689310432 0x27943db80430d22) (w 0x261c439896b0b82 0x2c4f38d4d04e6 0x8c18a808f14a6 0x8e4f4831b005a)))) (q (q (q (w 0x2f8a016c1f100ad 0x2f4a021c9f30ee2 0x20c22140578e5a 0x1bdc37787290dba) (w 0x20e35b86f080db 0x10c4f987810b71 0x22e155824c8087 0x27cc135804313d9)) (q (w 0x60c4a984428087 0x1adc036409191d6 0x1edc745879b1d16 0x2afc474406d84a6) (w 0x1ddc5ae409f891a 0x29e2078aa08143 0x2b60b1806f1701 0x144202fc54900bd))) (q (q (w 0x37d205bc4cd0272 0x135c3d784bd0776 0x2fe5688a7309b2 0x832060c82d0885) (w 0x15140c190511c76 0x36e0b789fc819b 0x2014070c0fd0165 0x112072c135153e)) (q (w 0x3e4059404583aa 0x54a079c16702c6 0x3cc0988b810166 0x23a455e8b0c81e7) (w 0x127c1f782da81f3 0x15247bd40fd8a9a 0x17940ec8674820b 0xefc1a480be8257)))))))) (q (q (q (q (q (w 0x29145a18bc511ba 0x2f3c26b40bf8e92 0x1b2c24886b28273 0x3b9a0a1c33b0692) (w 0x1dc404941579606 0x39c0ab89868127 0x2fa44fb89ef13d2 0x38740a18acc81cf)) (q (w 0x179409580f9017e 0x1e3c3f580ed03b2 0x290c50f89ad0ece 0x32a05fc74512ee) (w 0x7642f28e1d1c02 0x1d9c4b587451342 0x226c16540f98a26 0x3b9c27488bb0432))) (q (q (w 0x25fc51380ed077e 0x39c05f869701f2 0x1e2c21687810a26 0x24c00b89e50f6e) (w 0x24e02189f30536 0x2fe3c5854713d9 0x1aa2049c9f30126 0x13a2073c2611536)) (q (w 0x27a407380ed0432 0x64c4b589f113de 0x10b44dd8c950e32 0x1e043b880150f6e) (w 0x122c027813881f3 0x1ab414286f70d52 0x23c46ed823f12a2 0x13a445d82191136)))) (q (q (q (w 0x28045f586971dce 0x280c4fd80ed1376 0x2e407c89f912da 0x2fc3c08771002a) (w 0x303c4f980430126 0x24644f940439fd2 0x1244b580430816 0x1edc561404393e6)) (q (w 0x24e2ac8bac8093 0x1bba05cc7971d61 0x1edc369903701b2 0xed413e8d0a817f) (w 0x1a7c5da40d98762 0x16e02d849707ca 0x7942cc8cc115b1 0xb603a802c81f3))) (q (q (w 0x58a095cc7102d1 0x228209cc35b18e2 0x19ca0a1c5e902e2 0xd9467141578b6a) (w 0x644bf40d981b2 0x64500415b9412 0x12445d9401992ee 0x1944b5416f8b2a)) (q (w 0xe34136847282e3 0x27aa0bac1bf14ca 0x178404f417d8086 0x340c13780e682ff) (w 0x7f406c4085810a 0x106c35b8bd081b3 0x237c34b8baf13de 0x16424b8813176a))))) (q (q (q (q (w 0x23944f7418583c2 0x23ec37a806d0d8e 0x2fdc463848b0b02 0x268461e8c811892) (w 0x7840c2894f01b2 0x17741f2882f130e 0x27c4390872301e2 0x1e0c3db89f513da)) (q (w 0x5f429280151556 0x325c4f9874f0086 0x10c2058f8f0e9e 0x27ea036c9f30282) (w 0x36621689f91cf6 0x27a2036c9f300da 0x27cc0368193936e 0x250440086f480db))) (q (q (w 0x320462488c90916 0x2b3c4d08c3d03b2 0x17741f2836f130e 0x1edc4f689f10fd6) (w 0x5f400a85251556 0x27cc06c878f13e6 0x325c4f9406d80da 0x10c2058f8f0e9e)) (q (w 0x36603689f30282 0x27e44fd85891411 0x27cc03680d9085a 0x1b40c989f280db) (w 0x92c0df81d280db 0x268461e85ef005e 0x159c2868015010a 0x10c26881410f16)))) (q (q (w 0x1edc4f9842d0816 0x32cc4f8402f82fa 0x3b428687490b3e 0x27dc0ba898681b3) (w 0x540428c3d01b2 0x1edc2058567005e 0x504021842d0f16 0x27940be84d113e6)) (q (w 0x14844f6402f80da 0xbe189802e80db 0x1e42042c50d0325 0xc5c01740d98baa) (w 0x5e00b89f2805f 0x26ec39184e10f15 0xbc2a089f281db 0x2eb)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,314474553374930035568724746310),(2,123703179010133),(3,12953264180),(5,1056889),(6,1148544363044741160),(8,16979255381),(9,1031410636598706216),(10,2040039),(11,983142),(12,1121521658252230680),(14,7969898769481171411079),(16,9150287705672744869909),(17,64987585124560023427915816),(18,15369674953),(22,8043496574800048037928),(23,8053497881),(24,139102516093015),(25,32945590051500394952376348),(26,386275075690429627804764799041),(27,64381166666242057993084980),(28,8377363106487111451338147499655208),(30,1148544912062472232),(32,42374274424414169463757937175984341150),(33,14429388853),(34,38388006895676051561898013),(36,1148524018388901928),(37,1035937326709145640),(38,84121834545192),(41,77078319172872786601517096),(42,17114521721),(43,1139540462862303411),(45,21269737260936610713658106922792124433),(47,1013428126611644569),(48,4361245475000170661199032611045409),(49,972888033719361671),(50,117108256833608),(52,110510113611816),(53,47758325830954728444067893),(54,123151275712537),(55,84121834528808),(56,8301940143016330559528),(57,110510717607976),(58,84122371432488),(59,76775940166527386445865045),(60,905329638980591656),(61,110511187370024),(62,117112150016204),(64,1099002018432000153),(65,1139541562978074800),(66,136904298168407),(67,534855084593347402509719765124),(68,99139259899807235830259720),(69,126455716831273),(70,4259929638539003912007765164257674918099370028),(71,14429438073),(72,9335065933273747882199),(73,7859218286896838025352),(74,140204712845525),(75,127007486189734),(77,7969952819276588195880),(78,1098981673440272436),(79,21270224100666820733184355090473492512),(80,8523395679382683246727),(81,4422080338314117699579800034803847),(82,91270472073256),(83,7261394825205866787613918974517317),(84,12885893145),(85,7121298999745717608488),(86,65289927079801733493366824),(87,106114013265960),(88,17114497145),(89,84122438541352),(90,9408879935014238224577),(91,9076798001593164488851),(92,174245343403954335408128412159541938225174),(93,8458081755156015568616188358918164),(94,62642425194495804248937927457571938329),(95,77078319199902630702809128),(96,74356907868126720044556438),(97,8523427204579470811176),(98,864778000343506977),(99,16711852118),(100,1062191244018993835717580496917),(101,2576175540340474259280834415018016),(102,1139534415212912816),(105,1148541614333436064),(107,2596457950851078521807337546817561),(108,2596457949339663006384469106458656),(109,5132014198392018537763210515841225),(112,959350843269783592),(113,105563317805121),(114,65289927318514504714887208),(115,1035924682996744232),(117,16980295801),(118,139104932896981),(119,38689980096166527360032793),(120,16980295809),(121,65289927228424370091401256),(122,16712106086),(123,1427389267286397353519817048842763530240524313),(124,21270183525942279616123556462634475549),(125,84122639949876),(126,968387732828266536),(127,86321663205428),(128,1116963634611494999),(129,117107988783156),(130,1013428127551135879),(131,86321931657268),(133,84122639835188),(134,7969952790684990742580),(135,117108257234996),(136,86321663090740),(137,702640713217089569),(138,117108525670452),(139,117107988668468),(140,968391031631585332),(142,1139534415212847257),(144,959370085729984564),(146,968387732828315801),(147,783716505653289012),(148,8486529200182671515712),(149,7969952794534355206278),(150,16711852185),(151,990912328974688415),(153,1062975419294580776),(156,4381527885208174547434160374743070),(157,8523368657784919023751),(158,123709488275657),(161,1032479775090480891390486372381),(163,19608465954859358163311341174744358932),(164,4685909891720541683777),(167,4685909891720541372436),(168,1148544913673560104),(169,7969862720892540354693),(171,9335169517714511937656),(172,8117540287063797243956),(173,1144051203006005272),(174,990910679572586548),(176,7933005263191407755399),(181,1135037413527748797),(182,9002970472558433034292),(183,21270183491279958294722432588461637640),(184,117104699834392),(185,9002970490153102155909),(186,8053751861),(187,136342931841048),(188,1148538315798208669),(189,1139508572796952628),(191,2596462902913430265277994207092768),(193,1139534415481471191),(194,23112715638845652563908341356559728521609562234897),(195,6862981519123384008744),(196,9408852893621439111208),(198,115457138711705834492715055),(199,9408744807232529891380),(200,13872528070709118427209),(202,38387158345452511361024053),(204,139102986395700),(205,113643749955258444944179273),(207,900803494868099159),(210,96218274398248),(211,9335047911177784369204),(213,76775091539734956401172520),(214,1108012517094187048),(215,38388007003775639711555615),(216,32644797613789417134792777),(217,38689205319404632676761620),(218,871548476862218111511356252177),(220,115457138711705834291388463),(222,8449622213886123122834),(224,1139534415212519488),(225,12885893173),(226,1013420430030217256),(227,114852675792886372512522293),(232,4295393304),(235,106390194929467234932301856),(239,2576175541247426891916886722117661),(241,1148557007630352436),(243,123153423212629),(246,32704756629011106798439131865541730463507066462278),(250,38388007003778938716274776),(255,117661972242536),(259,106115489833105),(265,954873082366861401),(269,12483698833),(270,1040457422299570216),(271,95118829191208),(274,90718635196456),(275,272377942209317940915126026313),(276,1040457422299242536),(277,73751042726502088359551037),(278,534854480019500388186961190964),(279,3800484190580992712726),(280,871548476862227118710610993169),(281,1026915284114505769),(282,1026924629963341877),(283,67103352950434544265363508),(284,314473646569853337156956200991),(286,1148557008570081332),(289,96218475716648),(290,127005338427432),(291,127004801294376),(292,1032480380771010924905849700397),(294,126455515504681),(295,9408979023553499947060),(296,74357461333502624379863080),(298,12544222867120810598453),(299,127005338173480),(300,91820295004200),(301,174244678830568306901487180046612107091997),(302,314474553374930040517667561497),(303,792724804889280552),(304,96768164659240),(305,14362312789),(306,96768164429864),(308,7221164290312465483973489165377604),(309,16711950551),(313,126457259958377),(315,1040449724912705681),(316,1013416031648350361),(317,1062963875161702575),(318,106114751782952),(319,1026938377013362809),(320,103365100077108),(322,11879456808),(323,11879702568),(324,13960208573),(326,95116883034152),(330,871548477895258299287501799455),(331,65289927318511755197464628),(335,7933005284085014405160),(337,8302007697010741805108),(338,7261414630130764430353781572075593),(339,5903674260050381176964),(340,9298019304593834606645),(342,871576585531379915145427476560),(348,139103590383780),(354,1130522268155822230),(355,16711852056),(358,8377363106487111451338147499679784),(359,1040455223410761864),(361,7674624745369370665000),(362,136896043286552),(364,12483698728),(365,7969930299079226761256),(367,9298185948227756982471),(368,123710025162956),(369,9003024538847128756420),(372,959372834509135924),(373,68623991745300102137103029644802318418),(374,12550823988),(375,12013690932),(376,136902620020800),(377,4685864854623413854237),(378,2596462902611678452741300967170070),(379,1144036915261579422),(381,8301994206003068969000),(382,5608368711287790272536),(383,711654512695975969),(384,107603142224867673034735652),(385,689131016531509288),(386,8449586183988720205876),(387,1098981675118133300),(388,1098981675118002228),(389,1098976176620339252),(390,9002857882567748780084),(391,1843241),(402,65289927318514504312086568),(406,1071983718397173800),(407,76472491149949824915636264),(412,314474553005990651594350796861),(415,68916741666351189186887856),(417,1139500876215558196),(423,1013427027905683609),(424,609136020532996767301737037958),(425,106115557081245),(426,135802303709236),(427,103916399468596),(428,139100906020916),(430,106115557072948),(432,9187509990130280988712),(433,846760851511083048),(436,103915527053364),(437,314474552489441284032781615133),(438,139100905775156),(448,519972726879302071166366421863002574135326),(451,9002984003701568512133),(457,1035953272043544681),(461,1035918083376594984),(462,1148557009710850100),(473,123708011438132),(478,107599010100150317097787465),(483,1139547609687924788),(484,16710893592),(494,616563056195096252046170423348),(495,564564738657337360201624387716),(500,9002997515050206601364),(510,8191327264457945718919),(515,139103322087612),(529,66498779337646440899985460),(534,16711688264),(535,1139516820543406132),(536,9335083942172886859828),(541,15053106167432971141196),(546,139103053717710),(548,63145469524914422841368397206182887501),(554,125908377215129),(562,309521886338924840862033125405),(563,63477289743554284053985877395667230728),(568,73752924623208216073109653),(569,1013416030843027613),(577,140204712845519),(585,126035128835749417312296977),(588,831925025839625061987854589985),(590,103370942566972344440119369),(621,139103590645924),(623,314474553190408551085539557407),(626,1135023664799686749),(633,9335115471769868869780),(637,12617996333166656798742),(638,9150598488138068787264),(642,1139534415213011132),(644,999917878962077846),(646,8322211925),(672,16710795288),(677,1144045712428351679),(701,314474553374930040516258545695),(702,995397782834741403),(703,114852675792889670577594397),(705,14020102025498287898684),(711,125907840344228),(715,871548476862200091065532547101),(717,2596457951153199296246554059972681),(718,1135032462235500655),(721,69288605738234452908259457786001784884),(724,9150598488138068492316),(732,138552692973661),(735,1117009262330716185),(736,116558702321757),(738,139101979811997),(741,1135030266232471708),(744,21270102396309607776060446783033704480),(753,871548476862200092165044174879),(770,139650795937950),(772,106115556941876),(775,21270000932259644685932203906479398932),(777,15436013655),(781,130857387475110),(789,17114800228),(802,117661972242528),(806,9113723013288842002484),(808,65287897906425674170875920),(815,10201538613),(826,1427420575756821687515386645161983137542307860),(833,8523395679382884892825),(838,8412688192242478899252),(852,96768030212136),(857,4021840609816753848364),(858,63473233261632646361408555423021670444),(871,117110606028852),(872,125908376657972),(880,99136381775375726545518600),(884,16980295892),(885,314474553374930035569261510685),(904,139103322218702),(905,1032473428561973812063675949092),(906,129359564235807841105625138),(931,106115624304680),(936,16711360584),(939,16980549684),(941,16443547700),(942,16443416628),(965,2040024),(969,135805055565988),(970,1026935627428962436),(974,103367843513966311968006217),(978,1139533865389334624),(980,255046177048825345263880806473),(984,139101174472756),(986,139103724937380),(987,12953460776),(988,604183655912936424537983180932),(994,130855776870576),(995,125905154768936),(999,106115489980576),(1019,954848891298914397),(1023,16711950489),(1027,102763159216205216163799060),(1030,959351393092788276),(1031,15384998937023700566036),(1035,125357748035653),(1038,9076770979995400216723),(1041,136903761068104),(1042,564568667961435045571306504368),(1043,16711753752),(1044,139104060145843),(1045,7969952819276588228761),(1052,12886147193),(1058,1139544861982818427),(1061,274853519318478454370626551814),(1063,3350823),(1065,126459139006569),(1066,2324523968508660645906),(1070,139653412757623),(1071,85772108210197),(1073,216060075294796),(1078,21270183501184687682448588200282234940),(1080,1139547610292060360),(1081,85767611654165),(1086,14093884498192089227295),(1087,1148557007630098484),(1089,8523364146484884848772),(1100,1032480683002470323365603852365),(1101,3481929),(1102,3514697),(1103,1098968479300739124),(1111,139103590695076),(1112,3318097),(1113,5608481308422950846488),(1122,1098976177224319028),(1124,3514711),(1129,114852675792889671047356461),(1130,106390194929469984247898137),(1131,103366958002694580072947734),(1136,3514721),(1137,3547417),(1138,13208364209366677250121),(1139,316949224343209240451831373846),(1142,102763306808175503287689289),(1143,1032474637598514425730978979908),(1146,3383655),(1148,3449191),(1149,3481959),(1151,1032480683002357733374919475260),(1152,7748727258272121565717074581012559),(1153,1040455223410417817),(1158,2576175540340953888138649257287712),(1160,972865490711134341),(1161,309521584181274929547153317940),(1162,2596457949944125916191783693893664),(1167,316950433453500798318284529724),(1168,6896269356938044451899889581867012),(1172,4949472509238332368880946367332404),(1183,128150859817657792969162846),(1189,7139794463721548976613726559592479),(1193,1013430876934693071),(1203,8486529178192438960152),(1218,959370086669557812),(1229,2596457950851595089188197442682909),(1230,37887338632474507735689587015138607136),(1241,139098758209588),(1245,16712122597),(1257,121510330744989),(1262,8523364153085175996551),(1263,309521584181288440345229762577),(1265,102762421305909871135760404),(1287,138548934582325),(1291,8117540287063797211188),(1293,990909029500002437),(1300,314474553005990655443782287404),(1303,990910679572701236),(1305,16980279383),(1306,2576175539736011340464121482543136),(1320,123709488275616),(1321,954873080286290009),(1323,123159664599129),(1324,1144019321397559454),(1325,1008923978503233625),(1328,115457138711705835902058558),(1330,140200686117036),(1333,3416421),(1335,3383639),(1337,3416445),(1339,21270183535851542844599138460688384032),(1340,2596457951153199336783898911285280),(1341,9408969986661927780404),(1345,16644571177),(1348,3383679),(1349,1032473428561955796015093415956),(1351,87421443301508),(1356,15101280465),(1358,106115691282591),(1361,963883583378350217),(1362,977347096280104984),(1371,105563317805080),(1378,136905708183705),(1379,126458199482487),(1380,115457101795697489711996990),(1381,64987179143083960426365063),(1383,12953313437),(1384,3416405),(1387,8006751703236677795904),(1390,1144050657679908961),(1393,2454411750822624829774249354067988),(1397,8191327264457543114887),(1398,119307279958088),(1400,103363288014900),(1401,972890232944377992),(1402,21270224090767531659269966293019115552),(1406,999917878961823879),(1407,945824880326294207709865033759),(1408,2596448041285876913300408279572512),(1410,84122639433780),(1414,871548477969045276132096204873),(1416,3320765255823988736044),(1418,136905574064343),(1419,9002983995448989761608),(1420,968391031027605556),(1421,1098981673708707892),(1423,117107988676660),(1425,968384434159108228),(1430,1139548159443738676),(1431,1148524019664019609),(1432,990910129816936500),(1433,871548477969045276132095811609),(1434,381157129215548774945545736780762153385992),(1436,14020097521899533074492),(1443,7969961819875954598024),(1448,125909249400884),(1450,3449209),(1458,139104194699440),(1462,1013430326977044532),(1464,73752518749803148616515732),(1466,10201538625),(1470,123709890928846),(1471,968358042658717828),(1473,139100905914420),(1477,38388007003775639376035900),(1478,14093884498193632993367),(1485,2039897),(1490,972894631259349128),(1491,136905708183753),(1492,4095636601008770613294),(1493,3449175),(1496,136904567431383),(1501,124807187562548),(1502,124805576818740),(1503,874017103607259134218628964361),(1505,21270183535851542438757256940415844384),(1507,124524082349806706056069180),(1509,13872528070709252628553),(1510,1135011021691519029),(1517,968361341596360756),(1520,136904567349449),(1521,16980582646),(1522,16712114228),(1523,16712122420),(1526,140200685862964),(1527,1013416031782568089),(1529,2596448046424069914591512599199773),(1531,2596388618048186536256527420096534),(1532,106115557081140),(1535,102762421323925919114084425),(1536,113643749955257345633869897),(1537,8523368657784918974599),(1538,954846692007223385),(1539,332153643850445937005517072049050961485844),(1545,7969898751339229552775),(1546,139101174235188),(1553,126456656355462),(1555,314474552489441284032781590545),(1556,864776896871931929),(1560,871548477895258300936769216537),(1561,972869339471618183),(1562,2596462895357238023783994054197280),(1563,125358553669749),(1564,12618144956902162473030),(1566,86867257270295),(1567,139104932757705),(1568,1139542110049198132),(1570,959364588843016244),(1578,9335025395928627650713),(1581,7969898751338826735668),(1582,38388006895680449608409117),(1587,9002898420460879396916),(1588,968358592548855860),(1589,136903627317300),(1591,9335065929424986906676),(1592,117108257235078),(1593,959364588171894836),(1597,968391031362986036),(1598,16711950537),(1604,139102919041076),(1605,1121513416210718772),(1606,7969961801733610037300),(1610,17114800372),(1611,16712106110),(1612,139102516387892),(1615,135802303840308),(1617,74357239909522245437104278),(1628,38387490413869084560539692),(1630,114852638899398225093468220),(1660,38388007003775639510253630),(1663,138552693170293),(1681,1135037413527888044),(1690,138548934615101),(1698,139642339319839),(1701,8412616104406569263134),(1702,125357748330601),(1704,12618117933655130808342),(1705,138553766912117),(1726,7932901679850289528979),(1730,102762974748767778006278212),(1733,174245675710953281637096638110207630901268),(1735,107598678058758090038738980),(1748,7969952820925855498373),(1749,129756332163183),(1752,3320778767723590647824),(1758,940942028977764200924333088845),(1759,140203236393136),(1772,108312969494662),(1778,126034354072504369630814285),(1780,12953460752),(1781,115457138711701987074228283),(1782,5111771402567281864138860839272596),(1790,114361021358189),(1794,14631444681),(1796,604183655912936430039030988932),(1803,609133602681357536391301628050),(1806,2576175539736011340464119670374431),(1821,981902929958609095),(1823,68916741666347340694356100),(1833,21270224100671354684636769964616515616),(1835,1148556458747240655),(1841,1067478469435760772),(1845,1148547662855405744),(1847,102762421323925919113617413),(1849,2535600813381616266739538607964192),(1851,113945981302062516437450784),(1853,16711852233),(1860,9335065929974743072916),(1862,113643749955258445145481289),(1867,68916741666347340694462600),(1887,9076770979996407218326),(1892,17114800357),(1893,21270224100671354205007912149505785888),(1894,4575283472122610548773),(1904,21103888044648668034536139977004335124),(1912,8302034753247350628505),(1919,1013431976714756297),(1927,114852638899398225093468189),(1943,9076770979996205965462),(1952,9076798002144061571207),(1962,1139528917520195737),(1963,7121289985950399856799),(1991,9187487472685860585624),(1995,8523368653936427344008),(1996,67405584369311056089612424),(1998,871548476862218111512295497757),(2013,972885831676248197),(2029,140203236311206),(2039,999917878961578119),(2041,871546361242042795309518037024),(2046,871548476862227118710610714641),(2067,332153643850445943352488319017588210991189),(2068,140204444393625),(2084,1022438075987951764),(2088,139103322087600),(2089,140204511649982),(2107,136354877857879),(2110,1013431976714739913),(2119,2535600813381616266737337705422877),(2120,16644751479),(2128,16712130662),(2144,314474552969101674194794111049),(2145,871548477969045276132096270416),(2156,1819524072808636460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755836 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a0bec02f12d5 0x176c15241938f72 0x10b44f241978baa 0x23d444d81ec8347) (w 0x22d445d85d50bb6 0xf9434b8bff0f52 0x164425d82d50032 0x63435941b78a1a)) (q (w 0x25040e388d30f5e 0x230c4648a731132 0x56c61c87eb0f1e 0x1d244f980191d92) (w 0x27ac28685910976 0x660ba8043005e 0x195c3d485dd036d 0x27cc16a83e50032))) (q (q (w 0xbc4f5850d0b22 0x27da00cc1750086 0x5c0adc3e50292 0x10c0ba801913d6) (w 0xa920dbc9f30c56 0x17542ed86af11ee 0xefc3d4886d11fe 0x5c1f28149036e)) (q (w 0x12ec00c87f90682 0x10c4f5850d0b22 0x27cc01783c902ea 0x6624c8624802f) (w 0x27cc0be80170ea1 0x27b200bc9f31736 0x1ddc4f8402f8a6a 0x23e04789ea8087)))) (q (q (q (w 0x5d652480551455 0x1a2c30d80892091 0x14f42da80908113 0x3ae07589f482fb) (w 0x5a0dbc65f002d 0xc44f441bb862a 0x6fe3d289eb000a 0x10ea0e3c0b1144d)) (q (w 0x1edc37a41c98b2a 0x27ac09e89e883a7 0x7b61fa882483b7 0x9483e8e5716f9) (w 0x80629c89ec83e3 0x27b2105c50d05f9 0x6dc03d89eb059e 0x8364f880171a9a))) (q (q (w 0x2045f782a904f1 0x9e210ac1b70f6e 0x240c3db8bef14b2 0x6dc0dd89e50443) (w 0x194c0d6801700aa 0x27ac10689ed0eee 0x8d40d541ad93e2 0x6ae3db82fb04f2)) (q (w 0x9e2106c07b059d 0x17c3db8221179a 0x70c0db801700aa 0x27d2110c0170f4e) (w 0x8840db81c18382 0x1baa110c9eb0376 0x284c1a58a210a5e 0x714523899514a2))))) (q (q (q (q (w 0x280c08e805f041e 0x5c11081750376 0x27b44f581ad036e 0x3ce07981b680bf) (w 0x1f2c4f681ab13c9 0x13d40dd8645036e 0x4e208ec01700be 0x268410782fb151e)) (q (w 0x4e60db855513ca 0x6dc4f2805313ed 0x71c0188017038e 0x27b400b8005023a) (w 0x34a002c1bb00be 0x8540e14053841e 0x1d6400b8031043a 0x1602f89ed000a))) (q (q (w 0x6dc0b180e102cd 0x13d4002864481c3 0x164f8801700be 0x277414f83d11105) (w 0x5e4016405f87ea 0x2fe05f89f6805b 0x279208ec2030125 0x1244fb41758376)) (q (w 0x96a0bcc175036e 0x2d424589a11a9a 0x1edc4fb8dbf165e 0x13d439f800b036e) (w 0x1d9433b80050a3e 0x5e44c38599002e 0x2d633b800502ea 0x115403d80bf13c9)))) (q (q (q (w 0xc40db81bb016a 0x5c01889f5002e 0x4aa05ac017011e 0xab40d440bf803a) (w 0x4fc27d80d50826 0x9940af8247023e 0x26847fe894f00ea 0x2eac470821d153a)) (q (w 0x33e449e89411a9a 0x2c1d6837514c2 0x5c28f84f50ec2 0x19dc00280b50bba) (w 0x80c08489e70f6e 0x2a8a06ac175036e 0x1b5c122861b0f8a 0x261c06a835304ae))) (q (q (w 0x3560ba87b709ea 0x9940af824718e1 0x8a43db8a8f00ea 0x7346a689a1129e) (w 0xd2c613836b1716 0x147c06a8c5d0b32 0x1405a85dd002e 0x3560ba81b70cee)) (q (w 0x73400e8c710ca1 0x3174613836b1342 0x156403d811d130e 0x5c28f80d50816) (w 0x19dc00280b50bba 0xc44fa8175036e 0x80c079401d802e 0x15640fc80be81ab)))))) (q (q (q (q (q (w 0x3ce00e89ea817f 0x14d462e80d5130d 0x150c07289e71342 0x19dc002801701e6) (w 0x6dc0dd89e5016a 0x2cc6ec86a8816b 0x111479781310f6e 0x27d43aa84ef09da)) (q (w 0x1314192804318e2 0x19dc05a80f30a86 0x2d60db81bb13ca 0x7405a805f13d5) (w 0x9543d9401d836e 0x2d649588b500bf 0x5c00e80b113ed 0x42600e89e881e7))) (q (q (w 0x2c5688a7300bd 0x17e2c880170e7e 0x2374861841313cd 0x27d43c7859100be) (w 0x7430f8a5b0016 0x19dc00280f3032a 0x4400b81090002 0xec42540118212)) (q (w 0x430c5c681b91202 0x230c46e893b1aa2 0x27d43c785b900be 0x177430f8a5b0016) (w 0x27a40ca84bb002e 0x14008840b0dd2 0x27ac079801d0cee 0x4d409280c08023)))) (q (q (q (w 0x21cc571403b8a9a 0x1e40a982ff0b82 0xec4d085e502ea 0x10dc1dc80290916) (w 0x27a4047829f15e6 0x30c03d83f51c7e 0x13d402180230a9a 0x19dc002801d0022)) (q (w 0x27b2008c1b7002e 0x16647ce401d838a 0x12459789871342 0x6dc00b800b0f6e) (w 0x300449188e10a46 0x12600b800b0e7e 0x174c48f85811de1 0x283c08f88e711ae))) (q (q (w 0x83c2aa818901c2 0x246c537804913da 0x27dc4f385231802 0x1cfc00589f104e6) (w 0x5d400b80310022 0x12600b80eb036e 0x27b452b85df211d 0x261c5078053002e)) (q (w 0xc44fb88531342 0x440db8455002e 0x12403d811d017e 0x5c07581b702ea) (w 0x1e74431404993d6 0xc01c8a6f1092 0x7d41f2891b0d92 0x27c413989e70efe))))) (q (q (q (q (w 0x1cfc005851f0bba 0x4e2001c011002e 0x38408f89e705ea 0x144f6820f0aaa) (w 0x2b1c39f800b0006 0xe6400b80490022 0x5c07581b702ea 0x5c28f806a800b)) (q (w 0x5d405f811d003a 0x6dc002807b0092 0x164f5801701d6 0x5a01cc077144d) (w 0xc322404981d6 0x2b1c3bd80390092 0x5c0088005001a 0x1400689f68007))) (q (q (w 0x27c2006c0170022 0xbac05a40398022 0x27a40ff85b90976 0x2c28f85dd0072) (w 0x1e9c00280170e7e 0x6dc00e800d0f1e 0x5c07581750006 0x3540db400393d6)) (q (w 0x5cc04340058006 0x2fcc4f484c50eaa 0x261c4d081d50bca 0x153403d8005168e) (w 0x5d4008885d0016 0xc02a89f7036e 0x160473b400d802e 0x2684276877f0bca)))) (q (q (q (w 0x3d540178c7100c2 0x131419280e50eaa 0x3401189e70a86 0x4442e873f0016) (w 0x1544fb81b702ea 0x3630f80170006 0x27a42628da9010d 0x268402281af0916)) (q (w 0x1ec0028b47130e 0x27dc0db81750a9a 0x27d400b800300aa 0x17941b5401d801a) (w 0x1403089a1130e 0x150c19280e5005e 0x27d400e802313ce 0x27dc0db8175001a))) (q (q (w 0x187c00b800300aa 0x27d43638b64801b 0x7542f28c5d0cea 0x21cc4c385c11342) (w 0x27a40028b470a56 0x1942a6807b0f6e 0x1a5434d827310a6 0x217439f800b001a)) (q (w 0x1544fb81b702ea 0x444f880170006 0xbec5bf80e0801b 0x15240ba820f064a) (w 0x6dc001800d13da 0x2f2c0e289e6803b 0x27a42bf893116aa 0x143c78987003a))))))) (q (q (q (q (q (q (w 0x344f685490382 0x5d41cc89f713e2 0x154008800b036e 0x119a001c0170006) (w 0x248c44e891b1512 0x23943ce8cb8800b 0x5c18c8002801b 0x1f1c5de88ae8007)) (q (w 0x207400740118006 0x5e3bb8c0307f6 0x4200ec00306c1 0x2a0a008c003021e) (w 0xc0088007025a 0xc197401193ea 0x46008896a8047 0xc8c3e380230151))) (q (q (w 0x3ac00189f50022 0xc3e384da8023 0xf3c3c98ba6805f 0x27ca01cc0030f8e) (w 0x3b44fa40118022 0x2d441b840118022 0x11617680030026 0x2fe201bc003006d)) (q (w 0x2bf464f825f04fa 0x1260018f411fde 0x31cc5de80450501 0x13042c68142808b) (w 0x17e177816c80a7 0x17a030c00305d1 0x1a6c166405f8006 0x7242c2884f1752)))) (q (q (q (w 0x112431481d7031a 0x1ce400585dd171a 0x2a2448e8a730a46 0x1e3c49188e11236) (w 0x43c003804480cb 0xc3e380110f4e 0x116001817712d6 0x984368803f001d)) (q (w 0x7f44d0406b8d52 0x27dc46a894f17da 0x23840ef859913be 0x1ce4293877f1246) (w 0x1de001800b0eca 0x1f1c02f87b700d5 0x2a4035c0030eb6 0xe02022c0450646))) (q (q (w 0x236c0918bc31512 0x5bc6188bf70dfe 0x177461a817f122a 0x7841f2878f0fd6) (w 0x1144f940798b32 0x61a043c78b008b 0xc1b48357050e 0xf942ee80f9130e)) (q (w 0xb1c02240b58ff2 0x3060638044817f 0x27c44f380b5192d 0xc14368819f001e) (w 0x7401c808700be 0x184c008875b0f8e 0xc02280150182 0x7418e80be803b))))) (q (q (q (q (w 0xe600181d1003b 0x1ae00e806b13c9 0x261c08a860906a9 0x27dc34f805d00f2) (w 0x9476489bb05e2 0x30429086130022 0x2794022801513e2 0xc00e803900d6)) (q (w 0x21c2a989ec8023 0x183a008c011008a 0x3014459848b0e7a 0x3ec041897b12e2) (w 0x61c130800f1882 0xd6406e8027050e 0x2eec5de83b91706 0x1adc4578add0266))) (q (q (w 0x1f1c1cc8011047a 0x294c58b401d8006 0xc28980110eb6 0x30cc0978216804b) (w 0xe6c221806305b2 0x163c02586a9014a 0x1f1c07e80c300f6 0x288a013c0030026)) (q (w 0x9c52980250a52 0x9630f80110a26 0x27ca013c54d004d 0x14442e98bc319fe) (w 0xc2c19b84710e5e 0xb6408982ed060e 0x4dc354804b050a 0x1fdc3fc875b009a)))) (q (q (q (w 0x9c3e3864d04a2 0x187c1cc80130b96 0xe6001878f0022 0x116007806f0735) (w 0x11401c808f1499 0x94013864d04a2 0x1d6c009889f0b96 0x187c1cc87c70022)) (q (w 0x2dd44bd40258006 0x27ac00e89f5004a 0x237406e80ba804b 0x257417681b50616) (w 0x134354828505b2 0x28541288529008a 0x172c4cb8027068e 0x1d0c2c88013113e))) (q (q (w 0x2c43ba8a2312f6 0x744fa87f9004a 0xe6430f80110eb6 0x2a0c00189eb0f8e) (w 0x174c0e5401d8732 0x9e00181d0804b 0x6945c1401d803a 0x22bc0228bbb009a)) (q (w 0x1f1c3ad889f0f6a 0x1e3c01a40398006 0x27dc01ac51f0bba 0x4c01c89f519fe) (w 0xc00e80110162 0x7444f9896b063e 0x5045ba401d8006 0x3a031c01d008b)))))) (q (q (q (q (q (w 0xc3048b1b15e2 0x2f0c01289a080d7 0x33c0f0878f1c3a 0x6c08d82b301a2) (w 0x2ef40738c23066e 0x217c60386531776 0x1aa401f806b130e 0x1d6c3e387b704c2)) (q (w 0x27a400e85bf0282 0x27d43c780110b72 0x2c00e83230006 0x18c4f280b113ee) (w 0x9600889e90e7a 0x9421883230f8d 0x18c008801d13ca 0x2eec813401d8006))) (q (q (w 0x1a423840258502 0xa045dd86a900d6 0x443ad86090f6e 0x92031c0030f8e) (w 0x27ca012c0030eb6 0x44438401d803a 0x209c00e406b93ea 0x21e00889e88107)) (q (w 0x7444f8815b13cd 0x31ac4f58ec9010e 0xc00e8083002a 0x30fc4fa408392d6) (w 0x74035801d0022 0x28d419b802480d7 0x2f844fb89eb0f1e 0x743ad87c7192a)))) (q (q (q (w 0x27a43a187a70b72 0x1c52012c0030022 0xd1433e837910aa 0x32c48680df0192) (w 0x17740a78a350292 0x7a43a1852d0f1e 0x21e00184bb0ff2 0x7a43fc831d0049)) (q (w 0x10b44f489e50a5a 0x7404180110816 0x1dc47c7402580d6 0x187c00e800317ce) (w 0x20c0a080250022 0x960018306803b 0xc22035c0030615 0xc1ae40838006))) (q (q (w 0x2d6001830c814b 0x45205dc0030501 0xc07d40bf8006 0x30e00181028183) (w 0x45a063c0030215 0xc17740c98006 0x33e0018be48197 0x1d72068c0030ead)) (q (w 0xc3ad40d58006 0x37e00182ec81bb 0x1ec2070c00306b1 0xc1b640e58006) (w 0x3ce0018a1681db 0xda207cc0031609 0xc5fc40fb8006 0x4260018b188207))))) (q (q (q (q (w 0x2e0a085c0031189 0xc5de41138006 0x45e0018bda822b 0x21fa08dc00314f5) (w 0xc346411d8006 0x4960018c448247 0x2fb2095c00318b5 0xc633412d8006)) (q (w 0x4ce0018b2c825f 0x24a209cc00318d1 0xc406413f8006 0x5260018c7a8287) (w 0xd520a7c0031661 0xc21141538006 0x5b60018c8882b7 0x32320b7c0031915))) (q (q (w 0xc64c41738006 0x5de0018c9e82eb 0xf1a0bcc0031225 0xc093417f8006) (w 0x61e001864c824f 0x2c6a0c4c0030685 0xc4d9418d8006 0x6660018198832b)) (q (w 0xf720cfc0031309 0xc51741a58006 0x6ae001822c8353 0xca0d6c0030d9d) (w 0xc58f40338006 0x436001810c836b 0xa5a0dbc0031335 0xc60a41b98006)))) (q (q (q (w 0x7060018be68377 0x77a090c0030241 0xc0ac41c38006 0x7160018c6e82b3) (w 0x3fa0e5c00316d9 0xc2d140ff8006 0x41e001810683a3 0x572087c003021d)) (q (w 0xc304415d8006 0x446001811083ab 0x8da0ebc0030765 0xc0bd41df8006) (w 0x69e00181a682f7 0x1a0fcc0030f8d 0xc04e40078006 0x80e001842e813b))) (q (q (w 0x87a107c0030449 0xc44f42158006 0x4e0018012843b 0xd8a10fc0030739) (w 0xc03842218006 0x88e00182a280e3 0xa320c7c003031d 0xc0f142258006)) (q (w 0x8a6001824e83c7 0x462116c00304a1 0x3040b140038006 0x304c0958a8f001e) (w 0x4ae008822c8233 0x69a116c7710381 0xbc15c87110942 0x444007402f83f2)))))))) (q (q (q (q (q (q (q (w 0x440c389ba8223 0xad4130423583f2 0x39e3db81d301ce 0x2e2a0e9cc7d0469) (w 0x61c297812b04e6 0x34d40de859f13ce 0x4c4fa821d130e 0x27a406e81f90072)) (q (w 0x27b45d889f30022 0x27b4187896b003a 0x27cc1cc80a9003a 0x4e00e89ed1762) (w 0x6c25884b500fd 0x301c329811501ce 0x217c3c7803f0b3e 0x27d43548261130e))) (q (q (w 0x7e401787b700c6 0x5044f2800b01ba 0x27cc00980270a66 0x27a400e89ed1762) (w 0x744f6830f0022 0x6e0ea80828027 0xbe4f9830f03a5 0x27b400880130c8a)) (q (w 0x2c40174013803a 0x444f6801313ee 0x37c13a4011803a 0x760e38a228027) (w 0x41c10280ad0445 0x2adc4bd402f8a92 0x362c37c8af48073 0x22c13780a2807f)))) (q (q (q (w 0x19c5658217049a 0x8cc090406382c2 0x4e42be82710656 0x18a033c011029e) (w 0x3c09b83fd090a 0x43c0a4849f00ce 0x12940d340638006 0x59c3938217016a)) (q (w 0x424014800906a2 0x11140318e09070e 0x43c262814f0b5a 0x1bb2033c01101aa) (w 0x1ef410b86dd094a 0x88403fc1690226 0x35407e8e09021a 0x53c222810f098a))) (q (q (w 0x43403f408b8022 0x18c09b8e090372 0x16b4222808b00ce 0x131406a810f029e) (w 0x1d844f940638022 0x8840d0816880cf 0x35407e8e09021a 0x274c2a1810f098a)) (q (w 0x32f203fc011029e 0x22e0088d531a6a 0x28fc4cb87411e1d 0x2bfa045c0110116) (w 0x2684051c7cb1a8a 0x19c045892b1512 0x53c2c087cb15ba 0x1fe541807e8117))))) (q (q (q (q (w 0x27d403f808b004d 0x1bcc10d821680ff 0x3843de816908ee 0xfec0dc810d0d06) (w 0x18c60180170daa 0x150c03f8c55088a 0xe4262810f029e 0x5e4f489ed13d6)) (q (w 0x2794022c04513e5 0x4fa00bc01700c7 0x3eec704803b0e4e 0x4240018543026a) (w 0x4426280d5021e 0xc0c0af403b92d6 0x45c08381ef041e 0x27a203fc1350312))) (q (q (w 0xf44015403b8076 0x7dc5478099041e 0x4640b2822503de 0x43c2ac807b0136) (w 0x18c01d89ea8057 0x83c0354017802e 0x15a01dc0d50192 0x5ec07682190602)) (q (w 0x1c242c085c10312 0x28c564862913ea 0x1f2c0ee8d450bca 0x2a2448e8a6b13de) (w 0x1dfc49188e11236 0x3a5a02bc0110016 0x59406080c71646 0x18e008854d00f6)))) (q (q (q (w 0x2c340f285971d99 0x17044c388ef0e26 0x36140e889f500fe 0x4d4031881713ce) (w 0x2b4447080571342 0x13443bf891d1246 0x444f7873d0016 0x83c093821680af)) (q (w 0x3a5c0b48257026a 0x153403d80631c7e 0x214c6a6827707ea 0x13445418b7500ae) (w 0x4400b81e700ce 0x2cc0af401793da 0x279400b89f280af 0x7cc7ab401793d6))) (q (q (w 0xe64013406b83aa 0x139c7cc844480ff 0x142416281530266 0x6b459180731d7e) (w 0x2ba045c14901ca 0x1cc007808b008e 0x3940d681490a7e 0x22e0728746808f)) (q (w 0x8c04582151539 0x3c10780ba8047 0x2ba04cc1ad036a 0x4ca051c0690486) (w 0xdd42c087d30f1a 0x2a24470808b1666 0x17940cd891b1246 0x11c4f789a113ce)))))) (q (q (q (q (q (w 0x8043b0800b13ea 0x6046f640478022 0x2b606580c31afa 0x18410a87b700d5) (w 0x11c01189f48167 0x8e4f4801700fe 0x37c10a80a304e9 0x83c00780bf0106)) (q (w 0x3540ea818d00c2 0x2ac7fe894e808f 0x15ec491837511c2 0x11c4f38d4d0336) (w 0x26844c385e503aa 0x8043b0800b13de 0xcb400740a38022 0x353436381ad0292))) (q (q (w 0x974729833710a6 0x16644d085e51c3a 0x1d8400580a303c2 0x4439c878f0402) (w 0x2ae107800e8147 0x2d605180b3130d 0x4ec2e9885304b9 0x3a060c01115d6)) (q (w 0x52429f80c1015a 0x2b626280d50f4e 0x2a7405082d3001d 0x6b404683ad13e2) (w 0x124447a8a8903fa 0xcdc1a6833d0916 0x37a44a785d30bae 0x9745c585d11236)))) (q (q (q (w 0x279c6a6819b13be 0x7842cc89ef015a 0x131405180b3016a 0x1ce410087610016) (w 0x1fc01189e90022 0x2fc00d4023802e 0x8c4f6401b81aa 0xe6419180268047)) (q (w 0x8e01180a1802e 0x1cc3db822500d5 0x91c05740a3822e 0x197440740ad80d2) (w 0x2be3148a7711ba 0x85435f88290049 0x394068808b153a 0x29dc1bf8032804b))) (q (q (w 0x7642f28ecb1c3a 0x27d42dc89a10f1e 0xe640c587610016 0x7642f280ae8067) (w 0x27d44d0878f035e 0x2c00389ef10be 0x4426884e50e7a 0x1fc39e84d10066)) (q (w 0x2ce07f81108067 0x110c107849f07bd 0x17140b686a91c76 0x440ca80730f6e) (w 0x2a2413487d2816b 0x246c2c0837514d6 0x66c580808b123a 0x2c4f388171a9a))))) (q (q (q (q (w 0x39406881e70ec2 0x22a060c01113de 0x170442f803f06ea 0x7642f280c1016a) (w 0x2c00380331342 0xce03f81e709a2 0x12e41fa80511669 0x201c4f880431242)) (q (w 0x23d4544808d1cde 0x37946d888e315a2 0x175c2f0834d067a 0x249448e891b0ba6) (w 0x1dfc5f980d70ba2 0x27bc39e87610016 0xfe00881e113ce 0x1cc007820f0d51))) (q (q (w 0xfd405685d3016e 0xfc42980af0eee 0x1e3c39e800b0f6e 0x1d844f7817913ce) (w 0x261c008807f03c2 0x5e44f380a310be 0x1d8400389f50b72 0x444f781e709a2)) (q (w 0x5c0118033004a 0x27cc4f580a113da 0x8e00889ee802f 0x5e4f5822d002d) (w 0x6a403e83f3001d 0x26c50d82db01e6 0xb7c22140258ab2 0x26c70284370067)))) (q (q (q (w 0x49201fc01100f6 0x4e12b82250026 0x1464f984f501d5 0x647f9407d802e) (w 0x4364514800d1162 0x29bc47a88e10892 0xddc3648a730492 0x7d448e891b1246)) (q (w 0x1a54327877f19f2 0x147c3c785dd0ed2 0x3600889ef0e72 0x279c0f580650efd) (w 0x1d403d894f1a9a 0x147c3b489f10026 0x11944c380110e72 0x1e3c28f87390bba))) (q (q (w 0x7bc10782a68033 0x8e412b89a1024e 0x9fc4f885b900f6 0x1e3c3d3876909ea) (w 0xd400881070a3e 0x344b580190e72 0x40403e89f313ca 0x364f980a9002e)) (q (w 0x89c47d870b127d 0xa1437a86c711ca 0x3dc0c2848b129e 0x193c4f3869707ca) (w 0x428473d89ef130e 0x3c40ba8be31852 0x17743b484f513ea 0x1b400a8655019e))))))) (q (q (q (q (q (q (w 0x98c2a08011002e 0x27a400b800d09ea 0x6600b84f504c6 0x274c691849f04f5) (w 0x5640858e09050e 0x4401d80bf024a 0x155c5d387250e4e 0x137c4d04035819e)) (q (w 0x1d0401581ab0456 0x68c4b587250e4e 0x14743c3817113ce 0xee26880cf0a26) (w 0x1964c3874108c9 0x1e9c205803502e2 0x1c9410781a48117 0x2360088ac502de))) (q (q (w 0x25ac046808b13c9 0xee3c785dd0076 0xd4032c06513dd 0x430201ac0110f4e) (w 0x279c14386970b3a 0x4284092810b13de 0x2fc3d380cf0e4e 0x1ab45e3408b8022)) (q (w 0x1b1c42786f1059a 0x3dc86081c90916 0x279c3278697013e 0x1fac3c785dd13e2) (w 0xcdc046c741146a 0x2fc0928083050e 0x245419c40838046 0x1a5c1f2808d2182)))) (q (q (q (w 0x37c4f889e705b2 0x1da40118a790106 0x7a43f580cf002a 0xd62ee878f006a) (w 0x177401a801100c9 0x1b44f2803b0f1e 0x6400680170076 0x158c0f78118806b)) (q (w 0x8e44b589871342 0x279a01dc78f08ca 0x444f789f10f52 0x542ee87690076) (w 0x27a428a8591186e 0x1964f2803b8022 0x27a44f885b9010d 0x19400a87a70ed2))) (q (q (w 0x6401a89e5002e 0xc4503400d801a 0x2a0c0064019940a 0x3418e82c7006b) (w 0x98c4f4406593ca 0xd4032803b09ea 0x2794006831d002e 0xd6105897a801b)) (q (w 0x26201dc7331c11 0x28d44298337015a 0x261c0f085990386 0x4402383990e72) (w 0xea023c07f13e6 0x18405f801b041e 0x1da00dc01101aa 0xe644f389871a9a))))) (q (q (q (q (w 0x3400b80618022 0x11c2b6801b13e6 0x1c27a807f00da 0xc8c03e8017001a) (w 0x11e4f9800d00fe 0x2cc03582150175 0x7840d9406583aa 0x2b4032898710be)) (q (w 0x1a8c42989a10f6e 0x27a40ff89ef01de 0x9fc008800709ea 0x442ee876909ea) (w 0x404023807f13e6 0x80a023c00d002e 0x1c9c4fa817f09c6 0x98c4f481c10f16))) (q (q (w 0x5c006804709ea 0x30c45df807880cb 0x27bc3278697130e 0x1da40e090a10116) (w 0x1fac28e840b0bba 0x1ae03f842d0022 0x26844a781d900b5 0x261c0ea8acf040e)) (q (w 0x17743b489f100f2 0x1743f5851d002a 0x1fc03580230d4a 0x1c7c7405b885a) (w 0x16c27a842d0816 0x5c006804700ca 0x36c77f400d93da 0x440be85450962)))) (q (q (q (w 0x17ec3888198802f 0x5e066801705b2 0xfdc02581310155 0x12c416d807b00c6) (w 0x2a3a023c549027a 0x12e0b1816900de 0x2742218105001d 0x60c06884070442)) (q (w 0x2444181405b8a92 0x7ec09a817302ce 0x834023405d8a92 0x18e0088d4d008f) (w 0x1c443de84a104f5 0x414417040658226 0x44c14380650122 0x1422035c54900b6))) (q (q (w 0xeba036c1df029a 0x141203bc0a50c0a 0x1e64f289f501ca 0x8240ea87cf08e5) (w 0x37f43d7407d8f6e 0xba03fc78f0fa2 0x38c4f9402f861e 0x34187807d005e)) (q (w 0x34187807d13ca 0x2b2435e8844805f 0x2444a985d30886 0xa1c48d80651512) (w 0x60c089837b1d1a 0x16c4f489a113ce 0x2c55b8549038a 0xc3c00b80d10732)))))) (q (q (q (q (q (w 0x1ac4bd405b801a 0x1943b0805a80cb 0x1bb202dc00d061e 0x5a4036816b08fe) (w 0xa425085fb0442 0xc5b88e09003e 0x35426281cb0212 0x279c0db80f913d2)) (q (w 0x2adc2a48047130e 0x444fa8399061e 0xbc006806713e6 0x16c4fa87ed0046) (w 0x398c2a586f28007 0x1f2c17189530f2a 0x3409e853d01aa 0x29c0cd401f8022))) (q (q (w 0x29ac5aa88f91b1e 0x8643e8893b127a 0x18f437980490d8e 0x19dc00f8d230c62) (w 0xc3c3db873b0016 0x34528853d098a 0x9a004c0110012 0xf8465140038006)) (q (w 0x1b8408f84b902ee 0x22740a589e30432 0x1644718ad11516 0x253c492891d1246) (w 0x84c10880e91d1a 0x279c07281bb13d2 0x8c4fa8079002e 0x2c0a0800d061e)))) (q (q (q (w 0x5e05483210ec2 0x242e980431c2d 0x2641d7837519f2 0xc3c3db80770ec2) (w 0x13143c787a70f96 0x37aa004c00d0a7a 0x2c443ca837d1b56 0x1ab435882e302ba)) (q (w 0x2ce414e85810b1a 0x2419b81031716 0x29cc2498a89000a 0x253c48e891b00b2) (w 0x294429d82110efe 0x279c06a853d0246 0x2c0a081db13d2 0x1edc011873b0ec2))) (q (q (w 0x5c006830f0152 0x1600889a1039e 0x2a241d7837500fd 0x246c19b84b114e6) (w 0x1dfc06b89e7123a 0x14299859f036e 0x26843db81cf002e 0x3418780a9130e)) (q (w 0x8c39d87610016 0xe017800313e6 0x75c187805d1071 0x27ac00189f3001a) (w 0x33c58a89ea8007 0x18a001c00d0006 0xcfa002c00d061e 0x151425887b707ea))))) (q (q (q (q (w 0x25bc55b8967027a 0x340028011061e 0x7b442940058d42 0x151425889e50f6e) (w 0x1419089e7027a 0x3418780230d42 0x9ac4f980110006 0x3aa001c9eb001a)) (q (w 0x1627a89a110fa 0x7ec2aa810f0095 0x398c25880248013 0x55c74484f302ba) (w 0x5e008810f0aaa 0x25ec50a8aa50231 0x187c0df89f4803f 0xbdc83e402989ea))) (q (q (w 0x12c437b8d230d8a 0xbe008800d0f96 0x10e4b280071345 0x11e4b180071311) (w 0x3d44f4822f13cd 0x23b435a4049819e 0x230c4648ad11282 0x12ec2cd84f90d62)) (q (w 0x27a44f383e50362 0xc3b4802301ea 0x12e3f6878f019e 0x27d4012803102ad) (w 0xd625884f5006a 0x15444bd81cb007d 0xd3c01982da807f 0xe6401f80e30396)))) (q (q (q (w 0x442a8830f0962 0xce18780350f4e 0xbcc4d881fb003d 0x1c42d486451446) (w 0x13d430f840b0066 0x11401c800d061e 0xc400b401f8732 0x2d540c8401789ea)) (q (w 0x8c00289e7127a 0x27d43f689f30006 0x341878009002e 0x7c1cc80450072) (w 0x19144f940058006 0xc27a861f000a 0x1a5c0a34005801a 0x27c41df814509ee))) (q (q (w 0x12c411804913d2 0x1d04289855312d6 0x31f43ff80850f16 0x8c30f8005002a) (w 0x1600680030ed2 0x75c3db8077005d 0x27ca00ac00d0f96 0x16740fa40178052)) (q (w 0x268403b8d4d0bde 0x149c0eb87b7002a 0xc3c27a87cb0152 0x27cc00887a7001a) (w 0x14013800d002e 0x167c77040158006 0x288c4d8851b0042 0x1d042d48c3d0c8a))))))))) (q (q (q (q (q (q (w 0x13f44fa807d03ae 0x9c0a080151466 0x1da427a80230c3e 0x14006830f0006) (w 0x75c61e8048802b 0x1e2c2a9896b13ca 0x1400a8c7d0ffe 0xe0018023001a)) (q (w 0x23a002c07b0125 0x254526400d8006 0xc047800313d6 0xea00ac9f500a2) (w 0x5e008819f0442 0x5400e850d011d 0x104221401f8006 0x78c241821f0fb6))) (q (q (w 0xe643ba80d10452 0x4452686770caa 0x7c526811d0006 0x27d400a801d04c6) (w 0x344f940158006 0x6841f9812e803f 0x127c01282db0872 0x1403d83e90886)) (q (w 0x2fc06a85591056 0x8606a8080800b 0x7742f182950549 0xb4118894e804b) (w 0xc4d089f7032e 0xa400180248053 0x238400289e7077a 0x246c4918a6b11ea)))) (q (q (q (w 0x27b452b877f123a 0x543a0864f0102 0x2c33b907709ea 0x1a54000801d01aa) (w 0xe64071801f0046 0xa944f340258006 0x23d44d08dbd0056 0x177c2ed8a6b14e6)) (q (w 0x1744739891d1236 0x7942cc877f01b2 0x1a5400587410a3e 0x12745b840298006) (w 0xef415284630bda 0x29ac0298a6f11ea 0x148c0c8891d1236 0x244d0803313ce))) (q (q (w 0xa44f685550396 0x3e401289871a6a 0x1e9c327839901c6 0x2c33b9077002a) (w 0x1a54000801d01aa 0x114001801f0046 0x41c01b80568003 0x44f9400983de)) (q (w 0x5600189f68003 0x3f6c04b89d302b5 0x1cc264805f04b2 0x2c406a8013007a) (w 0x177c01589a0803f 0x2c28f85990172 0x5a40e680311aa6 0x2bb403d8165023e))))) (q (q (q (q (w 0x4426880f90816 0x110c2588f96804b 0x944f6834f0396 0x1ec00f89871a6a) (w 0x102c4f8896b15da 0xc44fa84d10002 0x7e00a80b1001a 0x6744d28d4b0111)) (q (w 0x5540a182450012 0x2640c9800f01f6 0x4c027806f009a 0x2c408780d50da6) (w 0x4a004c0110ee6 0x177c118894f00ea 0x64449188e10a46 0x2400889ef0016))) (q (q (w 0x8449189ed113a 0x279c4c385230322 0x44f789f112d6 0x54058800d0016) (w 0x1bc2004c011003e 0x122c35686d3050a 0x277c2e88583129e 0xd1c005859903ca)) (q (w 0x2a641449052801f 0x27b42aa81cb002e 0x247408d8a73001e 0x279c0c880f90a46) (w 0x27bc4f8896b1a9a 0x27d400f80090316 0xe6400680311aa6 0x354268800b0002)))) (q (q (q (w 0x5402a90910162 0x64f980450022 0x260678c950029 0x39ac09440018002) (w 0x1b144ce82850966 0x2e942ef8599042e 0x268c062898902d2 0x43c0028ad7044a)) (q (w 0x2c30f807b0056 0x27e428f803100aa 0x6441c80110002 0xc00e80150002) (w 0x1a41128a64800b 0x1edc0c78099075e 0x14007c9e7001b 0x7400a805513d6))) (q (q (w 0x3450a40058006 0x540008005140a 0x2792002c003003a 0x7f4021400d8002) (w 0x16644ef894b128a 0x14d40058047025a 0x184003805513d6 0x1a840cd892311c2)) (q (w 0x27d42b6801b0046 0x27ac018800d000e 0x2c02a85352122 0x102c30f80150002) (w 0xc00e800513e6 0x6a40398ba4800b 0x18042fb86310886 0x27e42a881f101a6)))))) (q (q (q (w 0x14007800113fe 0x5402a89eb0062 0x27c2003c003003a 0x1dfc0138023017a) (w 0x2c4f681510726 0x27ac291840b2122 0xc00a800100aa 0x1c00689f50022)) (q (w 0x1544f580311aa6 0x44002801d002a 0x27ca000c9f30006 0x426880038162) (w 0xc8c000c009002a 0xe648148a82800b 0x1e00a896b0002 0x9c003831d0001))) (q (w 0x35464a89f28003 0x600a8001000a 0x2400080030029 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h27 h28 h91 h116 h120 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2755836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z814,Z4071,Z814,Z814⟩,(R Z1812 u97 97),Z2416⟩,⟨⟨Z190,Z3615,Z190,Z190⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z2615⟩,⟨⟨Z492,Z3810,Z492,Z492⟩,Z1331,Z2195,(R u57 Z2919 57)⟩,⟨⟨Z657,Z3940,Z657,Z657⟩,(R Z1574 u27 27),Z2329,(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,Z4117,Z921,Z921⟩,Z1844,Z2437⟩,⟨⟨Z331,Z3663,Z331,Z331⟩,(R u21 Z1133 21),(R u120 Z2045 120),Z2661⟩,⟨⟨Z516,Z3861,Z516,Z516⟩,(R u28 Z1413 28),Z2230,(R u121 Z2935 121)⟩,⟨⟨Z713,(R (R Z3965 u27 27) u91 91),Z713,Z713⟩,(R u28 Z1619 28),Z2349,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z962 u17 17) u27 27),Z4146,(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,(R u101 Z1895 101),(R Z2482 u128 128)⟩,⟨⟨Z405,Z3716,Z405,Z405⟩,Z1188,(R u57 Z2076 57),(R u120 Z2795 120)⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,Z1513,Z2252,(R u57 Z2951 57)⟩,⟨⟨Z753,Z4024,Z753,Z753⟩,Z1727,Z2373,(R Z3206 u128 128)⟩⟩,⟨⟨⟨Z173,Z3546,Z173,Z173⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1941 101),Z2562⟩,⟨⟨Z465,Z3762,Z465,Z465⟩,Z1225,Z2154,Z2850⟩,⟨⟨Z613,Z3917,Z613,Z613⟩,Z1539,Z2268,(R u57 Z3000 57)⟩,⟨⟨Z790,Z4048,Z790,Z790⟩,Z1765,Z2390,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z819,Z4078,Z819,Z819⟩,(R Z1817 u97 97),Z2421⟩,⟨⟨Z262,Z3632,Z262,Z262⟩,(R u85 Z1104 85),Z2009,(R Z2641 u116 116)⟩,⟨⟨Z498,Z3822,Z498,Z498⟩,(R Z1337 u92 92),Z2218,(R u57 Z2923 57)⟩,⟨⟨(R Z668 u69 69),Z3946,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1583,Z2335,(R (R (R Z3103 u92 92) u116 116) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3428,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z925,Z4124,Z925,Z925⟩,Z1853,Z2458⟩,⟨⟨Z336,Z3670,Z336,Z336⟩,Z1154,(R u120 Z2049 120),(R Z2669 u56 56)⟩,⟨⟨Z530,Z3868,Z530,Z530⟩,(R u85 Z1475 85),Z2234,(R u121 Z2939 121)⟩,⟨⟨Z720,Z3971,Z720,Z720⟩,Z1640,Z2358,Z3160⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z981,Z4153,Z981,Z981⟩,(R u37 Z1908 37),(R Z2486 u128 128)⟩,⟨⟨(R u1 Z414 1),Z3722,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1213,(R u121 Z2100 121),Z2823⟩,⟨⟨(R u28 Z577 28),Z3897,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1518,Z2256,(R u57 Z2956 57)⟩,⟨⟨Z773,Z4031,Z773,Z773⟩,(R Z1735 u33 33),Z2377,(R Z3210 u128 128)⟩⟩,⟨⟨⟨Z177,Z3564,Z177,Z177⟩,(R u21 Z1044 21),(R u37 Z1961 37),Z2586⟩,⟨⟨Z472,Z3773,Z472,Z472⟩,(R u57 Z1245 57),Z2164,(R u120 Z2889 120)⟩,⟨⟨(R Z617 u92 92),Z3923,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1543,Z2272,(R u57 Z3011 57)⟩,⟨⟨Z796,(R (R Z4054 u27 27) u91 91),Z796,Z796⟩,Z1782,Z2395,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3333,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z823,Z4106,Z823,Z823⟩,Z1822,Z2427⟩,⟨⟨Z288,Z3649,Z288,Z288⟩,(R u85 Z1108 85),Z2022,(R Z2645 u116 116)⟩,⟨⟨Z502,Z3830,Z502,Z502⟩,(R u28 Z1405 28),Z2222,(R u57 Z2927 57)⟩,⟨⟨Z683,Z3952,Z683,Z683⟩,Z1595,Z2341,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3439,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z930 u81 81),Z4132,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1866,Z2465⟩,⟨⟨Z363,Z3694,Z363,Z363⟩,(R u85 Z1166 85),(R u120 Z2054 120),Z2771⟩,⟨⟨Z542,Z3876,Z542,Z542⟩,(R u85 Z1487 85),Z2238,(R u121 Z2943 121)⟩,⟨⟨Z730,Z3978,Z730,Z730⟩,(R (R Z1655 u92 92) u128 128),Z2365,Z3180⟩⟩,⟨⟨⟨Z146,Z3515,Z146,Z146⟩,Z989,(R u101 Z1932 101),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u65 Z437 65),Z3737,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1217 120),Z2117,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z596,Z3903,Z596,Z596⟩,Z1527,Z2260,(R u121 Z2976 121)⟩,⟨⟨Z779,Z4035,Z779,Z779⟩,Z1753,Z2381,Z3233⟩⟩,⟨⟨⟨Z182,Z3598,Z182,Z182⟩,(R u85 Z1062 85),(R u37 Z1972 37),(R Z2591 u116 116)⟩,⟨⟨Z477,Z3780,Z477,Z477⟩,(R u121 Z1280 121),Z2168,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z622,Z3929,Z622,Z622⟩,Z1550,Z2276,(R u121 Z3028 121)⟩,⟨⟨Z805,(R (R Z4058 u27 27) u91 91),Z805,Z805⟩,Z1797,Z2406,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3385,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4113,Z883,Z883⟩,Z1839,Z2432⟩,⟨⟨(R Z297 u69 69),Z3654,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1112 85),(R Z2034 u56 56),Z2651⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,(R u28 Z1409 28),Z2226,(R u121 Z2931 121)⟩,⟨⟨Z698,Z3959,Z698,Z698⟩,Z1606,Z2345,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z942,Z4139,Z942,Z942⟩,(R Z1870 u116 116),Z2472⟩,⟨⟨Z401,Z3710,Z401,Z401⟩,(R u85 Z1170 85),Z2064,(R u120 Z2791 120)⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,Z1504,Z2242,(R u57 Z2947 57)⟩,⟨⟨Z748,(R (R Z4018 u27 27) u91 91),Z748,Z748⟩,Z1712,Z2369,Z3184⟩⟩,⟨⟨⟨Z159,Z3522,Z159,Z159⟩,Z1018,(R u101 Z1937 101),Z2547⟩,⟨⟨(R u65 Z449 65),Z3756,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1221 120),Z2140,(R u120 Z2840 120)⟩,⟨⟨Z604,Z3910,Z604,Z604⟩,Z1533,Z2264,(R u121 Z2980 121)⟩,⟨⟨Z784,Z4041,Z784,Z784⟩,Z1758,Z2386,Z3237⟩⟩,⟨⟨⟨Z186,Z3611,Z186,Z186⟩,(R u21 Z1078 21),(R u101 Z1987 101),Z2600⟩,⟨⟨Z486,Z3787,Z486,Z486⟩,(R u28 Z1300 28),Z2191,(R u57 Z2914 57)⟩,⟨⟨Z648,Z3933,Z648,Z648⟩,Z1562,(R u101 Z2304 101),(R Z3050 u91 91)⟩,⟨⟨Z809,Z4067,Z809,Z809⟩,Z1801,Z2412,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z815,Z4072,Z815,Z815⟩,(R Z1813 u97 97),Z2417⟩,⟨⟨Z247,Z3618,Z247,Z247⟩,(R u21 Z1084 21),(R u101 Z1998 101),Z2616⟩,⟨⟨Z495,Z3816,Z495,Z495⟩,Z1332,Z2201,(R u57 Z2920 57)⟩,⟨⟨Z660,Z3943,Z660,Z660⟩,(R Z1576 u27 27),Z2330,(R (R (R Z3100 u92 92) u116 116) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,Z4121,Z922,Z922⟩,Z1846,Z2444⟩,⟨⟨Z333,Z3665,Z333,Z333⟩,(R u21 Z1140 21),Z2046,Z2662⟩,⟨⟨Z519,Z3863,Z519,Z519⟩,(R u28 Z1414 28),Z2231,(R u121 Z2936 121)⟩,⟨⟨Z714,Z3966,Z714,Z714⟩,(R u28 Z1625 28),Z2353,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3471,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z4147,Z968,Z968⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2483⟩,⟨⟨Z406,Z3718,Z406,Z406⟩,Z1194,(R u57 Z2080 57),Z2797⟩,⟨⟨Z566,Z3886,Z566,Z566⟩,Z1514,Z2253,(R u57 Z2952 57)⟩,⟨⟨Z761,Z4025,Z761,Z761⟩,Z1728,Z2374,(R Z3207 u128 128)⟩⟩,⟨⟨⟨Z174,Z3557,Z174,Z174⟩,(R (R Z1039 u92 92) u116 116),Z1958,Z2563⟩,⟨⟨Z466,Z3763,Z466,Z466⟩,(R u120 Z1226 120),Z2156,Z2852⟩,⟨⟨(R Z614 u92 92),Z3918,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1540,Z2269,(R u57 Z3001 57)⟩,⟨⟨Z792,Z4049,Z792,Z792⟩,Z1770,Z2391,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z820,Z4103,Z820,Z820⟩,Z1818,Z2424⟩,⟨⟨Z284,Z3635,Z284,Z284⟩,(R u85 Z1105 85),Z2011,(R Z2642 u116 116)⟩,⟨⟨Z499,Z3823,Z499,Z499⟩,(R Z1338 u92 92),Z2219,(R u57 Z2924 57)⟩,⟨⟨Z671,Z3949,Z671,Z671⟩,Z1587,Z2336,(R (R (R Z3104 u92 92) u116 116) u128 128)⟩⟩,⟨⟨⟨Z87,Z3430,Z87,Z87⟩,⟨Z926,Z4126,Z926,Z926⟩,Z1855,Z2459⟩,⟨⟨(R Z347 u69 69),Z3672,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1156 85),Z2050,(R Z2673 u56 56)⟩,⟨⟨(R Z533 u27 27),Z3873,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u85 Z1481 85),Z2235,(R u121 Z2940 121)⟩,⟨⟨Z723,Z3972,Z723,Z723⟩,Z1646,Z2359,Z3166⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z983 u81 81) u91 91),Z4165,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,(R u37 Z1910 37),(R Z2487 u128 128)⟩,⟨⟨(R u1 Z417 1),Z3724,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1214,(R u121 Z2102 121),Z2824⟩,⟨⟨Z587,Z3900,Z587,Z587⟩,Z1519,Z2257,(R u121 Z2973 121)⟩,⟨⟨Z776,Z4032,Z776,Z776⟩,Z1749,Z2378,Z3211⟩⟩,⟨⟨⟨Z178,Z3566,Z178,Z178⟩,(R u21 Z1050 21),(R u37 Z1969 37),(R Z2588 u116 116)⟩,⟨⟨Z474,Z3774,Z474,Z474⟩,(R (R Z1256 u17 17) u27 27),Z2165,(R u120 Z2901 120)⟩,⟨⟨Z618,(R (R Z3924 u27 27) u91 91),Z618,Z618⟩,Z1544,Z2273,(R u57 Z3013 57)⟩,⟨⟨Z797,(R (R Z4055 u27 27) u91 91),Z797,Z797⟩,Z1785,Z2399,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3337,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z824,Z4107,Z824,Z824⟩,Z1824,Z2428⟩,⟨⟨Z290,Z3651,Z290,Z290⟩,(R u85 Z1109 85),Z2024,Z2646⟩,⟨⟨Z503,Z3833,Z503,Z503⟩,(R u28 Z1406 28),Z2223,(R u57 Z2928 57)⟩,⟨⟨Z688,Z3953,Z688,Z688⟩,Z1599,Z2342,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3445,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z932 u81 81),Z4133,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1867 u116 116),Z2466⟩,⟨⟨Z374,Z3696,Z374,Z374⟩,(R u85 Z1167 85),(R u120 Z2056 120),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z543,Z3878,Z543,Z543⟩,(R u85 Z1488 85),Z2239,(R u121 Z2944 121)⟩,⟨⟨Z736,Z3979,Z736,Z736⟩,(R Z1656 u128 128),Z2366,Z3181⟩⟩,⟨⟨⟨Z150,Z3517,Z150,Z150⟩,Z992,(R u101 Z1933 101),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z440 65),Z3742,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1218 120),Z2135,(R u120 Z2837 120)⟩,⟨⟨Z598,Z3906,Z598,Z598⟩,Z1529,Z2261,(R u121 Z2977 121)⟩,⟨⟨Z780,Z4038,Z780,Z780⟩,Z1754,Z2382,Z3234⟩⟩,⟨⟨⟨Z183,Z3604,Z183,Z183⟩,(R u85 Z1066 85),(R u37 Z1974 37),Z2592⟩,⟨⟨Z478,Z3782,Z478,Z478⟩,Z1288,Z2169,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z643 u5 5),Z3930,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1551,(R u37 Z2278 37),(R u121 Z3036 121)⟩,⟨⟨Z806,(R (R Z4062 u27 27) u91 91),Z806,Z806⟩,Z1798,Z2408,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3390,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z902,Z4114,Z902,Z902⟩,Z1840,Z2433⟩,⟨⟨(R Z298 u69 69),Z3656,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R Z2035 u56 56),Z2655⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,(R u28 Z1410 28),Z2227,(R u121 Z2932 121)⟩,⟨⟨Z700,Z3960,Z700,Z700⟩,Z1609,Z2346,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z943,Z4140,Z943,Z943⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2474⟩,⟨⟨Z402,Z3712,Z402,Z402⟩,(R u85 Z1171 85),(R u57 Z2067 57),(R u120 Z2792 120)⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,Z1507,Z2243,(R u57 Z2948 57)⟩,⟨⟨Z749,Z4019,Z749,Z749⟩,Z1723,Z2370,Z3192⟩⟩,⟨⟨⟨Z160,Z3524,Z160,Z160⟩,Z1021,(R u101 Z1938 101),Z2548⟩,⟨⟨Z455,Z3758,Z455,Z455⟩,Z1222,Z2141,(R u120 Z2841 120)⟩,⟨⟨Z606,Z3911,Z606,Z606⟩,Z1536,Z2265,(R u121 Z2981 121)⟩,⟨⟨Z786,Z4042,Z786,Z786⟩,(R Z1760 u97 97),Z2387,Z3257⟩⟩,⟨⟨⟨Z187,Z3612,Z187,Z187⟩,(R u21 Z1079 21),(R u101 Z1988 101),Z2601⟩,⟨⟨Z488,Z3789,Z488,Z488⟩,Z1305,Z2192,(R u57 Z2915 57)⟩,⟨⟨Z650,Z3937,Z650,Z650⟩,Z1563,(R u101 Z2310 101),Z3052⟩,⟨⟨Z810,Z4068,Z810,Z810⟩,Z1808,Z2413,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3322,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z816,Z4076,Z816,Z816⟩,(R Z1814 u97 97),Z2418⟩,⟨⟨Z258,Z3619,Z258,Z258⟩,(R u21 Z1085 21),(R u101 Z1999 101),Z2618⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,(R Z1335 u92 92),Z2215,(R u57 Z2921 57)⟩,⟨⟨(R Z665 u69 69),Z3944,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1578 u27 27),Z2332,(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3424,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,Z4122,Z923,Z923⟩,Z1849,Z2456⟩,⟨⟨Z334,Z3666,Z334,Z334⟩,(R u21 Z1142 21),(R u120 Z2047 120),Z2663⟩,⟨⟨Z521,Z3864,Z521,Z521⟩,(R u21 Z1449 21),Z2232,(R u121 Z2937 121)⟩,⟨⟨Z718,Z3969,Z718,Z718⟩,Z1630,Z2354,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3475,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z4151,Z969,Z969⟩,(R u37 Z1906 37),(R Z2484 u128 128)⟩,⟨⟨(R u1 Z408 1),Z3719,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1196,(R u121 Z2093 121),(R Z2804 u117 117)⟩,⟨⟨(R u28 Z568 28),Z3895,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1515,Z2254,(R u57 Z2953 57)⟩,⟨⟨Z769,Z4026,Z769,Z769⟩,Z1729,Z2375,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z175,Z3560,Z175,Z175⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1959 37),Z2565⟩,⟨⟨Z469,Z3764,Z469,Z469⟩,(R u120 Z1227 120),Z2158,(R Z2858 u117 117)⟩,⟨⟨(R Z615 u92 92),Z3919,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1541,Z2270,(R u57 Z3002 57)⟩,⟨⟨Z793,(R (R Z4050 u27 27) u91 91),Z793,Z793⟩,Z1773,Z2392,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z821,Z4104,Z821,Z821⟩,Z1819,Z2425⟩,⟨⟨Z285,Z3644,Z285,Z285⟩,(R u85 Z1106 85),Z2016,(R Z2643 u116 116)⟩,⟨⟨Z500,Z3824,Z500,Z500⟩,Z1339,Z2220,(R u57 Z2925 57)⟩,⟨⟨Z674,Z3950,Z674,Z674⟩,Z1588,Z2339,Z3105⟩⟩,⟨⟨⟨Z88,Z3432,Z88,Z88⟩,⟨Z927,Z4130,Z927,Z927⟩,Z1862,Z2460⟩,⟨⟨(R Z349 u69 69),Z3689,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),(R u120 Z2051 120),Z2753⟩,⟨⟨(R Z536 u27 27),Z3874,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u85 Z1482 85),Z2236,(R u121 Z2941 121)⟩,⟨⟨Z724,Z3973,Z724,Z724⟩,(R Z1653 u92 92),Z2361,Z3174⟩⟩,⟨⟨⟨Z139,Z3505,Z139,Z139⟩,⟨(R (R Z984 u81 81) u91 91),Z4166,(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,(R u37 Z1911 37),Z2488⟩,⟨⟨(R u1 Z420 1),Z3733,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1215 120),(R u121 Z2106 121),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨Z592,Z3901,Z592,Z592⟩,Z1520,Z2258,(R u121 Z2974 121)⟩,⟨⟨Z777,Z4033,Z777,Z777⟩,Z1750,Z2379,Z3226⟩⟩,⟨⟨⟨Z179,Z3569,Z179,Z179⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),(R Z2589 u116 116)⟩,⟨⟨Z475,Z3775,Z475,Z475⟩,(R u121 Z1268 121),Z2166,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z619,Z3925,Z619,Z619⟩,Z1545,Z2274,(R u121 Z3026 121)⟩,⟨⟨Z798,(R (R Z4056 u27 27) u91 91),Z798,Z798⟩,(R Z1788 u33 33),Z2400,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3339,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z825,Z4111,Z825,Z825⟩,Z1830,Z2430⟩,⟨⟨(R Z295 u69 69),Z3652,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1110 85),Z2026,Z2649⟩,⟨⟨Z504,Z3835,Z504,Z504⟩,(R u28 Z1407 28),Z2224,(R u57 Z2929 57)⟩,⟨⟨Z694,Z3954,Z694,Z694⟩,(R Z1600 u91 91),Z2343,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3446,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z934 u81 81),Z4134,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1868 u116 116),Z2468⟩,⟨⟨Z376,Z3707,Z376,Z376⟩,(R u85 Z1168 85),(R u120 Z2057 120),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z545,Z3879,Z545,Z545⟩,Z1496,Z2240,(R u121 Z2945 121)⟩,⟨⟨Z741,Z3980,Z741,Z741⟩,(R (R Z1657 u92 92) u128 128),Z2367,Z3182⟩⟩,⟨⟨⟨Z151,Z3519,Z151,Z151⟩,Z1012,(R u101 Z1934 101),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R u65 Z443 65),Z3746,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,Z2138,(R u120 Z2838 120)⟩,⟨⟨Z600,Z3907,Z600,Z600⟩,Z1530,Z2262,(R u121 Z2978 121)⟩,⟨⟨Z781,Z4039,Z781,Z781⟩,Z1755,Z2383,Z3235⟩⟩,⟨⟨⟨Z184,Z3608,Z184,Z184⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1985 101),(R Z2593 u116 116)⟩,⟨⟨Z479,Z3784,Z479,Z479⟩,(R u28 Z1290 28),Z2170,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z645,Z3931,Z645,Z645⟩,Z1553,(R u37 Z2291 37),(R u121 Z3037 121)⟩,⟨⟨Z807,(R (R Z4063 u27 27) u91 91),Z807,Z807⟩,Z1799,Z2409,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3399,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z908 u17 17),Z4115,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1842,Z2434⟩,⟨⟨(R Z323 u5 5),Z3658,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1129,Z2042,Z2656⟩,⟨⟨Z510,Z3859,Z510,Z510⟩,(R u28 Z1411 28),Z2228,(R u121 Z2933 121)⟩,⟨⟨Z707,Z3963,Z707,Z707⟩,(R u28 Z1613 28),Z2347,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z946,Z4141,Z946,Z946⟩,(R u101 Z1889 101),Z2476⟩,⟨⟨Z403,Z3713,Z403,Z403⟩,Z1180,(R u57 Z2070 57),(R u120 Z2793 120)⟩,⟨⟨(R Z559 u91 91),Z3883,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1510,Z2250,(R u57 Z2949 57)⟩,⟨⟨Z751,Z4022,Z751,Z751⟩,Z1724,Z2371,Z3204⟩⟩,⟨⟨⟨Z161,Z3525,Z161,Z161⟩,Z1027,(R u101 Z1939 101),Z2553⟩,⟨⟨Z459,Z3759,Z459,Z459⟩,(R u120 Z1223 120),Z2142,(R u120 Z2842 120)⟩,⟨⟨Z609,Z3915,Z609,Z609⟩,Z1537,Z2266,(R u121 Z2982 121)⟩,⟨⟨Z787,Z4043,Z787,Z787⟩,(R Z1761 u97 97),Z2388,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z188,Z3613,Z188,Z188⟩,(R u21 Z1080 21),(R u101 Z1995 101),Z2606⟩,⟨⟨Z489,Z3791,Z489,Z489⟩,Z1313,Z2193,(R u57 Z2916 57)⟩,⟨⟨Z651,Z3938,Z651,Z651⟩,Z1569,(R u101 Z2311 101),(R u28 Z3070 28)⟩,⟨⟨Z811,Z4069,Z811,Z811⟩,Z1809,Z2414,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3325,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z817,Z4077,Z817,Z817⟩,(R Z1815 u97 97),Z2420⟩,⟨⟨Z261,Z3620,Z261,Z261⟩,(R u85 Z1103 85),(R u101 Z2000 101),Z2639⟩,⟨⟨Z497,Z3821,Z497,Z497⟩,(R Z1336 u92 92),Z2217,(R u57 Z2922 57)⟩,⟨⟨(R Z666 u69 69),(R (R Z3945 u27 27) u91 91),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1582,Z2333,(R (R Z3102 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3425,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,Z4123,Z924,Z924⟩,Z1851,Z2457⟩,⟨⟨Z335,Z3668,Z335,Z335⟩,(R u21 Z1144 21),Z2048,Z2667⟩,⟨⟨Z525,Z3866,Z525,Z525⟩,(R u21 Z1458 21),Z2233,(R u121 Z2938 121)⟩,⟨⟨Z719,Z3970,Z719,Z719⟩,Z1635,Z2356,Z3158⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,Z4152,Z972,Z972⟩,(R u37 Z1907 37),(R Z2485 u128 128)⟩,⟨⟨(R u1 Z411 1),Z3721,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1205 u56 56),(R u121 Z2096 121),Z2806⟩,⟨⟨(R u28 Z573 28),Z3896,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1516,Z2255,(R u57 Z2954 57)⟩,⟨⟨Z772,Z4027,Z772,Z772⟩,Z1732,Z2376,Z3209⟩⟩,⟨⟨⟨Z176,Z3561,Z176,Z176⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1960 37),Z2567⟩,⟨⟨Z471,Z3769,Z471,Z471⟩,(R u120 Z1228 120),Z2161,(R u120 Z2888 120)⟩,⟨⟨(R Z616 u92 92),Z3922,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1542,Z2271,(R u57 Z3010 57)⟩,⟨⟨Z795,(R (R Z4053 u27 27) u91 91),Z795,Z795⟩,Z1774,Z2394,Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3331,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z822,Z4105,Z822,Z822⟩,Z1820,Z2426⟩,⟨⟨Z287,Z3645,Z287,Z287⟩,(R u85 Z1107 85),Z2020,(R Z2644 u116 116)⟩,⟨⟨Z501,Z3825,Z501,Z501⟩,(R Z1340 u92 92),Z2221,(R u57 Z2926 57)⟩,⟨⟨Z678,Z3951,Z678,Z678⟩,Z1589,Z2340,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z929,Z4131,Z929,Z929⟩,(R Z1865 u116 116),Z2461⟩,⟨⟨(R Z352 u69 69),Z3690,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R u120 Z2053 120),Z2770⟩,⟨⟨Z539,Z3875,Z539,Z539⟩,(R u85 Z1484 85),Z2237,(R u121 Z2942 121)⟩,⟨⟨Z727,Z3974,Z727,Z727⟩,(R (R Z1654 u92 92) u128 128),Z2362,Z3179⟩⟩,⟨⟨⟨Z141,Z3506,Z141,Z141⟩,⟨(R (R Z988 u81 81) u91 91),Z4167,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,Z1931,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z434 65),Z3735,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,(R u121 Z2109 121),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z593,(R (R Z3902 u27 27) u91 91),Z593,Z593⟩,Z1521,Z2259,(R u121 Z2975 121)⟩,⟨⟨Z778,(R (R Z4034 u27 27) u91 91),Z778,Z778⟩,Z1752,Z2380,Z3232⟩⟩,⟨⟨⟨Z181,Z3570,Z181,Z181⟩,(R u85 Z1060 85),(R u37 Z1971 37),(R Z2590 u116 116)⟩,⟨⟨Z476,Z3776,Z476,Z476⟩,(R u121 Z1271 121),Z2167,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z621,Z3928,Z621,Z621⟩,Z1546,Z2275,(R u121 Z3027 121)⟩,⟨⟨Z804,(R (R Z4057 u27 27) u91 91),Z804,Z804⟩,Z1796,Z2401,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3341,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z827,Z4112,Z827,Z827⟩,Z1834,Z2431⟩,⟨⟨(R Z296 u69 69),Z3653,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),Z2029,Z2650⟩,⟨⟨Z505,Z3840,Z505,Z505⟩,(R u28 Z1408 28),Z2225,(R u121 Z2930 121)⟩,⟨⟨Z697,Z3958,Z697,Z697⟩,(R Z1605 u91 91),Z2344,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3449,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z4138,Z936,Z936⟩,(R Z1869 u116 116),Z2470⟩,⟨⟨Z400,Z3708,Z400,Z400⟩,(R u85 Z1169 85),Z2059,(R u120 Z2790 120)⟩,⟨⟨Z547,Z3880,Z547,Z547⟩,Z1500,Z2241,Z2946⟩,⟨⟨Z747,Z4017,Z747,Z747⟩,(R (R Z1658 u92 92) u128 128),Z2368,Z3183⟩⟩,⟨⟨⟨Z156,Z3521,Z156,Z156⟩,Z1016,(R u101 Z1936 101),Z2541⟩,⟨⟨(R u65 Z447 65),Z3752,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,Z2139,(R u120 Z2839 120)⟩,⟨⟨Z602,Z3909,Z602,Z602⟩,Z1532,Z2263,(R u121 Z2979 121)⟩,⟨⟨Z782,Z4040,Z782,Z782⟩,Z1757,Z2385,Z3236⟩⟩,⟨⟨⟨Z185,Z3609,Z185,Z185⟩,(R u21 Z1077 21),(R u101 Z1986 101),Z2594⟩,⟨⟨Z480,Z3786,Z480,Z480⟩,Z1296,Z2188,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z647,Z3932,Z647,Z647⟩,Z1557,Z2299,(R u121 Z3039 121)⟩,⟨⟨Z808,(R (R Z4064 u27 27) u91 91),Z808,Z808⟩,Z1800,Z2411,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3412,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z920,Z4116,Z920,Z920⟩,Z1843,Z2435⟩,⟨⟨(R Z326 u5 5),Z3661,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1131 21),(R u120 Z2043 120),Z2657⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,(R u28 Z1412 28),Z2229,(R u121 Z2934 121)⟩,⟨⟨Z710,Z3964,Z710,Z710⟩,(R u28 Z1618 28),Z2348,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z957 u17 17) u27 27),Z4145,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,(R u101 Z1891 101),Z2479⟩,⟨⟨Z404,Z3715,Z404,Z404⟩,Z1182,(R u57 Z2074 57),(R u120 Z2794 120)⟩,⟨⟨(R Z564 u91 91),Z3884,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1511,Z2251,(R u57 Z2950 57)⟩,⟨⟨Z752,Z4023,Z752,Z752⟩,Z1726,Z2372,(R Z3205 u128 128)⟩⟩,⟨⟨⟨Z172,Z3543,Z172,Z172⟩,(R Z1036 u92 92),(R u101 Z1940 101),Z2560⟩,⟨⟨Z463,Z3760,Z463,Z463⟩,(R u120 Z1224 120),Z2143,Z2849⟩,⟨⟨(R Z612 u92 92),Z3916,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1538,Z2267,Z2999⟩,⟨⟨Z788,Z4047,Z788,Z788⟩,(R Z1763 u97 97),Z2389,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z189,Z3614,Z189,Z189⟩,(R u21 Z1081 21),(R u101 Z1996 101),Z2613⟩,⟨⟨Z491,Z3797,Z491,Z491⟩,Z1319,Z2194,(R u57 Z2917 57)⟩,⟨⟨Z656,Z3939,Z656,Z656⟩,Z1573,Z2325,Z3073⟩,⟨⟨Z813,Z4070,Z813,Z813⟩,Z1811,Z2415,Z3318⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
