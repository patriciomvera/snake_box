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
private def s2756097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (lf 125906229469349) (lf 8707854109071898083468) (lf 15369576617)) (node (node (lf 918828891648401540) (lf 98966247473176) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 1761367) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 2031736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723839311931) (lf 1810525) (lf 139104127525053)) (node (lf 8117288054694580748428) (lf 55531042086981) (lf 123710025097375) (lf 3326241))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (lf 126455515504774) (lf 14966972559) (lf 139104127590573)) (node (node (lf 82209907429028706310520840) (lf 105563585773596) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 106114751766673) (lf 48934106603545) (lf 16980582645)) (node (node (lf 963857191877664914) (lf 138551887888456) (lf 963857191877664914) (lf 963857191877664914)) (lf 139101174472885) (lf 68725718491165) (lf 1148555360443678942)) (node (lf 105014031999119) (lf 47833655336967) (lf 53332689952801) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (lf 12483674284) (lf 15101206729) (lf 1958125)) (node (node (lf 12013756563) (lf 117658348077086) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 66526426767385) (lf 17114800375)) (node (node (lf 972865490711134356) (lf 138553498501216) (lf 972865490711134356) (lf 972865490711134356)) (lf 11732696719620923932702) (lf 121510330736797) (lf 3187075)) (node (lf 53330676293661) (lf 48933166964805) (lf 6913040483) (lf 3424585))) (node (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 51132995510293) (lf 1007715)) (node (node (lf 117108257235091) (lf 109963242962996) (lf 117108257235091) (lf 117108257235091)) (lf 8120606745) (lf 136904298930329) (lf 8523833403)) (node (lf 981871590655615122) (lf 106115691421873) (lf 69825498701903) (lf 3227925)) (node (lf 123705863938201) (lf 1794255) (lf 61029808365639) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (lf 1026915284316102788) (lf 7449747535) (lf 16711753897)) (node (node (lf 9961593105864873598982) (lf 116558433779736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 26941189333009) (lf 103367511405016791359471638) (lf 9224480056518695862450)) (node (node (lf 47830433718279) (lf 116561118134336) (lf 47830433718279) (lf 47830433718279)) (lf 68723839311901) (lf 68725718605909) (lf 1139548160517701820)) (node (lf 34636831121435) (lf 125908377215173) (lf 140202699612319) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920688686960707141640) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 7674638256168252850316) (lf 123155772080156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460905) (lf 66526426882121) (lf 16980549861)) (node (node (lf 1677910037) (lf 125358553464916) (lf 1677910037) (lf 1677910037)) (lf 139100905971885) (lf 139103322218715) (lf 1148553160883421374)) (node (lf 8191210140627843104918) (lf 12027736546106405347334) (lf 106390194929471083827036192) (lf 3244351))) (node (node (node (lf 40133852209159) (lf 3187075) (lf 40133852209159) (lf 40133852209159)) (lf 7315234853) (lf 5839167571) (lf 1958065)) (node (node (lf 46730922074131) (lf 136350046027806) (lf 46730922074131) (lf 46730922074131)) (lf 134702859460773) (lf 119311441764505) (lf 17114783959)) (node (node (lf 17044376608787) (lf 138553766936676) (lf 17044376608787) (lf 17044376608787)) (lf 106115691307167) (lf 8265136760400524181660) (lf 3293443)) (node (lf 87045020344130017658339344) (lf 12101460473106039095304) (lf 59930162520133) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 98965710602256) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 102762974708232082422267924) (lf 811059)) (node (node (lf 86321931657349) (lf 125356405981236) (lf 86321931657349) (lf 86321931657349)) (lf 8120508441) (lf 9150562459341049888920) (lf 17114816731)) (node (lf 33537319477275) (lf 869299194305052832) (lf 52232909938719) (lf 3293463)) (node (lf 123705863905425) (lf 7315529805) (lf 13208400238163494748198) (lf 3539285)))) (node (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (lf 25841275035655) (lf 14027448519) (lf 68726792429613)) (node (node (lf 113810124972175) (lf 126454038577176) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 9076798002144061571222) (lf 8121131093)) (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 95507501207548606221221916) (lf 68725987057749) (lf 69827243663423)) (node (lf 86441664369572614550798358) (lf 125908377182341) (lf 140202699514015) (lf 3244331))) (node (node (node (lf 1543626759) (lf 3309935) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 12396644407632502292496) (lf 17114718439)) (node (node (lf 1543675923) (lf 138548935098396) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 66526963769429) (lf 16443416757)) (node (node (lf 119307280507029) (lf 139652204838996) (lf 119307280507029) (lf 119307280507029)) (lf 9298010295745849426076) (lf 139103053766813) (lf 70927023808609)) (node (lf 18144022470673) (lf 127008023109831) (lf 123710025113761) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 5839151123) (lf 130857723101360)) (node (node (lf 46730922074117) (lf 1376296) (lf 46730922074117) (lf 46730922074117)) (lf 1098977826827436180) (lf 136903762043033) (lf 13872528070710259515480)) (node (node (lf 87421711769747) (lf 139653412798566) (lf 87421711769747) (lf 87421711769747)) (lf 140200551768223) (lf 9298167940976408625308) (lf 3416479)) (node (lf 123705863954589) (lf 13490512009) (lf 13134604257418382426148) (lf 3342667))) (node (node (node (lf 15944059559941) (lf 116557896908816) (lf 15944059559941) (lf 15944059559941)) (lf 91277957943850287122137102) (lf 121510599237781) (lf 2056437)) (node (node (lf 117108257235077) (lf 139650057355316) (lf 117108257235077) (lf 117108257235077)) (lf 12819341499) (lf 6376104027) (lf 70926889607277)) (node (lf 85837127663781805736280084) (lf 106115624206496) (lf 105785658228184424664121374) (lf 3522841)) (node (lf 8264866511433774596240) (lf 14027432133) (lf 15504023721) (lf 3473751)))) (node (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (lf 1324114368627269638) (lf 14966972615) (lf 15906676941)) (node (node (lf 927837190414786694) (lf 86871887822876) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702673) (lf 1777753) (lf 8389566517)) (node (node (lf 118207768879239) (lf 123158724870216) (lf 118207768879239) (lf 118207768879239)) (lf 139100906021045) (lf 68725987057693) (lf 115457138711704186097745982)) (node (lf 105014166282395) (lf 1630279) (lf 9371954918370892693662) (lf 3309875))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (lf 163831125229612) (lf 14027448465) (lf 16040714415)) (node (node (lf 10134659219) (lf 1294366) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 66526426865689) (lf 8121147479)) (node (node (lf 119307817394325) (lf 138552827412566) (lf 119307817394325) (lf 119307817394325)) (lf 69823350956063) (lf 139103322218701) (lf 70926889590849)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 1013431976714764448) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 3359103) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 14698602707) (lf 1007735)) (node (node (lf 46732801122309) (lf 138549740404776) (lf 46732801122309) (lf 46732801122309)) (lf 4362510361) (lf 136903762026697) (lf 8523849851)) (node (lf 102815008776339) (lf 8657575999) (lf 53332690034719) (lf 3383707)) (node (lf 106113677910161) (lf 7969930299079227113608) (lf 15906676901) (lf 3211601))) (node (node (node (lf 95117487743109) (lf 139647641436176) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 9003002018649834406036) (lf 2056439)) (node (node (lf 117110136348821) (lf 1753174) (lf 117110136348821) (lf 117110136348821)) (lf 12819325083) (lf 16846135515) (lf 114852675792889672658288700)) (node (lf 121508719763613) (lf 55530505183301) (lf 123710025195679) (lf 3522845)) (node (lf 55528894308389) (lf 15906480325) (lf 15503794345) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 1695823) (lf 2040009)) (node (node (lf 918828892453732493) (lf 1245208) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040452239) (lf 103367511432038939215151174) (lf 1859795)) (node (node (lf 1237015) (lf 2064508) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 53332555817045) (lf 1139548161054703836)) (node (lf 8117414157133615939732) (lf 55531042021381) (lf 140202833862815) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 8781650092566125265038) (lf 1135037413527748780)) (node (node (lf 6493974569610265067656) (lf 109961632350236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460909) (lf 53332287348809) (lf 16712114405)) (node (node (lf 963857191810515078) (lf 139651399532616) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115557073053) (lf 105181121531399715726917660) (lf 1148555360443678910)) (node (lf 122608365592727) (lf 56629748359175) (lf 106390194929471084095537232) (lf 3178813))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 15101206673) (lf 16040960209)) (node (node (lf 7748434236364146507923) (lf 123155906297886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93091568025196665124454420) (lf 123709622509781) (lf 16712130791)) (node (node (lf 972861642219094152) (lf 139653010145376) (lf 972861642219094152) (lf 972861642219094152)) (lf 11732696719620923834398) (lf 139103053717661) (lf 3195139)) (node (lf 53328528744465) (lf 40136939708425) (lf 194620404039779) (lf 3457353))) (node (node (node (lf 110511187370117) (lf 83572547584016) (lf 110511187370117) (lf 110511187370117)) (lf 8707709976289488437388) (lf 102762974726248130400632900) (lf 1007699)) (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (lf 4362412057) (lf 136903761928345) (lf 17114833147)) (node (lf 981886983952629915) (lf 106115691421857) (lf 53332689936415) (lf 3326229)) (node (lf 106113677893777) (lf 14631420108) (lf 61029808136231) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 1026919682362613892) (lf 6375989319) (lf 1117019166727536808)) (node (node (lf 87420906365063) (lf 117657945423896) (lf 87420906365063) (lf 87420906365063)) (lf 26941055115281) (lf 103367511432038939215052822) (lf 2007157)) (node (node (lf 47830836371475) (lf 117660629778496) (lf 47830836371475) (lf 47830836371475)) (lf 68723570810925) (lf 51133398294557) (lf 9335178535360133824700)) (node (lf 34636831121431) (lf 117111478853765) (lf 140202699579599) (lf 3326247))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (lf 11342766245) (lf 44535388905489) (lf 1648386740300070990)) (node (node (lf 7674638256168252850312) (lf 125354795368476) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 48934106505241) (lf 16980549845)) (node (node (lf 84628054144109948558278664) (lf 126458065109076) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100905971869) (lf 123709890977949) (lf 70927023841401)) (node (lf 8191210140627843072142) (lf 118211393167559) (lf 106390194929469984315408416) (lf 3309887))) (node (node (node (lf 40134925950983) (lf 3219847) (lf 40134925950983) (lf 40134925950983)) (lf 4094009357) (lf 6107603027) (lf 1941713)) (node (node (lf 46731190509587) (lf 138549069316126) (lf 46731190509587) (lf 46731190509587)) (lf 846776247694688404) (lf 136904298930391) (lf 16577781975)) (node (node (lf 32437673631771) (lf 139653278580836) (lf 32437673631771) (lf 32437673631771)) (lf 140200686117039) (lf 9298167940976811344028) (lf 3318163)) (node (lf 88521357631641) (lf 12101460473106039078920) (lf 59930162520101) (lf 3244363))) (node (node (node (lf 7379382255801213173892) (lf 1179664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 102762974726246480931749908) (lf 679987)) (node (node (lf 99516339658901) (lf 126455917625396) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 9150593986187843141784) (lf 17114816699)) (node (lf 51129237069845) (lf 106115624304816) (lf 69825364418639) (lf 3326231)) (node (lf 123708011454617) (lf 6241755205) (lf 13208400242012120989734) (lf 3359063)))) (node (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (lf 56628003282983) (lf 14966989007) (lf 1639370194458083372)) (node (node (lf 113811198713999) (lf 136349643374616) (lf 113811198713999) (lf 113811198713999)) (lf 11879702697) (lf 9076770979996205891734) (lf 8121131061)) (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187765) (lf 53332555767837) (lf 115457138711704186634747998)) (node (lf 86441664369572614550798350) (lf 1026932878649892996) (lf 8265145767599913156766) (lf 3309867))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 14027448521) (lf 16040911055)) (node (node (lf 3422724115) (lf 139648446742556) (lf 3422724115) (lf 3422724115)) (lf 1378133375302656018) (lf 53332287332377) (lf 2023543)) (node (node (lf 119307817394327) (lf 123159664394326) (lf 119307817394327) (lf 119307817394327)) (lf 1564735) (lf 123709890928845) (lf 70927023808577)) (node (lf 35736342749213) (lf 118211393151111) (lf 123709890961569) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (lf 11879686285) (lf 14430150867) (lf 1007733)) (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 9002857884217955877012) (lf 123709622493385) (lf 16712130777)) (node (node (lf 102815008792731) (lf 138555109113976) (lf 102815008792731) (lf 102815008792731)) (lf 864796144299262110) (lf 1826911) (lf 3449251)) (node (lf 88521357598865) (lf 14027399365) (lf 13134604253569890156580) (lf 3391821))) (node (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 121510330671253) (lf 2007267)) (node (node (lf 117110136316053) (lf 1572928) (lf 117110136316053) (lf 117110136316053)) (lf 12685107355) (lf 6376087579) (lf 68727732019293)) (node (lf 85837127663781805736230924) (lf 106115489988768) (lf 105785658223678075989245982) (lf 3326235)) (node (lf 8265006124671624773776) (lf 14832771277) (lf 2040039) (lf 3490135)))) (node (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 16040714439) (lf 15906676909)) (node (node (lf 927837191354310790) (lf 92369446043676) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766697) (lf 53332287348821) (lf 7852564565)) (node (node (lf 118208171532435) (lf 125357748158536) (lf 118208171532435) (lf 118208171532435)) (lf 139100906021021) (lf 68725718556749) (lf 115457138711701987074490430)) (node (lf 105014166282391) (lf 47834058006599) (lf 9371950412022486253726) (lf 3326259))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (lf 1433773) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 10403094675) (lf 105563719991326) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 66526963769417) (lf 8523800679)) (node (node (lf 119307817394313) (lf 139652339056726) (lf 119307817394313) (lf 119307817394313)) (lf 69823216705567) (lf 123709890863261) (lf 70926889394241)) (node (lf 53330676293663) (lf 1035945575462789254) (lf 1013431976714698912) (lf 3227975))) (node (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (lf 15906218149) (lf 14430134419) (lf 974947)) (node (node (lf 83417800140907063963435012) (lf 139649252048936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120705077) (lf 119311307448473) (lf 8389615707)) (node (lf 120407194820755) (lf 8657575997) (lf 53332690001999) (lf 3326223)) (node (lf 123708011454623) (lf 181425459019852) (lf 15369543845) (lf 3293521))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 9002984002601856041108) (lf 2023635)) (node (node (lf 117110136283269) (lf 1835104) (lf 117110136283269) (lf 117110136283269)) (lf 16845889723) (lf 14832853147) (lf 114852565098911132447113276)) (node (lf 103914386137229) (lf 55531042054213) (lf 123710025162959) (lf 3440927)) (node (lf 10773348927599370608644) (lf 15906611405) (lf 2040037) (lf 3440987))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (lf 125906229502117) (lf 5436465223) (lf 2039977)) (node (node (lf 918828892453707908) (lf 105563317338136) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715618958) (lf 103366625961301253300994070) (lf 1859763)) (node (node (lf 47830433718291) (lf 2080894) (lf 47830433718291) (lf 47830433718291)) (lf 35738221912093) (lf 68725987057755) (lf 1139548161054703804)) (node (lf 8117414157133615890572) (lf 11953940561512800755716) (lf 140202699612375) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 1712209) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 116558702215196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686289) (lf 66526963769431) (lf 16712114389)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 139101174472877) (lf 105181121517887267174711324) (lf 1148555360443547838)) (node (lf 7010483411371519295630) (lf 56630687948871) (lf 106389051217826615441096736) (lf 3326269))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 8265082710607389065360) (lf 16040960177)) (node (node (lf 1220629) (lf 125354929586206) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 119311441764553) (lf 16712130775)) (node (node (lf 972865490711134344) (lf 126459138850916) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691405471) (lf 139103053652125) (lf 3227907)) (node (lf 53330676293657) (lf 12101460473106039095364) (lf 15436906723) (lf 3490121))) (node (node (node (lf 92919001391241) (lf 85771570872336) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 102762089264516544363790356) (lf 1007667)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (lf 8120705065) (lf 9150593986187843240136) (lf 16980599003)) (node (lf 981886983818403986) (lf 106115691323553) (lf 69825498701855) (lf 3211543)) (node (lf 123708011454621) (lf 5436448837) (lf 13208400242012121219142) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 1026919682631049348) (lf 7449731143) (lf 1941613)) (node (node (lf 113809185431687) (lf 123155503644696) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 9076798002144061571270) (lf 8389599349)) (node (node (lf 47830836371463) (lf 123158187999296) (lf 47830836371463) (lf 47830836371463)) (lf 68723570810909) (lf 68725718605853) (lf 1139544861982818492)) (node (lf 34636696870935) (lf 125908377247941) (lf 122609976598687) (lf 3522857))) (node (node (node (lf 1543577607) (lf 3211631) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 53331750363153) (lf 1648378493358686254)) (node (node (lf 7674638256168252833928) (lf 126454307012636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 66526426882073) (lf 16980549813)) (node (node (lf 88520954929301) (lf 136353669906516) (lf 88520954929301) (lf 88520954929301)) (lf 139100905906333) (lf 139103053766869) (lf 70927023841377)) (node (lf 1318945) (lf 127008023060679) (lf 123710025212065) (lf 3326271))) (node (node (node (lf 40133852209157) (lf 3375485) (lf 40133852209157) (lf 40133852209157)) (lf 7315365933) (lf 5704933395) (lf 1941681)) (node (node (lf 46732801122323) (lf 139648580960286) (lf 46732801122323) (lf 46732801122323)) (lf 1098981675319574692) (lf 123709622509721) (lf 1144050661371723990)) (node (node (lf 50029859676187) (lf 136354877866086) (lf 50029859676187) (lf 50029859676187)) (lf 140200686117023) (lf 9298167940976811278492) (lf 3326211)) (node (lf 88521357631633) (lf 119310502125765) (lf 59930162274341) (lf 3260747))) (node (node (node (lf 7379454313395251101828) (lf 105562780467216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 102762974726248130400518164) (lf 111830139851395718072385586)) (node (node (lf 117108525703317) (lf 136351522422836) (lf 117108525703317) (lf 117108525703317)) (lf 4228358203) (lf 9150593986187708924056) (lf 1144052860663316666)) (node (lf 33537319477269) (lf 106115624304800) (lf 52232641437727) (lf 3375385)) (node (lf 123708011454609) (lf 7315497029) (lf 16040911047) (lf 3408215)))) (node (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 16040730831) (lf 1639378441399271468)) (node (node (lf 96217938911367) (lf 138548666662936) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783057) (lf 9076798002144061472918) (lf 8389566565)) (node (node (lf 87421443301511) (lf 116561655005256) (lf 87421443301511) (lf 87421443301511)) (lf 106115557187741) (lf 68725987057741) (lf 115457138711704186634747966)) (node (lf 88521357615255) (lf 1026937276696404100) (lf 9371954918371161194654) (lf 3326251))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 15101206735) (lf 17114718415)) (node (node (lf 1812127763) (lf 92369580261406) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 66526426865737) (lf 8523817079)) (node (node (lf 119307280507017) (lf 126458199326806) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956091) (lf 139103322218709) (lf 70927023611969)) (node (lf 53328528793629) (lf 127008023044231) (lf 123709890896033) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 14698586323) (lf 958563)) (node (node (lf 46731190509573) (lf 126455112319016) (lf 46731190509573) (lf 46731190509573)) (lf 1098981675319459988) (lf 136904298930389) (lf 136905708437720)) (node (node (lf 120407194837147) (lf 139654620758136) (lf 120407194837147) (lf 120407194837147)) (lf 1144019321196232862) (lf 53332690034775) (lf 3514795)) (node (lf 106113677910169) (lf 14564335817) (lf 13134604257418382180388) (lf 3490125))) (node (node (node (lf 42333143965709) (lf 125353990062096) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 9003002018649834406084) (lf 2007251)) (node (node (lf 99516339626117) (lf 1638472) (lf 99516339626117) (lf 99516339626117)) (lf 16845873339) (lf 104576584825608357357961242) (lf 114852675792889672658419804)) (node (lf 88521223397525) (lf 1613893) (lf 123710025195735) (lf 3375389)) (node (lf 1351717) (lf 15906513101) (lf 1892553) (lf 3539287)))) (node (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 13893165199) (lf 16980484301)) (node (node (lf 44533509398543) (lf 98966515908636) (lf 44533509398543) (lf 44533509398543)) (lf 97318390276241) (lf 48934106603593) (lf 7852564533)) (node (node (lf 118208171532423) (lf 126457259802696) (lf 118208171532423) (lf 118208171532423)) (lf 106115557138605) (lf 51132995575837) (lf 115457101795695841518534718)) (node (lf 122606352326799) (lf 56630151028807) (lf 1843297) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 15101206733) (lf 140203773255855)) (node (node (lf 10403111059) (lf 109961766567966) (lf 10403111059) (lf 10403111059)) (lf 3557187621) (lf 53332287234073) (lf 8523800663)) (node (node (lf 720660063086346376) (lf 125359358771296) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216607263) (lf 139103322218653) (lf 70926620958785)) (node (lf 53328528777241) (lf 1646665) (lf 1013431976446263456) (lf 3375433))) (node (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (lf 12684992653) (lf 14698569875) (lf 974931)) (node (node (lf 86321931657363) (lf 1474612) (lf 86321931657363) (lf 86321931657363)) (lf 3557105689) (lf 136903762026649) (lf 8389615675)) (node (lf 120409073901723) (lf 8657575969) (lf 69825498701911) (lf 3522833)) (node (lf 88521223381137) (lf 1695949) (lf 9003074083391570215076) (lf 3342673))) (node (node (node (lf 112710479126669) (lf 86871619387416) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 9003002017000365523092) (lf 2023603)) (node (node (lf 6641530511650192507012) (lf 1867876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9224227824150620029082) (lf 14967070931) (lf 114852675792886373586534460)) (node (lf 121508719730837) (lf 46734143692805) (lf 140202833862871) (lf 3522847)) (node (lf 99517413531813) (lf 14832738445) (lf 1876169) (lf 3277149))))) (node (node (node (node (node (lf 141838207991812) (lf 3440993) (lf 141838207991812) (lf 141838207991812)) (lf 125906229436549) (lf 6376005711) (lf 1646761)) (node (node (lf 9961593105863934074886) (lf 109961363914776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 103367511432038939215151126) (lf 1728691)) (node (node (lf 47830836387863) (lf 109964048269376) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311917) (lf 53332555816989) (lf 1139548161054572732)) (node (lf 1302559) (lf 117111747322053) (lf 122610245099679) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3506535) (lf 13221798021) (lf 13221798021)) (lf 2751782921) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 53332287348761) (lf 16712114357)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 139101174472861) (lf 123709890978005) (lf 1148555359906676926)) (node (lf 8191075032088930599054) (lf 56630687883271) (lf 106390194929471084095537184) (lf 3211583))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 1728595) (lf 1958097)) (node (node (lf 15944596496403) (lf 126454441230366) (lf 15944596496403) (lf 15944596496403)) (lf 103915996881045) (lf 136903762043093) (lf 17114783975)) (node (node (lf 972865490711117960) (lf 136354743648356) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200686117051) (lf 9298167940976811344076) (lf 3252619)) (node (lf 53330676293649) (lf 12101460469257547055112) (lf 1876069) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 86871082516496) (lf 110511187435657) (lf 110511187435657)) (lf 4228259887) (lf 102762974726248130400632852) (lf 811091)) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 8120705049) (lf 8265118743802991411352) (lf 16980598971)) (node (lf 1286173) (lf 106115557105825) (lf 69825364451415) (lf 3227927)) (node (lf 106113677861009) (lf 6241787981) (lf 13208400242012121219110) (lf 3490133)))) (node (node (node (node (lf 9798992004) (lf 3228003) (lf 9798992004) (lf 9798992004)) (lf 1368103) (lf 5302181903) (lf 68726792429645)) (node (node (lf 96217938927759) (lf 125354526933016) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783081) (lf 8191327264458147414166) (lf 8121131109)) (node (node (lf 10256524826167014998022) (lf 125357211287616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 68723570745373) (lf 53332555767885) (lf 2089087)) (node (lf 34636696838159) (lf 117111747289221) (lf 140202699579551) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 11342749833) (lf 12396576851988690042896) (lf 1648386740299874350)) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 53332287332425) (lf 16443547829)) (node (node (lf 84122774184073) (lf 138552693194836) (lf 84122774184073) (lf 84122774184073)) (lf 9298023808194401632412) (lf 121510733455517) (lf 70927023841345)) (node (lf 18144022470681) (lf 118210990497927) (lf 123710025179297) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 6107619411) (lf 15906513073)) (node (node (lf 46731190542357) (lf 98967321215016) (lf 46731190542357) (lf 46731190542357)) (lf 1098981675319574676) (lf 119311441666201) (lf 2039929)) (node (node (lf 10404369013426366930962) (lf 138553901154406) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200551866527) (lf 9298154428528259072156) (lf 3350935)) (node (lf 106113677910173) (lf 14564270279) (lf 13134604257418382426180) (lf 3293515))) (node (node (node (lf 1155085) (lf 109960827043856) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 121510599237829) (lf 2023669)) (node (node (lf 99516071190661) (lf 138550545711156) (lf 99516071190661) (lf 99516071190661)) (lf 4228341811) (lf 1794139) (lf 2072701)) (node (lf 33537050976269) (lf 869299194305052832) (lf 69825364418591) (lf 3408153)) (node (lf 7084274890716363292816) (lf 100344827939109294114897932) (lf 1892581) (lf 3424599)))) (node (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (lf 1324083581899038726) (lf 14027448463) (lf 16980484325)) (node (node (lf 113811198697607) (lf 139648178307096) (lf 113811198697607) (lf 113811198697607)) (lf 12953460911) (lf 9076798001593970114710) (lf 8389566549)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472891) (lf 53332555702301) (lf 115457138711704186634616894)) (node (lf 88521357615247) (lf 1026937276964839556) (lf 9371954918371161129118) (lf 3522863))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (lf 483375) (lf 123709085573265) (lf 17114718383)) (node (node (lf 3422740499) (lf 98966650126366) (lf 3422740499) (lf 3422740499)) (lf 12148170899) (lf 48933972287513) (lf 8121147495)) (node (node (lf 88520954912905) (lf 136353804124246) (lf 88520954912905) (lf 88520954912905)) (lf 69823350956079) (lf 123709890928797) (lf 70926889590881)) (node (lf 53328528793625) (lf 1035945575865450695) (lf 1013431976714764496) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 3506557) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 14295916691) (lf 958547)) (node (node (lf 46732801187861) (lf 136350717116456) (lf 46732801187861) (lf 46732801187861)) (lf 4362510377) (lf 123709622493337) (lf 2056315)) (node (node (lf 120407060603027) (lf 139654889193596) (lf 120407060603027) (lf 120407060603027)) (lf 1581121) (lf 69825498701915) (lf 3547567)) (node (lf 123705863954585) (lf 14564270217) (lf 15906676933) (lf 3178833))) (node (node (node (lf 86321394720901) (lf 138548129792016) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 8117540287063797563540) (lf 2007219)) (node (node (lf 117108525670533) (lf 1736788) (lf 117108525670533) (lf 117108525670533)) (lf 12819325107) (lf 14967087323) (lf 114852675792889672658419772)) (node (lf 103914654638235) (lf 46734412161093) (lf 140202833862875) (lf 3440925)) (node (lf 55528357437477) (lf 14832738501) (lf 1892521) (lf 3359067)))) (node (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (lf 126455515512999) (lf 16040845519) (lf 16980484269)) (node (node (lf 82208726765350394861289480) (lf 1277980) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879686313) (lf 66526426882133) (lf 7852433461)) (node (node (lf 711652314142883974) (lf 136352864600136) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115557138589) (lf 68725718556701) (lf 140203773386943)) (node (lf 87421577519247) (lf 56630687899719) (lf 53332690051153) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 14027432081) (lf 1144045712428351662)) (node (node (lf 14161207443) (lf 116558836432926) (lf 14161207443) (lf 14161207443)) (lf 29140480991253) (lf 66526963769369) (lf 7986798679)) (node (node (lf 7969714099905612644488) (lf 136354475212896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11732417495893935505438) (lf 139103053717709) (lf 3162371)) (node (lf 53328528777233) (lf 44535120453701) (lf 1013430876934635680) (lf 3408201))) (node (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (lf 15906349229) (lf 1744981) (lf 974899)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (lf 8120606761) (lf 123709622395033) (lf 8523833435)) (node (lf 837756402579759250) (lf 96718788228421268288176160) (lf 53332690001951) (lf 3178773)) (node (lf 106113677893785) (lf 1794253) (lf 1892455) (lf 3375445))) (node (node (node (lf 112711552868493) (lf 92369177608216) (lf 112711552868493) (lf 112711552868493)) (lf 12819226767) (lf 9003002018649834291348) (lf 2056403)) (node (node (lf 7822122132367603810436) (lf 1884262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1548349) (lf 9224371956933029675162) (lf 139105067180253)) (node (lf 6936696433977169445004) (lf 55530236715013) (lf 140202833862863) (lf 3244321)) (node (lf 99517145063557) (lf 15906480269) (lf 1876137) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24524acc2e511a1 0x120a4adc4bb0962 0x23ea4aec39f0946 0x249a4afc8f9094a) (w 0x24ca492c925094a 0x249649284b1093e 0x258602a805d001d 0xb2e165867705a9)) (q (w 0x1c5a4b1c0f503fe 0x112424349658db2 0xd1c1a5824092cf 0x1974331871692d3) (w 0x16c031800e92d7 0x25be428881692db 0x1216245865d0909 0x122e38686710e11))) (q (q (w 0x1c262af84a70909 0x1232386c31f059d 0x1faa4b8c6c90b16 0x12143de897390b6) (w 0x25de1cf83c712eb 0x20144bcc851109d 0x25f62d386f512f7 0x29a4bfc60f0a2a)) (q (w 0x2361f18085011a 0x260633d867f0e41 0x185c4c1c0250725 0x1b94381847508f2) (w 0x57a4c2c4550d56 0x1db205dc1750176 0x15e41f1417592e6 0x19d423b49878b02)))) (q (q (q (w 0x19fc23c447788fe 0x1c0a23fc6ab0e06 0x119a4c4c6ab0dc6 0x12424c5c449093a) (w 0x263e08b898d8d92 0x264606f80ef001d 0x21344c9c85b10b1 0x1af42b786f90e2e)) (q (w 0x45400749958db2 0x19ec24a49978222 0x19bc167448f891e 0x3ec1c5847a892b) (w 0x1c2608387089333 0x266e477861711d1 0xd161a283490481 0x17924cec1d50289))) (q (q (w 0x138c48a499f8b82 0x136c49649a189ba 0x22224d0c9a1123e 0x2684449888709b2) (w 0x216442d883c89b3 0x268e37187069343 0x1f7a4d2c0f308f1 0x11944d3c7eb10b6)) (q (w 0x1c144ab49a98906 0x26ae36a86790d82 0x1f224d4c4491351 0x75446149ad9096) (w 0x26c60a289af83d6 0x268a4d9c4410b6d 0x26de19089b58d5a 0x21644dcc85b1005))))) (q (q (q (q (w 0x11a24dec5a91377 0x1a4424f8483134e 0x20dc33649bf8892 0x12942d448378eb2) (w 0x1ccc38b49c18e7a 0x26c64d8890c9387 0x26c40f581d71175 0xebc02249b1828a)) (q (w 0x209441a87f0938b 0x272633385d2938f 0x20144e5c8510fc1 0x26e64dc87ea939b) (w 0x202c40449cf8906 0xeb61d684929013 0x1f8a4e8c6a10da9 0x11ac3bb87e39086))) (q (q (w 0x1d54430477782e6 0x274e1c384748eab 0x26924eac6e30e09 0x7f412049a58d62) (w 0x27661d7848e93af 0x276e47a84db11ed 0x22624dfc6b9137d 0x1d9408749dd83be)) (q (w 0x227407988a48ecb 0x278614d824093bf 0x69a4f1c2a906e5 0x11042df49e58396) (w 0x228c26f88a893cf 0x1b04362893a93d3 0x245407988e093d7 0x237407988f693db)))) (q (q (q (w 0x23b4079892c93df 0x27ce33085d293e3 0x1da24fac6170915 0x1a04382474b8e96) (w 0x1f3a4fbc6770ed3 0x8e41ed87931002 0xc9431b824093f3 0x1b1436a49fb862e)) (q (w 0x39c15b82ce93fb 0x2806073800e93ff 0x3a501c2a906d5 0x7f41654a05875e) (w 0x1ab41908706940f 0x119432b846c9413 0x7541a6837088cb 0x8e43a787949417))) (q (q (w 0x283622984788f2b 0x283e19586ad0e0d 0x902508c6bd12a9 0x163c4c74a138dce) (w 0x1d9e41d8766931f 0x277c07580ed11c5 0x1dae3a7876a91c7 0x122a4efc24f0481)) (q (w 0x15162a28a158c3a 0x285e40d88350fc9 0x11da50cc5d308d2 0x286e1c3854101ca) (w 0x2876161866b08d5 0x225250fc80b0fcd 0x7ac46f4a218a22 0x77c4864a2391ce)))))) (q (q (q (q (q (w 0x72c4614a2583c2 0x18342454a2783c2 0x28ae42188409453 0x207a516c9cb107d) (w 0x1b9427f481f90b6 0x28c629c85b6945f 0x1b52519c7930471 0x14f45074a358d82)) (q (w 0x28e61fb83e2946f 0x55c27f4a3b89ee 0x28b4368415788ba 0x28fe1548370947b) (w 0x1fac42c896b090d 0x12942d488030eb2 0x2166089800e8eb3 0x3ac0a34a418232))) (q (q (w 0x15743ac4a4383be 0x77c19383728eb3 0x291e4218852948b 0x1be2500c0fb1401) (w 0x13e43444a498a32 0x11ec51d84789497 0x293632c86f89477 0x293e44384af1111)) (q (w 0x20b2528c0e9028d 0x294e31683db135a 0x201c52ac8430f81 0x16a452cc3c914af) (w 0x2976371872094b7 0x1443a987c10791 0xcf411c4753900e 0x20ec3a247c18676)))) (q (q (q (w 0x2986003879114bf 0x298e18c83290481 0xf6c0038a5f0f95 0x1d4442786f894bf) (w 0x25ee4bd86f894cb 0x20ec3e54a678b56 0x29ae2ae848294d3 0x21443df4a6d8d7a)) (q (w 0xcb41204a6f8fc2 0x26ec38b431b8636 0x1d363a7874c865b 0x173a3a7c2b70185) (w 0x1f8440b84630cce 0x202c3f94a718ea2 0xccc36b871694e7 0x29de372868894eb))) (q (q (w 0x1a7c28980d708cd 0x29ee0fc85d294f3 0x23724e7c9cf0b4d 0xdec4834a7d8d4e) (w 0x112447c4a7f921e 0x25ee4bd85a69503 0x902541c9b90b4d 0x202c3e24a858dd6)) (q (w 0x2a1e3ab87708f8b 0xdcc1b883230689 0xdec2314a89839e 0x1f8e3f188529517) (w 0x1d163a38745000d 0x1af423389a714d5 0x9cc1b547478892 0xb744414a6b84f6))))) (q (q (q (q (w 0x2a3e02983c6951b 0x2a46470837b11d1 0x23d23cac7951065 0x1bd2549c8fd06f6) (w 0x34c46e4a9587da 0xe560138394952f 0x23723c6c7570f19 0xadc00742d985b2)) (q (w 0x1e863ab87a09533 0x2a6e1c1837d1235 0x1bd2530ca610471 0x295c2d54a9d8c1a) (w 0x1e463c88238953f 0xf6a550c6610b9d 0xc4c12047cb8f96 0x174c0fa82ca9547))) (q (q (w 0x118c33186f8954b 0x1d463a887e1109e 0x13fa427c6671549 0x556374858902aa) (w 0xb3a552c96f0f7d 0xb644794aa784ae 0x2aa641a87c285b3 0x11a203fc07f04c5)) (q (w 0x199438b4aab94de 0x1dbe4e5876e955b 0x1cfe3a0873f000d 0x169a3a0c5130b4d) (w 0x1dbc2334aaf837a 0x2ac617188d08edf 0x2a0c5364ab391e6 0x1d5c3f44ab58aba)))) (q (q (q (w 0x2ade37187228eaf 0x22e255cc513113d 0x7c0074abb820e 0x2afe0a88182957b) (w 0x11e24c6c5531319 0x1a844814ac18a86 0x2b1602383c89587 0x1a6418681b512f5)) (q (w 0x9bc3ca862c958f 0x114c248462d8812 0x40c023813c8f2b 0xf6c4d687fe9593) (w 0x1a40a345738ae6 0x2a8e18e8aa2935b 0x11ea565c257065d 0x216c40a4acd88a6))) (q (q (w 0x15bc19c8716902b 0x2b461278208959f 0xb3c166837301ea 0xd5207ac1e5063e) (w 0x8f41b9836b03b6 0x8c104824f0476 0x15bc2424ad3859e 0x179256ac4ab073e)) (q (w 0xf8a56bc4890cce 0x16e42998527086a 0x23dc0ed84d50b7a 0x121422488b90aa6) (w 0x12ac35f848915aa 0xa545514ad9873e 0x227a56dc37106da 0x7940958add819e))))))) (q (q (q (q (q (q (w 0x147c4c54adf835a 0x23f2571c0cf15c3 0x2b9e2e08ae58bf6 0x108a574c5fb1525) (w 0x48401d83e3130e 0x2e450085330a4e 0x1b5433d847b08ea 0x189457488f709aa)) (q (w 0x1a9c0928ae70bca 0x23d41cf86bf0902 0xb3201dc42506ea 0x19e433e87050bb2) (w 0x23da090c6a70daa 0xec1e44ae795d2 0x202c3de8827078e 0x2b643f587f310b6))) (q (q (w 0x23d41cf84ab0206 0x1ef457483c68077 0x12243f9c7eb10b6 0x135447b844915b3) (w 0xec48286c10daa 0x23d435f84ab073e 0x27f201dc1030d4e 0x2aec56f44cb8996)) (q (w 0x1d5c57149fd83b6 0x7944fe889f0ee2 0x2b9a3abc6970956 0x1dc635386d509aa) (w 0x1fc423481290911 0xf1c3e188350fca 0x12ac35f86970ee2 0x23dc22488f5073e)))) (q (q (q (w 0x132c47c86d509aa 0x12ac3f941298d4e 0x1a9c26588f9073e 0x93c166477191ea) (w 0x1f0e12a87050d02 0x76c1b68373068a 0x1dc424481071172 0x112409489030642)) (q (w 0x1afc36a84d511ee 0x132c47c839f0956 0x4aa094c8f50d4e 0x41c0d78ad502ea) (w 0x16cc1b683451172 0x2b4c12d889f0242 0xb3c166853d018a 0x12ac19087050e0e))) (q (q (w 0x241435384cb11f2 0x12ac35f8ad882eb 0x132c47c8449073e 0xd123b8c8f50d4e) (w 0xb341b68ad3040a 0x27f614b83708fe7 0x1fcc5518ad98692 0x1dc408388b915bf)) (q (w 0x1a9c26588f90eae 0x39c51d477191ea 0x6942c0857902ca 0xd241b882770356) (w 0x9de062812a8357 0xdd442d847b0eda 0x15bc56a89770fd6 0x12ac0298107035e))))) (q (q (q (q (w 0x22e40ed81aa8693 0x2a8c189889f0692 0x76c3f941ab863e 0x3e444f83491172) (w 0x23dc26a81ab059e 0x24140ba89030ee2 0x19e433d867d0d82 0x132c47c803b0252)) (q (w 0x23fc47a86a700a6 0x88c30188dd1566 0xab41b8403b85ba 0x160604780aa8357) (w 0x27e23f9c51f08cd 0x24020a5c14b029a 0x217a01dc2e90076 0x135436a4a3b9086))) (q (q (w 0x1d544b24ae38d4a 0x29be53783ca8eab 0x1d5c2d989a31205 0x23e435384ca95cf) (w 0x291c40c4ae991ba 0x2bb62bd848c95d7 0xec577c5f31201 0x2724234403b85d2)) (q (w 0xb2a578c69b06f6 0x124a579c373049e 0x119a57ac4970b5e 0x90257bc967134e) (w 0xdca18ac3150646 0x1dbc0954af98546 0x2bee34d84688edf 0x8f415a82090599)))) (q (q (q (w 0x2bfe0f2837295fb 0x23dc029875713f9 0x1b541e784d511ea 0x2a8c36089030696) (w 0x2ba448286a70642 0xba416e890111ba 0xa8c4b447578076 0xdb4581c3731603)) (q (w 0x23d447b805315ce 0x1b0436a83cf09aa 0x237457489050d4e 0xba416e87571202) (w 0x4a447f47578076 0x4a635386d5079e 0x4a2569cad30599 0xf3c47a80530be6))) (q (q (w 0xd2445c41298daa 0x7940ed88f7113e 0x104448185bd0ee2 0x14c1db81750832) (w 0x12043538223077a 0x1b4c33e867b0cf2 0x5d636188ff0e1e 0x5d41a4c60311e9)) (q (w 0x237457486a70252 0x4a617482dd1202 0x5d6313862913f1 0x1d5a1e7c6670bd1) (w 0x88c559803b0252 0x262c4d384888077 0x112435f839f093a 0x1b4e2fd82088253)))))) (q (q (q (q (q (w 0xb44167801d04ae 0x51c00e82d084af 0x75c4cb875781de 0x2b7e0ed8ade8ee3) (w 0x20841e382270bd1 0x29ec40b88510f7e 0x1afc2e0837b093a 0xc3428f8a1c844f)) (q (w 0xa5c5514a1d81ae 0x2ba61b8836d15cf 0x16fa57cc31d15f1 0x53427a443b8876) (w 0x11ac3f186fa960b 0x1bec57585d08fc7 0x7de34a861103ee 0x2b4a575ca170b9d))) (q (q (w 0x18343824b078642 0x23e41cf83489613 0x2c1c46e4b0b8d8a 0x171c34a869d1206) (w 0x12742b789a8961b 0x147c54988f51172 0x3144f7860315be 0x227c481820905a2)) (q (w 0x2b4c07a8b07063a 0x138411188dd0eae 0x3d62e3890503d6 0x19ac1578b0502e9) (w 0x179437d82c30c1e 0x208442987fb0f3a 0x206c4288843106a 0x1b642e088171032)))) (q (q (q (w 0x1fdc42d8774855f 0x113c0a68b0502e2 0x217c3e0871c8cd7 0x208c40088430f26) (w 0x5d41ed85e50f9e 0x21ac17581b10cd6 0x194415182ad0662 0x100c21a85bd083e)) (q (w 0x11d4299852707c6 0x174c306860f06ea 0x17040fb82af0ba2 0x1b6437781f90576) (w 0x1dd62b7816705fe 0x11d423c843d1305 0x1e4e33d866f0b7e 0x51c23d801f0725))) (q (q (w 0x227a3e0c67b0cde 0x22e4280817d0eea 0xf8c21a85bd130e 0x5f606285330a4e) (w 0x179438e8a3b1045 0x19ac2e8860f02ea 0x7dc17581b1055e 0xab4186835510d6)) (q (w 0xdcc44f833304ea 0x3140be853706da 0x154c4c388b90f82 0x149c1f184350b7a) (w 0x23dc3c985010a66 0x1b6430188f5044e 0x241433d81eb09c2 0x88c58685c10b8e))))) (q (q (q (q (w 0x1b1447c80f503f2 0x19bc33e86b30d82 0x23dc29a879282fb 0x23e430188f5044e) (w 0x5f448185c70d8a 0x13841118b0d01ea 0x19bc01d888303d6 0x23cc58586b30cfa)) (q (w 0x2b9436288f90d82 0xdcc151834481eb 0x20d4412417d86da 0xabe21a85bc83ef) (w 0x1384175ca7d0da9 0x89e1cf82268cd7 0x1c7621a857b0b79 0x14ec2df477587c6))) (q (q (w 0x14ac2dc453b887a 0x23e429d87750aea 0x1e7450e8227113e 0x29ec40d88350fca) (w 0x23f40f5837b03f2 0x89c2e088fc844f 0x1a84345866b1206 0x23dc27086d50d46)) (q (w 0x138407a86d50d4a 0xd2401d88f31106 0x15bc46540f591fe 0x2872113c93912ae) (w 0x206a295c7e50f3a 0x6c0a0453b906a 0xbc4565466b828a 0xb2a345c2d1059e)))) (q (q (q (w 0x37c4b0477581d6 0x1e4e0f481450282 0xdc207ac5f301e9 0x2a8c1a2879d84e6) (w 0xa841a247c1863a 0xa1240bc36d06e6 0x1f041a28295011e 0x23e40b831d1546)) (q (w 0x25a455182a106e5 0x7b43e0cadb0696 0x208634082ce9033 0x140406288258e0e) (w 0x17524b0c46308d2 0xb3c0fa86811612 0x1e7c161498385aa 0x1f9c53d880b0cd2))) (q (q (w 0x35c41a84631036 0x7e41bd852b0a3e 0x1e7e14b83148a57 0x1b4437c8a471081) (w 0x1a3436c872b1037 0x21064b9883c906b 0x12a41cf86d1090a 0x127c28f8834930f)) (q (w 0x268436849a98d6a 0x1b4442084869343 0x287624f84491083 0x1ad439589a112c9) (w 0x1e5626187949477 0x291e00d801d0595 0x220a53dc1530305 0x28b4233403b8076)))))))) (q (q (q (q (q (q (q (w 0x23da565c6d1145b 0x126426b88350a3e 0x18c47a4adf8d6a 0x23e441a8a41096a) (w 0x2c1635a89a90a3e 0x1a1c15b8abd08f5 0x1cac5808904957b 0x1f84428883f0da2)) (q (w 0x1ae4348851f1316 0x2c1e30b87049603 0x28ea584c2fb15fa 0x2a0447b4b0b8ade) (w 0x1faa540c4d7099a 0x12242e98815902a 0x2c362e0839f06f6 0x2c0412780c50595))) (q (q (w 0x2c064b4831d06e6 0x314549820505a9 0xd143f087f308c6 0x15bc41f88b910a2) (w 0x1cac51d82ff0da2 0x147c580890515be 0x1ae4199849903d6 0x23dc34884df11ea)) (q (w 0x2c1c5694b0f89ae 0x1f0c12082b505f6 0xc841b98b0304ea 0x7ac44f8b0f1206) (w 0x277e13a89de85f7 0xb5415a8ad386e6 0xc7c0758b03859e 0xbee0f5822305f6)))) (q (q (q (w 0xc741b9824f05a9 0xbee17d890085ab 0x2a0417d81eb15d1 0x2a060f5837085f7) (w 0xbee26682fb11f1 0x11ea50ec6b91439 0x185c1044b0f81e6 0xdcc16682551623)) (q (w 0x2c4e0f583210e0a 0x1f9c2b7872b0ea9 0x227c4b487f3120a 0xdcc06280eb049e) (w 0x19f43488b03059a 0xccc24f84490d66 0x24143958994849f 0xc7444f89690a3e))) (q (q (w 0xccc34882ff063e 0x240c57481eb049e 0x290445c88f91626 0x1d5c33c8223132e) (w 0x902127c1eb0cfa 0x3bc13a87c31612 0xc841b68b0306e6 0x1d5611181eb1206)) (q (w 0x1f9e1678a471531 0xc7c0758a43006e 0xb443ab8208932b 0x23dc3588a99957a) (w 0xc7c18e889f160a 0x2c1601b812f05fe 0x153a4fec96913f9 0x16fc1ec84f707ee))))) (q (q (q (q (w 0xb2a584c4410b7a 0x18c43904ad195a2 0x19cc34282d09627 0x1ac42298b0e8ce7) (w 0x2c561fd86228d0b 0x2b4258bc2790e45 0x153a568c373148e 0x192c2de85bf09ee)) (q (w 0x19cc2ee8abd0c32 0x1abc00e801f0eae 0x19441ff80848eaf 0x17f403684430152) (w 0xa5c1b8827f0502 0x1d363a68006957b 0x5c40b980730295 0x15d424740738362))) (q (q (w 0xdc414086508297 0x15f42474b19852e 0xd5c07a89009637 0x2c7e02883ca963b) (w 0x1bbc58488f51526 0x23d458087249643 0x2c843578b09049e 0x153c40c86e910d6)) (q (w 0x16e4482842507e6 0x259c2a9856f0b7a 0x1f8442887bf0fda 0x1ae424f84490fe6) (w 0x265c02088f91172 0x3cc4f789911482 0x40c44f80c501de 0xaec0a28a43028e)))) (q (q (q (w 0x93e34686ef03d6 0x2a8c58289fd1209 0x7ac0a08ad1063a 0x28ec4b489049033) (w 0xdb41b983330546 0x153c1fd8b191546 0x16f42df855309ee 0x21443df83cb084a)) (q (w 0x2a4c25a846d0fc2 0x227c4b6851f11ea 0x206406280eb01be 0x1a3437781eb08be) (w 0xdc54c446d808e 0x27bc358814105aa 0xaec111846d11ee 0x2a8a236c24f03d6))) (q (q (w 0x26543ab87e7157a 0x88c0a082d5006e 0x1abc12786ef03d6 0xccc1b642d588da) (w 0x1ad441a8a3b05fe 0x123c58d8553120a 0x2c04574446d8d1a 0x20fc368872b120a)) (q (w 0x1ae44c587e110a2 0x23d425a846d11f2 0x227c4b6851f0072 0x37c4f78991025e) (w 0x93c16a80c501d6 0x93e34681eb0576 0x2c0439182791501 0x2a8c44f8adf120a)))))) (q (q (q (q (q (w 0x12640f582ff063e 0x133447c84d711ee 0x22e216ac4df11ea 0x25a41a289051616) (w 0xdcc15183330d1a 0x19bc33882d506da 0x126426682fb11f2 0x3d40f58b1d049e)) (q (w 0x1ab4481424f86ae 0x17aa127c24f0eaa 0x1af456742d5873e 0x11b628f86f885f7) (w 0x11a4231816b0321 0x216c42187df0ef6 0xdec24387eb0fde 0x17ae34d8449093a))) (q (q (w 0x1fca3aac5c10bcd 0x1a44224849f147a 0x1dee55382d08eaf 0x1f8648082e511e5) (w 0x2409147e7849e 0x1dec36947eb8016 0x23d23f7c6a705a2 0x17ec30188fd0bd6)) (q (w 0x3ac4f7889f0366 0x15bc19c87eb0fde 0x23e448287711172 0xaec111810301ea) (w 0x1b04359867d0996 0x1dc63f386a70daa 0x95e35382570285 0x12740288aab078d)))) (q (q (q (w 0x23d4549869b073e 0x11242fd860311fa 0x21ac12b80c513de 0x1dc447c88ff0f26) (w 0x132c36a867d0d86 0xaec11187e70d4e 0x1d5e35c875684af 0x17a23b8c7b30f61)) (q (w 0x1afc1cf87938b82 0x1b6439786f88f63 0x95c27087e08fcf 0x2a14391424f849e) (w 0x11ec1c4820884af 0xd141b8438985a2 0xea40cc1db0fdf 0x2407f403b849e))) (q (q (w 0x210c41140ff801a 0x127c22487f2849f 0x1a4450e48238d1a 0x25b613c8a849087) (w 0x262e19283170481 0x1fca4cac68d1475 0xcc250ec69f01ae 0x2bda51dc23b047e)) (q (w 0x7c23d4a998892 0x19bc0788147154f 0xe7c2414aab8cf6 0x1df63d9877c957b) (w 0x2b4646e82df1201 0x3d256fc03b11b9 0x2b7c01d8ad105ae 0x220417488ec8077))))) (q (q (q (q (w 0xb7c16e889281eb 0x1ae450840f581ea 0x284636c8ace91db 0x2b3e4818309113d) (w 0x1ca439286371509 0xf6c53487b695bf 0xd3c39247b7870a 0xdb2534ca850482)) (q (w 0x1ca257bc3211606 0x48a393c7270cf2 0x9641044729856e 0x132434240218042) (w 0x1c36075870c8d0b 0x2c3a24ac67d0929 0x1afc4ae4b018d62 0x270e35a89c292bb))) (q (q (w 0x1fca56ac10715a9 0x1af450847f38d2e 0x1f0e19487c29423 0x1d1a41ac6b51069) (w 0x76440b47478936 0x25fe34a897e902f 0x2b1a3acc6b90eb1 0x1afc4c34ac78a32)) (q (w 0x23e0ec808e930f 0x2582295c6990a55 0x1ab44c149618d5a 0x2c0e35f8b0c9307) (w 0x1a3a4c749000d 0x1e3c11c40078e86 0x9c63cb82708473 0xaca3a1c7990565)))) (q (q (q (w 0x1f1c1ed42b38f36 0x1e5e3e483da8f1f 0xf6a3ccc7cd07b5 0x1f441ed479b8f9e) (w 0x1f1e3e983ee87b7 0x13d21f7c7d507dd 0x1fe427a47c98fee 0x13d63fd84f48f9b)) (q (w 0x170a3e7c80f0b85 0x20442e147d19026 0x19b641c866c8b87 0x1f1a3e4c85b0f91) (w 0x21443e647c790a2 0x19b6428866c8f9b 0x1de21f7c80b07dd 0x1ecc3ae47798f66))) (q (q (w 0x9c63d982708ebb 0x1e3a11cc8490471 0x212c003478f9092 0x1e5e4258796800f) (w 0x1e1a3b0c83b0ec1 0x20ec3dd47879076 0x1eee41d87ce8f67 0x1f6a3ccc82f0f31)) (q (w 0x20043a447cf9002 0x1e6e400879a8e93 0x1d6a3d6c7af0f59 0x1ebc3c1475b8f5e) (w 0x1dce3d787728f07 0x1d8a3c5c7af0f15 0x1ebc3d247638f5e 0x1e063d787808f4b))))))) (q (q (q (q (q (q (w 0x2842159c7af0565 0x1ab43e147af8e5e 0x1f4e1ef89848f87 0x14aa3acc7310eb1) (w 0x24046452b861a 0x1bf430685dc811b 0x1f560fc85d48bbb 0x8223edc57f07c5)) (q (w 0x1fde168877b003a 0xb3a3fcc5770fb5 0x1a04375877b065e 0x80415b82d08ff7) (w 0x202e078800e9003 0x1a3c494480f81c2 0xb6c46e48118d22 0x1c9414083529027))) (q (q (w 0x1d12417c6e314ba 0x121c24284510742 0x1d421587c69073 0x10ae307852106f2) (w 0x14864a5837b1245 0xb423e3c3391209 0x19c43fd483b83fe 0x1a3434789488ff7)) (q (w 0x212e21a85b69093 0x115c00748518afe 0x1a3c34988e890b7 0xe0c03887769293) (w 0x9444b647778d36 0x25b61a5837084a3 0xb324c2c37508f9 0x2bf415a8a118046)))) (q (q (q (w 0x1f0c13a824115fb 0x1f0e57b837306da 0x2c1616580210309 0x2c26226844b14bd) (w 0xf2a585c0cf08c9 0x3144274a9f953e 0x25bc34d846508c6 0x154c24b484f9396)) (q (w 0x1c1c12a8a12961b 0x131c36a42558916 0x1c92263c6c50d4a 0x1ab43e14a138dc6) (w 0x96c10447c38642 0x1a0416682cf0046 0xb3a587c48b0e0e 0x90257ec2b515fa))) (q (q (w 0xda214ac2a1052a 0x19fc2494b1b8666 0x2c862ac85a6963b 0x2c8e31285530e41) (w 0x46e22d811b0185 0x38e0718151056e 0x2c9643581e3113d 0x169a593c50308c5)) (q (w 0x2cae2818b298aae 0xd0a596c6c91425 0x22e211bc341046e 0xf8a1a0c905069a) (w 0x172441b43438b0a 0x2cc63738706965f 0x2cce2c7834d1659 0x25c2594c5071651))))) (q (q (q (q (w 0x14b41f14b358756 0x274e29f89d2966f 0xdba59cc0fb08f1 0x1ec0514b3b869a) (w 0xcec38b4b3d8116 0x276608e89d8967f 0x123a3d1c7a30621 0x1b7437c458d8b1a)) (q (w 0x26625a1c3031683 0x9a438d49998d62 0x1894328426784ce 0x187c4b48b2c84d3) (w 0x187c4b44b4593aa 0x1e3c4148614968f 0x1f5e3c787d68c2b 0x2d144824b49885e))) (q (q (w 0x2d2e13e8a62968b 0x1bf25a6c31d15bd 0xe0453842438486 0xc045a04b4f8c1e) (w 0xf9455086f48603 0xd42f44aa18c1e 0xc8418f88b09683 0xce0198b4096a3)) (q (w 0xf8a5a0c5c10b9d 0x2d1427b83fb0b16 0x1ab419089a313aa 0x2d1648188f3120a) (w 0x1ff406480c70a49 0x31e3e587990e8a 0x1c1a292c61f0689 0x270a5a9c2d30d02)))) (q (q (q (w 0x2d4a5aac3350dc2 0x163c45c4b538d5a 0x1e4e35b879296af 0xf225acc60d0e05) (w 0x2d5c4824b5b80a6 0x2d7621383c896af 0x8225afc027001d 0x9141214b618c3e)) (q (w 0x91635b87548487 0x21aa2eac1f50ba9 0x1b8438a4b63855a 0x11ec1fb854c96cb) (w 0x2da631a8a5c96cf 0xca45b5c61f13a9 0x20ac3094b6d8d5a 0xc1c5304b6f8f36))) (q (q (w 0x2dce19589b496e3 0x295e2d48a570795 0xadc073877b0711 0x16aa1c4c9990d62) (w 0x196438c4a5994b2 0x25a456f47198e36 0xa5c4b482568e37 0xdfc1e342578546)) (q (w 0x2dd6306826886ff 0x11e423d83f70725 0x2de600580e716ef 0x29a25bdc6e70e09) (w 0x2db45968a5d0502 0x298c30f870496fb 0x10408f4b7f8482 0x2e0e2488b81891a)))))) (q (q (q (q (q (w 0x1cb45c2c6d912f5 0x28e423d4b878aca 0x155c3cd4a3988f2 0x155c3e54b898ac2) (w 0x112c5934b8b8ac2 0x2e361958544964f 0x23c56d82811545 0x902047c1d9102e)) (q (w 0x21c25c7c2a3052e 0x2db44b44b91885a 0x2e5634082d09727 0x124a5cbc5111205) (w 0xbfc3a84b99876a 0xab41b94b9b909e 0x2e7e1d583e2973b 0x11ea5d0c4531331))) (q (q (w 0x27342334ba381ce 0x284416749cd8b4e 0x2e9601b83d89423 0x1c4a5d3c45b001d) (w 0x1c4a4ddc5a71376 0x18dc3914ba98db2 0x187429f89889757 0x18dc1a88722975b)) (q (w 0x2ec630184e6975f 0x1c145088b610599 0x173a5b0c6790cfa 0x2ece34a83790c1e) (w 0x2ed614f82930481 0x17925dbc3f90725 0x3a5dcc409080a 0x2ac056808b00ee)))) (q (q (q (w 0x2eee416862e8117 0x16a25cdc6951735 0x161424645638ac6 0xe0c0688464977b) (w 0x2f063488a98977f 0x206e32e86631035 0x201c32c8a2b0da1 0xee25e1c5a712f6)) (q (w 0x2f1e2f68bc58836 0x2f2636284d10da9 0x152e2a883df0a95 0x169c2a8c8091089) (w 0x2f3607982ce9797 0x2a405580190109 0x1d0625887408033 0x6a40d3827f0131))) (q (q (w 0x69e352847a8133 0x2b2e24f84491595 0x51a5e7c05b001d 0x2bca5e8c06301de) (w 0x2bda579c969063a 0x185c3814af78d5a 0x1c1412d8b1097a7 0x2f5629a84769623)) (q (w 0x29325ebc6a917a5 0x20fc50f86d110ae 0x199c3f14a4d9396 0x287c23547e38cc2) (w 0x1bec2e78663103a 0x1b425ecc6950fc6 0x18c412b4bdb896a 0xdec1e34bdd8d8e))))) (q (q (q (q (w 0x2f8601c83b897bf 0x28d25f1c43d07c5 0x1c125f2c4e10d46 0x121a5f3c3730c9a) (w 0x173a243c5a71372 0xc345e149b98c1a 0x27525f4c6930a32 0x18dc4c5836b0c8a)) (q (w 0x1b645634645956e 0x299442e4ac78aca 0xc344b286d914cb 0x187c2454beb8a32) (w 0x2fbe2a886d097db 0x5125f8c05d028d 0x1a9c5e44bf3822a 0x2fde4b4836c97eb))) (q (q (w 0x2fbc3a04bf995f2 0x9c2ed820897f7 0x50401b814697fb 0x2096195882497ff) (w 0xe1639f87b50709 0x1ed6168877b0411 0x2572600c6b1059d 0xbfc41a43cf879e)) (q (w 0x190632087209807 0x269c545c69b1515 0x1af44b249a792ba 0x301e2298492980b) (w 0x1912604c6bf12cd 0x10943284c0b9726 0x2c2e1bd8b0a981b 0x1b52607c39f0909)))) (q (q (q (w 0x25a43224c118d4a 0x30563508c13864a 0x2d1c3224c178d82 0x1b043508c1713aa) (w 0x306619685a6982f 0x185260dc64d06d5 0x4243a646158492 0xf6c41c8109820a)) (q (w 0x291c05348398f96 0x2a62053c27f0412 0x9e418a4a998d7a 0x73c1a6836d0e4e) (w 0x1b0450942799512 0x2ff63bd8bfc983b 0x2b5a60fc37b1431 0x122a56bc973103e))) (q (q (w 0x12dc5854c218a6a 0x12bc1bd84649617 0x309622085bc9847 0xdcc1b682f913bd) (w 0x11d4012847885f3 0x16e2613c6a513bf 0xadc5af4c2983d6 0x16ea5afc2cb059e)) (q (w 0x7042d34c2b884a 0x126c2ae87350a26 0x30be31b8726985b 0x11da618c4d71349) (w 0xb2a619c0f70716 0x1b1c5894c358402 0x114c264898e9627 0x30de2bf8726931f))))))))) (q (q (q (q (q (q (q (q (w 0xc243f34c398c6a 0x2c1e3548b069877 0x200217cc2f90595 0x10b454f4c3d8d5e) (w 0x30fe3658492953f 0x2912620c3270915 0xaa45054c438552 0x311e0ea8140988b)) (q (w 0x1c1a1d6c6cb0759 0x312e3548c49864e 0x1c9a626c61713a9 0x1c12627c6350b22) (w 0x188435486e3064a 0x31463718bae8c43 0x314e24884190925 0x124424984190b2d))) (q (q (w 0x315626e89d08833 0x315e0e980650279 0x316623c83f708f5 0x30425b3cb6708f1) (w 0xaac0564c1189ba 0x317635382ce98b7 0x10624680410921 0x123a62fc1ad0325)) (q (w 0x47424b43b38766 0x318621e85be823b 0xe4a631c32b12c1 0x274a632c6170c3a) (w 0x274e22984c50d56 0x2b0635580ed1581 0xda2633c4530992 0x1ab46054c69868a)))) (q (q (q (w 0x14040d685a69817 0x31b60db85a698d7 0x31be33c867f0081 0x30a638c32113c5) (w 0x44c06f82b708b6 0x2dee30b8b7a98e7 0xeca63ac2750ca1 0x31de2bd83b38232)) (q (w 0xdca517c575145d 0x1ba427f4c79854e 0x10543934c7b8aee 0x11640204c7d8826) (w 0xeb622d83ac98ff 0x2c1a3fbc0690fed 0x1f40564c818dc6 0xcac583443f887e))) (q (q (w 0x88c3054c838dc6 0x321e2af85a6990b 0xee42464c89836a 0x15341f084f71917) (w 0x31f43284c8d98b2 0x77c0758182991f 0x28f651e84629923 0x283607984c91419)) (q (w 0x2002649c4590921 0x2f6a400c6af01be 0x1b8c5e94c958d22 0x9b43174c978d52) (w 0x173c2808b589933 0x326e15f866c96b3 0x327629a86ab08e9 0x327e07986b105a1))))) (q (q (q (q (w 0x328600f80250285 0x512651c3df0b2d 0x329e26f8ca580d2 0x2da23fbc7f70285) (w 0xed45d34b698afe 0x2e9e365848f0922 0x32a606e80e9001d 0xe5a4f0c28f13c1)) (q (w 0xf1a012c02508e6 0x8963d8839f044a 0x1cb428886d912f9 0x9b410b43978d2e) (w 0x26ea239c5e50bd2 0x1d322f4c5110db2 0x1d42655c0cd01b2 0x39c3a747518a22))) (q (q (w 0x1164517474f88ae 0xbc41204a2f8a52 0x1c1c381825f195b 0x1cf425285a6995f) (w 0x8c00d82329963 0x1b2422c8bbc9967 0x1374070847a977b 0x292265ac67b0cde)) (q (w 0x1be2524c6d9061a 0x6e42d44cb78616 0x19c2724cb9885a 0x2c0a65dc13d0282) (w 0x271c2424b038892 0x25ea4e3c39f0f62 0x169a65ec5190612 0x3ec41d4cbf8aca)))) (q (q (q (w 0x13145d0483b8d62 0x33061bd85d29743 0x27524ccc4db1331 0x14d45064cc38c3a) (w 0x1a1c1684cc58d5a 0xc840f589e2998f 0x332e1908a029993 0x2ada666c1d506d9)) (q (w 0xf12667c6310d8e 0x154c3934cd187da 0x1b046084cd38c4a 0x2e6c41f8c9499ab) (w 0x115c1c44b9b86f6 0x335e0ea8c688713 0x2fe457c89fd1545 0x2fe60db8c8693fb))) (q (q (w 0x26b24f3c4df13cd 0x1a427249ad89be 0x2a2a643c141027a 0x14f43834cd9942e) (w 0x3376034813e99b7 0x51a66fc4130b7d 0x44c1d64ce180c2 0x338e1938b06875b)) (q (w 0x7a4672c4430b79 0x1516193854499cf 0x2752012c3f70049 0x1b044e84ce98d42) (w 0x28363588a0c99d7 0x1c921d6c4cf0759 0x1aa45bd4ced8d82 0x2ce63588b3896f7)))))) (q (q (q (q (q (w 0x1f4a648c31f1921 0x1a743ea47d38a5a 0x1fee37187fa8fab 0x2b1a5bcc6b116f1) (w 0x1a645244ac78e5a 0x2c0e24e8b029493 0x2d3a538c69b14e1 0x1ae45654b4f8d2e)) (q (w 0x29363468a4c9597 0x2d8240dc6571035 0x19543f14b618cde 0x2f0635c8bc08fc7) (w 0x2b5a587c6ad161d 0x3543bb4ad78d7e 0x2dfe3568b7e8eef 0x2fa2550c6951541))) (q (q (w 0x1cb45f54be98e6e 0x22e0e6808a97d7 0x2e6a5e1c68d1785 0xf842cc4b9b896a) (w 0x115c5bc45958b2a 0x29263968a488b33 0x2d3a581c69b1605 0x1a445654b4f8a36)) (q (w 0x2de624f8bc09597 0x2faa550c3e71541 0x1b245be4bc18d32 0x2f0e39b8bc296fb) (w 0x2fae281850f07b5 0x17040fc869d0ba5 0x150c07c882499df 0x326c23448258d56)))) (q (q (q (w 0x33c653784629937 0x33ce3728531141d 0x174a67ac5c50d11 0x2aa429d8225844a) (w 0x2a2c3ef87e5103e 0x1a6c2e0849d0892 0x2c045fe8c9e99ef 0x3cc36a867b0cfa)) (q (w 0x4142444bfd89ba 0x1afc1cf84ab08a2 0x16ec22084e888a3 0x176c1c944ab8b72) (w 0x33e662c85db804e 0x33ee07986b11602 0x33f635c86bf1299 0x17042f2c39f0bc9))) (q (q (w 0x24f4398894a99ff 0x187c194848a927b 0x12d45168c948653 0x196e33386550cb6) (w 0x154636885510b55 0x40600680090201 0x120c08283a514bd 0x1ffc2b841059812)) (q (w 0xe7c24445718f2e 0xf3423c47ff8d7e 0x125a1e6ca0108fa 0x118a516c6c908b2) (w 0x25e44e5851b152a 0x1be400b8b70952b 0x25e44e5846708c6 0x1cfc3af80da96e3))))) (q (q (q (q (w 0x2fc60778bf08ebf 0x302608980df0281 0x340626b81eb028d 0x8cc551821d1919) (w 0x50c0ea83670fd6 0x24358814713be 0xc7c190867d00c2 0x266407981ff0596)) (q (w 0x20a646c83b0d0e 0xa6237802907fa 0x2124041c519170d 0x229c49c88c11276) (w 0x1ec447e446f926e 0xe7c1e287c5104e 0x20e34a8082904f 0x228c491891b117a))) (q (q (w 0x20c4634d039242 0x22b44a78951128a 0x10942378d03104e 0x87413e87230ca2) (w 0x10b42a84083841e 0x188c0418aa2843b 0x11f41ba8391071e 0xd8c1b382330052)) (q (w 0x1ac40d681e703aa 0xbfc340867d00c2 0xb2c18f8321063a 0x1a1c4cc80f303fe) (w 0x137426484991076 0x1fac1a28a3e8053 0x4f40ff82cb063a 0x323426488fb0052)))) (q (q (q (w 0x11f2014c0f300c2 0xaa411940838a9a 0xb4415b800f007e 0xe4c23e427d8d62) (w 0x1bb41ef84f9071f 0xc4c19086b113fa 0x15942af893a8723 0x23042ae88cc88df)) (q (w 0x1ad448244f988de 0x27f40da8d028ddb 0xc8417f88a3117a 0x27f423747eb863e) (w 0x261c2fb88ac88df 0x2f0a413c31f114e 0x209c460c1b50a32 0x209e39b82ff08de))) (q (q (w 0x14644fe88351199 0xc7c17f88271132 0x17dc3668cf4904f 0x212441346cd93fa) (w 0x2552413c7eb0642 0x6d428c8695170e 0x3236457894713fa 0x132435883910d99)) (q (w 0x4d413e82c50266 0x3cc01484db09ba 0x2324646895284fb 0xe4618f832105fe) (w 0x11bc4c3873112ad 0x232c49c894f13fa 0x17dc1c88849104e 0x115c00781150fd6))))))) (q (q (q (q (q (q (w 0x136c24c802904fa 0x40c19084dd0992 0x2784119427d8266 0x2004100800f007e) (w 0xc4c014813504fa 0x8cc10d8aa2826b 0x3c02c813d06ce 0xa407988010402)) (q (w 0x146444f427d826a 0xc7c17f8bc30723 0x240427c83211206 0xeda366c72308df) (w 0xa0c02285ed0836 0x19fc007821b0d9a 0xedc02245ed8cf6 0xe3a141c2830c72))) (q (q (w 0x1b362c983df09ee 0x25c366872708dd 0x86c3588283050a 0x12642f6800f0bee) (w 0x2a8c26e84c909b6 0x9f4189802913c2 0x4f41b181d5035a 0xe3a04bc0f3026a)) (q (w 0x1d3c0b183df09f6 0x75404b828388ae 0xa407986b1027a 0x4d418f831309b6) (w 0x1ac4141409784fa 0x20e1c980828507 0x21da237c6b911f1 0xa0a2f6c8650a32)))) (q (q (q (w 0x4ec02c800f0fde 0x4d413e89e1012e 0x3cc18e8313063e 0x23f204bc4db0052) (w 0x28ac09ac6d10d1e 0xa0e2d3827d900e 0x20a3a7c46f1201 0xedc041c3dd07c2)) (q (w 0x2412022c00f008a 0x13e414183b78e62 0x11450485011202 0x4ec4b4827f0bee) (w 0x29ac0d681df0266 0x90466b89e306d6 0xad40fe874f0552 0xb2c3408687056e))) (q (q (w 0x1ac404b8c35059e 0x136c24c802901e6 0x11647d84dd0992 0x1c9422a863d0b25) (w 0x1b3204bc6890e46 0x1a0c04b40838106 0x1ac45a680830cfe 0x20e551831f0642)) (q (w 0x33ea04bc21b0465 0x8cc60886090cf6 0x181c1c9460986ce 0xb3c3438c5908f6) (w 0x3cc3588c350d07 0x51c30489008d9b 0x1b34079822b045e 0x902115c029008a))))) (q (q (q (q (w 0x3c02c89e1012e 0x8ac1688097856e 0x1ac4366831d0626 0x8ae022802901e6) (w 0xb4418e8313012d 0xa407986b10596 0x3cc3588682812f 0x25c10080450052)) (q (w 0x154c39284f88c13 0x2102341c67f0cf6 0x12ec5e146cd894a 0x229c49c89170a32) (w 0x1cdc04189568fd7 0x1a0c3f586cd0e62 0x181c67d867b088e 0x23ec01481190e9e))) (q (q (w 0xb1418f82ff0d9e 0x80411583211092 0x51c1b181d5035a 0x182411781430206) (w 0x20e02280f3012e 0x20c00786070b31 0xa402280970402 0x219c0df88988053)) (q (w 0x6d40dc8864808b 0x337c2dc4045808a 0x25e2618c9c8107 0x32b2115c3070df1) (w 0x6040c1827f04ba 0x16620d4c1a913ca 0x123a162c0e7187a 0x123a304c03f0086)))) (q (q (q (w 0x2342341c0370072 0x1b3626f803b194a 0x1fae2d483e70b4d 0x2ab23f7c4f70b25) (w 0x1814468465f8cbe 0x2404420c2d7104f 0xb5c46848a785b6 0x24e627b8596922f)) (q (w 0x1fac5a4828d13f1 0x1b04482494f8b52 0x29ae3608a5c93cb 0x2bfa556c5c1183d) (w 0x172c3f14aff862a 0x1e8441b82c38586 0x1a6423587e90fbe 0x1a6433482c288d7))) (q (q (w 0x172e501887e8587 0x172c1118b611815 0x1b8c58383211726 0x78c1b745cb8642) (w 0x122c37285488cd3 0x27ec55b47e38e0a 0x307e2548482969b 0x1b8c55b866f0e05)) (q (w 0x3d607a88d0991b 0x12de26084b71259 0x327635a86b712a1 0x32960f584cd0b7d) (w 0x986130825f0309 0x46430486831389 0xa5403c80a2995b 0xe6c60f4cdf80ba)))))) (q (q (q (q (q (w 0x1f4267ac6b50ad6 0x1f461cf83a11956 0x1d7a003c0070ec9 0x15543e547658162) (w 0xddc52f4cfb8ab6 0x2c063438b009a07 0x3cc5ff82cf16be 0x1ecc1d44d058d62)) (q (w 0xed408e47b38f96 0x341e39b8aca823b 0x34260a280b9028d 0x1c8a685c0f11a01) (w 0x1cac37a4d0d8d8e 0xec4684d0f8db2 0x44c07081429a23 0x25e22980969a27))) (q (q (w 0x14d4355845313bd 0x91c12685d09a2b 0x345e08b813c848f 0x33ba68cc0411915) (w 0xe7c1e74cef86f6 0x19bc33e82cc879f 0x25cc40f83ce9a37 0x347602183b8879f)) (q (w 0x347e288849b0b4d 0x412690c6d90ded 0x1d243c441058706 0x14140ba474988e6) (w 0x173c55283c48f13 0x348e0768140954b 0xee2692c0550289 0x14445cd403d807a)))) (q (q (q (w 0x158431387129a4f 0x10c63eb84309a53 0x1f5e10a83a70f25 0x34ae42181271595) (w 0x16aa557c519155d 0xcd45194d2d8a1e 0x112454a4d2f866e 0x34c629e8c40952b)) (q (w 0x179a699c0eb190d 0x832135c26b04de 0x77c691420d8bfe 0x27261bd89c89a47) (w 0xda269ac687092d 0x3643a24d3783aa 0x34ee01a87649a73 0x4243a683a70911))) (q (q (w 0x1e643fe8522874f 0x101428187ca8a47 0x270424187eb1962 0x1cf424f84490d72) (w 0x1ff617787428f33 0x12aa69ec72b1751 0x2342255c1e50a7a 0x320c4824d3f85d2)) (q (w 0x1bda641c8fd113e 0x7944614d418dba 0x26dc4824d43839e 0xcfa6a3c9031a8b) (w 0x34f44ca82ed04de 0x2a541ed4d49906a 0x352e2b3856b0db2 0x2c16075831f1609))))) (q (q (q (q (w 0x297a6a6c57707c5 0xdca6a7c37d0736 0x84c4fc4d518642 0xc0874213874a) (w 0xfac5f587b70ed6 0x172c44b40038a06 0x2c122e5c881112a 0x2c3c4588b0583be)) (q (w 0x79c4324d5396a2 0x1b8c6254d5583be 0x312e47888e9113a 0x171c4798d531105) (w 0x2b4428985110a02 0x256447d8d3f0d9e 0x302c4824d538076 0x1f84481832116c2))) (q (q (w 0x1cc46accad11aaf 0x171c6a98acb0e6e 0x354e01d88fb0d9e 0x2f3a6adcb051155) (w 0x4f406084e5040e 0x77c38681410596 0x1ab444f80eb1922 0x220c6ad89030902)) (q (w 0x1b3c39888430206 0x2d442808d3f08be 0x23cc6a385110a26 0x23ec28885011aa6) (w 0xdb2060c03b12b2 0x264c103c70714ea 0x23c439886d1107a 0x1aa419381df1346)))) (q (q (q (w 0x237c47788e9113a 0x144428980c101ea 0x1ae434886cf0a02 0xec4ac88fb093e) (w 0x313448240c19aa6 0x240c6ab86ad0642 0x1cdc3988ad10fc2 0xec47d80c11596)) (q (w 0x18342ea40c18d9e 0x297a2eac48b16a6 0x147606a850b0a3a 0x1b8c47d8a37113d) (w 0x1b8c507887a8d53 0x283e01d88fa91df 0x2bda51bc37707b5 0x297e44188fb03d6))) (q (q (w 0xf6a59fc6e1167d 0x1c6438b840d0dbe 0x1b7c206852296a7 0x148e39989c30e32) (w 0x353c3e886df106d 0x334224837b06ee 0x3540da80068fa3 0x1e6a5e7c0b10e82)) (q (w 0x197c38987fd081a 0x62c2d4465f8cca 0x1c5a3fecb53080a 0x2faa626c6e105da) (w 0x2faa3fec50f0ffa 0x1c4c087840d0ed6 0x1b8601a86e1167e 0xcfc0e482670141)))))))) (q (q (q (q (q (q (q (w 0x1d2c3b387ab0efe 0x1014207810f0b52 0xd45f587fd16a6 0x21aa207c6e10a1e) (w 0x8a23a5c8831976 0x1d2a133c26704da 0x8a2043c08718be 0x32e414583a90bc6)) (q (w 0x1c641338a33010e 0x35543a540878b3a 0xa2c04f42679106 0xcf40c5818f1466) (w 0x1e6c3cb87b9010e 0x16a2043c0350206 0x99c04381b9080a 0x1dcc3b5814f021e))) (q (q (w 0x23cc370840f0eb6 0x542318b270a1e 0x1d7c00880170026 0x3045e780c50162) (w 0x120c01a895905be 0x272c4b989931012 0x40c3c6877d0eba 0x211c41f883d108a)) (q (w 0x167439886d11086 0x1a4422f86cf141e 0x127c22486b90902 0x325c54940139a7e) (w 0x1e6c2e14087920a 0x23ca0c5c39b073e 0x1f2a0c7c89f064e 0x241a133c51b0a12)))) (q (q (q (w 0x23aa145c90f0bfa 0x118a19eca910bea 0x351462543a9946e 0x144c4ac88f31206) (w 0x283c00985010a22 0x338c44e440f85be 0x320c47886e311d2 0x5c69d45e39206)) (q (w 0x272c4b984630906 0x1b44421883f107a 0x127c22486b90d22 0x1cdc2f188f28dc3) (w 0xc8458345e38dc2 0x24143718ad111fa 0x2f3a3a5c7e11206 0x25cc4048483006a))) (q (q (w 0x1b44421883d108a 0x127c22486b90d22 0x1d7c39b874a8ebf 0x30420789590bc6) (w 0x4c69f86cf05be 0x6ec003440f941e 0x1dfe2e38d588bc7 0x1dfa3afc75f0dc1)) (q (w 0x4e20780130d9e 0x4c28887370ebd 0x34fc50782df0182 0xddc1d08d4e8027) (w 0x103e26f8c248183 0x34323bfc1d71131 0xfb430947b98c62 0x28de0ea88b88ffb))))) (q (q (q (q (w 0x1b3c507855d0e95 0x32c28e474b8026 0x2cfe00883ca8a3b 0x2bce0f58af306d9) (w 0xdb259fc3e7167d 0x15742af87e10682 0x16ac37e81ad05fe 0x4c36783e507da)) (q (w 0x20fc4bc84610446 0x1cdc36888451012 0x2f3e35c849f0d22 0x90c12580890141) (w 0x7ea044c311046a 0x90c30940a18492 0x86411a861283f7 0x1bf405081fb0452))) (q (q (w 0x1b742d581c90112 0x122441b83bf0786 0x1d3405880cb0166 0x1e342af82df0892) (w 0x20f44b988470eba 0x5c3db88451012 0x1e943c587830eb6 0x33ec3dd83db0f02)) (q (w 0x25e45e7879b1056 0x1d2c39b86d1107e 0x1a4423086b9093e 0x34fc009855b0aaa) (w 0x79c0a040898446 0x10b43f0888310d6 0x12c24483c90206 0xef427280890742)))) (q (q (q (w 0x25cc3e28bcf0f6e 0x1cdc368883d108a 0x120422f80170e96 0x1ae434886cf0892) (w 0x16740628d3f093e 0x88c00985550ab6 0x144439b8a3c8113 0x2243a580a18d22)) (q (w 0x88c24f86b90892 0x72605880068113 0x184a044c089141d 0x198437a86f9061e) (w 0x1d343ff88290066 0x7ee1ed87b70f1e 0xfb42d5816d0df9 0x156c06581fb07ca))) (q (q (w 0x144411180130aaa 0x25e422480a1002e 0x20f440f8973107e 0x1cdc36888451012) (w 0x7ee35c849f0d22 0x1d8c3ff80b101b5 0x86600b83db0f6e 0x2b443f089fd1209)) (q (w 0x8641f285ab035a 0x21144b9880903f6 0x1cdc05086d1107a 0x1b3c224874b0a22) (w 0x34fc24f86b90d22 0x15742ad808905be 0x283c11180130aaa 0x22340ed887c8113)))))) (q (q (q (q (q (w 0x7ac45441fb935e 0x40c3ff421983be 0x90e2888d06846b 0x88c688808911f6) (w 0x1c32044c2230e96 0x256404442498d5e 0xa245a440898446 0x21a40ea8cba8497)) (q (w 0xb2c44088df116e 0xb4114809f03ea 0x1d743c681030062 0xa2616588dc813f) (w 0x1224017822903ea 0x16ac108824b013e 0xc3c0b6816f13f2 0x1e34062848105fe))) (q (q (w 0xd041b8409f8b3a 0x16ac0d687e102db 0xc413882870496 0x18ac1ed87ad046e) (w 0xc6108879b1062 0x23cc1a08aa306d1 0x92c2d581ad11ba 0x12240178229050e)) (q (w 0x27e413282110062 0x27c37e85cd0c22 0x1d143eb8b430f1a 0x157c2ad855519f6) (w 0x207c4b988470d9e 0x25e44228809107a 0x283c35c86d1107e 0x4c69f82df08be)))) (q (q (q (w 0x2d3c06a80cb0446 0x272c23180891516 0x127c368883f0892 0x2cba017c6910d72) (w 0x1b646a58d0f0566 0x25e42318b43005e 0x1b4441f883d1396 0x127c35c86910892)) (q (w 0x22411182df0026 0x344447d402f8196 0x88c01787370063 0x27e1238310805f) (w 0x1f841a087271209 0x84c3aa86250aa6 0x1b7404f86fd0c22 0x12243d985c1106e))) (q (q (w 0x36c00280b10166 0x25cc40f87610f4a 0x33ec1ed896f12f2 0xdec1c0883f107a) (w 0x1cdc05086d10706 0x157c2ad855d0aaa 0x1ae434886cf0892 0x4c69f82df093e)) (q (w 0x283c01780890446 0x141218030800b 0x2c1445440058446 0xbe44688e7121a) (w 0x1e8a04fc6f3165d 0xc7c1b640a18472 0x147c688802e8423 0xb7c00285010a22))))) (q (q (q (q (w 0x2242e382231a7e 0x13e2002c22312b2 0xdb45b081d51426 0x1f841a085cb0642) (w 0x157c2ae890311ba 0x1b3c2a982230902 0x88c00982df1a7e 0x23ec00280890b8e)) (q (w 0x147423440058076 0xbe26f89b28027 0xf6a044c00511a1 0x118c0648381074e) (w 0x1a442248bbf08ce 0x240a064c49f0d72 0x1a4436882138e6e 0x23fa114c49f0d72))) (q (q (w 0x25cc06482378bee 0x8a441f883d1396 0x22444185550ab6 0x8a631b8aa28193) (w 0x7460e8834d0421 0xd0445c81db147d 0x32404488fb11e6 0xc7c0f289e28193)) (q (w 0x8e60f68ce48423 0x23d4274804f10d6 0x33c0d7876f0c0e 0x117c47d8211113e) (w 0x1a4436784490902 0x2244418107093e 0x3242af855311e6 0x92e17088dc8193)))) (q (q (q (w 0x27f2064c0c91106 0x9c600288b503aa 0xaa450586071179 0xa1e35c87371a4e) (w 0xa1c159cc451195 0x27f2138c0c904e2 0x324138812503f6 0x35c13c889a84e3)) (q (w 0x9e600288b5119e 0x35c44c81df02d9 0x9e41548a0b116e 0x9c613880c90aa6) (w 0x9c412182b311b1 0x5b2138c0c9000a 0x5b600288d10552 0x324092827103f6))) (q (q (w 0x102c20383c484e3 0x9c613888f284f3 0xa1e1548af91031 0xdaa138c2711209) (w 0x7ac47d42298452 0xdcc18e89688567 0x2a8c5fb431186e2 0xc46188828f0536)) (q (w 0x22447d838183d6 0xace2af82b28787 0xdc41b9832312d1 0x35c44f43238552) (w 0xaa457f88dd09d3 0x23ec15483710696 0x174c15e846a8b9b 0x2a4c5ec82c30de2))))))) (q (q (q (q (q (q (w 0x103c1b982ff11ba 0x1e8429d88570552 0x2b2c3f487e5143e 0xacc47d85cd08ce) (w 0x127c35c86910892 0x240c2af85c70aa6 0x9c42af83c30112 0x9ec11940c98192)) (q (w 0x278c1b88aa3058e 0x3bc00780590552 0x324482427181be 0x76c44c40c991e6) (w 0x22e2159cd431152 0xa6c4b442bd83b6 0x862161c36d06e6 0x17721e1ca2301ae))) (q (q (w 0x23f2235c67305fe 0x177604485cd8bfe 0x11ac16540c98192 0x332a235c2010d5e) (w 0x220a315c8dd0682 0x157c315867385c2 0x2a5a315c0c90112 0x1bbc2e580cf0d52)) (q (w 0x2234255887a8dbb 0x117c36e80d301ae 0x34e2a986cf0902 0xf641ba80251305) (w 0xe64023804f11ea 0x22e408384890ede 0x7b40ed85b510d6 0xc8416181ad0b66)))) (q (q (q (w 0x172c46e88fb1a8e 0x171c04486ef0d72 0x1f9429d87df12e6 0x112424f869108ce) (w 0x32431580d30ce6 0xd144f08368804b 0x96012890481a7 0x8044b48d1b1425)) (q (w 0x237447e83210c42 0x3242a9888305c2 0x9648280250112 0xf661908b931405) (w 0x942af8a3702d9 0x12ae4f0837082db 0xb0c192831712d2 0x22447d81eb0c57))) (q (q (w 0x96064802502da 0x32631581d513b9 0x9647980251209 0x30ba0b6cbaf14d1) (w 0x1bc653186dd86a2 0x2db40b6867d059e 0x17420b6c6ad0dc6 0xad441746f38b82)) (q (w 0xb9c441470d8cfa 0x1d6e3038a928e97 0xcc239475d8bfe 0x11ce3a580248067) (w 0x11ae481846b11f9 0x1d6a3b0c2db11e1 0x14468846b0b8e 0xdd44bc8acb018a))))) (q (q (q (q (w 0x1b4441f89cb08c6 0x127c34884490d72 0x1dbe39c890288d7 0x33723c0c02508d6) (w 0x1e04409478389be 0x32643c94781804a 0x5b445c478d933e 0x241439e8acb018a)) (q (w 0x942af87810aa6 0x171c3ad80888f1f 0x1e862e085d28f27 0xb4436381f511fe) (w 0x5b418c870d105e 0x1d120b6c6ad1306 0x13cc3e585710292 0x7a42218c5a8293))) (q (q (w 0x1ddc03a814889e7 0x23d413c84f310d6 0x1bc01580590c0e 0x3bc0b88173001e) (w 0x1aa40b680c501be 0xd6c1ae890511f6 0x14ec41f86d112b2 0x1f944e587791552)) (q (w 0x11243c984630fd2 0x154c24f86b90d22 0x11cc3c0802506ae 0xd44509406f8f1e) (w 0xb44531867d0e1a 0x52610086ad186a 0x2b1213cc5cd11a1 0x1bc2ee4351884a)))) (q (q (q (w 0x289c3bf88a880df 0x1bc409802486b7 0x72c0e98864804b 0x22640ee886680df) (w 0x2dcc450406f80de 0x2dcc44f41d3936e 0x144c28885011206 0x1d2c4794473804a)) (q (w 0x173637889b489e7 0x22e447d81d111e5 0x23cc0f2831083a3 0x177604488fb0e96) (w 0x227a378c74b1109 0x147c48145dd8bba 0x13ca2eec0250bba 0x9428085dd136e))) (q (q (w 0x2b241e445dd88e6 0x21144b987c50912 0x1b442058407107a 0x26b439c857111ea) (w 0x240c07581d10a36 0x1a4422486a9113e 0x94278849f0d72 0x22e40eb800511a2)) (q (w 0x74623985dd11f6 0x74428f85cd1205 0x9428085531172 0x324418f82f883a3) (w 0x321c46942f981d6 0x15c623988fa89e3 0x40c3bbc7ff046d 0x3ac4d688f50892)))))) (q (q (q (q (q (w 0x20f44b9800511a2 0xbe447987390da2 0x1ae424f869103c2 0x2a4c61583ca8eff) (w 0x18402c800f1002 0x1f143bf813d008e 0x23d439c86d1108a 0x78417c89ad11e6)) (q (w 0x1a44468889f01d6 0x147c002849f0d72 0x177401285010aa6 0xbc47a42f98ae2) (w 0xb4447e81f51606 0x31f2017c6ad0292 0xfd411983e304ea 0x16dc13acc7b0436))) (q (q (w 0x4e416380bb001e 0x2ee06f80ef026e 0x4342e0851d1431 0xbc47e875b03ea) (w 0x1a44224814905a2 0x14468856d093e 0x1b1c47f870d0d52 0x1ab44d18319105e)) (q (w 0x154c0c380250a02 0x16ec02c8274805f 0xb1c05d800f02be 0x19ec01780df01de) (w 0x1c0c18c8a63105e 0x1ab435489a302ce 0x23444818d470dc6 0x942808553000a)))) (q (q (q (w 0x7440c385dd08e6 0x50a017c2f90ae2 0x28a05dc06909be 0x6140cf831b0522) (w 0x237a051c0770302 0xbc46e410d85ce 0xbc170888c805f 0x28920a4c0250a22)) (q (w 0xc8c469418185b6 0x22a40a48181000a 0x9401785110a3e 0x52416d890c8293) (w 0x52601780250a22 0x23ca0c3c673005d 0x2344064819f85b6 0x61c0a480051206))) (q (q (w 0xbc012855f0a26 0xc8c47940c991f6 0x28940a4c8d1113e 0x746002859d113e) (w 0xbc16d81870192 0xa460f588f284eb 0xbc16d81870192 0x61e31589028193)) (q (w 0x1446882f991e6 0x9413a851f0637 0x241401782db0192 0x1cdc5f78d1e804b) (w 0xbe24f86b90d22 0x23ca064c5cb1109 0x224481827587b2 0xc8e46e81ad005e))))) (q (q (q (q (w 0xc8c658873d17dd 0x127c35c8691035a 0xbc695875e8647 0xc6a017c7370486) (w 0x178a017c02f0646 0x32c400b80351a56 0x25cc40484630906 0x20f442280b11396)) (q (w 0x1b444218acb107e 0x1a44224802f0e7a 0x240a121c49f0d72 0x144c288850103a6) (w 0x22520e9c24311ba 0x74c173888111de 0x90c28085110a26 0x7220e9c673004a))) (q (q (w 0x70437041c981b2 0x1a4422484671962 0x227a121c73d093e 0xc8e479831b83be) (w 0x61a1e5c3d911b9 0x144c47981878646 0xbe044802f0a22 0x1c820c3c737030d)) (q (w 0x61c47943238836 0x210c5bc88d101ae 0x6b464343f5800a 0x31440485a708e7) (w 0x117c3688acb108a 0x1ae434886cf0902 0x23d22b8c59d093e 0x21ac21685cb8c0e)))) (q (q (w 0xbe40d681e70b4a 0x61c53c89cb100a 0x61e39b849f0892 0x284c55b841f0b25) (w 0x15c40c388f28bbb 0x61e1fa81030112 0x2344481831b0c55 0x144428988f3000a)) (q (w 0x15c2017c02f030e 0xf8a0c3c8430206 0x194218dc5890b22 0xc645318bb50c6e) (w 0x1874381870507e6 0x1fac6ad0dc6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,136129065544298844013302790103892060463110),(2,66526292647977),(3,1106912743459221716996),(9,56494542810656395003609061501729742854),(12,515044718053547161499015979150),(16,125355601207437),(18,567520079878217813),(20,8265100717857529208985),(23,631395665912693166448937967680),(24,1376352),(25,886453928529969478109954899991),(29,1843241),(30,1035941177416278159),(32,9076798002144061571207),(34,711654512695975969),(55,725163654659670032),(57,47189460025189667374672626098035130385),(63,71334187369106840803901585),(65,1013430876934627488),(67,9335043403174673817669),(68,92367097618517),(69,62870636590033325060661384),(70,4422080338314117699579800034803847),(71,106115020087441),(75,1139534415213011140),(76,549707643026093256057979797638),(79,68623930875785650539425724779484192818),(80,19345063877848428137775132),(81,344402312521997222101737868195732145635461),(83,2542568099300901199494519804879232591740412044),(93,8301940149613401129108),(96,27204041057644087159070738),(99,2515249074903823188992562502352900),(100,5608377720134768689176),(105,58337607609941672504590495),(113,968373436358566035),(122,136351522816152),(127,954848893111279751),(128,954862087519248519),(130,255925562426391607418977517292756342921159690269433862),(132,1842020078028251140),(134,864790092622233625),(141,7932901679850289528979),(142,74357461301979076927676551),(144,9335174023512826806453),(148,287233222348656069942127542292),(154,13872978434521488605272),(164,1148505870204993564),(165,8302021240249378193558),(170,9408830389920510238877),(171,9224371956933029240979),(182,59155818453342449865933508958374109252),(186,38387490413869084560539692),(190,106115489857695),(192,5940558740996733272117),(195,3428106071359244404646022977609813),(197,30226798351064124178899015),(199,139100905013276),(207,12885893173),(211,9187451443338951557268),(212,4503239673990855957787666187206804),(213,106115624075409),(228,25691629156803867679301638),(232,631417427758145933034125787164),(233,77074629378151097603645525),(251,3481959),(253,869283245211238424),(259,519993498440013365382417626641998239678558),(262,810742502269427844),(264,1013416031178530973),(265,138547123134561),(268,869283249036984348),(270,21270102396309607517783509552932847633),(274,3992318007128177800448616884762115963963867177),(275,9372081014208897974367),(276,9408915944018437120176),(277,940873120095352198416701071405),(282,103368728957680200691892297),(283,1384550),(284,1013431976446140561),(289,479174067268913966303654697848188743090200),(290,13208413752811003355174),(291,13134604253569890099245),(292,8449478080004806123673),(293,12080586777),(295,3449191),(296,1148555909729329329),(298,9335151500565008490670),(299,1148553160883183793),(304,8744747577974843482260),(307,1783494178157273166),(308,129756332163183),(309,13208400238163494690863),(312,7121258456903912202389),(314,1148557005348479040),(315,84630304899092368748363784),(316,819240),(318,13024428207130849230936),(321,4624706338856997825855122534236192),(323,8301904127414525755551),(324,103365100077108),(325,105559827742784),(328,123705863905344),(330,106115355779217),(343,1013431976446255264),(345,869283245211238428),(350,123708011454494),(353,1148524020469407904),(354,7969952816526467080339),(357,103366241058964),(362,108203214782563296289038374),(364,12886376473),(373,136905708208180),(380,1148510824450457664),(381,115457138711704184554004511),(384,114852675792886372512571451),(392,1148524019999645856),(394,106115557081245),(397,140202699489439),(401,9408965512753544028359),(404,139102986346669),(406,106692426519498125117997118),(414,8412526001625280061492),(416,106115690905630),(417,1148540514956067020),(418,106115691282591),(420,2039880),(424,12102005439998038974534),(429,725163659088871452),(447,99135643847059385736036357),(448,9408852893623049855129),(450,30225949719762040749342724),(452,7969952817076222886035),(455,4949472510447701054496573549084804),(456,85770296369245),(458,1026937276696404133),(459,314474552895283167754157989920),(467,67963718160773255231715762716331360260),(468,67797524091525848814907959157025521737),(470,1040449724912705683),(473,8191327264457945718919),(475,139646634762337),(481,477899262766580139683649945621),(485,1148557006153785396),(486,604181237950603220591672991878),(487,1022574139561868918658238586918),(492,1148557006153883817),(493,224306412503116),(503,129661279064764051601522700),(506,1148557006959190185),(519,1013431975439237273),(524,5152341173534742346508954449985686),(533,126035128835749417312296977),(536,3542180230654153293840),(541,8302025743848334500000),(543,7563957791726800871560),(552,12618036865012607426579),(562,12544200349672429617172),(565,76169004933603599795806293),(566,940873120095352198416231268381),(567,14362288247),(569,5030592243528567645564446555930657),(571,990910679573102740),(575,9335115471769868869780),(578,12617996333166656798742),(579,21270041497080665636292930020198055958),(581,139104060407996),(583,999917878962077846),(586,135802303979668),(597,869299194170777760),(603,1117009261793714201),(611,16711868629),(613,136905574064343),(620,977347095474798616),(628,85767611654165),(632,41210611658986025820422552859412529192),(633,12886147193),(634,126941712488478997090025498),(636,1144031963700273247),(654,3431477246561202905094),(656,9371972920119111884869),(657,4259615216967233200713900197497386322564202524),(658,1139541010806202527),(661,2535551290943898797158613677056029),(669,3481957),(674,139101979811997),(677,1135030266232471708),(680,2596448046424512636448182318530592),(689,871548476862200092715202641951),(697,38084668604606074516504606),(704,62870636662092569238446216),(710,7969961827575153287318),(714,1144037465621446814),(716,8412688192242479177875),(737,222108194734179),(741,1384520),(742,9408979010358152175775),(746,7221164283057729943153544014897220),(749,112163609419941),(750,631425893670441575936614187166),(754,108203214782563297027350601),(756,21270224108098994920349051613742800928),(757,160630060596891669320068071977207424327702),(758,9297861653862831333392),(772,999917878961823879),(778,4575283472122610548773),(784,1148557008569901229),(789,1148557006153785504),(790,4095636596059961507884),(800,1148555360443670750),(802,9408979023553902420158),(813,38690090785640917651496980),(815,519972726879284732752113871844544577167378),(820,7121298999746992775313),(821,972865490711134341),(822,126035018231867610875183154),(825,10201538613),(833,999917878961578119),(834,968391031027835033),(837,623995531359238162279860240532),(852,1148557005347880988),(870,1013420427815624854),(873,1121490876490883204),(878,140202632143007),(880,21270102336881231708201142116914757653),(886,17046642807),(888,105563317805080),(889,13134604257418516668452),(900,12618009843414641926169),(902,77078356052838589461323934),(908,14093889002892771967038),(909,1148553159809441964),(910,1013428677844263072),(915,140203706269886),(916,7896021713497137275014),(927,213856219611140),(928,871548477747684348346891501597),(929,1819486138784964626),(930,218254266122244),(931,314471832406338143370275766292),(932,7261394823090025093707105831010308),(933,10201538625),(934,224851335888900),(935,16644751479),(936,8458081755156015568616188358983740),(937,106690950568276104610914321),(938,13208400242012121243686),(939,38690238458669950350630932),(940,314473343563590139808772784150),(941,125355667660869),(942,11342094405),(944,1144013269855313985),(945,3350805),(946,15717068780757343856017412),(947,3252503),(948,1139544861982556339),(949,3350807),(951,138547123134529),(952,3547457),(953,3350811),(954,846776246755106969),(955,103369392972912309733761046),(956,3547421),(957,1098977826827509908),(958,3547423),(961,68009493705636830541693076),(963,3252519),(964,2576175538225075449395465706487852),(965,3350823),(966,7424248318090267668849566115545158),(968,217707194990636),(970,9076811516241478590614),(971,216060075294796),(972,65803926046321381553062865978951999520),(973,222657145061452),(974,869299193432563872),(975,106115557105821),(976,13134604254669603110948),(983,14093884498192089227295),(984,13208332683068834390054),(985,30830929165428868883472390),(986,73752887527039391577047172),(987,30226466255621554296102916),(988,140204511649982),(992,1148524019999572113),(993,9335079428127093751968),(994,3514697),(995,139642339319839),(996,124826092304153396034289690),(997,217709342736460),(998,126035018123768025208995866),(999,3318097),(1000,37726427271556591028104045687359086459100659359750),(1001,1139531116745236680),(1002,13134568224770857803817),(1005,1148541615004664012),(1008,16644571177),(1009,626471413061271037147977580700),(1011,114852638899398225093468220),(1013,106390194929471083827011616),(1015,8265145769249180598430),(1017,102763306749625409193877524),(1019,4949472509238332382405489346134164),(1020,140202833862860),(1021,9408969986663605567636),(1022,1639370194458026028),(1023,103366958002694580072947734),(1024,1031423831812808851),(1028,3514721),(1029,959350843269857414),(1031,117108257235078),(1032,125358553636981),(1033,12080586817),(1034,2924887),(1035,106115489849489),(1036,1013416030843011231),(1037,38690238458672699331469372),(1039,3383655),(1040,1130537659506532500),(1041,102763306898245296610058260),(1042,139102516584605),(1043,2039848),(1047,77078356160941473930887326),(1050,4686036011202275639356),(1051,124826092412252981700476978),(1052,465525885967551004076928298734546093023236),(1053,959366238378991749),(1056,16710639669),(1057,4722911470107442716694),(1060,138553766912117),(1061,1013431976714764495),(1063,1032498818955705305665744052292),(1064,1148541614803321039),(1068,968358042658717828),(1069,117112149426308),(1107,532533),(1120,309521583406480148304480165917),(1137,689132662241525788),(1142,139654620700759),(1163,11274821685),(1170,1008923978503233625),(1180,9371954918371362455710),(1182,9371972933313453039716),(1188,125356406153333),(1191,32154463401017748780271486543298314825434107592736),(1196,11275280449),(1197,954873080286290009),(1198,103366958043230825345597513),(1199,123159664599129),(1200,6896645719727638112269359454502980),(1201,846776247090651269),(1202,115457138711705835902058558),(1203,103367511432038939215175702),(1204,140200686117036),(1205,14093889002891698135102),(1206,1148524019664150688),(1207,3416421),(1208,9408812373322977894598),(1209,3383639),(1210,12138380987250208456726),(1211,255044061096568090692025499656),(1212,3416445),(1213,21270183535851542438757256940415844384),(1214,21270183535851542844599138460688384032),(1215,2596457951153199336783898911285280),(1216,140203706269907),(1217,881489779466072385642467991620),(1218,9003002017000365129797),(1219,316949224343209240451831373846),(1220,1148557009039884501),(1221,139101174472878),(1222,9408812373322977427551),(1223,1148536116774953113),(1224,99516071190662),(1225,3383679),(1226,4686036011202409857086),(1227,87421443301508),(1228,7859258841835083341957),(1229,1067452076055625780),(1230,7969862721992052097160),(1231,13208400242012121243718),(1232,14130782487742193238104),(1233,1148557009576755388),(1234,8117540287063797440665),(1235,17115859209289541455071325853751853129),(1236,38388007003766293057208349),(1237,75264635345086908319383676),(1238,8301940149613870915732),(1239,869283249036984350),(1240,65287639638491247896166430),(1241,1013431976714764489),(1243,1148557007965921461),(1244,13135149197371340767300),(1245,21270224100671354684636769964616515616),(1246,115759370031484459931009056),(1247,36573474423088291454156820),(1248,871546361242042792560269205536),(1249,115457101795697489711996990),(1250,64987179143083960426365063),(1251,255046176938117856474140295190),(1252,107598678045237394344058916),(1253,3416405),(1254,21270000932261458332952081026183856148),(1255,21270041497080665636292930020198367264),(1256,139104933036248),(1257,1139528917520589001),(1258,1148557009576886460),(1259,837769048171552933),(1260,8191327264457543114887),(1261,119307279958088),(1263,9003002018649834406021),(1264,106115355779241),(1265,106115489931424),(1266,16712130686),(1267,1013430875927609497),(1268,8006589573650897764380),(1269,136905774579798),(1270,7379386762146062336052),(1271,84122639433780),(1272,9150274193224595308596),(1273,13134635787013820284964),(1274,139103590645948),(1275,139104060145843),(1276,3320765255823988736044),(1277,1148557009240989885),(1278,140200686035104),(1279,1098995419684708499),(1280,117110136283270),(1281,106115624304809),(1282,968384434159108228),(1283,846776247359185044),(1284,1139548159443738805),(1285,1148524019664019609),(1286,990910129817165977),(1287,786473),(1288,1098981675319574661),(1289,1148557009710989502),(1290,139102986543292),(1291,2924885),(1293,7969952819276588228755),(1294,102763306749625409194074141),(1295,3514709),(1296,9297843613625530097688),(1300,139102986403949),(1301,3449209),(1302,9408839397120100843670),(1303,1139534415481462938),(1304,9335065933273479381197),(1305,222105241501740),(1306,140204444647640),(1308,73752518749803148616515732),(1309,1135011022027219100),(1312,118207768879236),(1313,7969862734086948462728),(1314,1139516820409262233),(1315,103366240837765),(1316,14020097521897922011165),(1317,74357940935342691024781490),(1318,103065649051646486838444092),(1319,7822320290747717984280),(1320,7969714102104837128325),(1321,4095636601008770613294),(1322,3449161),(1323,2596388618048038926267444009107464),(1324,2596388617443576016460129555972104),(1325,2596388618048038926267444143325192),(1326,1148557009711120606),(1327,9334921795540850835480),(1328,2140029502323630850052),(1329,139100905971886),(1330,115759370157600644539318332),(1331,21270183535851542438748247541600976928),(1333,1148557009912447198),(1334,103367843486943064869191750),(1335,12581075819022487420936),(1336,126034501646459158531842116),(1337,3514711),(1338,115461676898979994475085918),(1339,76473634987712128990462130),(1340,102762273731957281459183645),(1341,66497856896837421320347796),(1342,16712114228),(1343,8412616123095850721344),(1344,1013416031782568089),(1345,103670111835338168452448288),(1346,140204578291884),(1347,3547417),(1348,106114684543133),(1349,102762421323925919114084425),(1350,10200981545),(1351,99135164164157825475747865),(1352,8412616116498780954676),(1353,125357748035653),(1354,8458081755156237015113465927999565),(1356,2576153250166027710283027342082068),(1357,1026930671908069381),(1358,114856697196610189892943964),(1359,2596388617443575984932180835049480),(1360,114861087521699731356655693),(1361,106115557138606),(1362,2353026939601072314785845666693188),(1363,73752444949314401467441285),(1364,3481929),(1365,9113664467040757555333),(1366,2353014560200310512591923113656340),(1367,871548477895258300936769216537),(1368,11274821657),(1369,12886278169),(1370,2596462895357238023783994054197280),(1371,1148557009711120574),(1372,85768417288277),(1373,86867257270295),(1374,846786653983331405525146026057),(1375,66497856775239681491239059),(1376,9335025395928627650713),(1377,16712114300),(1379,38388006895680449608409117),(1381,4722911469007931088916),(1382,9002984003701568995476),(1383,138548934615101),(1384,16644472873),(1385,7121303503347291300000),(1386,103367843513964111937658905),(1387,124825649622825824359596054),(1388,106114617442463),(1389,869299193835159697),(1390,85767611424789),(1391,1148553159809417388),(1392,841837009925958029095454613524),(1393,136905708282069),(1394,2039908),(1395,106115557138609),(1396,106115624247456),(1397,12581201935207095877700),(1398,74357239914028594649227462),(1399,1892472),(1400,881516070392496665598707925012),(1401,77077322904563873509220500),(1402,74357239909522245437104278),(1403,1139516820744831124),(1404,106115020202144),(1405,102762421305909871135719444),(1406,9003038032051945513128),(1407,1013416030843027613),(1408,7969952814327443906713),(1409,31133566489239492302766102),(1411,139105000005820),(1412,3136320334185749331972),(1413,102762421323924269040902169),(1414,9076766473646993752159),(1415,9335079442970970595496),(1416,76473782561643824523026564),(1417,140204511650014),(1418,1135037413527888044),(1419,9408965512751396298927),(1420,1062963874222170272),(1421,869298093987987519),(1422,9261373529272213880982),(1423,99135164195684672134782993),(1424,871548476862218113161630056479),(1425,1148555360442638431),(1426,106113676836880),(1427,102762974748767778006278212),(1428,871548477969045275582340005917),(1429,871548477969045275582340440096),(1430,1148557008100319422),(1432,1139544860908814523),(1433,1148557007630377119),(1434,9408812373322977894601),(1435,1139532216055480524),(1436,8117540287063797440645),(1437,9408708775685859311775),(1438,435807185773826451725500874887),(1439,812116776543489274743064010757),(1440,13134604257418516668484),(1441,114852675792886372512522269),(1442,968373434143703104),(1443,1148557009106772159),(1445,1139542110049312935),(1446,9408979023550479843517),(1447,15385147562958430838861),(1448,869298644079050780),(1449,8276168943170207795639795449389118),(1450,14093884495993535733819),(1451,122609975935006),(1452,7221164292126739332839702784614468),(1453,99135164195684672269000729),(1454,99135496273110094796341256),(1455,9002898420463094104198),(1456,9335165015761937146024),(1457,12953460752),(1458,115457138711701987074228283),(1459,5111771402567281864138860839272596),(1460,1148557009711014095),(1461,1148557009576493229),(1462,140204712566957),(1463,4021840617514677665836),(1464,312048138983758395850398658787027263178465492588445702),(1465,1148557007965823133),(1466,114361021358189),(1467,604183655912936430039030988932),(1468,36573474445607390108893204),(1469,139103590383803),(1470,9408979010357816631455),(1471,1139548157161939118),(1472,4990022473165680938117542937026706),(1473,609133602681357536391301628050),(1474,21270224108098389977810386484313161760),(1475,2576175539736011340464119670374431),(1476,1824027674583752780),(1477,1783495277937418316),(1478,139101979713693),(1479,12953534641),(1480,7822068058931142991945),(1481,1148557006153965749),(1482,1130537659036631188),(1483,138544975421525),(1484,74357461274957479163379847),(1485,3671433088694405910588113621262409),(1486,106115489857681),(1487,981902929958609095),(1488,968391031363379333),(1489,73752444949314404689027219),(1490,65289669010057028514799751),(1491,8523395679932774531204),(1492,115457138711705835902189662),(1493,1148555360443285679),(1494,140204712829133),(1496,9187487474335262343320),(1497,13134644785966536564809),(1499,1067478469435760772),(1500,13208400238163494838351),(1501,1765480330611507246),(1502,1148538315999994054),(1504,314474553264218049226603929629),(1505,309521583406480150505382707232),(1506,1076486768202145926),(1507,131405062922374),(1508,136905573982361),(1509,113945981302062516437450784),(1510,9002970478057132277913),(1512,7969898762884168753285),(1513,1139548161054646492),(1514,9335065929974743072916),(1515,139105000005852),(1517,113643749955258445950787657),(1518,140203236270257),(1519,99135643847065983007637512),(1520,1035941177416278153),(1521,123709689569486),(1522,1148554809546907801),(1523,9335178535357247881376),(1524,309521583406480148304010412061),(1525,1837521980522930254),(1526,139102986404013),(1527,13023977843319620141144),(1528,7969808679346279424133),(1529,7969714103204348756103),(1530,136903627546777),(1531,1148524020469432480),(1532,871548476862218111512295497753),(1533,21270102396309607517792516752992895005),(1534,9187577544126571544729),(1535,972865490711117959),(1536,959370086871089300),(1537,6973441285742484226136),(1538,115457138711705834291388478),(1539,9076770979996407218326),(1540,7969961813278951940243),(1541,1148557009710751925),(1542,130857722839121),(1543,103366958029716727928528918),(1544,136905708183705),(1545,9408979023553902420157),(1546,9408979025203304079549),(1547,140204713124033),(1548,21270224100671354205007912149505785888),(1549,130305081458876),(1550,1148557009912316094),(1551,846787561231098438158222172230),(1552,1139540463198052540),(1553,102762421346446116274118676),(1555,9187469459386929922181),(1556,8302034753247350628505),(1558,106390158035979087915786269),(1559,140202632265903),(1560,8302025742199402438809),(1561,8117540287063193264261),(1562,1031427680908943508),(1563,1148548761964372158),(1564,140202833731774),(1565,114852638899398225093468189),(1566,1031423831812767891),(1567,8523368657784919343254),(1568,1139540462862344349),(1569,1139516819939500185),(1571,7969862721992052097172),(1572,9335178535359059861661),(1574,115457138711701986000478267),(1575,140201625632927),(1576,1148557009710604447),(1577,9076770979996205965462),(1578,1139547611432919193),(1579,6235715653377287422097),(1580,9002984002601856114836),(1582,1121499673456427156),(1584,1013430876934611104),(1585,6896645717611132484228220340289604),(1586,1139541011276013700),(1587,1139528917520195737),(1588,7121289985950399856799),(1589,106393626312117862257115224),(1590,871548476862227120910640603161),(1591,1130525566757953671),(1592,1139516820744904864),(1593,968373436022988947),(1594,1071986467646464175),(1595,8302007728900203028615),(1596,869298093518225553),(1597,9408852908469007302810),(1598,140201759989950),(1599,9076798003793396162695),(1600,140204712960188),(1602,1117019166727536681),(1603,5030592243528567645568295047970964),(1604,871548476862218111512295497757),(1605,4990042282019735149658621567631494),(1606,9408979019155319259326),(1607,9408911464059450671280),(1609,9076798003793396162710),(1610,13872528070710259261513),(1611,140204712960220),(1613,4650168178185767948605416452004964240816775205),(1614,139653412757623),(1615,959366238378950809),(1616,972885831676248197),(1617,9371954918370355814558),(1618,8302025743298779947161),(1619,8301940149613870915734),(1620,86321931657350),(1621,1842018980395655174),(1622,67103352950436192794558599),(1623,9335178535359059845294),(1624,871546361242042795309518037024),(1625,792726454291046533),(1626,9187591054926460166291),(1627,940873120095352198416700973101),(1628,871548476862227118710610714641),(1630,21270183535851542438757254739848855581),(1631,871548477969045276132095819807),(1632,107598678045244541303857188),(1633,1148557009576632508),(1634,9335065929424987136153),(1635,1098994319703179412),(1636,9335065917328211648665),(1638,869299194304913561),(1639,140204712976574),(1640,99135938994968413849854022),(1641,140200484135007),(1642,140204444393625),(1643,7121289985950399848601),(1644,107900356057288093106585673),(1645,9335178535359395365021),(1647,477901076598062975933941399685),(1648,7969754636150751002757),(1651,1013431976445812881),(1652,1148557009912430780),(1653,140204713124056),(1654,1148555360644874430),(1655,107598198429891477224464425),(1656,2352987321590326626501989864341512),(1657,139102919237789),(1658,103367843595028905834700873),(1659,255046176864326375480163336233),(1660,604180029024783605412608123028),(1662,136354877857879),(1663,108203214782563297228677193),(1664,8301994206003069091976),(1665,222854899623056136557652131844),(1666,7969952809929397239961),(1668,972865490711109768),(1669,8301994206003068993669),(1671,114852638899400975483502684),(1672,1843368),(1673,7969961830870668173448),(1674,9335065929974877429893),(1675,7932820615056929751176),(1676,609136020754362200886062203080),(1677,135802303979684),(1678,1035941177416278183),(1679,871548477895258300936702566432),(1680,114852675801898521180602428),(1681,7969952812676565639318),(1682,7969714099905612619911),(1683,3671433088694405910588113956806729),(1684,945824880326280696911385862223),(1686,871548476862200095464049188896),(1687,1819524072808636460),(1688,1139540463197888669),(1689,41210611658986026595257867047414210710),(1690,9076798001593164652694),(1691,7121298999746992791705),(1692,14647097629632178044934),(1694,115457101809208290205089886),(1695,11275280409),(1696,114852675792886373586272315),(1699,990898033041326204),(1700,520004296044201963825927713729290068033566),(1701,69294284820358067820682516562981871701),(1702,1148541615004565708),(1703,1825632291587963895034968969199622),(1704,1139516820744962208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756097,get4 s2756097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe0e98025005d 0x10141df87dd085d 0x90c0e38cab07ca 0x32c456585a308c6) (w 0x2114404883f1396 0x20f44b98483006a 0x1ae424f86910da2 0x90e39e88430892)) (q (w 0x240c44f8b7311b9 0x90c28985110a02 0x940e98125005e 0x1d140dd879883a7) (w 0xd405880d90392 0x112435c849f0906 0xbc16d81d287cb 0x23cc0f28148805f))) (q (q (w 0x526002816711f6 0x2b7444141d3805e 0x945bc81d30ae3 0xc4408382bc83a7) (w 0x23ec44188f311ba 0x74e044802f03a6 0x227c46e851f1a8d 0x74c0a4850111e6)) (q (w 0xe0446e4149805e 0x74e04488fb11e6 0xe06363863b156d 0x178e10d82930465) (w 0x5220d4c1510351 0x1d2c0a4c02f03a6 0x1d7e36d87cc83a7 0xcf439c86ef08d5)))) (q (q (q (w 0xe141ed85c7074a 0x1be41f686db1a9e 0x354184874d0dfa 0x119c23180b10dc2) (w 0x20fc4bc89cb024a 0x20f44b98483006a 0x1ae424f86910da2 0xc2639c88430892)) (q (w 0x23d411bc39f046d 0x31446880bb067b 0x23fa1c2c103000a 0x2a4c1cf83a58be2) (w 0x1446880bb11ea 0x11ae075889e87db 0x11241c2846907da 0x147c081849f0d22))) (q (q (w 0x21d4400800e870b 0xfb602c806500c2 0x20fc4e5838511f5 0x1b4441e89730906) (w 0x112435c849f0d22 0x237418487391086 0xe162ff8a928613 0x1fb44e5875d08c5)) (q (w 0x1a44224896712b2 0x3532370c49f0d72 0x23fc3638b1316d2 0x23d4371839f07ea) (w 0x25cc24186c79206 0x11241c284630fbe 0x2ec24f86b90d22 0x181c36346fd8206))))) (q (q (q (q (w 0x1f7c4b984830d8f 0x22437e80c508ce 0x127c35c86910892 0x2a2c46246e18dc2) (w 0x1b8447d46fd917a 0xbc0a481d30612 0x22e2370c8dd004a 0x17ac39cc16d0b06)) (q (w 0x23f430388f5070a 0x240c37186a917ae 0x1fb44b780890d22 0x17ae24f86b912ce) (w 0x1ab43aec64b0e05 0x4c42df89030dc6 0x23f2098c5eb025a 0x5ac5eb81910e72))) (q (q (w 0x11a448186e30d52 0x1a4422480bb070a 0x272c3fa877d0112 0x1ae44b387ed12de) (w 0x4c62808131093e 0x11a44818607010d 0x1fb44e58131018a 0x210c4b3835906ba)) (q (w 0x127c35c86910892 0x21e280808906ae 0x23f44b787f902d9 0x307c1fa8bd70fda) (w 0x1a4422483850d8e 0x22447a86e30d72 0x2241ab80bb1206 0x23ec04381030a02)))) (q (q (q (w 0xbc0a483090dc2 0x178a043c1d3004a 0xb1c531800f00b2 0x3bc48186ad1346) (w 0x1404044808701be 0x5240e983090dc2 0x1732043c025005e 0x30400941318b06)) (q (w 0x127c34884490736 0x21c40940138a16 0xbc47d40878292 0x5263398086805f) (w 0x52404380d703a1 0x181c483416b805e 0x5343a287cb0736 0x22ec03a8071016a))) (q (q (w 0x75c0b9817110da 0xd40d681eb03d2 0x1c4366833c80e3 0x25cc081848311a2) (w 0x1fa43ef8b790ef2 0x74450e851f061a 0x1424f86b90892 0x5240178087004a)) (q (w 0xa4417c402582d6 0xbc012800511a2 0x329c49040258292 0x21c16d8024805f) (w 0x1c60678822804b 0x21e2888737030d 0x241205ac2e7112d 0x10141ed4025804a)))))) (q (q (q (q (q (w 0x16a459587eb0212 0x220c2ae812701a2 0x2114404855d1086 0x1b4441e897314da) (w 0x9435c86910e62 0x23f2084c49f0892 0x17e430088ff020a 0x127c35c84491106)) (q (w 0x49e30685d0820b 0x1b4441e89730209 0x23d435c849f0d22 0x20f44b98a6d006a) (w 0x11a41f5855d1086 0x112408484670a06 0x1cc4368883f1396 0x1ae424f8691004a))) (q (q (w 0x20e444141058112 0x15740828cf506fa 0x11a41f5883d12e6 0x112408484670a06) (w 0x1cc4368883f1396 0x1ae424f8691004a 0x21f40fd8286820b 0xa1c45c4109911a)) (q (w 0x42403882b311f6 0x1b4441f89cb0112 0x1ae424f86910e56 0x23cc012856f020a) (w 0x34e0a980d280e3 0x1c446e41498306 0xff4153808080e3 0xd140a4817f06d2)))) (q (q (q (w 0xaf447d40d381a6 0x54e63889028293 0x15bc03881498292 0x23cc0448105004a) (w 0x99c6a4407191ba 0x42406887450f52 0x103442180350162 0x120c36c89930e26)) (q (w 0x1cac368883d12e6 0x1ae424f8691004a 0x41c44140d18892 0x94395884301a2) (w 0x227c0f2815281a3 0x34444188fb019e 0x3460448071020a 0x27c41b85e10b85))) (q (q (w 0x1c4c6268d4105de 0x1eca04fc6d91326 0x197c06088370bc2 0xd4348833f0216) (w 0x10343cd87ab04de 0x25cc24189930e26 0x27c22486b9093e 0x120c389840d0f36)) (q (w 0x25e44b9899308d2 0x20f428d85091396 0x1b445658843107e 0x112439586d9132a) (w 0x9424f86b90d22 0x22408281488213 0x41603880d10212 0x1ab419088211411))))) (q (q (q (q (w 0xc844fa875a8293 0x14044e584691206 0x41c4b38a990fda 0x1a4422481051106) (w 0x224012849f0d72 0x23cc03880d10212 0x265c461407191ba 0x26bc14340d189e2)) (q (w 0x147c1088898820b 0x3444d681050dfa 0x117c1658c3503fe 0x1436784490902) (w 0x1b4441f89cb135e 0x41635c849f0d22 0x26a444c82871151 0x26bc08282ff063e))) (q (q (w 0x942ae856f0e56 0x4261438226820b 0x7fc068816b98e2 0x1b3c240845f0596) (w 0x15bc4d7870f000a 0x34608280250aba 0x5b628e874d0751 0x34419081091281)) (q (w 0x1c3c24080c5020a 0x942ae856f135e 0x4260c5883681a3 0x1cac3ab846b0209) (w 0x230a068c0d1004a 0x15742b789af02fa 0x12040b54105804a 0x15742b789af0e1e)))) (q (q (q (w 0x4120b5c0d1004a 0x15740b589410642 0x1c404480d1004a 0x16408a813c81a3) (w 0x45608881a8820b 0x32e06a80cb02d9 0x34646e80d111e5 0x33341b9829b0689)) (q (w 0xc5c4f0881882d7 0x61a0b6c16b064a 0x23ec0ef87311572 0x1c4044802503d6) (w 0x1ab4103417181a2 0x2d444c98d331162 0x1404289883d0206 0x61c04386d11086))) (q (q (w 0x120422f859d0e62 0x127c35c86910d9e 0x8b41b44087804a 0xe7c529417f8596) (w 0x26a441a89e90a12 0x9bc0bf82ff063e 0x5042418d3d081a 0x2a544b98993027a)) (q (w 0xccc41f883d0206 0x1b644ca86d11086 0x1ae434884490e56 0x5c40438025093e) (w 0x54c044807101a2 0x5c4138808902e2 0x237447980710112 0x21e106823280e3))))))) (q (q (q (q (q (q (w 0x1c2068c37d1a05 0x2cc3a141538e96 0xc0468785c9106e 0x1a4400b84610f6e) (w 0x5e3cd86d90e66 0x8ac687837b0c25 0x1ae42248461002e 0x2a543cd882b12f2)) (q (w 0x1b64348849f0e66 0x23ec4d688f4802f 0xd6c4b987770167 0x36a0b8c55d0ade) (w 0x5c4058810f0002 0x112400b84630a3e 0x15bc04489cb107a 0x1dac3b1856b0ace))) (q (q (w 0x20fc0a981251a96 0x9403887330da2 0x6348849f0d72 0xef43ff83a51525) (w 0xd6c059849f0892 0x321c05d8384802f 0x1d5c1ad80170206 0x120422f800108d2)) (q (w 0x20fc4e586cf0892 0x1ccc368883d12e6 0x1ae424f869100e2 0x224012856f0aba) (w 0x318c481400182a6 0x20fc4e58449113e 0x1ae424f86910da2 0x122401683c6802f)))) (q (q (q (w 0x1f1441e89730742 0x75c059402d908a 0xb4059c8fb1172 0x112423080170a3a) (w 0x1a4403887330da2 0x15bc2ae86b9093e 0x54c04480250ad6 0xef41c240018002)) (q (w 0x42318089005b 0x1ccc368883f1396 0x112435c802500e2 0x1574059849f0d22) (w 0x2240a980250ade 0x4f411a88fe8003 0x200400780610be2 0x22e454981d7020a))) (q (q (w 0x2cc22483bd11f6 0x272c224800108d2 0x1b4441e8973107e 0x127c34880710e66) (w 0x942b7855d0d72 0x11a2000c08902a6 0x272c22480c5005a 0x1ae439986d1107e)) (q (w 0x2fca059c691093e 0x3c0eb806909be 0x2cc47d88b911ea 0x1c400080df01de) (w 0x224012856f0aba 0x99c5b8400182a6 0x265408783370ece 0x2d5441f87af0db2))))) (q (q (q (q (w 0x112424180351326 0x1a44368883d12e6 0x1ccc42186b9093e 0x35400b40db804a) (w 0x120c01a800706fa 0x33d442180b101b6 0x1b4441e89730892 0x1ae424f86910e66)) (q (w 0x1c40008125004a 0x1d9459f8522802f 0x1b7c06880cb08c6 0x272c00b82fb0672) (w 0x21143e28993107e 0x2c406d8483006a 0x25cc2248cf51086 0x1a4439986d1107a))) (q (q (w 0x49401286b9093e 0xfb200bc0710002 0x43c21682fb13e6 0x6b4008801514ae) (w 0x1d94230876b0286 0x90c5f584e5190e 0x2c400b859d185a 0x25bc367848108be)) (q (w 0x21144048993107e 0x210c24180350206 0xef404481250002 0x20f44b9844919ea) (w 0x1a4403887330da2 0x4601286b9093e 0x112436c85090211 0x3a00bc6b90d22)))) (q (q (q (w 0x75c09e810500c2 0x40c00380af1172 0x4c2914007824a 0x1c3d783390216) (w 0x2702003c03511f6 0xefc003859d08e6 0x2b2c23483eb06fa 0x1b3c240845f0022)) (q (w 0x20244c9883f1396 0x25cc2248483108a 0x127c34886d1107a 0x442181030d72) (w 0x22401280710e66 0x460598024800f 0x1a009cc2d113d 0x1e04480710022))) (q (q (w 0x4647d80bb11e9 0x210c00381030112 0x9403887330002 0xbfc61a88fc815f) (w 0x174c04e80b386be 0x53c21786610326 0x1dcc3ec82fb0672 0x1d9c5f58797021e)) (q (w 0x544e08799080a 0x321c3b28461035a 0x30b4121850f0a06 0x117c05880af0b3a) (w 0x1df43b886cf0902 0x202441f896f108e 0x40c4c98b55108a 0x25cc2248483006a)))))) (q (q (q (q (q (w 0x127c34886d1107a 0x1ccc00088430d72 0x224092802500e2 0x40c0084015800e) (w 0x253c123835e8023 0x170438c862902ea 0x1c4410b8754813b 0x1704336809d066e)) (q (w 0x25bc0878003016e 0x2ca001c50307d6 0x1c6404e8629129e 0x1e1c3d980030672) (w 0x27043cc84050ece 0x16742818c87035a 0x2b2c23483eb0022 0x1b3c240845f002a))) (q (q (w 0x272c4238771000a 0x202440f883f12de 0x40c4c98b55108a 0x25cc2248483006a) (w 0x127c34886d1107a 0x1ccc00088430d72 0x224092802500e2 0x329c47a4003800e)) (q (w 0x23ec45c81d70023 0x246c3568bd2802b 0xbe0a284df005e 0xbc0f4860710dd) (w 0xd7c14688fb07da 0x1ecc1c18175060a 0x2d4c20681b30e9a 0x1b5c36f87190a46)))) (q (q (q (w 0x1ebc17d83390216 0x2d544238771002a 0x120c01a81031326 0x1b4441e89730892) (w 0x210c35c849f0d22 0xfac28080250e66 0x3ac56584690026 0x272c0038003018a)) (q (w 0x2244228809107e 0x1ccc36884490002 0x127c348802500e2 0x646e81530d72) (w 0x2001c16d11e5 0x10d42dd400785b6 0x30415880168027 0xaa4544401586f6))) (q (q (w 0x15bc45c82db11e6 0x20fc4e58a1d113e 0x1a44012872b0da2 0x1124000849f0d72) (w 0x1c0eb8002802f 0x22e447d80171206 0x19cc012856f0aba 0xe00288d10002)) (q (w 0x33406c874504cd 0x23ea003c46908c6 0xa2c44182190022 0xc2c08386f70c22) (w 0x27c16d8a33067e 0x1e5c3cd80150f4e 0x25e408185090a22 0x9bc50e86d9152a))))) (q (q (q (q (w 0x264c69e840d000e 0x272c4b98483006a 0x1a4424f86b90e56 0x36453040078892) (w 0x119c65b8c4d019a 0xd41378007106a 0x25cc4c984831a7a 0x20fc41e89cb12f2)) (q (w 0x1b644ca86d11086 0x1ae434884490e56 0xc0008025093e 0x460c088a8800f) (w 0x6141ff82610101 0x194479818f1a62 0x140409e82db00c2 0x31406b889f03c2))) (q (q (w 0x20fc08189cb08d2 0x1a4422486d11086 0xc000849f0d72 0x26fa00ac0071206) (w 0x23d444f80d7046e 0x7ac15489e7148a 0x9400a873311e6 0x240c28080030002)) (q (w 0x77c6434015800e 0x11a41f280c511e6 0x40c4e589731012 0x227c41f883d108a) (w 0x1cc428986d11086 0x117c092801511f6 0x1a4436784490902 0x4012849f0d72)))) (q (q (q (w 0x5600086730006 0x241c4908c431145 0x172c0168014802f 0x23cc6218902802b) (w 0x19940c687c8805b 0x33d43e880d116a6 0x264c066846306ee 0x25cc24180351956)) (q (w 0x127c34884670d72 0x44643402f8892 0x61c08180c501ae 0x120422f88431596) (w 0x1e0a008c0010d9e 0xbc47a801103c2 0x227c24180350392 0x31406b89cb12e6))) (q (q (w 0x2b2c41f883d0206 0x9434886d11086 0x5417088830006 0x112435c849f0002) (w 0x23d411b84828023 0x119c3ef860712e6 0x1ccc016889f01ae 0x5417088830022)) (q (w 0x1ae43488449000e 0xc0008025093e 0xf12000c00511a2 0x2e3c1b7400387ce) (w 0x1e0ed8286800b 0x282008c22f028d 0x961378015849a 0xc7c4b18a0701a5)))))))) (q (q (q (q (q (q (q (w 0xbe02383c6805b 0x1c615482290e4d 0x1b94040c61d07c5 0x27631c86508113) (w 0x2cf204fc58907c5 0xcac3ba40a180ae 0x2ce0008900815f 0x2ca05bc3451999)) (q (w 0x17cc47f40bb8c0a 0x32e27089d08183 0x1a6c4c18a1712c1 0x3661cf8aa481a7) (w 0x275a06dc32b01a5 0x41616782cb056a 0x221a050c29d0141 0x2bac23141098c06))) (q (q (w 0x43e1a68cec8217 0x53e34d8b5908c5 0x36a0a9c61f19d1 0x13dc2a440db81d6) (w 0x42e1bd810a82db 0x5c6294853907c5 0x2c0c3f689cb1935 0x127434f84490ffe)) (q (w 0x174a0bfc5c106f6 0x25bc3368469057e 0x10ba0c0c69f1396 0x11244d34183838e) (w 0x62e17f8b1a830f 0xb0a0c8c6bf11fd 0xc541b94193862a 0x77c0c941a983be)))) (q (q (q (w 0xd2c14783708327 0x1c5a0c9c1df0326 0x24405541b38cc2 0x74621283c48393) (w 0x12aa0e9c61f0481 0x5ac1928317068a 0xa3c12a416b83aa 0x265c07480a283f7)) (q (w 0x13842de40a380ca 0x272c4b7814e840f 0x1ffc0bf87ed0dae 0x17041bd86bf0892) (w 0x60436b814e82ff 0x4f20a7c9cb12de 0x53c08187bf005e 0x11242e0837b02fe))) (q (q (w 0xdec0a7402f873e 0x33ac482414f8b82 0x1a7c0fc8aac82ff 0x8362168b1e8303) (w 0x8462f985fb1289 0x1fb210bc4e311e9 0x11241a4895d029e 0x1af42ae8ae50d42)) (q (w 0x63c66d42198182 0x1a8433c88fb113e 0x89c06588fa844f 0x86644180d70432) (w 0x1124468818115c9 0x181406082190692 0x89e31089688433 0xef451a803b09cd))))) (q (q (q (q (w 0x117c43f88970212 0x86430286a10902 0x8ae32482568453 0x138c49188a3148a) (w 0x19344d5422d93a2 0x22cc2718327148a 0x1bbc11686c11246 0x17ec4a5422d8d42)) (q (w 0x254435f802f046b 0x31445981df0be6 0x8de35080d7045a 0x18342808cd90fa9) (w 0x90e1bd89d51346 0x262c4b4863b0e45 0x1b8c1928327115a 0x95e2f988d484ab))) (q (q (w 0x1a8412b82430421 0x834432424384aa 0xf0c0ef81e70f7e 0xbc1bd814f11a2) (w 0x31415d86a10892 0x2912017c6bf01ae 0x956455814f8c9a 0x284a12bc1df17ed)) (q (w 0x95c2a4896909ee 0x330c4d182550c42 0x95606586a113aa 0x95419385fb1155) (w 0x117c11b8243005e 0x181406b822d0892 0x13dc320402f93ca 0x275466189a30a92)))) (q (q (q (w 0x304c11bc6e30d42 0x274406584e31246 0x8b40b386a108be 0x60411a422d93ca) (w 0x112446d85f312a2 0x53c11b4181845a 0x53e06586a113aa 0xbc0c0845f182a)) (q (w 0x86411489e50c0a 0x1c8c20f8a12805f 0xbc47941818dc6 0x85e10b89d0805f) (w 0xc8410cc60311c1 0x8b65838b608453 0x2d8410c42358cf2 0x8a410b8679160e))) (q (q (w 0x42601786050212 0x12544e885b309cd 0x22041908af70292 0x34e1bd80d2842f) (w 0x8662f9821111d6 0x25bc55481f70449 0x1a6c2e087ed0fe2 0x239c4748a9114da)) (q (w 0xe7c1de8449119e 0x89406988fc844b 0x86606584490432 0xb2c62e85d90ed1) (w 0x17ec10c42298d42 0x34c114894a8433 0x34e224821911e2 0x86611285f311d5)))))) (q (q (q (q (q (w 0x34c19088f10bf6 0x2a4467b40d38196 0x266a112c3bd11d2 0x23ac28082250b8e) (w 0x12543828707119e 0x1b0c33c86a10dde 0xc8446e40d381a6 0x117c10b80d3044b)) (q (w 0x2c3a069c3bd0902 0x17ec19087c30b66 0xef424089d109ce 0x85e4408321046a) (w 0x17ec3e1821911e1 0x32e4e880cb0272 0x2a444678cf711d5 0x2c1c1de8b6111d2))) (q (q (w 0x19e435087070a02 0x85c11280cb0d86 0x181422f810901a6 0x1b040a740cb805e) (w 0x1b040648c1308be 0x1a8437780cb0e1e 0x2342017c8f3005e 0x2ec436a40c985ba)) (q (w 0x494350848108be 0x1814018859d005e 0xbc30280c88197 0x2374190822c805f) (w 0xbc06586790c0a 0x32e1908b60805f 0x23ca069c8150ba1 0x1afc2f2402f805e)))) (q (q (q (w 0x332409087c28213 0x53e19081eb09c2 0x85e382852506d5 0x8666678b4713a9) (w 0x1692017c02f0165 0xb7c4684229885a 0x5cc03a8072845b 0xc944b4838080e7)) (q (w 0xd1400240759316 0x5ce0fd836e800b 0x2e3a0fdc3210495 0xd3c120423596f6) (w 0x90e14c8580846f 0x234446e82d7005d 0x95635f8abc8497 0x50212bc6d70e05))) (q (q (w 0x1614516426189ca 0x9c62618d1484cf 0x344a143c4cf1959 0x1ad469e428b8992) (w 0xa463468d0e851b 0x32da158c58f16f9 0x129c5fc42b38d32 0xafe35f8cfe857b)) (q (w 0x34a2161c6a517f9 0x1a5c3a842d78d76 0xbe635883cc85df 0x61a180c6bf079d) (w 0x1cb42f441878936 0xc2639b8d26860b 0x28a185c6bf074d 0x11bc14140a3839a))))) (q (q (q (q (w 0x309c30183928507 0x19ec23a83f90bae 0x19e429a870309aa 0x28219bc6a115c6) (w 0xdec67b40a1839a 0xd660f38cde867b 0xb208ac0dd0229 0xdec57d402d839e)) (q (w 0xd76171888286b7 0x2b921afc8d1005e 0x1b9c0e94381867a 0x235a0e9c7070916) (w 0xbe01783570fc2 0xd7c250849b1119 0x126c24e891886bf 0xcf406d8ab88707))) (q (q (w 0x23d447f88fd1526 0x17cc2fd88d10892 0xe0c12588fb0706 0xba06dc35f0c06) (w 0xbe06d893f0936 0x36e356831915f9 0xbe05d8d11005d 0x2ee3568a630209)) (q (w 0x902017c001005d 0x4163568a631662 0x92e296853f07c5 0x612011c02308ed) (w 0x242207bc07701ee 0x1b7c27a418585b6 0xe4a1afc567089e 0x39455f438587e2)))) (q (q (q (w 0xe8618b8b8e81cb 0xf8a03ac0750431 0x16445354219871a 0xf741ef8592871b) (w 0x20c3e98be2874b 0x135c29a89e70b7e 0x1b9c30f8004874f 0x23da002c7070916)) (q (w 0x129448043a9805e 0x1c041b3809c877f 0x180c1df43c39316 0x268a1e6c4a311ea) (w 0x18d44c583e30a5a 0xdaa1e7c6ab0c6e 0x1c9a1f2c9d5168e 0x92c2c489a313f6))) (q (q (w 0x313c5d686ab07c6 0xaa41f243e7869a 0x1c0460685a487db 0x323c2c943f18a02) (w 0x1c9c296870107eb 0x277c3038bb687ff 0xffc64b898908ea 0x262c5a686370cf6)) (q (w 0xaa431583e506c6 0x1674240822d0d56 0x240439e88f307ce 0x150c0e7800487cb) (w 0xedc48040058d56 0x1cd448843e587ca 0x1cc4489441f92aa 0x36220fc41f0e7a))))))) (q (q (q (q (q (q (w 0x21ac4ed85c1085a 0x18341ba88ff11fa 0xffc6468c9708fa 0x120432286370cf6) (w 0x1a4c2ce86ab005e 0xc5c4f089691316 0xc94315813903ce 0x8b435583ed0ce6)) (q (w 0x24041f386ab00ea 0x24041db83e5079a 0x1d439e88f280eb 0x125446e40759202) (w 0x23741ec8b6081b3 0x17721dbc6e3160e 0x14b430f83b712d2 0x120411289a313aa))) (q (q (w 0x1d41dbc59d0d56 0x1cf44798731120a 0x1a040fe82cc87b3 0xaa45018217068a) (w 0xf9c48243e58642 0x313a1f6c3d90e62 0x14b45bf83e3069e 0x2eb418d85cd0dba)) (q (w 0xfb446f841f0dc6 0x1d603a873d07b2 0x240218dcb610301 0xe4046407580ea) (w 0x8ec11e8354869f 0xc944b48b4c87b3 0x25a42c98ade87db 0x33a44d1861f0a5a)))) (q (q (q (w 0xffe36086ab07da 0x1b041f6815312d1 0x12041ff818102a7 0x60603a86c10b3a) (w 0x1d4302891711e5 0xb6444043ff8302 0x1d40c08cd507fe 0x8ec11e83528303)) (q (w 0x3074627809e85b3 0x2eb437186ab195e 0xe3204fc6c118a2 0x27c29683e30c6a) (w 0x27e0c08075175a 0x309c0c0cbb708e9 0x1c121a9c6ab0e06 0x10943a9438d9836))) (q (q (w 0x79c1e183f110d6 0x6d41cf83710c72 0x234447a8b8f1316 0x22e41f1818f11fe) (w 0x19e41ab838d062e 0x1ca1c6c48109f2 0x21ac40680c50ef2 0xe4c21c83f1034e)) (q (w 0x2aac58c82650502 0x1c041b183611316 0xf8c201850105fe 0x19e41a9853f0fa6) (w 0x2b0444f81b50c06 0x1ce26e8c550cf6 0x79c404822910d5 0x19343798373103a))))) (q (q (q (q (w 0x6d403987050c1a 0x234447a869d03f2 0x22e447e88ff113e 0x17cc24084f9071a) (w 0x140456087d30d56 0x19e433d83530a7e 0x1ce26e860318aa 0xd144c580950349)) (q (w 0xc5c0b28997001e 0xe4c65a8be7064a 0x14fc03981d51556 0x17ec3e98ac106a6) (w 0x315430186790cf6 0x220a039c6ab09ba 0x2374039c0730192 0x25604f8075079a))) (q (q (w 0x25447987351209 0x2aa45ad4095813e 0x32448b8884813f 0x1aac2a18c488193) (w 0x1d4302809482cb 0x1b046088882812b 0x302a0d2c2c3112e 0x24140d28ab30d82)) (q (w 0x32a0d2c075012a 0x32e19086d50242 0x187c32580a703e1 0x84382821716fe) (w 0xdac62e82cb0d02 0x36c5878b8f08e2 0x32c16188250f86 0x23cc2fd86ab0642)))) (q (q (q (w 0x16740d287350043 0x1d4302809500ea 0x24fc16f88d280eb 0x7ac1d3409591ce) (w 0x32e1708897014f 0x252090c4a91231 0xf8a04acd1100ea 0x26dc5c9852d0636)) (q (w 0x24320d2cbad0642 0x234c0d2821785ca 0x3cc52f41a5927e 0x2434174888d0453) (w 0x2540d289430e66 0xb9603a88d3127e 0x1a045e682e91119 0xc6e3558321160e))) (q (q (w 0x85a1a9c5910db9 0x24fc46982e50636 0x175204ac09500ea 0x19fc19086ab130a) (w 0x344404a42179412 0x74e4c581d2812b 0x23ea172c34d189d 0x3534393407580ea)) (q (w 0x74c5d686370696 0x308218dc6ab0a6a 0x2261908a090112 0x14d418d80cb11e2) (w 0xc6e1a58c368197 0x74c0658639120a 0x19ca065c6ab0a6a 0x1d41b0c8dd014e)))))) (q (q (q (q (q (w 0x22603a85350112 0xe3625684a9110d 0x1a3c2e080d315a9 0x23f447a88ff1172) (w 0x1a0416681f51106 0xd8419083e51412 0x1944303860d0bee 0x32c04484350c72)) (q (w 0xaa429a86ab03a6 0x240403a80a7012a 0x1f4c040847e8113 0x32e5d683e28103) (w 0xf8c2cd843d0b6d 0xe9c0eb87d30196 0x220c303853509ae 0xb8408640cb8902))) (q (q (w 0xe3a086c0cb01a7 0x31ec0af800b01ce 0x2eb409883e308aa 0x41411f88250d56) (w 0x2021b0c5350652 0x2d429a84d701e6 0x43430383611226 0x43639988f28103)) (q (w 0x1d8448940818102 0x14d426b885106c3 0xe3c0698882871f 0x1a1c41d839281a7) (w 0x135c61880f317aa 0xd3c1dd438f8a6a 0x7bc13f834f8846 0x15fc09887270026)))) (q (q (q (w 0x18e421a83e107ba 0x244a098c329020a 0xa4c2fb8131016a 0xe3c1948481020a) (w 0xf7429a80d3104a 0x20408680b58c0e 0x22404a80751202 0xf74049834e8103)) (q (w 0x17fc040408987c2 0x18f418d4081812a 0x25605c80fc8127 0x1d205cc44704a9) (w 0x1d61d48081066e 0x2222040c3290209 0x69447340d385c2 0x4161f383b681fb))) (q (q (w 0x3f6367822d01fa 0x4c66278353046d 0x23ca090c4a50241 0x1207ec95901fa) (w 0x29d40b24005864e 0x79c0c7889f06de 0x1f0a0b2cb6310d6 0x3cc10b81a598d6)) (q (w 0x19fc07d8180846f 0x1aac50482170916 0x8dc47941818642 0xc6e0de889e842f) (w 0x22120c0c1a50301 0x85c275818105d2 0x25bc367848111ba 0x1b444228809107e))))) (q (q (q (q (w 0x1a3c482855d11a2 0x1ae409080fd045a 0x16aa07ec8fb00ea 0x3f20c0c4290a2e) (w 0x72207ec8fd12b2 0x237a0d2c2ad00ce 0x7261168905020a 0xaec482810511e5)) (q (w 0x6d445c41058392 0x6f444c416582ca 0x22dc11b887c8393 0x75456c81d2842f) (w 0x20940e443378d56 0x21a20e4c8b7042e 0xf8c21281bf034a 0x14b429f85a3113a))) (q (q (w 0x8dc19b85010a86 0x8dc46e41a5835a 0x7240dc8164842f 0x5960e481b71106) (w 0x85c07a8321161d 0x22020dcc5a70a02 0x6b40b287c3034a 0x8b417488f30372)) (q (w 0x264c40481050aba 0x20fc41e884512de 0x1d434788d10da2 0x23f407e86b90d9e) (w 0x239a07ec95911f6 0x12b4446822d0452 0x2432082c0fd094a 0x3f4252810512b2)))) (q (q (q (w 0x2a412e801881fb 0x1b3c1908ad08033 0xccc19640a991a2 0x2342082c36b0b4e) (w 0x2f34441416595a2 0x2a4583868102ca 0x1b3c46882e90d56 0x3f436788d10fc2)) (q (w 0x3f614c82408153 0x63a0b2c34d1a6d 0x136c58041a5836a 0xcc24241b9979a) (w 0x72612a839f0cce 0x2a210bc96b04a9 0x9fc4c542298b3a 0x79c055837306e2))) (q (q (w 0xa661538065046f 0xd5c0d2816b1171 0x69463c8044834b 0x23fa0d2c1ad02d6) (w 0x28c62b41c98392 0xaa452281a48147 0x22e4051886a834b 0x1a3c014890e865b)) (q (w 0xa6443543379292 0x8a4479842d084a 0x1b4442288090b52 0x167435c8075066e) (w 0x72214cc229094a 0x88c1ed878b0bee 0x1ae40e4c81f12e6 0x16a421387eb0452))))))))) (q (q (q (q (q (q (q (q (w 0x18ba19bc075094a 0x7dc430810905f6 0x25144ae87f114e6 0x9943cb85f7105a) (w 0x252434780f30176 0x1b4432986550cae 0x8a435c8337107a 0x16a421387eb0532)) (q (w 0x227a084c075094a 0x42428388dd104a 0x12942d3829905b6 0xcb444f410980ea) (w 0xbc0e4850711c6 0x20f409a41c98a02 0x109c21681090392 0x1d42d485a70fd6))) (q (q (w 0xb6c11484a50d72 0x1ae403a827d0532 0x6944794109894a 0x21a20d2c1090452) (w 0x150c41288b70146 0x71c16d88e3113e 0x4240d281bb0382 0x8a2051c229005e)) (q (w 0x85a051c0a30bfe 0x8a2084c9731326 0x2eea051c0a30b96 0xafc3d8879704da) (w 0x22e40b588f2834b 0xb6c051855f0452 0x23744f780ba82d7 0x5ac01788b90dba)))) (q (q (q (w 0x8a405185530abe 0x28e051855d120a 0x237417080bb9106 0x8a4173827482d7) (w 0x2220e4c16b0176 0xa0430e83e30c0e 0x74c194848b0dca 0xc8450182a91412)) (q (w 0x14042ff82828113 0xccc3ac84250112 0x280c2ca8abb03e2 0xc841f289e3104a) (w 0x1d4240890511e6 0x8a4252859d0d56 0x177c0b580bb0146 0x22605d82e70392))) (q (q (w 0x157417382751209 0x2ec114816b0112 0x28e17388f28113 0x22447f85f70451) (w 0x2841a281728113 0x150c07b80e5001e 0x227c0c788b910d6 0x6b411486ab11e6)) (q (w 0x70c0db81bd038a 0x2a2044c0bb0112 0x198c12a40a19a22 0x264c4b982fb0ade) (w 0x2ee22a81548153 0x23ca044c08911f5 0x3960448883014e 0x261a07bc27511b9))))) (q (q (q (q (w 0x22e447a81558ade 0x241446e80071576 0xb8403a868f01ee 0x23f404480a101ca) (w 0x1e47980a10c0e 0x238205ac0b50195 0x1c0c30e8607071e 0x2a417d82db0dae)) (q (w 0x264c29a86ab00ea 0x1c05088b9107a 0x1d409a83a703ae 0x12a42e540a98d72) (w 0x2d444180a10152 0x22400383570142 0x2a6026837e8113 0x1e00382e70111))) (q (q (w 0x2261cf84510e91 0x23fc00385ff0141 0x2d611f8080800f 0x1e05085f7000d) (w 0x28649f84a3123d 0x1ca065c91711b9 0x23d40bf84a30e1e 0x137447988fb11ba)) (q (w 0x2ada065c0cb0c16 0x2eb436083cf02a6 0x223444384a300e6 0x3d446882dd0192) (w 0x222039c8dd0196 0x1ca044c973103e 0x1c48040739a22 0x32416188828193)))) (q (q (q (w 0x2ac401040cb80e6 0x344403980cb0192 0x842f980c88043 0x114c261848c8043) (w 0x3263028d1080e7 0x25ea065c6750919 0x199c24140e5861a 0x16a207acbb9080e)) (q (w 0x2b9c40c40f7838e 0x1e7209acaf902fa 0x5dc0af415384f6 0x5ae0ca80bd05e6) (w 0x26ca0b9c4410fa5 0x5cc496417f8a52 0x17043068aa4831f 0x1c0c4a6869b06f6))) (q (q (w 0x19bc3658399128e 0x324c24784b717ae 0x28bc0bf8195123e 0x63c22f802f126e) (w 0x16dc21286e51126 0x63e29485b903ae 0x1b9429486a10eb9 0x14a42db818f0387)) (q (w 0x22241738908831f 0x222a0e3c02f000e 0xa1412041c985ce 0x324c24786cb1a3a) (w 0x72448541d387c2 0x193c32181d30393 0x6540cc819702fe 0x75c0c781c702ba)))))) (q (q (q (q (q (w 0x97c2db85b903b6 0x1b9429487030e0e 0x57451781c882bb 0x76c0eb818f038e) (w 0x7220aec5290b72 0x19d427f81950922 0x63c0e3815d0cde 0x16e437281db03ae)) (q (w 0x341dc415d8a52 0xbcc0b5815f091e 0x63e02083b882d7 0x5ac383866f1a31) (w 0x241c53f83c482d7 0x1b4442287c51026 0x4341b041958d22 0x23d425a86ed032a))) (q (q (w 0x2f41cc815f016a 0x1b2c5898c93091a 0x109422c8a2f02d6 0x2f5c0f08c2902ba) (w 0x1b941f085b70b72 0xbc47c817f0a52 0x19bc5c08c92816b 0x116451781770e0e)) (q (w 0x1b940ab815d0b72 0xbc0e4410d8a52 0x5742dc81ef021a 0x14a42db8443016a) (w 0x12e425a888682ef 0x10405e811e832b 0x28bc0b586cb1926 0xf8444580bd88b2)))) (q (q (q (w 0x1b940bf802f02ba 0x14a42dc817703ca 0xf8405e4197816a 0x16e40f2815d0dca) (w 0xb8447240bd8a52 0x5dc5048197017a 0x2d401785290dca 0x2f40f740b582fe)) (q (w 0x14a42db85b90886 0x24da05ec10d02ba 0x14a42db80bd0386 0x16dc22080b5005e) (w 0x32449b40bd8a52 0x28bc577816a8193 0x7840bf80c908b2 0xf8401780b5017a))) (q (q (w 0x57429485b90dca 0x16dc0b988f6816b 0x2fb205ac0b50a52 0xdec5a040bd864a) (w 0x43620d86508193 0x29720aec6b51275 0x10441f1416b8d92 0xee40a583e282e7)) (q (w 0x21c2fb8101025e 0x8ec63884cd014e 0x34441478a4502a6 0x10f4652408783d6) (w 0x2162043c0870a72 0x1334043814117fe 0x32cc670408783d6 0x7ac1478153010e))))) (q (q (q (q (w 0x2d2043cd11099a 0x262c4f140a78aea 0x21e68881eb010e 0x21a05ac66f0195) (w 0x21e26681eb0e3a 0x21c065c6071a21 0x4be33c8b1c810f 0x254a0a5c009023d)) (q (w 0x2ea0a9c0750e5a 0xc941a240bb8a5e 0x19f4343848c82ef 0x65e25a8bde82ff) (w 0x12120ccc3a911f1 0x70e4b98ad71646 0x71e0f2831506d9 0x726227856704a9))) (q (q (w 0x74e0178007124d 0xa0f7c4cd0b79 0x15f40b5400387d6 0x8a61ce83c4842f) (w 0x34e2136c40b13f1 0x10441dc40cd819a 0x9f6299843a84eb 0x7ba14cc81b08cd)) (q (w 0x14dc23b41ef8afa 0xbee2be879485bb 0xa62194c5270b71 0x28a42e742998d22) (w 0xdb2196c6670a02 0x130c23a433795a6 0xd4e3588474869f 0xdb208fcb33023d)))) (q (q (q (w 0x135c16e425184a2 0x8ec1a5832e85bb 0x194c085436185e2 0x11ea085c6630cc2) (w 0x3cc600436f81e2 0xe3e28f8b9a86ff 0xb2c62c85db034d 0x272423141a78d4e)) (q (w 0xe4e34d89cb12de 0x13402486bf0111 0x1363b6812a8093 0x8a044ccf908f5) (w 0x161c6494023804e 0x1acc5cc8c9c873b 0x149c2998172874f 0x50a0b9c5b90b7a))) (q (q (w 0x14bc1f143b79482 0xec457643bb8a82 0x1ac45d143c38d96 0xf3e2998c60879b) (w 0x8721e6c4570799 0x45210ec68d0a32 0x6fc10e41158396 0x2bf45c7421d8e6e)) (q (w 0xdbe1c5836e87b7 0x216a16ec0ed05b9 0x2ffc0a38479003e 0xb760f0853705ba) (w 0x124a1c5cb891465 0x15745c243e78226 0x238c23c43eb8e5a 0xfc622f85010a32))))))) (q (q (q (q (q (q (w 0xf8a1ffc52707c5 0x2545bb442f8872 0x78e0f18b9c812b 0x10ee2ba843517c5) (w 0xffa221c5b90b7e 0x130c221871d079e 0xe8e1d183c687ff 0x144434b84491399)) (q (w 0x77c4b681a8878f 0x73c3cf817c8353 0x18c430544439512 0xa5c4c5823488af) (w 0x87625d821c846b 0x11865de8c7f0771 0x118e22984c90919 0x26044b844698d96))) (q (q (w 0xa6220ac4150822 0xf746514299949a 0x11be04883e288d7 0x5aa239c2ad0cd1) (w 0x32520b5c6350b16 0x272c5158a8b0cba 0x12ec2d38805100e 0x125c099848c88eb)) (q (w 0x158421385a288fb 0x1bd4012828c8913 0x20f417689791326 0x1b444ca8835107e) (w 0x1c6a012c6b50db2 0xed461f44918d92 0x3c60788aa6876b 0x2b224ac0591a21)))) (q (q (q (w 0x46a24fc1e7055a 0x6f4012415982b2 0x129e2b28c6c8943 0x20242d381c50941) (w 0x12fc34686d1108a 0xcfa0e2c7310d6a 0x9bc62689f9060e 0x1eac36c87171752)) (q (w 0x14640e243078f36 0xcfe3468d20838b 0x1c94657828114b9 0x109c2b144a18dc6) (w 0x135635584a08957 0x392278c27f0135 0x1b6428c872d0d32 0x13d608b899c81cb))) (q (q (w 0x222207ac40501e9 0xf445f04405896e 0x5721e8cc530926 0x70465e415d91da) (w 0x120c33380328927 0xce40f8973090a 0x29da22ec45d1495 0xbc49b448388b2)) (q (w 0x14243af44b7925a 0xbb400a45038896 0x141e35b878c802b 0x334217dc6c905f5) (w 0x25e4001829107d2 0x1b4442287c5107e 0xe395868d0d6a 0x2820aec6cf02b9))))) (q (q (q (q (w 0x1ac44ff40a18242 0x56615c81588243 0x7ba15cc23d06b1 0x116c1f341ef83d6) (w 0xf9e2c5841486b3 0x6e219fc72b067d 0x1a6c06441b98d62 0x105634d8cc08193)) (q (w 0x1b420aec3a702b9 0x1afc07a43a78d1e 0xf1e24d83c681eb 0x124a1c9c37b0725) (w 0x14c02444938e76 0x142e28f889e8093 0x279a207c1eb081d 0x145e0f5840f09ee))) (q (q (w 0x24a2211c4350845 0x10a4696451d805e 0x14960778ce08a47 0xa342d181750c59) (w 0x280a294c737132a 0x3bc165453392d2 0x1b242be80408597 0x15062bd884a8a7f)) (q (w 0x102e205840d0519 0xa3620484070519 0x16f2194c5790651 0x2d2203c5b907e6) (w 0x25bc578418f831e 0x149c61844099396 0x74663445588aa 0x3c635880f301e2)))) (q (q (q (w 0x32522a1c6711729 0x3422b1c6b50e62 0x1194233844b089a 0x159e27c85a681a3) (w 0x10c6284851b0861 0xcfa284c0ed028d 0x25e44b78611048e 0x20d40b48024848f)) (q (w 0x28ac282835f0b4e 0x157425288451012 0x5a60ec8370804b 0x2d721afc8290ff9) (w 0xa9407e451b8736 0x63e33a818e81fb 0xce40dd85651831 0xf741f08546854b))) (q (q (w 0x109c1cd8a5a8a8f 0x155422789ce8ad7 0x7de0fb81a48af3 0x160634886b717b5) (w 0x1bd22c1c6770e15 0xfa628a85a307d2 0x2b4055807d08dd 0xf620e803c80fb)) (q (w 0xc84356823507b5 0x27d458742358552 0xabe2bf82ae87b7 0x30a220ec9fd11b9) (w 0x2a8c46e446f8aee 0x161e289892e8aff 0x90228ec0070a39 0x12a436842f585ea)))))) (q (q (q (q (q (w 0x4641da45918d72 0x16563fd88dc876b 0xdca2e1c05b17e5 0x119a2e3c321046a) (w 0x201425345c98a22 0x17462c7810e8b97 0xf1a2e9c27b0441 0x18fa1e3c72d0aba)) (q (w 0x55c50245d58502 0x16e20abc6e90b0a 0x324a2ebc1e50a6e 0x2b322edc6c90b0a) (w 0xbf22eec6b116be 0xbf61208969150a 0x24d22f0c4b117f5 0x182a2f1c6b90d6e))) (q (q (w 0xa622f2c6510c32 0x15944b245e9861a 0x14a40c485028bd7 0x265462685a707d2) (w 0x20f44c986d90aca 0xa4412688451012 0x1a44368883f12f2 0x62628884b10d6a)) (q (w 0x29ea2f8cb7f11b9 0x73c14b8b8f062a 0x17e634885e0862b 0x264c40483e90a51) (w 0x20f4422802512f2 0x1b441878303107e 0x1cc435a84a5106a 0x9628c86d90d1a)))) (q (q (q (w 0x20d2101c2030595 0x22920c5c9950316 0x24ca294c5110a32 0x14543c441d383a6) (w 0x121654184848c03 0x157c482810f1171 0x240a087c5530aba 0xc8617f8321170e)) (q (w 0x299a305c1bf01c9 0x1a5449446138cb2 0x128c2b546198d2e 0x112424d85c88ad7) (w 0x172601789030d2e 0x188a310c3bd0691 0x39c169462b84be 0xf0c51c42d3856e))) (q (q (w 0x17762ee88dc8787 0x18b610683930f7d 0x32e22c6c1170b19 0x317446e462f9012) (w 0x213c17f82ee8c77 0x1a1c3da463d8a22 0x8c663463f96ee 0x212011cb3901f6)) (q (w 0x21605580a504a6 0x29625984bd1229 0x156c1cd89750a35 0x2d4191818e84a7) (w 0xc8e2be818f8ce2 0x16dc2de81e10a9d 0x240a1cdc3e107ba 0x237228dc02f15c2))))) (q (q (q (q (w 0x754128431f863e 0x2372128c34d1416 0x341446e42c38586 0x190608b8c468b6f) (w 0x1c8432886d71539 0x191650888dc8c87 0x1cc428881891069 0xeac2c641898962)) (q (w 0x140e28189f88757 0xdb61b883a106d9 0x28c207cc0f911b9 0x31d439143a1887a) (w 0x14142bc443d8c6e 0x3ae07588dc8af3 0x11861f0858508c1 0x25ea15bc2b711b9))) (q (q (w 0x7ba2c6c6db0a0a 0x7f446e43e787ce 0xb3616688dc83fb 0x2372168c2d111b9) (w 0xc4c46e42cf859e 0xc7618e88dc8627 0x2372079c0f311b9 0x39c46e40df81be)) (q (w 0x3be07788dc81cf 0x237207dc0fb11b9 0x1ac446e46498d5a 0x193635788dc8c97) (w 0xcc20ffc1ff11b9 0xad446e43318576 0xc6618c88dc856b 0x2372100c20111b9)))) (q (q (q (w 0xaec1054205840a 0xb1e16388dc8417 0x2372164c2c911b9 0x269446e432b8656) (w 0x195652188dc8c9f 0x237232ccaf911b9 0x1a1446e465f948e 0x199e4b088dc8ccb)) (q (w 0x2372336c77b11b9 0x298c46e46858d16 0x1a6656d88dc8d17 0x237234ec2bb1475) (w 0x2bdc46e40e381c6 0x1a9e42788dc8d43 0x2372354c72911b9 0x2d1446e46ad987a))) (q (q (w 0x1ac65b688dc8d5f 0x2372158c2b111b9 0x166446e46c3971a 0xe261c488dc8b33) (w 0x2372363c9b711b9 0x302c46e46cd9696 0x23e04788dc8dab 0x237236dcbd111b9)) (q (w 0x2d7c46e46df9726 0x1b9e50488dc8dc3 0x237237bcc7311b9 0x331446e46fd97ea) (w 0x1c4e4c888dc8e23 0x237238ccc9f11b9 0x2e8446e47298fee 0x1cee4cc88dc8e73)))))))) (q (q (q (q (q (q (q (w 0x23723a1ca0d11b9 0x33cc46e42f985f2 0xa601488dc8e93 0x23723a6cc0911b9) (w 0x2e6c46e475197e2 0x1d5641288dc8ea7 0x2372162c2c511b9 0xaec08047579402)) (q (w 0x1d6668d88dc8203 0x2372184c30911b9 0x2bcc46e475b9aa2 0x1c603888dc8ebb) (w 0x2372386c70d11b9 0x92446e45cd8b9a 0xc4618888dc8493 0x23720a4c14911b9))) (q (q (w 0x2bc46e402d805a 0x53e0a788dc815f 0x237206dc0db11b9 0xf9446e437f86fe) (w 0x6e60dc88dc87cb 0x2372040c08111b9 0xd4c46e4135826a 0x69e0d388dc86a7)) (q (w 0x23721e6c3cd11b9 0xaec04a41218242 0xaee22a88dc812b 0x237222ac52511b9) (w 0xb2c46e45258a86 0x3c607888dc8597 0x23721c7c38f11b9 0x2ba446e45438b8e)))) (q (q (q (w 0xb4e16988dc8b8f 0x2372101c20311b9 0xf6c46e4235846a 0xc8619088dc87b7) (w 0x23723b0c7c111b9 0x18fc46e463d8c7a 0x8e01188dc8c7f 0x13c23b1c4cd08c1)) (q (w 0x4045ff41a18342 0x13c628f85e88203 0xa36146840b0791 0x2c2a205c51f0531) (w 0x183428080c9142e 0x2ea22f4c7050e0e 0x1d9639586b51342 0xa1227dc4fb02c5))) (q (q (w 0x8fc197836106ce 0xa1626b82dc847f 0xb7622984c51669 0x1072197cba5180d) (w 0x1614390436183ce 0x25a1b3c6c90dd2 0x32c610827118ca 0xbe0178902812f)) (q (w 0x2d605a817f05a1 0xb420bfc1e90ea1 0x11b20f4c66f0cfa 0x20a138c697061a) (w 0x20e1ee83e10a9e 0x15f40f783f31851 0x1c740b885be83df 0x133c08c813e88db))))) (q (q (q (q (w 0x5dc0be413f80b6 0x7a4175417786da 0x5f433d808882fb 0x1e821b6c0f31822) (w 0x3ac167454f8a76 0xad419b45bf8656 0x1d4615b82ce8e3b 0x4d23b3c0eb028d)) (q (w 0xc34481413583b6 0xfcc2a6430d913e 0x1dae69f88828ed3 0x1dc64a0872b1285) (w 0x1dc4398873712ad 0x1dce55d88f88ee3 0x923bac68d0de9 0x10b407b47778aba))) (q (q (w 0x1de60da8cbe81ef 0x342010c5fb0041 0x5da066c69f019a 0x26e4385417783aa) (w 0x2852385c6d70cc2 0x181c3b545398a72 0x52e005814a8ed7 0x10122bac57507c5)) (q (w 0x2452202c6cf096a 0xb3a0cac405032a 0xadc202c649044a 0x1df60ff82888ef7) (w 0x199a140c28106a9 0x272c1bd86a7065a 0x153c3f2432d92de 0x153e34d8c2306f6)))) (q (q (q (w 0xe9a333c01b1599 0x12ec4ca477f8952 0x2e5c47b47818aca 0x14a42c388b08f07) (w 0x1e1e55c88f68b0f 0x23dc3c4c00111f1 0x13340f58ce08f17 0xf741f085488f1b)) (q (w 0x5a614a816887c3 0xc7c18984fb0ded 0x1d0c32586e1001e 0x3cc26486410cca) (w 0x364112854c8a93 0xe43418c0709ee 0x2ffc0a18d2303d6 0xfdc26480f30232))) (q (q (w 0xdc2370c7430cca 0x1e34688478f971e 0x1e3647c80ef11f6 0x1b42808c0313c5) (w 0x26542a98ce70b72 0x1d34007479383d6 0xa223cac4cd03d6 0x1e5447d4799863e)) (q (w 0x1b9a3c6c8f90f1a 0x123c097846b02da 0x1b1c1fd89d4825f 0x23420b6c649044a) (w 0x149439143fb9406 0x1b1e15488d088d7 0xdca391c20111a1 0x12540a24795852e)))))) (q (q (q (q (q (w 0x23ec0f584cd0232 0x107224ac8f90f1a 0x3ac3cc478d83be 0x37c15b82d08f37) (w 0xbfc32682ce8f3b 0x2414184883511fa 0xd8406f82b70dda 0x1b4007878311ee)) (q (w 0x23d425d86ef0a92 0x8740df86128f3f 0x21ac294889f085a 0x1743cd82ff0cca) (w 0x1cdc00e865f003e 0x23d43cf84bb0d1a 0x184e06f800e837f 0x2a4c3a9865d19e1))) (q (q (w 0x1e7e47a868d11fa 0x168c06c86871619 0x227c40480eb0492 0x1adc2c0821d108a) (w 0x227a124c42d0e6e 0x1adc124821d063e 0x10b43cf85ef11fe 0x23d43c188f710d6)) (q (w 0x1b8402a803912b6 0x1cdc37781bf0232 0x26344824055808e 0x1adc44f81890bc2) (w 0x23fc0d681df1172 0x116c1d6874d0c82 0x3c47b86130226 0x1524267868d0e6e)))) (q (q (q (w 0x23e402a805b00c6 0x19742f04055892a 0xebc2478553139a 0x37c4f7800f0962) (w 0x133c0a180c501de 0x6fe18e820280c7 0x1adc2f085530e36 0x241436485f511fe)) (q (w 0x3c39c88f70312 0x6d403181130232 0x1cdc44f88b90a32 0x133c27a86550d1a) (w 0x18e02a849511f2 0x1b42101c6b711fd 0x272c51584670cba 0x3a124c805100e))) (q (q (w 0x2d5a068c0d10056 0x20fc2b1889f036a 0x23d421380d11396 0x27bc12485a70b46) (w 0x1a3439b88f90aa6 0x256c06f80ef018a 0x3ac079852900c6 0xd7c3ba4249892a)) (q (w 0xdf4331844d0e7e 0x25e423284671846 0xc3c346883f1396 0x107214cc7370532) (w 0x1bb45d3835f8272 0x227c14c86d10406 0x1a3447c802b0232 0x14a4062873701de))))) (q (q (q (q (w 0x23d424a80eb01e6 0x1254079895b0e26 0x18c079824911ee 0xa6637088f68493) (w 0x12ec39283211209 0x23d40f485251172 0x17742a4802706c6 0x6b426486650532)) (q (w 0x51c5b383f109ee 0x1324229865509ea 0x167447b864b0e86 0x154214cc68d0dde) (w 0x1cdc0d681e71722 0x81422b437d8d1a 0xc7415182890c86 0x154c2128491075b))) (q (q (w 0x10740d685a70b56 0x202441f89790d92 0x1e7a1d7c511108a 0x21ac21680510bde) (w 0x1adc47a88ff06c2 0x1cdc36783af0da2 0xa6428884b10d1a 0x75468b43af91a2)) (q (w 0x6260c488b8889b 0xa641d7844d120a 0x23e402a80630492 0x159423a4055892a) (w 0x22e447e87870e62 0x18e22f88f5120a 0x22ac46285130ef1 0x12c42ce893d1296)))) (q (q (q (w 0x125402280628493 0x18e02a890302ee 0xa6607581df0d41 0x18e02a890300c6) (w 0x17bc1f982810bc9 0xf6c3f1836b03aa 0x8d430b854316f6 0x12542ce80630532)) (q (w 0x240c11286490d9e 0x228a031c45f00aa 0x1dea140c8bd0ef2 0x79c2a1429981be) (w 0x18e02a890300c6 0x3cc26486e10bb9 0x240c11288f7075f 0x231a22bc8f900aa))) (q (q (w 0x9242d386f30aca 0x20fc422896f1012 0x1a4425887310da2 0x1a04382860d120a) (w 0x3c165864503ea 0x24e413f82870bea 0x36c28083e106aa 0x8d42fe83db06d6)) (q (w 0x77c37682990c92 0x7542ce8225075e 0x115c0318543035a 0x23e402a8903092a) (w 0x18c36486d480c7 0x15647c80551206 0x154c2c780451785 0x18e248852905fe))))))) (q (q (q (q (w 0x7f41b081930a66 0x181c4ad83cb1206 0x182206dc59d0052 0xd8c2e982890272) (w 0x20242d3855300e2 0x107436881ad108a 0x8cc2fb85290406 0x1cdc15480db0f36)) (q (w 0x256c1e589030d1a 0x15401488f90c0e 0x1ee2038c4950b3a 0x58c1dc83470dd6) (w 0x4ec1ac85db18a6 0x116c37b841d0326 0x1c402c800f0226 0x181c1548a0b0d92))) (q (q (w 0x18a038c8f900aa 0x6fc3be83610326 0x181c4ad807101de 0xa447c83cb1206) (w 0x18e24a859d00aa 0x252c4988a8b1245 0x20d452680719036 0x1e6c17f85ff0a52)) (q (w 0x256c07781ff0efa 0x36e39b859d0052 0x5d2038c83500e1 0xddc2f38b43061e) (w 0x22ac4a589450896 0x1d4c23384650cb6 0x207c41f89791396 0x58e34686d1107a)))) (q (q (q (w 0x183c314838b0315 0xa445a1830f048a 0x2294494892b06fa 0x20f440f81631262) (w 0x1cdc368883f12f2 0x2c220b1c68d0a52 0x2d3c16b802b1536 0x3c23384650db2)) (q (w 0x27b4491891b123a 0xa2406280df02c6 0x272c4c9807105fe 0x80c368883f107a) (w 0x8cc2fb85ff041e 0x1a3439b895b0552 0x14a4031860701b6 0x12542ce80550052))) (w 0x2c7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,38388007003766842276257862),(2,1139527816666407069),(3,139102516093015),(8,7969754638899999875220),(9,1013431976714690720),(10,32945590051500394952376348),(11,60452526669347290104725532),(12,515044718533180521813973803150),(16,9335174014715659878487),(17,9003002018649833775156),(18,2576175541247168623989055906283549),(20,8265100717856723771444),(22,7121204408210624249908),(23,8322211925),(24,1376352),(25,8377363110718351819989349611126824),(29,1843241),(30,126457260597391),(32,9076798002144061571207),(34,711654512695975969),(36,124825391345890243593314313),(38,124522606191392711323582472),(42,7121199901310045569076),(49,9408708756440714231860),(55,725163654659670032),(56,462826226626256818049405930108707620454460),(57,9076811516241478590662),(58,16979599447),(62,539804727765020337880956018824),(63,71334187369106840803901585),(64,139102986289204),(65,76170628643448888942133404),(66,515044717463179285298995593348),(67,1139534415212847257),(68,73752444949314404957331604),(69,62870636590033325060661384),(70,4422080338314117699579800034803847),(71,106113543577652),(73,1148541613930717359),(74,332153477494243710764112688966967449649205),(75,1139534415213011132),(76,549707643026093256057979797638),(78,1062963875161702575),(79,128451615321339429755625497),(80,1117015866312695895),(81,12885893145),(82,954873078675611673),(83,1139534415481471191),(84,99135643847059385736175621),(87,1139500876215558196),(89,16643711061),(90,67103352950434544265363508),(91,869298093719543961),(92,103370942566972344440119369),(93,1148538315798208669),(94,139102986444973),(96,2039910),(99,2515249074903823188992562502352900),(100,13134568225872584286281),(101,1843401),(102,8052958439684968077836288243703814),(104,56495151379512290357000186244283047956),(105,954846692007116853),(108,135802303709236),(109,42207045825987747224118901841012203572),(111,84122639949876),(113,968361341596360756),(114,314474552489441284032781615133),(115,117107988783156),(117,86321931657268),(119,84122639835188),(120,7969952790684990742580),(121,117108257234996),(122,108211478892374874439426127),(123,871548476862227118710610993169),(124,117108525670452),(125,117107988668468),(126,12483698833),(127,954848893111279751),(128,65289816399338940839026741),(130,2152277833243742049053784458566714406090768416),(132,8376952117345392167870998744997950),(133,37178453904783914190938185),(134,1062963875161890992),(135,9224493539271373480023),(138,8191345248066774179987),(141,7932901679850289528979),(142,74357461301979076927676551),(143,631425892526603795490061566086),(144,117110606028852),(147,13135149197371340767268),(148,287233222348656069942127542292),(151,2832539043191478543530391624780261496653529140),(152,140201625485471),(154,123708011438132),(159,7933005263191407755399),(164,1139531664957014068),(165,86871620378757),(167,9335174021312259760180),(169,9150166094738910617687),(170,2596462902611678452741300967170070),(171,631415919036265033522105000068),(172,968376734893375635),(174,76774759484807189300715639),(177,3914911144991410277767356267282484),(178,9408708775685859303577),(180,869299194170695825),(181,140204712845519),(182,1148557006959288372),(184,139103322218702),(185,8302034751048126095520),(186,38387490413869084560539692),(187,139101174227097),(190,1121515065478119476),(191,8302007694811181654068),(192,871548476862200091065532547101),(193,831925025839625061987854589985),(194,954868682239672373),(195,255046177048825345263880806473),(196,5829743153172492066901),(197,3914940856760319666274953388064856),(199,631423778013390785985061249224),(200,15436013655),(201,1148524019194241177),(202,954873082366861401),(203,99136381775375726545518600),(204,16980295892),(207,12885893173),(208,927846536733384838),(210,7261414630130764430353781572075593),(211,616559429417637408160995246132),(212,1148524019664003225),(213,106115624075409),(217,115457138711701986336292926),(220,7859218306690127700020),(223,869289846107054132),(225,8377266591295115416948147822837782),(226,314474553374898513668189954073),(227,1013416031782551709),(228,103367843513966311968006217),(232,12102005413058997436484),(233,1139533865389334624),(241,106115489833105),(244,135800693096500),(247,77077323008161509956657305),(251,8620336073575426348758247408238665),(253,1139516821281382425),(254,95119098552372),(255,92919806599220),(256,125905424130100),(257,15436030071),(258,125905692565556),(259,9187491980683265704089),(261,1026913085091250229),(262,99135496273106795925676049),(264,16710942820),(265,138547123134561),(267,1148557009174143191),(268,1031444175731146949),(270,37783396506501086663909393),(274,139101174472756),(275,1148557008569901247),(276,99135717634039529469452356),(277,140204242903217),(278,11275280437),(282,139101174374452),(283,76472232805451453848232072),(284,1013431976446140561),(287,42374254122180900571708623038769758350),(289,7674633752569565028488),(291,1032480380771010931502919467053),(292,7140037122939946554198305419305045),(293,139103053717710),(295,3449191),(296,9408970012502934151321),(297,29319698144468333557366792),(298,103366958029716727928602697),(299,1139544861982818427),(304,5030592243528567785179883496456340),(307,1148538315932745878),(308,129756332163183),(309,13208400238163494690863),(310,28715308972093318854197292),(312,114852675792889670577594397),(314,1035942826683719814),(315,84630304899092368748363784),(316,819240),(318,8302007727800557576352),(320,58490088687693233985935930863339110472),(321,4624919266659485776052448496648224),(322,9003024534994945253524),(324,103365100077108),(325,968391028141875336),(326,7748692595648716315175026227224584),(328,14020097521899533074524),(330,106115355779217),(332,1139516818865676340),(338,2596462902913983667602405120811039),(343,1148541614534811808),(344,1148557007630098484),(345,114852675792889671047356461),(346,12550823988),(347,12013690932),(348,7121222419309793493125),(349,1013430326977044532),(350,106390194929469984247898137),(351,13208364209366677250121),(353,1121513416479154228),(354,7969952816525661593652),(355,103914923008052),(356,134702859329588),(358,1098981675118133300),(359,1098981675118002228),(360,1098976176620339252),(361,9002970478055991173172),(362,108203214782563296289038374),(363,115457138711704185628008527),(364,105565935476894),(366,1148536116775346377),(370,140201625657503),(373,136905708208180),(375,1032480683002357733374919475260),(378,138001394286764),(380,66498779337646440899985460),(381,1148541614467752086),(382,77076142290419659933319322),(384,124825391341390493196558374),(386,2576175540340953888138649257287712),(387,519972726879302071166366421863002574135326),(388,309521584181274929547153317940),(389,8296352310013491277394380142559236),(390,138548934582325),(392,1148524019194265652),(393,106115557187636),(394,8117436684477735870612),(396,139100906020916),(397,85768416796697),(398,106115557072948),(399,106115556941876),(400,32071459088198018005852615277573046303),(401,631423778013390787634328690888),(404,8302021240249243664543),(405,139100905775156),(406,8458391259206418590629721151184948),(407,4990007617582904262690735348285575),(408,9298010295745312423989),(411,869298094659117216),(414,31133566511758590756855849),(415,14020097521899533074492),(416,106115690905630),(417,1148540514956067020),(418,106115691282591),(420,2039880),(423,73752777022235678772707524),(424,12102005439998038974534),(425,8117540287063797563444),(428,9076770979995400216723),(429,102762421305909871135760404),(430,10201079849),(431,9408816864824151679028),(432,1148524018120400948),(435,140203706245335),(438,75264635255013267310059572),(439,73752444949314405024342149),(447,959370086669557812),(448,75259432714668850471837737),(449,1008916273667170389),(450,1026935627428962436),(452,7969952817075350298676),(454,900803496478711895),(455,2596457950851595089188197442682909),(456,85770296369245),(457,126034243351507530727104548),(458,1026937276696404133),(459,314474552895283167754157989920),(461,623989790068512244248981659801),(462,9076784491345179041942),(464,1139534415682797773),(465,99135717634035680440025095),(466,1008928926440464542),(467,13872528070710259392600),(468,16980279383),(469,7969961827575354613913),(470,19083952606625297693764882135509683760106006122848715583225908),(473,8191327264457945718919),(474,8523368657784918974599),(475,7969961797884983705732),(477,121510330744989),(479,136345952133207),(481,4949479939599278535764892458827924),(483,38388006895679902000087060),(486,972894630654926900),(487,1013428677710028960),(488,74357424381469331744276617),(492,139650795937950),(498,9335151485720326299700),(499,77077323008161510090875033),(500,63145469524914422841368397206182887501),(501,2576175539736011340464121482543136),(502,1148557009710751933),(503,129661279064764051601522700),(504,4949442797771027083831316274978868),(506,42373970163505269163197417732135321758),(509,106115624304680),(511,123709488275616),(514,1139516820543406132),(515,1013431976446238880),(516,126034243333491482144571412),(517,316950433453428736874076413972),(519,1013431975439507609),(522,13134536697925339783204),(524,5152341173534742346508954449985686),(526,140200685862964),(527,1144050657679908961),(529,8781663611061588770958),(533,126035128835749417312296977),(535,119860794851473),(536,37782474056700813969571856),(541,123710025162961),(542,9408965512754483560623),(543,7563957791726800871560),(545,12953313437),(550,7932969233844632977544),(552,12618036865012607426579),(554,7969754636150750879796),(558,74357940935342691024519315),(560,77078097834465200302645448),(561,9076798001594171441305),(562,12544200349672429617172),(564,8523395679382884892825),(565,77078097870478050912796724),(566,9335065929974877388960),(567,77077323026178108227592345),(569,869299194304897169),(570,2596448041285876913300408279572512),(571,990910679573102740),(574,74357129229057803179794585),(575,9335115471769868869780),(577,76473634987712128990503090),(578,2596388618048186536256527420096534),(579,21270041497080665636292930020198055958),(580,871548477969045276132096204873),(581,139104060407996),(583,999917878962077846),(584,1148539965200146604),(585,309521886338924840862033125405),(586,869278847165186100),(591,7674714813513627435144),(592,9408979023553902657756),(595,871548477969045276132095811609),(597,871548476862200092165044174879),(603,1139547059529613432),(611,16711868629),(613,136905574064343),(618,9408979023552426246357),(620,977347095474798616),(628,85767611654165),(632,316950433453428736873606651924),(633,12886147193),(634,7969961819875954598024),(636,1144031963700273247),(637,995397782834741403),(641,69288544814247616271266619933816356890),(643,906280312266878369298641436742),(644,7969952794534623781000),(645,85770296336469),(651,1013430326172065945),(653,102762974703728482190598164),(654,1139536058171293783),(656,9371972920119111884869),(657,871548476862200095463847829536),(660,954848891298914397),(661,2535551290943898797158613677056029),(668,139103322087612),(669,3481957),(671,9408852906269715611783),(672,1013430876934693071),(673,139101174235188),(674,139101979811997),(675,1135030266232471759),(677,1135030266232471708),(679,255046177048816334215395442708),(680,2596448046424512636448182318530592),(689,13872523567109222604873),(691,7140037118708706059433119064981536),(693,316941969976562747592247869448),(696,85772108210197),(697,38084668604606074516504606),(698,1013432526134952140),(700,2596457949944125916191783693893664),(703,106115557081140),(704,13872528070709252628553),(705,9335178530961013309619),(707,1135023664799686749),(710,2596457949339663019896917323120672),(712,13872528070710125060169),(714,9408969986661927780404),(716,8412688192242478899252),(731,7969952809927987896372),(735,9335151477473183735860),(737,7969898751339229552775),(739,106115624075316),(740,1531277205459083284),(741,1030004802997573951319183712281),(742,9408979010358151995444),(744,9408965514402341593247),(745,126456656355462),(746,1144045712428351679),(747,8302034751048126046365),(749,1148538315999994006),(750,65289927318511755197464628),(752,2596448046424512636449281628438557),(753,126458199482487),(756,42041906573270439883460536296846630937),(757,945824880326294207709865033759),(758,9297861653862831333392),(760,1139548157161881652),(764,316949224416969195148770803741),(768,314474553005990655443782287404),(772,999917878961823879),(773,314474552489441284032781590545),(778,4575283472122610548773),(780,125358553669749),(784,2040009),(789,1135037413527748797),(790,16783471068323683840258472132265410577),(791,1062191242912175681045075845137),(797,1121499673254854708),(798,8458081755155462166293977072435252),(799,4949472509238775189826153401581620),(800,7969961819875954598036),(804,16980549684),(805,16443416628),(806,16443547700),(807,8117540287063797211188),(812,106114483224628),(815,103363288014900),(818,968391031027605556),(819,73752444958323253210849413),(820,7121298999746992775313),(821,972865490711134341),(822,1098976177224319028),(825,10201538613),(833,999917878961578119),(834,623995531359238160629116338228),(837,139100905914420),(844,869299192425750580),(846,1135011021691519029),(851,1032498816004185719276344737844),(852,7896012694752540540980),(854,1031417233333706804),(855,968343197439230004),(856,140204712501300),(865,139101979516980),(867,12953460776),(870,1139542110049198132),(873,1121490876490883204),(874,1148557009710751796),(877,7969898751338826735668),(878,140202632143007),(879,1148557006153965620),(883,1139548159443738676),(886,17046642807),(888,105563317805080),(891,968358592548855860),(894,136903627317300),(900,12618009843414641926169),(901,7221164290312465483973489970683972),(902,77078356052838589326934068),(904,9335065929424986906676),(908,959364588171894836),(909,1148553159809441964),(910,7121289987599197536308),(913,125905154768936),(915,140203706269886),(916,4949472509238332368880946367332404),(924,968391031362986036),(925,7859258841833204129844),(928,871548477747684348346891501597),(929,990910129816936500),(930,218254266122244),(931,314471832406338143370275766292),(932,139102919041076),(933,10201538625),(934,7969961801733610037300),(935,16644751479),(936,1098981673104728116),(937,2596457950851595089192046538858548),(938,139102516387892),(939,117107988676660),(940,135802303840308),(941,1139516820409286708),(942,77077322904563871630131252),(943,126035128804232467466305562),(944,1148524018590162996),(945,631423777459965944126303174809),(946,38388007003782237653811288),(947,7969714102104837128244),(948,9298167940976811319452),(949,13490126969),(951,138547123134529),(952,1144052858850648185),(953,117658347577367),(955,314474553374898509820704751645),(959,113643749955258444944171081),(960,38388007003771789810057247),(961,138552692973661),(963,116558702321757),(964,14362288213),(965,14363033721),(966,1148524018388901940),(967,106115624288416),(968,217707194990636),(969,20554775527705227860235591117134904888366784512062),(970,106115489980576),(971,216060075294796),(972,869284898573287476),(973,869284898573328436),(974,1098968479300739124),(976,13134604254669603110948),(983,14093884498192089227295),(994,3514697),(995,139642339319839),(997,217709342736460),(999,3318097),(1001,1139531116745236680),(1005,1148541615004664012),(1008,16644571177),(1011,114852638899398225093468220),(1015,8265145769249180598430),(1017,102763306749625409193877524),(1023,103366958002694580072947734),(1028,3514721),(1029,959350843269857414),(1031,117108257235078),(1032,125358553636981),(1035,106115489849489),(1037,38690238458672699331469372),(1039,3383655),(1043,2039848),(1047,77078356160941473930887326),(1050,4686036011202275639356),(1056,16710639669),(1060,138553766912117),(1064,1148541614803321039),(1068,968358042658717828),(1107,532533),(1120,309521583406480148304480165917),(1142,139654620700759),(1170,1008923978503233625),(1182,9371972933313453039716),(1197,954873080286290009),(1199,123159664599129),(1204,140200686117036),(1207,3416421),(1209,3383639),(1211,255044061096568090692025499656),(1212,3416445),(1213,21270183535851542438757256940415844384),(1214,21270183535851542844599138460688384032),(1215,2596457951153199336783898911285280),(1219,316949224343209240451831373846),(1223,1148536116774953113),(1225,3383679),(1226,4686036011202409857086),(1227,87421443301508),(1230,7969862721992052097160),(1231,13208400242012121243718),(1238,8301940149613870915732),(1239,869283249036984350),(1240,65287639638491247896166430),(1245,21270224100671354684636769964616515616),(1246,115759370031484459931009056),(1249,115457101795697489711996990),(1250,64987179143083960426365063),(1251,255046176938117856474140295190),(1253,3416405),(1255,21270041497080665636292930020198367264),(1257,1139528917520589001),(1258,1148557009576886460),(1260,8191327264457543114887),(1269,136905774579798),(1271,84122639433780),(1272,9150274193224595308596),(1274,139103590645948),(1275,139104060145843),(1276,3320765255823988736044),(1282,968384434159108228),(1285,1148524019664019609),(1287,786473),(1293,7969952819276588228755),(1295,3514709),(1296,9297843613625530097688),(1301,3449209),(1306,140204444647640),(1308,73752518749803148616515732),(1312,118207768879236),(1314,1139516820409262233),(1316,14020097521897922011165),(1319,7822320290747717984280),(1320,7969714102104837128325),(1322,3449161),(1324,2596388617443576016460129555972104),(1325,2596388618048038926267444143325192),(1330,115759370157600644539318332),(1335,12581075819022487420936),(1336,126034501646459158531842116),(1340,102762273731957281459183645),(1342,16712114228),(1344,1013416031782568089),(1347,3547417),(1349,102762421323925919114084425),(1350,10200981545),(1351,99135164164157825475747865),(1353,125357748035653),(1359,2596388617443575984932180835049480),(1360,114861087521699731356655693),(1364,3481929),(1365,9113664467040757555333),(1367,871548477895258300936769216537),(1370,2596462895357238023783994054197280),(1372,85768417288277),(1373,86867257270295),(1376,9335025395928627650713),(1377,16712114300),(1379,38388006895680449608409117),(1383,138548934615101),(1394,2039908),(1402,74357239909522245437104278),(1407,1013416030843027613),(1411,139105000005820),(1412,3136320334185749331972),(1413,102762421323924269040902169),(1416,76473782561643824523026564),(1417,140204511650014),(1418,1135037413527888044),(1419,9408965512751396298927),(1423,99135164195684672134782993),(1424,871548476862218113161630056479),(1426,106113676836880),(1427,102762974748767778006278212),(1428,871548477969045275582340005917),(1429,871548477969045275582340440096),(1430,1148557008100319422),(1433,1148557007630377119),(1435,1139532216055480524),(1437,9408708775685859311775),(1453,99135164195684672269000729),(1457,12953460752),(1458,115457138711701987074228283),(1459,5111771402567281864138860839272596),(1461,1148557009576493229),(1463,4021840617514677665836),(1466,114361021358189),(1467,604183655912936430039030988932),(1473,609133602681357536391301628050),(1477,1783495277937418316),(1479,12953534641),(1487,981902929958609095),(1492,115457138711705835902189662),(1493,1148555360443285679),(1494,140204712829133),(1497,13134644785966536564809),(1499,1067478469435760772),(1502,1148538315999994054),(1504,314474553264218049226603929629),(1505,309521583406480150505382707232),(1506,1076486768202145926),(1507,131405062922374),(1508,136905573982361),(1509,113945981302062516437450784),(1514,9335065929974743072916),(1518,140203236270257),(1522,1148554809546907801),(1524,309521583406480148304010412061),(1527,13023977843319620141144),(1531,1148524020469432480),(1535,972865490711117959),(1538,115457138711705834291388478),(1539,9076770979996407218326),(1543,103366958029716727928528918),(1544,136905708183705),(1547,140204713124033),(1548,21270224100671354205007912149505785888),(1553,102762421346446116274118676),(1556,8302034753247350628505),(1559,140202632265903),(1561,8117540287063193264261),(1564,140202833731774),(1565,114852638899398225093468189),(1568,1139540462862344349),(1577,9076770979996205965462),(1580,9002984002601856114836),(1587,1139528917520195737),(1588,7121289985950399856799),(1591,1130525566757953671),(1595,8302007728900203028615),(1598,140201759989950),(1600,140204712960188),(1602,1117019166727536681),(1604,871548476862218111512295497757),(1605,4990042282019735149658621567631494),(1610,13872528070710259261513),(1614,139653412757623),(1616,972885831676248197),(1620,86321931657350),(1624,871546361242042795309518037024),(1628,871548476862227118710610714641),(1633,1148557009576632508),(1641,140200484135007),(1642,140204444393625),(1643,7121289985950399848601),(1655,107598198429891477224464425),(1662,136354877857879),(1664,8301994206003069091976),(1668,972865490711109768),(1669,8301994206003068993669),(1678,1035941177416278183),(1679,871548477895258300936702566432),(1681,7969952812676565639318),(1682,7969714099905612619911),(1687,1819524072808636460),(1690,9076798001593164652694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x922122c2811245 0x91447b87370ea6 0x202403882ff19ae 0x1b4441f88451396) (w 0x14a4346873712b6 0x7f410086ed00e3 0xa430382a902c6 0x125402a80630b3a)) (q (w 0x77c520813c82c7 0x18c06d816301d6 0x23e402a84950c0e 0x10b41c9887081b7) (w 0x58e3688551107e 0x2314100c5650bc1 0x204449488ab1296 0x5c10088bc848b))) (q (q (w 0x9140b189151246 0x34d200bc81112b6 0x4bc09c840501b2 0x16941e285530732) (w 0xcb421687bf100a 0x248c520852110f2 0x5c398893d1262 0x894303895b06ae)) (q (w 0x19241f282a9148a 0x167401485ff1022 0x150c0f381ad0dda 0x5e0ff81f51206) (w 0x19e433f86e50831 0x5243738139025a 0x1a0415a85f0825f 0x5c11982cd04f6)))) (q (q (q (w 0x150c1b5812f0a02 0x240c324822507ca 0x12542ce88f901b6 0x5e02a82a900c6) (w 0x41206dc299001d 0x219a082c3210aca 0x41445e8899043a 0x41634686b50db2)) (q (w 0x248c2908a9f10f1 0x4164ad81051262 0x1dc408286ad001d 0x75409b80db1206) (w 0x181c15481ad03be 0x164023859d0052 0xa2206dc06500c2 0x1c2082c0df045e))) (q (q (w 0x181c1548105063a 0x37c356859d0052 0x8bc3cd40718dda 0x18402c800f00e2) (w 0x12540318055002e 0x3ac01640719206 0x36c2a18070805b 0x5c0318055092a)) (q (w 0xf940978542802f 0xccc3c040718c92 0x24c448a88bf06d2 0x144418f81df005a) (w 0x140403889030b0e 0x23e41548607002e 0x12542ce80550052 0x1d4200bc90100c6))))) (q (q (q (q (w 0xdec316402d81be 0x1bf400b4055895e 0x79c692401791f2 0x148c2b985a680c7) (w 0x1034137850280e3 0x2014126833b031a 0x273c1f5897f1192 0xe5c60c89bb090e)) (q (w 0x14440d681d51a3e 0x23b424d84490d2e 0x36e4aa855d0db2 0x41634b849b07d5) (w 0x754097c71d06fd 0x16c27241378512 0x3c09b813d0282 0x5c24081d5132e))) (q (q (w 0x4840888260826f 0x4f41eb81408293 0x75409b81110292 0x2da088c0170902) (w 0x107205bc111037e 0x1a04167411183aa 0x157c14141378ce2 0x10740d681d5117e)) (q (w 0x1cdc00b84810002 0x249a0a4c9030b0e 0x120449281490002 0x1d743c68149802e) (w 0xb3c326840506fe 0x90458b836a831b 0x18ec48041bf92d2 0xe9420984448403)))) (q (q (q (w 0xf8a122c7210ca2 0x18d432384ff0802 0x9640af82450e3e 0x6a41b5854b04b6) (w 0x1b541b0839502ca 0x8ac26e81bf0bf6 0xadc4808a350c06 0x80433b8687056a)) (q (w 0x4dc06c80170902 0x231a0afc2890eba 0x20fc2af896f0f42 0x129439b83a70506) (w 0x23ec34686b90902 0x10940dc83ac82cb 0x7d40b2855106ea 0x1b3c3468149035a))) (q (q (w 0x18c45c7836b0e3e 0x12941d3883f12f2 0x6fc10281fd11fa 0x77c0ea8137056a) (w 0x1ae43ae818d083a 0x240c0af8737002e 0xe4414480d90daa 0x1b54481841d03be)) (q (w 0x5963ae88fb01b2 0x194412283d30371 0x81412d814902ca 0x2e3c0ef81d5037e) (w 0x120436a841d06c2 0x1d7409b80d9002e 0x57c0c682b50512 0x1a1c26e81a68293)))))) (q (q (q (q (q (w 0x12043c5415f86fe 0x5c0c6c90102cb 0x6e631d837f034f 0xa24240812f09c9) (w 0x16dc0c6412f802e 0x18ea097c017025e 0x4be144812f0e3a 0x23dc34386770111)) (q (w 0x4bc09980898512 0x226431788a28267 0x1b4428c85ed108a 0x6fe377868d0506) (w 0x25ec4be80250029 0x1a3439686d91832 0x814120839104ca 0x13e43968901037e))) (q (q (w 0x139401488d1141e 0xd5c48281330286 0x7540ef81ad0902 0x524476812f03ce) (w 0xa2415a80170142 0x2452012c0170166 0x1c408851d02c6 0x240403a848103a6)) (q (w 0xbc3838b070a02 0x4dc33b80251206 0x79c0d6828903ea 0x2840a488ed025e) (w 0x1cb406d4025802e 0x24fc4aa892d128e 0xb3c481864d02ca 0x4bc012840506fe)))) (q (q (q (w 0x18fa012c0170292 0x22206dc64b0052 0x5c32682cf0002 0x226012812f0276) (w 0x5c04480db02c9 0x9409d8289003a 0x3062012c901025e 0x36e36c80898e5a)) (q (w 0x1b6427c85870111 0xea4481890511f6 0x2e3c24c836b0666 0x57c15a819105d6) (w 0x75401285f30c76 0x120409781ad03be 0x960a480d9002e 0x1d12044c0b3002d))) (q (q (w 0x5401a879101aa 0x2c4126826f05da 0xc140828ab5090e 0x1cb406d83c7072e) (w 0x22200ac5110892 0x6b414140358c06 0x1a1c2db83f11202 0x192c1bf85fd09b6)) (q (w 0x13e4396803511ee 0x9430180b711f6 0x241400b84810292 0xefc00b40b18292) (w 0x9405888fb0c06 0x2c4439d81988163 0x192420286870c0e 0x120401280b11206))))) (q (q (q (q (w 0x961448137002e 0x7ac19b82b50371 0x166a012c289004a 0x48c1c4841d0106) (w 0xc7c11280170902 0x145c20784df03d6 0x2ffc0128141026a 0x20e26f81eb135a)) (q (w 0x51c0be801d0da5 0x7ac012831d09c2 0x86421b8018803b 0xb24104847b18b2) (w 0x6340bf82bb0e32 0x15fc14a869904fe 0x120409186a9017e 0xc4c18e831f002e))) (q (q (w 0x5045ff801d004a 0x68c1b8401983d6 0x50400c8239055a 0x135c0d3401983d6) (w 0x1b200cc01d0032 0x340426b80f117fe 0x740c6406d83d6 0x20c00c806d002e)) (q (w 0x1384008817c8033 0x12a43c9401183d6 0xb144828915125a 0x240c00b84810246) (w 0xccc0f58455044a 0x5041188371068a 0x7ac18e8bff028e 0x20c00c80110112)))) (q (q (q (w 0x135c47b401d804a 0x640088089003a 0x460f580190622 0xfd200cc2970afd) (w 0x2eac1d286e90c46 0x1b042fd8c2f0c6e 0x5c24080191416 0x25a42bf8011044a)) (q (w 0x66012831d0112 0x13f41ea864f11ed 0x31f43f78593088a 0x7a4235401d874a) (w 0x7432886230bb2 0xd8431b8c2f074a 0x5c240857f12d2 0x440128225063a))) (q (q (w 0xc4c5c78a0b0032 0x6c44394019804a 0x7602288c31152 0x2452036ca651809) (w 0x19c03280a10586 0x19e24c84a3028e 0x51a041c9951201 0xa4032860509ca)) (q (w 0x79c00b84810c0e 0xb0c04189048113 0x13e4033808911ee 0x23c34c88fb0666) (w 0x89448180170902 0x79c00c8011004a 0x13e4396806c80cf 0x1b6434b84810a22))))))) (q (q (q (q (q (q (w 0xdc4199890511f6 0x89448182ff055a 0x79c00c8011004a 0x19e047801700ce) (w 0xc4c18e83450f1d 0xfaa036c1d5004a 0x1a3418f82ff0722 0x5c25282251206)) (q (w 0x7400c88fb120a 0xc7c008806700da 0xb0a041c901004a 0x5447b40298052) (w 0x128c482848109f2 0xd240c8802911f6 0x1b400e80830be6 0x5c1ab801900ce))) (q (q (w 0x941128903063e 0x59400b40118022 0x28d200ac01101e6 0x142c1c0401994fa) (w 0xd2430288d111ee 0x3ac00b814f1206 0x27c2012c01101e6 0x4400b80250166)) (q (w 0x7542e14015802a 0xef41a48900804b 0x3cc01a88f68053 0x27bc00840358022) (w 0x1b61af8a3480cf 0xbc34b85290e8d 0x171c32c83448107 0x15bc46189af0113)))) (q (q (q (w 0x146c3ef897304aa 0x3ac06280831152 0x1a5c224801101e6 0xd40338383005e) (w 0x5c1a4839f002a 0x4403689428143 0x13e2036ca7d002a 0x12040ea8139146a)) (q (w 0x2c653e8011002e 0x1f7c4b98255083a 0xd2400880c50b92 0xd403383830892) (w 0x2840368015002e 0x2cc04488cc8167 0x25cc12a855f0162 0x28403685c90fbe))) (q (q (w 0xe0c2248011018a 0x5400b803500ce 0x44aa406d8692 0x286000891e8113) (w 0x5a041c083073e 0x1b403380350142 0x408888c88143 0x20c04482550abe)) (q (w 0x3142e487df12e6 0x112400880f301d6 0x5c01a80670706 0xd6050806d002a) (w 0x1b401a8001127d 0x5600b801500ce 0x69a00bc05911a1 0x54060801101e6))))) (q (q (q (q (w 0x56360822a8023 0x22e41a082510e4d 0x64c44f4035821e 0x17ec47e833d11a2) (w 0x154c2af803480b3 0x1fcc3ef897304aa 0x44288805901ae 0x1274060870f0892)) (q (w 0x2a4c0e840358692 0x23ec0f58be5040e 0x2aa412a8553077a 0x1fcc3ef87e512e6) (w 0xe7c224801101ae 0xd41a4849d0182 0x1660d4889e806b 0x234200ac035002a))) (q (q (w 0x25bc572860519de 0x11242b782550fda 0xd624e85f311fe 0x241401a84431171) (w 0x227c00a801111ea 0xd440a240358c06 0x26bc47d84e1040e 0x95408185530ade)) (q (w 0x4434f839f0252 0x2342033c49d0892 0x19c30282110a56 0x1f944b98aa9120a) (w 0xd2424e851b0fbe 0x35c00a84490d3e 0x19e01a851f0022 0x287c42b8a491209)))) (q (q (q (w 0x4401a8a79002a 0x56033849b0892 0xd608983d11a11 0x23444a581f900a9) (w 0xd2400886050bf6 0xdec47e40678a22 0x16944038a55163e 0x18140d488d1003a)) (q (w 0x1444257859d0456 0x19c42e886a3085a 0x17cc51a818f0aa6 0x5447c84d10d8a) (w 0x21ac0338349077a 0x24141568058803b 0x105c0d04059803a 0x19ac02e82b9093e))) (q (q (w 0xd4120825d001e 0xdc433a869d05e2 0x4041568bc906e6 0x740f3805902ce) (w 0x1bbc22f85f30022 0x5447c86c509a2 0x2b420b809a803b 0x79c11d82a10572)) (q (w 0xc8c47d403580ba 0x17cc1a483bd0d8a 0x23e4268801d1792 0xc200ac905002a) (w 0x215437c401d8c0a 0x79c1b9853b05fe 0x23fc4358b6319de 0x1cb447e81f900aa)))))) (q (q (q (q (q (w 0x17ec468801d0a22 0x4434f85f30c0a 0x5600a86d90692 0x23e400ecac31791) (w 0x13d200ac015005e 0x13442f9811707a2 0x181401040558d8a 0x180c481801d11f2)) (q (w 0x23da00ec01511ee 0x114c02a4015802a 0x3b45558b768043 0x19ec26e86a503be) (w 0x15600a85fb1822 0x4445c8ac7113d 0x5426388f90946 0xd241de8055003a))) (q (q (w 0x86010801480b3 0x182c19981ab10d5 0x157435d889f1782 0x8447c80550946) (w 0x74008805903aa 0xc40608349077a 0x3b4142401d8c0a 0x28d400e89048043)) (q (w 0x5600a86a509ba 0x1adc10e8bad1205 0x23ec44f886b11ea 0xf8c502890111fe) (w 0x1b242ed8c0718a6 0x760078119002a 0x23d410e87d31205 0xc647d889f10d6)))) (q (q (q (w 0xc202ac61b0ca1 0x7ac0318d2302ba 0x28142cb8901028a 0x540208c0718a6) (w 0x7ac6918063003a 0xa2c0078119028a 0x2fbc65c403189ea 0x8b202cc8f50976)) (q (w 0x159402c805d8c0e 0x22e443586930e62 0xc4359890111f6 0x18c0f5801d120a) (w 0x3c08c8d23028a 0x13d414580150022 0x76145800f076a 0x1942018c60711a1))) (q (q (w 0xa8c131405987e6 0x19e26683e680c7 0x1bc2036c0cf0815 0x1c0cc408385ce) (w 0xca41ec408991f2 0x149c26b81eb08de 0x28603a88f88137 0x54a052c0a5149d)) (q (w 0x192c16940b18e62 0x2de26783aa8167 0x118205fc4d304f9 0x192c01140d98d92) (w 0x36e26d836e8047 0x7ba076c6490b7d 0x1ae43bf4101899a 0x43e1a58baa820b))))) (q (q (q (q (w 0x148a088c0111105 0x1b243b14123895e 0x4be25182528253 0xd2099c68d0ec9) (w 0x1cd415240358012 0x4ee34782468273 0x63a0a1c55b0ad5 0xb840e241498cde)) (q (w 0x54e2888430829f 0x1c2a0aec23b047d 0x1afc019415f8ca6 0x19b417a81368067) (w 0x234209bc6810ce2 0xa7446841638536 0x5f614f88d082cb 0x23420bfc1fd11a1))) (q (q (w 0xa9c468418f851e 0x6862ff88d08327 0x23420d1c5f711a1 0xa4c46841a78556) (w 0x19603288d08357 0x2342034c06911a1 0x17c468406180c2 0x15e02b88d080bf)) (q (w 0x23420d8c1ff11a1 0x8bc46841b98436 0x71611988d0837f 0x8220e8c223043d) (w 0x88c10541d38446 0x7be2828b2083d3 0xe4c17782c11845 0x7e61bd85111396)))) (q (q (q (w 0x141c227830b1065 0xe7c40f84ad034a 0x2b20fec97308a2 0x17e03c816500be) (w 0x5f60be81ab0481 0xd3a0ffc57b0ae9 0x303c47a420188a6 0x1e62102c8f911fe)) (q (w 0x184685420781f2 0x82e00b800e8413 0x30ca108c0170039 0x14bc0ab42198776) (w 0x55e16e8219177a 0x84210dc0171361 0xa22108c00908a6 0x301a077c0ef0362))) (q (q (w 0x7c333421f8072 0xde01b821e8447 0x166415b872305a1 0x1e401a421f8c96) (w 0x6fc3ce800e806b 0x9b203cc01700c2 0x1c544cf8ba904d6 0x1b6435d85c102ea)) (q (w 0x436208810c837f 0xfb2116c6c71489 0xfcc21e422f8d92 0x187466187030d16) (w 0x1712118c6490dc6 0x20bc34482f11902 0x11642c28b2d0e1a 0xac4324823107c6)))))))) (q (q (q (q (q (q (q (w 0x320411788f28467 0x13b408982668473 0x19ca11fc0d90772 0xdac1b9871f08fa) (w 0x11f427642458d92 0xdac1b9871f0292 0xc45e382478d92 0x92636386510c62)) (q (w 0xfcc12482df02d9 0x2eb430e8cc30916 0x8bc007845b0d9e 0x17411f416d91e6) (w 0x124436f80bd0a5a 0xf8c2c28b2d1626 0x1b3c00788f302da 0x9220b6c16b0dc6))) (q (q (w 0x2754245867507e6 0xb7c30e8bad045e 0x118c123423f8d9e 0x1b241dc8267023e) (w 0x1741b3858508b2 0x161424882a316d6 0x23cc117823f07c6 0x5b4005816b0d9e)) (q (w 0x23ec39e807511f2 0x120c248870c8017 0x1ac411883e30b0a 0x171400582b10c92) (w 0x23e411c816b0d92 0x2e47d873d00ea 0x8bc5ee80590915 0xd9c1f1861d11e6)))) (q (q (q (w 0x5ac00580598c62 0x23ec39e807511f2 0x1660b580588017 0x23fc274854f11e9) (w 0xc447b805d91fa 0xbf403181f503d2 0x27dc0b0850107fa 0x187411885450916)) (q (w 0x2ccc11c83df175a 0x8bc36486e3021e 0x1740fa81c480c7 0x91450280430072) (w 0x8bc02c8009001a 0x2cb436f836708b2 0x2f429885010546 0x14b447b85850922))) (q (q (w 0xb7c2c28491017a 0xf8c2c28b2d0dbe 0x24006816b00c6 0x23e411c800b00b2) (w 0x2e47d873d00ea 0x120c59682f7105d 0x92c1a184a0801b 0x5ac36486ab175a)) (q (w 0x1cf400588f28073 0x5fc4b4400b91f6 0x23ec00582128087 0xc740bf82cc8017) (w 0x1c8424881490d02 0x16636486350b16 0x10e1b580430511 0x23ec398800b1209))))) (q (q (q (q (w 0x11c401b81c48017 0x3c38385f10372 0xb3407d8681056a 0x89405987590512) (w 0x310201bc6c70d56 0xb6c040405d8c1a 0x5ac0b882170c6e 0x18e03a88f90016)) (q (w 0x18e03187331209 0x23e405ec08711e5 0x43e005806300ea 0x47e3288c8502f9) (w 0x108a031c06311e5 0x13c13f81970732 0x207443587c506d6 0x4c31c80c903da))) (q (q (w 0x23f41f1860d0af6 0xa5c4fa85390916 0x1b9c04082250dca 0x220c47a88ff0ce6) (w 0x1d447c810f00c6 0x1232009c00b11ee 0x19e433f86ff021a 0x1d6c47e85b30bd2)) (q (w 0xb8432482250342 0x23fc44f803b0d8e 0x18c043888311ea 0x4c29e81710af6) (w 0x2c47b807511f2 0x20601d81a28027 0x1daa009c00b0026 0x1d447c8063010e)))) (q (q (q (w 0x25a009c00b0026 0x21c441801303f6 0x2c03a88f900c6 0xe6a031c76f0027) (w 0x14fc6454075886a 0x23ca043c6c90afa 0x3d40fe406380c6 0x1f145d980a90792)) (q (w 0x25bc4b9881f0092 0xe7c41f883d108a 0x6c03540498b82 0x3d60f687608037) (w 0x1d5c04981370e41 0x1cc043853f0836 0x15f436484530986 0x1c9c20d80868127))) (q (q (w 0x15f422984c300e6 0x4de0f58372821f 0x586033812907c5 0x5b600580630ce6) (w 0x18c0b681010ce5 0x4040b0416d8016 0x5860b6878a8203 0x5b6617857f06d5)) (q (w 0x8840e2865f00d5 0x3d457f828901fe 0x25a41a5817f063a 0x18c36380110016) (w 0x584363816d02c2 0xec005857d00c6 0x24a035c78b0016 0xd940a58055012a)))))) (q (q (q (q (q (w 0xd3413a863500ce 0x21c2eb817312d2 0x1cc08781490a7e 0x1b2422984c305f6) (w 0x1ac031800b0afa 0x26c15783e280ab 0x2a041e782f10662 0x440f581a9026e)) (q (w 0x19cc033c6c709ae 0x2c009806300d6 0x2a1c13b84768127 0xf8c32887f507f2) (w 0x16b42d885af040a 0x18dc61785530aee 0x21ac55d857f009e 0x6b461c888311ea))) (q (q (w 0xdac1b881ed03b6 0x1ac033838d0d8e 0x15404988f90016 0x13204dc0630026) (w 0x2aec1cf804f0386 0x220c47a88ff10d6 0x6b40628681071a 0x3d43ac8043059a)) (q (w 0xd3418e817f0cb2 0x24c325809b12d2 0x4c00586c700ce 0x15447c806b00c6) (w 0x149c2bb85ba809b 0x2c01d804c80ab 0x2412026c00b0102 0x13400989030e56)))) (q (q (q (w 0x1543ed85bc8027 0x13626980bf0882 0x2c01d80310025 0x5c030800e8017) (w 0x5e4ad88fa8027 0x19fc6378bc50919 0x15636487250e4e 0x1b24371816b0465)) (q (w 0x240c184827880c7 0xb6c00088f900c6 0xc22033c8f50406 0xf8a035c2790d6e) (w 0x1b240b580d90462 0x23cc03388f68103 0x101c1f1406791f6 0x1334094807503c2))) (q (q (w 0x18c48140938afa 0x12d4205406385b6 0x2c44f8acf11ea 0x1a1c34280c50dde) (w 0x52402a8075010e 0x15f416d84cd0126 0x20c03186ef00ce 0x23cc47b800111f2)) (q (w 0x18e0b18bf680ab 0x19e00580d709e1 0x13a41138c2311f9 0x6a4008836b1206) (w 0x1d4117890280eb 0x15436381a90f0e 0x21142c088fe80eb 0x23ec47a8075143e))))) (q (q (q (q (w 0x19c44f40758016 0x5c36381a90022 0x240a00bc07500aa 0x1d644182e10102) (w 0x1d447f867300d5 0x23d400b86cf09da 0x18c1b9401791f6 0x712031c1e5063e)) (q (w 0x10c07f85d30036 0xc740bf80f506d6 0x154363801100c6 0x6c08086728037) (w 0x15400b857d0922 0x77c528401791ee 0x5e00b87888037 0x58c0c78969038d))) (q (q (w 0x5c47b40558352 0x18e25888fa802f 0x1d9a00bc031002d 0x64c334406b83c2) (w 0x5e0d1801680eb 0x5ac118836707c5 0x1ec0b280ac8103 0xbc47c407b839a)) (q (w 0x26e08887e08127 0x2fe00b86cf05d2 0xd0a06bc11111e5 0x1b24596816b0462) (w 0x5c16f80be81eb 0x5ac59b84d4802f 0x51a05fc6c9175a 0x177400781790446)))) (q (q (q (w 0x10410f83f70a9a 0x19943a180f301b2 0x192c22986c90992 0x2fc16d86f101b3) (w 0x125a07fc8f3002e 0x3fa01fcd1d007e 0x8441dc40ff8146 0x19ca080c4c908c6)) (q (w 0x286c5cf4129931e 0x131410c8157140a 0x6a4339415785ba 0xd404241618d8e) (w 0x9d41ee806503ce 0x844080886b007a 0x19cc10e84c908c6 0x1c6c10188f5113e))) (q (q (w 0x2fc0b089030d92 0xc400b8129002e 0xd60d1819f11f6 0xbe415b845d16cd) (w 0x1714502875702ae 0x17f439c8041091a 0x2fc22986c9098a 0xd407f803d8c96)) (q (w 0xfc0e24085802e 0x3c39080570c6a 0xb340f880fb0d02 0x19640908043040e) (w 0x1b1c38d831d02fe 0x192c22986c9010a 0xd405f803d01b2 0xc741b5403d802e))))))) (q (q (q (q (q (q (w 0x214363871b069a 0x68c01a86c9007a 0x4dc0a58094806b 0x68458a825f05b2) (w 0x14dc375817d021a 0x18d4428819b0e42 0x114c0438149021e 0x130c17d80cb017e)) (q (w 0x68c1ff86c900e6 0x1643ab8594807b 0x21443908537007a 0x14fc0d180870c6a) (w 0x1b2401a80cb0986 0xb7c01ac01708a6 0x1b3c3f08034807b 0xd4174803d0222))) (q (q (w 0xf65d68016806b 0xfe145880b028d 0x162c2c2803d07c5 0x10fa01ec903006a) (w 0x19401f404383ba 0xfe26481ad008a 0x6a401f8be9113d 0x5c44184c90422)) (q (w 0x15f447d858f0aa6 0x23ec25d82e1006a 0x1b1c01e80350afa 0x15f447d4045833e) (w 0x3cc62c4057806a 0x16632584530992 0x16141f1804509e6 0x1ce00b80350b16)))) (q (q (q (w 0x169c21685191649 0x1b4442288090b52 0x68c20e8203035a 0x1a342a9800b0976) (w 0x1140398035007a 0x11616f803d80ae 0xf8c02280591105 0x5c01a858b0b0a)) (q (w 0x23d201ec03d05d2 0xb7c01e80458062 0x28143b4832e80af 0xf341a980f90eae) (w 0x1ce44e9838718b2 0xf447a4073898a 0x1b2402b864b00e6 0xf8c2be801708a6))) (q (q (w 0xd601a858b0b0a 0xf614882b316dd 0x255c16d822d1225 0x2c2a8851100af) (w 0x1bb2039c0350d26 0x1ce0398085806a 0x3340158ca90279 0xf8a043c5590f96)) (q (w 0x2334038809109de 0x2ac03b8a41010e 0x7740d38043015a 0x109c2cf887900ca) (w 0x12040398425085a 0x48c41f89cb006a 0x21436888451012 0x15a021c00b0d26))))) (q (q (q (q (w 0x169c216842702a6 0x211440480430b52 0x24c444b80850da2 0x256c34980350016) (w 0x15e11689028087 0x154428882db11e6 0x1c635a86930016 0x90c12080dd02b1)) (q (w 0x1940d3807b0116 0x59c03788bb10da 0x198c01e805680e7 0x25e44e58c2308ce) (w 0x2c35a86d1107e 0x127a02bc5610d26 0x4f44338a4100ee 0x1ee0b3806f089a))) (q (q (w 0x4540a885470131 0x18400988671482 0x15c062807b00ca 0xac16d8073045a) (w 0x272c2ce8b8b019a 0x20240918b2b107e 0x2c35a86d1108a 0x10942b085530d26)) (q (w 0x1c4216806f0b3e 0x10c339856502ce 0x5ec1b9402b92b6 0x127c03b8a41027a) (w 0x77c116887700ca 0x109447980578d8e 0x1b4442288090b52 0x1be349800b0d6a)))) (q (q (q (w 0xccc1bd81b30b9d 0x27d4239860d111e 0x218c44a83271882 0x54c16d806f110a) (w 0x169c21684270a02 0x20fc4b7802b0b52 0x2114404883d1326 0x2c02186b50da2)) (q (w 0xae47b895b0d26 0xaa021c1cd00f9 0x2412015c8f505c2 0x2ae42d5406f806a) (w 0x2c2b188451012 0x1ce0bb88b880e3 0x7e401e4077833e 0x20fc4bc800b0db2))) (q (q (w 0xf62ab85610ac6 0x19cc2b280771205 0x48c038859f007a 0x2c2b188451012) (w 0xf64ad802b00de 0x22c403281a7046d 0x54c43d88651142 0xb6c212842d084e)) (q (w 0xf42d487410b4e 0x1bc2b188451012 0xb84015895b0016 0x22fc0bb8184807b) (w 0x25e4524892f0aca 0x2c35a86d1107e 0x229401a89310d26 0xb6c11b890880e3)))))) (q (q (q (q (q (w 0x10b44388065034e 0x202403885a9084a 0x25e4524892f108a 0x2c35a86d1107e) (w 0x229401a89310d26 0xac4ad803d01a6 0x10bc021402b91ea 0x34201ec1a7087e)) (q (w 0x1a4c06280dd01d2 0x23cc11687828087 0x19f424b407185b6 0x116c0a883990186) (w 0x45c02380130792 0x159447988b9089a 0x15a023c5530b42 0x10b447986c70316))) (q (q (w 0x10c02385a3084a 0x1f1441f89cb035a 0x2114404800b0912 0xac038806f0ac6) (w 0x23d444182db12b6 0x240a021c8f705c2 0x23cc03381b500e6 0xb6c4ad889f1106)) (q (w 0xac18d802b0086 0x5dc49740478086 0x242441f89791492 0x7043688889117e) (w 0x229435a81bd036a 0xac02180471262 0x256c34980350016 0xf60e6803c8057)))) (q (q (q (w 0x742021c6810b05 0x10ec2dc404784e6 0x15041f1405788da 0x209a033c3a1014e) (w 0x28844444071951a 0x1c6038890080e7 0x1de21389bd05ad 0x267a03dc6cb0239)) (q (w 0x184520407d8782 0xe741f140858282 0x22e0708012810f 0x24608b899d0c82) (w 0x4a04ac4270451 0x2660a2814101ba 0x44c52080130035 0x133463b40138132))) (q (q (w 0x26653784648037 0x1c4420801511e5 0x1b1c0d440159202 0x2ae26d850880e3) (w 0xc52056c39f14b5 0x2fe59d82e50776 0x146028842d0159 0x51a01ec0650079)) (q (w 0x203c0a04065901e 0x5343af40c38436 0x14d425b40c58ad2 0x14542148a58819b) (w 0x34e3de8b5a81a3 0x22e203bc56100ed 0x23cc0cc889f000a 0x1632002c1bd036e))))) (q (q (q (q (w 0x156c0d240d98aaa 0x60c2d140dd8aaa 0x3a625d88fa81c3 0xc5c192834502d1) (w 0x1b2c47f40ff902e 0x1be03788f88203 0x52044c0891205 0x334c180410d8ce6)) (q (w 0x24c2087c81f05aa 0x12fc47d4111802e 0x2f605e89028227 0x30a009c0130219) (w 0x22e40f58209132e 0x30e08684d711e6 0x512026c1eb0099 0x22e08681410116))) (q (q (w 0xf208ac1a311fd 0x77c055403d8176 0x2ee45388f28157 0x4a012c02500c9) (w 0x754012401383be 0x2dc043402589b6 0x3222032c4cf022e 0x282c44f88b90a32)) (q (w 0x5400586c700e2 0x211440484a9021a 0x5400586930b22 0x206c2808c2880e3) (w 0x40c4c387ff0aa6 0x135c02a808b061a 0x25cc03888fb03d6 0x23d42548591107a)))) (q (q (q (w 0x1a4c00588ff120a 0x2ec00a80070346 0x15600a8089021a 0x23ec4af855f1181) (w 0x227c186804d002a 0x5400389051172 0x1a40558025021a 0x22408680bb00aa)) (q (w 0x1e5a012c8f9002a 0xcc4b987850392 0xe7c41e86270006 0x23fc47a86d10266) (w 0x1a4c00584a50aba 0x30a001c1a3002a 0x22c08188f502aa 0x45447d81eb09ae))) (q (q (w 0x178c349800b0006 0xd5c00a80250346 0x54044810d0176 0x543c588f90062) (w 0xc009810c8007 0x1aac06d801c8027 0x15942fc88f708a6 0x13d444f88b9036a)) (q (w 0x2c26780690026 0x43405d81a3193a 0x540018035120a 0x15942808bca803b) (w 0xfc45c84790da2 0x1aac63380e9101e 0x132422982110122 0x2c00e802b11ea))))))))) (q (q (q (q (q (q (q (q (w 0x2ec0d18c9d0d26 0xc01a8905021a 0x39200ec59d002a 0xfc45c889f0aca) (w 0x84404880e90026 0xc401588f50992 0x43405d801d1206 0x540018035120a)) (q (w 0x2164045401d8b3a 0x2ec0f582110412 0xc00e88fb099a 0x16040224025821a) (w 0x23dc13888531456 0x4c36c889f004a 0x7447d84cd017a 0x2ec1ab890511fe))) (q (q (w 0xd40d1800b021a 0xe8a001c0150006 0x264c14640138096 0x7642287c5107a) (w 0x9615f81c902e9 0xe00a82df0005 0xed41d88359001d 0x13741b640158d96)) (q (w 0xc01b402b8006 0x7140c7857e8067 0x10434186090eb2 0x143406240378006) (w 0xc103403f889e 0xc04d81a08083 0x10740ec88b88097 0x87448282bd10d6)))) (q (q (q (w 0x211440487770a32 0x1ae434684ad0da2 0x682026c0030016 0xc1a025c04b05d2) (w 0x200c083897b1326 0x34455784850cae 0x157455a80770af2 0x6f41cf86d90e5a)) (q (w 0x12c48040558a32 0xc06b404b8bf6 0x1c6092874a80d3 0xb4203bc0030599) (w 0xc16740878006 0x246001831c8117 0x3e2055c0030511 0xc06f40b78006))) (q (q (w 0x2f600180e68177 0xada061c00301f5 0xc53e40c58006 0x35e001864881a3) (w 0xad206dc0030c95 0xc18c40df8006 0x39e00182c681cb 0xcaa074c0030449)) (q (w 0xc4f740f98006 0x41e001857e81f7 0x1a2a086c0030cc9 0xc071411d8006) (w 0x48e00186a681c7 0x1ac2094c0030d5d 0xc15841378006 0x52e00186c28293))))) (q (q (q (q (w 0x1b320a6c0030b31 0xc36a41518006 0x55600186da82a7 0x1b9a0abc0030839) (w 0xc37b41598006 0x58e00186fc82c3 0x1ce20b2c0030e51 0xc3a141698006)) (q (w 0x5ce001874882db 0x1d520bac0030e99 0xc3ac41778006 0x5f6001830882f7) (w 0x2ba0c1c0030b99 0xc09040af8006 0x61600187568243 0xe3a078c00301e1))) (q (q (w 0xc2ee418b8006 0x64e0018542831f 0x8d2059c0030165 0xc38841998006) (w 0x67e00182ba8337 0x23a0d0c0030c79 0xc075408f8006 0x3ce00180f281d7)) (q (w 0xc7a011c0030045 0xc09a41a78006 0x2d600180b4826b 0x42076c00301d9) (w 0xc01640118006 0x6a600181b0805b 0x620bfc00302fd 0xc03c40198006)))) (q (q (q (w 0x6c6001823080f3 0x1aa077c00301dd 0xc07a406b8006 0x206001808081eb) (w 0x16204dc0030135 0x2ec0a040038006 0x170c0aa8997001e 0x22e0d3808a80b3)) (q (w 0x1aa05dc1111259 0x133407581e1010a 0x216378889280d7 0x232088c4b311f5) (w 0x7cc0e880470476 0x11e09f805b138a 0x8f417981d30165 0x12c0b6816109f6))) (q (q (w 0xecc210804680b7 0x10cc02d800f0232 0x321400180f302d2 0x12c0b6852d0496) (w 0x18e421c811e808f 0x474072870103e6 0x2ddc07880ef028e 0x3cc22980db0062)) (q (w 0x11c025816d0496 0x16e35a8900808f 0x3c40778179028d 0x114c06d803116ee) (w 0x12c0b684c901e6 0x212456787e6811b 0x1a5461d40b38096 0x12c0598947115e)))))) (q (q (q (q (q (w 0x1c3c3e385ea8167 0x21344c988b90233 0x1c3c20f805b0166 0x232059c16d0a02) (w 0x2cc034408d8fc2 0x7ca046c903011a 0x51c209865101fa 0x3c423480e50e02)) (q (w 0x5431983b1031e 0x2b041258047076a 0x3cc0b684c9011a 0x23ec47c808508a6) (w 0x1c4480401591ee 0x54038c8f3008f 0x19433e8164802b 0x132408b8ca116ee))) (q (q (w 0x36c079810d0006 0x196441804b08a6 0x72c0d4820b0279 0x45c05780e301d6) (w 0x23e403288f6811b 0x21a00ac01500e2 0x19606d80c30352 0x3e40fa81270085)) (q (w 0x14043c380af01da 0x270c2d389030cc2 0x6ec3e385650232 0x20fc4b788fd0e1e) (w 0x2114404883d1326 0x10e025800b0da2 0x12240e081810c29 0x1e1c44f8a710726)))) (q (q (q (w 0x2c9c0d08903011a 0x22e40188a9311ea 0x21144e588090086 0x2c22f86d1107e) (w 0x1d2c02588fd0d22 0x54031805b0fc2 0x23e4479890111f6 0x69c0e78c68802b)) (q (w 0x1c61ab80688087 0xd12043c0e907f5 0xce019808702fe 0x61400781a90155) (w 0x1b5c0ac408d8242 0x129c19985010e2e 0x21144c98809010e 0x22e42b283a7107a))) (q (q (w 0x1ad4005890311fa 0x2d9a055c04b0226 0x31405e811b02b6 0x5fc3638042815f) (w 0xcc48140438082 0x23dc00a80710156 0x1d465c886a8067 0x1e0442283331012)) (q (w 0x69c01888f5074e 0x23f445c889f0aca 0x12c08986b50016 0x22e42b2814e80eb) (w 0x10c44f407580ea 0x154c0a740ab80ea 0x2bc00740b393b2 0x1bbc0b484c50166))))) (q (q (q (q (w 0x3a057c45301b6 0x23fc1a2807b00be 0x76409081bf06d2 0x1094214881f1326) (w 0x155c17f830f0606 0x20f45b1886b0aa6 0x8740a788350aa2 0x23f405788f5074e)) (q (w 0x10c05581bd0a32 0x1ad4005845300ea 0x23dc025868d0226 0xce00a80710066) (w 0x10e06d80b70115 0x1a2019c03311f5 0x17e00a835705d2 0x27dc03b40338066))) (q (q (w 0x21c1a2817f0c3e 0x240a03ac0e901ae 0x57c38b407b8312 0x1404199896f1326) (w 0x11d4043883f107a 0x2c47a8a93074e 0x3a406b80630d6a 0x1594018804b11fa)) (q (w 0x1c403d88b9036e 0x23f40be804480c7 0x1d4481804b0d6a 0x23ec00a803300c6) (w 0x5648088f900be 0x52019c04b11f9 0x7d403b405f904e 0x18e2f4854f0d02)))) (q (q (q (w 0x5203ac4c70029 0xd7402f407782c6 0x1ca03bc8f300ee 0x48c064850100ba) (w 0x218c10687bf12de 0x223c44881e306f6 0xef405285f31112 0x12c0d380110692)) (q (w 0x6842e588b880bb 0x240c3c184430e5a 0xdec00883bd014a 0x17447b80330692) (w 0x1054287861480bb 0x25bc0918b270192 0x170434d87bf1396 0x23f4549820d0806))) (q (q (w 0x78c0a5886b07c6 0x23dc02e86ef02e6 0x441a483bd014a 0x17cc47f804b034e) (w 0x1ce038807680bb 0x22e203dc07511ed 0x201443584a7011e 0x26439681a1085a)) (q (w 0xdec00885711206 0x441de80a50066 0x1742c3805f00a6 0x1dc1a4807300ea) (w 0x21e03d805f002a 0x227c47e878700c5 0x1ec04380e90ae2 0x1741a4801101a2))))))) (q (q (q (q (q (q (w 0x1cc00a807500ee 0x17cc47f804b00be 0x5647c88fb002a 0x17648084810111) (w 0x384658405f802a 0x34bc30080250f9e 0x25cc40f880907d2 0xcd431389790276)) (q (w 0x4cc41f883d108a 0x1af42e086d1132a 0x1a3425286d90aba 0x23cc08a804b11fa) (w 0x54058805f1202 0x72c02c4025904e 0x220c44f88b909c6 0x16636c84930272))) (q (q (w 0x23f447f818711e9 0x157435e80590096 0x126c28886190be6 0x9202cc04b11ee) (w 0x34401540638fc2 0xb8c03186031106 0x23da015c8f3004a 0xac02c84810126)) (q (w 0x94171801500c6 0x1a1c5bb402591e6 0x10405b80430352 0x227a015c04b01b6) (w 0x541ab88f5009a 0x13ac0158901004a 0x4424080710062 0xba402f8015004a)))) (q (q (q (w 0x634480802500e2 0x854063402b802a 0x4ac0548b29138e 0x1ef44018abb0ace) (w 0x21ac08480ff0eda 0x2b402883330852 0xe7c44f836b0286 0x3a40bb8199000a)) (q (w 0x1204387890311fe 0x14c25183570aba 0x240a002c0330be6 0x209c24080050142) (w 0x24c47b80710692 0x54012802b0902 0x21ac0db8050800b 0x69c22181e31172))) (q (q (w 0x1af447f8055113e 0x1cb425185f30aba 0xd24038882700a6 0x54012802b000a) (w 0x67c1e1400591f6 0x133406d845301e6 0x51c0308996802b 0x6c00740258282)) (q (w 0x14e4077802d07c6 0x3e26680a701ae 0x5d40a2866b0415 0x6e26681d7022e) (w 0x5c438084350139 0x39c1db402b823a 0x1e40a881c50352 0x7fc2d8861d0ca2))))) (q (q (q (q (w 0x6ac015805700ce 0xb6266800f023a 0x10605a812d091d 0x10e04883d906d5) (w 0x23cc48180e9012d 0x69c3ca8afe809b 0x1bd2028c6c703ca 0x15636c871516ea)) (q (w 0x240202bc03b00d5 0xec02880570106 0xec02888f3000a 0x187412b4051800a) (w 0x15042a983e31386 0x20f4015899300ce 0x47419c8c950356 0x23dc45c88f5014e))) (q (q (w 0x1bc4266819b001e 0xc406b83570016 0x224a007c0050076 0x3a015c0d7005a) (w 0x1401d802b0d6a 0x37c20d811e801f 0x1940a380410c56 0x9c21a857b01de)) (q (w 0x5451c8b77003e 0x114c0cf810d0006 0x62c07d88f701b6 0x1334018889f11ea) (w 0x240c1ab803b0de2 0x1402d89010096 0x240c397803300a2 0x17543284003801e)))) (q (q (q (w 0x8042a08385176e 0x32c26180db0e1e 0xe9a007c04b000a 0x28ac12787a100fa) (w 0x1c5442e885f12de 0x194401b862503ea 0x3c58a85ad0b6a 0x1b1c347800b0bbe)) (q (w 0xffc26184530076 0x260258009000a 0x2bd2001c00300d1 0x40c223817b0732) (w 0x4ac1ad81f5032e 0x2a1c4e584090f8a 0x211c41f8845009e 0x7b40678c9510d6))) (q (q (w 0x3a40c988f7032a 0x240c026803111ea 0x494002803b0066 0x28c17386b50016) (w 0x154c0808b82801f 0xdac19989950012 0x1b1c02186b5011a 0x1b64377870f0076)) (q (w 0x2600284c308a6 0xe1419d826916c9 0x1844100802313f2 0x994280850d0c1a) (w 0xbfc0838835067e 0x10ac4c9801d0012 0x20fc41e804f12f2 0x13040f686d110d6)))))) (q (q (q (q (q (w 0x36c261814d07fe 0x49406588f711ea 0xcc34786b50016 0x1401d80a30d8e) (w 0x12c45c81af001e 0xdac19980548013 0xbfc22089791326 0x1b447a883f107a)) (q (w 0x12e428f818b0da2 0x1b1c0d7800f0012 0xec051889f1172 0x1a3c35a800b000a) (w 0x14400189010066 0xec00d84f28007 0xc4808005026a 0x132c47c400391f2))) (q (q (w 0xe002800301a2 0x120445c87af0111 0x135c07980248013 0xc45db400f83ae) (w 0x3345ea847f0046 0x5602580f309ae 0x5200dc0cb0009 0x41200ac481000e)) (q (w 0x2447a885f1456 0x1cbc48080030066 0xec00780151206 0xd5c0238085000a) (w 0x2402004c0030036 0xc24080090f16 0x26002803b104e 0x23d42b789870229)))) (q (q (q (w 0x4d40188abb1172 0x1401d800b0146 0xcc02e86951202 0x209c001800900d2) (w 0x1bc001c0050076 0x23e401c8954800b 0x174001806f0006 0xbc03740099206)) (q (w 0x5600180090176 0x6c438f800d07c5 0x35c04080f502d6 0x177c2e283570d92) (w 0x524001804b12aa 0x2ec049801512aa 0x2600189030012 0x92c1f185890305))) (q (q (w 0x365d681370262 0x692002c0051201 0x560dd84ab03de 0x37401e80f710d5) (w 0x6e00188b9120a 0x2ecc00d80030029 0x207c404803111ea 0x20fc41e884512de)) (q (w 0x8447d895f0da2 0x120400486950b82 0x36c00585df19fa 0x1401980010176) (w 0x5600183570106 0x2a8401881a511e9 0x156c4b78979103e 0x15445e1883f107a))))) (q (q (q (q (w 0x70428c86d101b2 0xc0058695094a 0x15b405c8a388037 0x207c5d981a50806) (w 0x20f44b7803f12e6 0x23d42548105107e 0x67c00788b90196 0x2b3c00d88fb09ae)) (q (w 0x20c07d8015113e 0x2437785c106ae 0x36c00585df19fa 0x1401980010176) (w 0x2412000c9010006 0x408a40058006 0x12447f4001904e 0x68c36880690066))) (q (q (w 0x23e4254874f0016 0xc0028001006a 0x1c42480451206 0x2ec002803511f2) (w 0x648080030096 0x117c003c0171201 0x641380050002 0x248c00886030fc1)) (q (w 0x260008003112e 0x2fa005c7e10001 0x3e0d380b7039e 0x6200ac09b0001) (w 0x2400a86cf09b2 0x5617480008013 0x2200bc03b0001 0x2402004c00105d2)))) (q (q (q (w 0xa200cc8f9098e 0xd2448f401b8012 0x1f82004c01b0012 0x220c000835719aa) (w 0xb8c000401b800a 0x76034801b8036 0x2c943f8842d013d 0x22e41cf81570e12)) (q (w 0x12f40b380c111e6 0xfc0fb401f8002 0x25dc3f687f106f2 0xe7c2af812f0e12) (w 0x30447e88b9113e 0x240400f84810ee6 0x40018053097a 0x54c479401f8096))) (q (q (w 0x2404360801f1206 0x43c21680d2803f 0x83c47f886b073e 0x18dc36e819d02ba) (w 0x764115836b020e 0x23cc0ab834d001e 0x24042f986c10322 0x12f400c801f001a)) (q (w 0x7447d8001002a 0x23dc00d80050012 0x117c004c0010076 0x40b1835c801b) (w 0x2a007c8f30016 0x1e0c19e40158c06 0x23f447d88f911ea 0x5400780930dde)))))))) (q (q (q (q (w 0x12c00680010012 0xec00585f311fe 0x3e1ab800b8002 0xfba008c0110015) (w 0x3540b78b090852 0x4c5458c230df6 0x1efc50f8855012a 0x42c538881d0a76)) (q (w 0x241bd869b0192 0x3c03440138002 0x340038004802b 0x1a00cc5f3000f) (w 0x48c3df401b81a2 0x23f45498783041a 0x69c0f1886b11f6 0x2460b83bd0222))) (q (q (w 0x2c025800d0002 0x25a200ec015000e 0x99c1b583e300fe 0x18d40818399020e) (w 0x21ac0958a8f0c6e 0x10b45438aa90ca2 0x1f9430681f5084a 0x4c2a780990fd2)) (q (w 0x1e0c44f85711616 0x23ec47e81291526 0x305c0d6801d11fe 0x14c002822b02ae) (w 0x4441a488f9077a 0x400a800b13d6 0x12c00680110012 0x1c00c8003001e)))) (q (w 0x139c51a80048003 0x1c00880010902 0x1c310800d0036 0x2e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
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
  have good : Claims4 f s2756097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,Z924,Z1957,(R u116 Z2689 116)⟩,⟨⟨(R Z296 u69 69),Z3923,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),Z2170,(R u121 Z2941 121)⟩,⟨⟨Z510,(R (R Z4062 u27 27) u91 91),Z510,Z510⟩,Z1504,Z2329,Z3204⟩,⟨Z719,Z1729,Z2417,Z3475⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z988 u81 81) u91 91),(R u101 Z1999 101),Z2797⟩,⟨⟨Z376,Z3946,Z376,Z376⟩,Z1222,Z2227,(R u121 Z2973 121)⟩,⟨⟨(R Z561 u91 91),Z4112,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1539,Z2349,(R Z3258 u128 128)⟩,⟨Z767,Z1774,Z2444,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2054 120),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u65 Z449 65),Z3971,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1305,Z2243,(R u121 Z3026 121)⟩,⟨⟨(R Z614 u92 92),Z4139,(R Z614 u92 92),(R Z614 u92 92)⟩,(R Z1576 u27 27),Z2373,Z3318⟩,⟨Z793,Z1820,(R u57 Z2490 57),Z3654⟩⟩,⟨⟨⟨Z181,Z3885,Z181,Z181⟩,(R u85 Z1112 85),Z2135,(R u57 Z2923 57)⟩,⟨⟨Z489,Z4038,Z489,Z489⟩,(R u28 Z1410 28),Z2268,(R u57 Z3118 57)⟩,⟨(R Z666 u69 69),Z1634,Z2390,Z3415⟩,⟨Z816,(R u101 Z1895 101),Z2606,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z932 u81 81),(R u37 Z1961 37),(R u116 Z2693 116)⟩,⟨⟨(R Z326 u5 5),Z3929,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1188,Z2194,(R u121 Z2945 121)⟩,⟨⟨Z521,Z4068,Z521,Z521⟩,Z1516,Z2335,(R Z3208 u128 128)⟩,⟨Z727,Z1752,Z2424,Z3505⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,(R Z1012 u52 52),Z2022,Z2824⟩,⟨⟨Z403,Z3952,Z403,Z403⟩,(R u120 Z1226 120),Z2231,(R u121 Z2977 121)⟩,⟨⟨(R u28 Z568 28),Z4116,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1544,Z2358,(R Z3262 u128 128)⟩,⟨Z773,(R Z1788 u33 33),Z2460,Z3609⟩⟩,⟨⟨⟨Z150,Z3866,Z150,Z150⟩,(R u21 Z1083 21),(R u57 Z2067 57),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z463,Z3978,Z463,Z463⟩,Z1332,Z2253,(R u121 Z3037 121)⟩,⟨⟨Z619,Z4146,Z619,Z619⟩,Z1587,Z2377,Z3325⟩,⟨Z798,(R Z1843 u52 52),Z2547,Z3663⟩⟩,⟨⟨⟨Z187,Z3901,Z187,Z187⟩,(R u21 Z1133 21),Z2141,(R u57 Z2927 57)⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,(R u28 Z1414 28),Z2273,(R u121 Z3143 121)⟩,⟨Z674,(R Z1653 u92 92),Z2395,Z3428⟩,⟨Z821,(R u37 Z1908 37),(R Z2618 u52 52),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,Z942,(R u101 Z1985 101),Z2771⟩,⟨⟨Z335,Z3933,Z335,Z335⟩,Z1214,Z2219,(R u57 Z2949 57)⟩,⟨⟨Z539,Z4076,Z539,Z539⟩,Z1521,Z2341,Z3226⟩,⟨Z747,Z1758,Z2428,Z3521⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u116 Z1034 116),(R Z2035 u56 56),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z408 1),Z3959,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),Z2235,(R u121 Z2982 121)⟩,⟨⟨Z595,Z4123,Z595,Z595⟩,Z1551,Z2365,Z3270⟩,⟨Z779,Z1808,Z2470,Z3619⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,(R u85 Z1104 85),(R u57 Z2080 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z474,(R (R Z4018 u27 27) u91 91),Z474,Z474⟩,(R Z1338 u92 92),Z2259,(R Z3073 u52 52)⟩,⟨⟨Z645,Z4153,Z645,Z645⟩,Z1599,Z2381,Z3331⟩,⟨Z807,(R u116 Z1854 116),(R Z2563 u52 52),Z3670⟩⟩,⟨⟨⟨Z258,Z3907,Z258,Z258⟩,Z1154,Z2156,(R u121 Z2931 121)⟩,⟨⟨Z500,Z4049,Z500,Z500⟩,(R u85 Z1475 85),(R u37 Z2278 37),Z3160⟩,⟨Z694,(R (R Z1657 u92 92) u128 128),Z2406,Z3439⟩,⟨Z825,(R u101 Z1932 101),(R u116 Z2677 116),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z962 u17 17) u27 27),(R u101 Z1995 101),(R u120 Z2791 120)⟩,⟨⟨(R Z349 u69 69),Z3940,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1218 120),Z2223,(R u57 Z2953 57)⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,Z1533,Z2345,Z3235⟩,⟨Z753,Z1765,Z2433,Z3560⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2047 120),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z3965 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),Z2239,(R u57 Z3002 57)⟩,⟨⟨Z604,Z4131,Z604,Z604⟩,Z1563,Z2369,Z3277⟩,⟨Z786,(R Z1814 u97 97),(R Z2484 u128 128),Z3644⟩⟩,⟨⟨⟨Z175,Z3880,Z175,Z175⟩,(R u85 Z1108 85),(R u121 Z2102 121),(R u57 Z2919 57)⟩,⟨⟨Z479,Z4032,Z479,Z479⟩,(R u28 Z1406 28),Z2263,(R u57 Z3106 57)⟩,⟨Z656,(R u28 Z1613 28),Z2386,Z3341⟩,⟨Z811,Z1866,(R u116 Z2580 116),Z3690⟩⟩,⟨⟨⟨Z285,Z3917,Z285,Z285⟩,(R u85 Z1159 85),Z2166,(R u121 Z2935 121)⟩,⟨⟨Z504,(R (R Z4055 u27 27) u91 91),Z504,Z504⟩,(R u85 Z1487 85),(R u101 Z2310 101),Z3181⟩,⟨Z713,Z1724,Z2412,Z3458⟩,⟨Z898,(R u101 Z1937 101),(R u116 Z2683 116),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,Z1958,(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨(R Z297 u69 69),(R (R Z3924 u27 27) u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1171 85),Z2191,(R u121 Z2942 121)⟩,⟨⟨Z512,(R (R Z4063 u27 27) u91 91),Z512,Z512⟩,Z1510,Z2330,(R Z3205 u128 128)⟩,⟨Z720,Z1732,Z2418,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,Z2009,(R Z2804 u117 117)⟩,⟨⟨Z400,Z3949,Z400,Z400⟩,(R u120 Z1223 120),Z2228,(R u121 Z2974 121)⟩,⟨⟨(R Z564 u91 91),Z4113,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1540,Z2353,(R Z3259 u128 128)⟩,⟨Z769,Z1775,Z2456,Z3598⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u120 Z2057 120),(R u120 Z2888 120)⟩,⟨⟨Z455,Z3972,Z455,Z455⟩,Z1313,Z2250,(R u121 Z3027 121)⟩,⟨⟨(R Z615 u92 92),Z4140,(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1578 u27 27),Z2374,Z3319⟩,⟨Z795,Z1822,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3656⟩⟩,⟨⟨⟨Z182,Z3895,Z182,Z182⟩,Z1128,Z2138,(R u57 Z2924 57)⟩,⟨⟨Z491,Z4039,Z491,Z491⟩,(R u28 Z1411 28),Z2269,(R u121 Z3132 121)⟩,⟨(R Z668 u69 69),Z1635,Z2391,Z3420⟩,⟨Z817,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2613,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z933 u81 81),(R u37 Z1969 37),(R u116 Z2697 116)⟩,⟨⟨Z331,Z3930,Z331,Z331⟩,Z1194,Z2195,Z2946⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,Z1518,Z2336,Z3209⟩,⟨Z730,Z1753,Z2425,Z3506⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,(R u116 Z1019 116),Z2024,(R (R Z2827 u53 53) u56 56)⟩,⟨⟨Z404,Z3953,Z404,Z404⟩,(R u120 Z1227 120),Z2232,(R u121 Z2978 121)⟩,⟨⟨Z587,Z4117,Z587,Z587⟩,Z1545,Z2359,Z3265⟩,⟨Z775,Z1796,Z2461,Z3611⟩⟩,⟨⟨⟨Z151,Z3868,Z151,Z151⟩,(R u21 Z1084 21),(R u57 Z2070 57),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z466,Z3979,Z466,Z466⟩,(R Z1335 u92 92),Z2255,(R u121 Z3039 121)⟩,⟨⟨Z621,Z4147,Z621,Z621⟩,Z1588,Z2378,Z3326⟩,⟨Z804,(R Z1844 u52 52),Z2548,Z3665⟩⟩,⟨⟨⟨Z189,(R (R Z3902 u27 27) u91 91),Z189,Z189⟩,(R u21 Z1140 21),Z2142,(R u57 Z2928 57)⟩,⟨⟨Z497,Z4043,Z497,Z497⟩,Z1447,Z2274,(R u121 Z3144 121)⟩,⟨Z678,(R (R Z1654 u92 92) u128 128),Z2399,Z3430⟩,⟨Z822,(R u37 Z1910 37),(R Z2619 u52 52),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,Z943,(R u101 Z1986 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z336,Z3937,Z336,Z336⟩,(R u120 Z1215 120),Z2220,(R u57 Z2950 57)⟩,⟨⟨Z542,Z4078,Z542,Z542⟩,Z1527,Z2342,Z3232⟩,⟨Z748,(R Z1761 u97 97),Z2430,Z3524⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1036 u92 92),(R u120 Z2043 120),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z414 1),Z3960,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1256 u17 17) u27 27),Z2236,Z2999⟩,⟨⟨Z598,Z4124,Z598,Z598⟩,Z1553,Z2366,Z3271⟩,⟨Z780,Z1809,Z2474,Z3620⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,(R u85 Z1105 85),(R u121 Z2093 121),(R u57 Z2915 57)⟩,⟨⟨Z475,Z4025,Z475,Z475⟩,Z1339,Z2260,(R u116 Z3086 116)⟩,⟨⟨Z647,Z4165,Z647,Z647⟩,(R Z1600 u91 91),Z2382,Z3333⟩,⟨Z808,(R u116 Z1856 116),(R Z2565 u52 52),Z3672⟩⟩,⟨⟨⟨Z261,Z3909,Z261,Z261⟩,(R u85 Z1156 85),Z2161,(R u121 Z2932 121)⟩,⟨⟨Z501,(R (R Z4050 u27 27) u91 91),Z501,Z501⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3166⟩,⟨Z697,(R (R Z1658 u92 92) u128 128),Z2408,Z3449⟩,⟨Z827,(R u101 Z1933 101),(R u120 (R u116 Z2678 116) 120),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u101 Z1996 101),(R u120 Z2792 120)⟩,⟨⟨(R Z352 u69 69),Z3943,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1219,Z2224,(R u57 Z2954 57)⟩,⟨⟨Z551,Z4106,Z551,Z551⟩,Z1536,Z2346,Z3236⟩,⟨Z756,Z1770,Z2434,Z3561⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1060 85),Z2048,Z2850⟩,⟨⟨(R u65 Z437 65),Z3966,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,Z2240,(R u57 Z3010 57)⟩,⟨⟨Z609,Z4132,Z609,Z609⟩,Z1569,Z2370,Z3280⟩,⟨Z787,(R Z1815 u97 97),(R Z2485 u128 128),Z3645⟩⟩,⟨⟨⟨Z176,Z3881,Z176,Z176⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R u57 Z2920 57)⟩,⟨⟨Z480,Z4033,Z480,Z480⟩,(R u28 Z1407 28),Z2264,(R u57 Z3111 57)⟩,⟨Z657,(R u28 Z1619 28),Z2387,Z3390⟩,⟨Z813,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u116 Z2583 116),Z3694⟩⟩,⟨⟨⟨Z287,Z3918,Z287,Z287⟩,(R u85 Z1166 85),Z2167,(R u121 Z2937 121)⟩,⟨⟨Z505,(R (R Z4056 u27 27) u91 91),Z505,Z505⟩,(R u85 Z1488 85),(R u101 Z2311 101),Z3183⟩,⟨Z714,Z1726,Z2413,Z3463⟩,⟨(R Z908 u17 17),(R u101 Z1939 101),(R u120 (R u116 Z2684 116) 120),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,Z927,(R u37 Z1959 37),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨(R Z298 u69 69),Z3925,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1180,Z2192,(R u121 Z2943 121)⟩,⟨⟨Z516,(R (R Z4064 u27 27) u91 91),Z516,Z516⟩,Z1514,Z2332,(R Z3206 u128 128)⟩,⟨Z723,(R Z1735 u33 33),Z2420,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,Z2011,Z2806⟩,⟨⟨Z401,Z3950,Z401,Z401⟩,(R u120 Z1224 120),Z2229,(R u121 Z2975 121)⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,Z1541,Z2354,(R Z3260 u128 128)⟩,⟨Z771,Z1782,Z2457,Z3604⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,(R u21 Z1080 21),Z2059,(R u120 Z2889 120)⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,Z1319,Z2251,(R u121 Z3028 121)⟩,⟨⟨(R Z616 u92 92),Z4141,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1582,Z2375,Z3321⟩,⟨Z796,(R Z1839 u52 52),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3658⟩⟩,⟨⟨⟨Z184,Z3896,Z184,Z184⟩,Z1129,Z2139,(R u57 Z2925 57)⟩,⟨⟨Z492,Z4040,Z492,Z492⟩,(R u28 Z1412 28),Z2270,(R u121 Z3137 121)⟩,⟨(R Z669 u69 69),Z1640,Z2392,Z3424⟩,⟨Z819,(R u37 Z1906 37),(R Z2615 u52 52),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z934 u81 81),(R u37 Z1970 37),Z2753⟩,⟨⟨Z333,Z3931,Z333,Z333⟩,Z1196,Z2217,(R u57 Z2947 57)⟩,⟨⟨Z530,Z4070,Z530,Z530⟩,Z1519,Z2339,(R Z3210 u128 128)⟩,⟨Z736,Z1755,Z2426,Z3515⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3820,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,Z2029,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z405,Z3954,Z405,Z405⟩,(R u120 Z1228 120),Z2233,(R u121 Z2979 121)⟩,⟨⟨Z592,Z4121,Z592,Z592⟩,Z1546,Z2361,Z3267⟩,⟨Z777,Z1799,Z2465,Z3612⟩⟩,⟨⟨⟨Z156,Z3873,Z156,Z156⟩,(R u21 Z1085 21),(R u57 Z2074 57),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z469,Z3980,Z469,Z469⟩,(R Z1336 u92 92),Z2256,(R Z3050 u91 91)⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,Z1589,Z2379,Z3327⟩,⟨Z805,Z1846,Z2560,Z3666⟩⟩,⟨⟨⟨Z190,Z3903,Z190,Z190⟩,(R u21 Z1142 21),Z2143,(R u57 Z2929 57)⟩,⟨⟨Z498,Z4047,Z498,Z498⟩,(R u21 Z1449 21),Z2275,(R Z3155 u117 117)⟩,⟨Z683,(R (R Z1655 u92 92) u128 128),Z2400,Z3432⟩,⟨Z823,(R u37 Z1911 37),(R u116 Z2626 116),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,(R u101 Z1987 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z343,Z3938,Z343,Z343⟩,Z1216,Z2221,(R u57 Z2951 57)⟩,⟨⟨Z543,Z4103,Z543,Z543⟩,Z1529,Z2343,Z3233⟩,⟨Z751,(R Z1762 u97 97),Z2431,Z3525⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),(R u120 Z2045 120),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z417 1),Z3963,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1268 121),Z2237,(R u57 Z3000 57)⟩,⟨⟨Z600,Z4126,Z600,Z600⟩,Z1557,Z2367,Z3274⟩,⟨Z781,Z1811,Z2476,Z3632⟩⟩,⟨⟨⟨Z172,Z3877,Z172,Z172⟩,(R u85 Z1106 85),(R u121 Z2096 121),(R u57 Z2916 57)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,(R Z1340 u92 92),Z2261,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z648,Z4166,Z648,Z648⟩,(R Z1605 u91 91),Z2383,Z3337⟩,⟨Z809,(R u116 Z1861 116),(R Z2567 u52 52),Z3677⟩⟩,⟨⟨⟨Z262,Z3910,Z262,Z262⟩,(R u85 Z1157 85),Z2164,(R u121 Z2933 121)⟩,⟨⟨Z502,(R (R Z4053 u27 27) u91 91),Z502,Z502⟩,(R u85 Z1482 85),Z2299,Z3179⟩,⟨Z698,Z1712,Z2409,Z3451⟩,⟨Z883,(R u101 Z1934 101),(R u120 (R u116 Z2679 116) 120),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u101 Z1997 101),(R u120 Z2793 120)⟩,⟨⟨Z363,Z3944,Z363,Z363⟩,Z1220,Z2225,(R u57 Z2955 57)⟩,⟨⟨Z556,Z4107,Z556,Z556⟩,Z1537,Z2347,Z3237⟩,⟨Z759,Z1771,Z2435,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u120 Z2051 120),Z2852⟩,⟨⟨(R u65 Z443 65),Z3969,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u28 Z1290 28),Z2241,(R u57 Z3011 57)⟩,⟨⟨(R Z612 u92 92),Z4133,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1573,Z2371,Z3283⟩,⟨Z790,Z1818,(R Z2486 u128 128),Z3652⟩⟩,⟨⟨⟨Z178,Z3882,Z178,Z178⟩,(R u85 Z1110 85),(R u121 Z2109 121),(R u57 Z2921 57)⟩,⟨⟨Z486,(R (R Z4034 u27 27) u91 91),Z486,Z486⟩,(R u28 Z1408 28),Z2265,(R u57 Z3112 57)⟩,⟨Z660,(R u28 Z1625 28),Z2388,Z3399⟩,⟨Z814,(R u101 Z1889 101),Z2592,Z3696⟩⟩,⟨⟨⟨Z288,Z3919,Z288,Z288⟩,(R u85 Z1168 85),Z2168,(R u121 Z2938 121)⟩,⟨⟨Z506,(R (R Z4057 u27 27) u91 91),Z506,Z506⟩,Z1496,(R u101 Z2313 101),Z3184⟩,⟨Z716,Z1727,Z2414,Z3467⟩,⟨Z920,(R u101 Z1940 101),(R u120 (R u116 Z2685 116) 120),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3760,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z929,(R u37 Z1960 37),(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨(R Z323 u5 5),Z3928,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,Z2193,(R u121 Z2944 121)⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,Z1515,Z2333,(R Z3207 u128 128)⟩,⟨Z724,Z1749,Z2421,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3791,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z997 28),Z2016,Z2823⟩,⟨⟨Z402,Z3951,Z402,Z402⟩,Z1225,Z2230,(R u121 Z2976 121)⟩,⟨⟨Z566,Z4115,Z566,Z566⟩,Z1542,Z2356,(R Z3261 u128 128)⟩,⟨Z772,Z1785,Z2458,Z3608⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,(R u21 Z1081 21),Z2064,(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,Z1331,Z2252,(R u121 Z3036 121)⟩,⟨⟨(R Z617 u92 92),Z4145,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1583,Z2376,Z3322⟩,⟨Z797,(R Z1842 u52 52),Z2541,Z3661⟩⟩,⟨⟨⟨Z185,Z3897,Z185,Z185⟩,(R u21 Z1131 21),Z2140,(R u57 Z2926 57)⟩,⟨⟨Z495,Z4041,Z495,Z495⟩,(R u28 Z1413 28),Z2271,(R u121 Z3138 121)⟩,⟨Z671,Z1646,Z2394,Z3425⟩,⟨Z820,(R u37 Z1907 37),(R Z2616 u52 52),Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3769,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z936,(R u37 Z1971 37),Z2770⟩,⟨⟨Z334,Z3932,Z334,Z334⟩,Z1213,Z2218,(R u57 Z2948 57)⟩,⟨⟨(R Z533 u27 27),Z4071,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1520,Z2340,Z3211⟩,⟨Z741,Z1756,Z2427,Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u116 Z1031 116),(R Z2034 u56 56),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z406,Z3958,Z406,Z406⟩,(R u57 Z1242 57),Z2234,(R u121 Z2981 121)⟩,⟨⟨Z593,Z4122,Z593,Z593⟩,Z1550,Z2362,Z3268⟩,⟨Z778,Z1800,Z2468,Z3613⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,(R u85 Z1103 85),(R u57 Z2076 57),(R u120 Z2901 120)⟩,⟨⟨Z472,Z4017,Z472,Z472⟩,(R Z1337 u92 92),Z2258,Z3052⟩,⟨⟨(R Z643 u5 5),Z4152,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1595,Z2380,Z3328⟩,⟨Z806,(R u116 Z1852 116),(R Z2562 u52 52),Z3668⟩⟩,⟨⟨⟨Z247,Z3906,Z247,Z247⟩,(R u21 Z1144 21),Z2154,(R u121 Z2930 121)⟩,⟨⟨Z499,Z4048,Z499,Z499⟩,(R u21 Z1458 21),Z2276,Z3158⟩,⟨Z688,(R Z1656 u128 128),Z2401,Z3433⟩,⟨Z824,Z1931,(R u120 (R u116 Z2674 116) 120),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z957 u17 17) u27 27),(R u101 Z1988 101),(R u120 Z2790 120)⟩,⟨⟨Z345,Z3939,Z345,Z345⟩,(R u120 Z1217 120),Z2222,(R u57 Z2952 57)⟩,⟨⟨Z545,Z4104,Z545,Z545⟩,Z1530,Z2344,Z3234⟩,⟨Z752,(R Z1763 u97 97),Z2432,Z3543⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1050 21),Z2046,(R u120 Z2841 120)⟩,⟨⟨(R u1 Z420 1),Z3964,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1271 121),Z2238,(R u57 Z3001 57)⟩,⟨⟨Z602,Z4130,Z602,Z602⟩,Z1562,Z2368,Z3276⟩,⟨Z784,(R Z1812 u97 97),(R Z2482 u128 128),Z3635⟩⟩,⟨⟨⟨Z173,Z3878,Z173,Z173⟩,(R u85 Z1107 85),(R u121 Z2100 121),(R u57 Z2917 57)⟩,⟨⟨Z478,Z4031,Z478,Z478⟩,(R u28 Z1405 28),Z2262,Z3105⟩,⟨⟨Z651,Z4167,Z651,Z651⟩,Z1606,Z2385,Z3339⟩,⟨Z810,(R u116 Z1864 116),(R u116 Z2579 116),Z3689⟩⟩,⟨⟨⟨Z284,Z3916,Z284,Z284⟩,(R u85 Z1158 85),Z2165,(R u121 Z2934 121)⟩,⟨⟨Z503,(R (R Z4054 u27 27) u91 91),Z503,Z503⟩,(R u85 Z1484 85),(R u101 Z2304 101),Z3180⟩,⟨Z700,Z1723,Z2411,Z3454⟩,⟨Z896,(R u101 Z1936 101),(R u120 (R u116 Z2680 116) 120),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z984 u81 81) u91 91),(R u101 Z1998 101),(R u120 Z2794 120)⟩,⟨⟨Z374,(R (R Z3945 u27 27) u91 91),Z374,Z374⟩,(R u120 Z1221 120),Z2226,(R u57 Z2956 57)⟩,⟨⟨(R Z559 u91 91),Z4111,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1538,Z2348,Z3257⟩,⟨Z761,Z1773,Z2437,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u120 Z2053 120),(R Z2858 u117 117)⟩,⟨⟨(R u65 Z447 65),Z3970,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1296,Z2242,(R u57 Z3013 57)⟩,⟨⟨Z613,Z4138,Z613,Z613⟩,(R Z1574 u27 27),Z2372,Z3317⟩,⟨Z792,Z1819,(R Z2487 u128 128),Z3653⟩⟩,⟨⟨⟨Z179,Z3883,Z179,Z179⟩,(R u85 Z1111 85),Z2117,(R u57 Z2922 57)⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,(R u28 Z1409 28),Z2267,(R u57 Z3117 57)⟩,⟨(R Z665 u69 69),Z1630,Z2389,Z3412⟩,⟨Z815,(R u101 Z1891 101),Z2594,Z3707⟩⟩,⟨⟨⟨Z289,Z3922,Z289,Z289⟩,(R u85 Z1169 85),Z2169,(R u121 Z2940 121)⟩,⟨⟨Z507,(R (R Z4058 u27 27) u91 91),Z507,Z507⟩,Z1500,Z2325,Z3192⟩,⟨Z718,Z1728,Z2416,Z3471⟩,⟨Z923,(R u101 Z1941 101),(R u120 (R u116 Z2686 116) 120),Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
