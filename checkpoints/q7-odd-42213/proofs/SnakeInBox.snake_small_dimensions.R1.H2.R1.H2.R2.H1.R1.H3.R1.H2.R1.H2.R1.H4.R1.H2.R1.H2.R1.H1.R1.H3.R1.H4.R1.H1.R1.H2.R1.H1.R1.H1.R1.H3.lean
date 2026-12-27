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
private def s2755181 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 125356405981236) (lf 128104447402149) (lf 128104447402149)) (lf 1695939) (lf 59930162520133)) (node (node (lf 24740957888517) (lf 3375445) (lf 24740957888517) (lf 24740957888517)) (node (lf 434227) (lf 125359358771296) (lf 434227) (lf 434227)) (lf 1728595) (lf 15638012073)) (node (node (lf 5838675991) (lf 3473789) (lf 5838675991) (lf 5838675991)) (lf 68723570810909) (lf 66526426865689) (lf 679987)) (node (node (lf 18144022470673) (lf 92369580261406) (lf 18144022470673) (lf 18144022470673)) (lf 125907840344261) (lf 53332690034775) (lf 136905574121688))) (node (node (node (lf 9463472261) (lf 3375385) (lf 9463472261) (lf 9463472261)) (node (lf 1532079) (lf 15772155968) (lf 1532079) (lf 1532079)) (lf 14027432077) (lf 9003074085041038983332)) (node (node (lf 96217938927759) (lf 3375457) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675319574692) (lf 139653412798566) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 102762974708232082422267924) (lf 16980484325)) (node (node (lf 2214797321) (lf 9664225296) (lf 2214797321) (lf 2214797321)) (lf 139100905971885) (lf 1117015867454570708) (lf 1728691)) (node (node (lf 106113677910161) (lf 12080021539) (lf 106113677910161) (lf 106113677910161)) (lf 56630687948871) (lf 123710025195735) (lf 70926889607229))) (node (node (node (lf 10134560903) (lf 3326247) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 1925187) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027448519) (lf 8781695141208057757862)) (node (node (lf 12013707411) (lf 3408231) (lf 12013707411) (lf 12013707411)) (lf 434217) (lf 103367511432038939215151174) (lf 17114718415)) (node (node (lf 1286173) (lf 12885426200) (lf 1286173) (lf 1286173)) (lf 140200551768223) (lf 68725718605909) (lf 16712114357)) (node (node (lf 55528894308389) (lf 15435874339) (lf 55528894308389) (lf 55528894308389)) (lf 8486466154191170060422) (lf 9371954918371161194654) (lf 1139548160517701820))) (node (node (node (lf 40133852209157) (lf 3342663) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318524493969) (lf 117661971955796) (lf 97318524493969) (lf 97318524493969)) (lf 53331750363153) (lf 15638257893)) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (lf 8120508441) (lf 1777753) (lf 1071986469257216176)) (node (node (lf 1302559) (lf 92369446043676) (lf 1302559) (lf 1302559)) (lf 680003) (lf 121510733455517) (lf 974951)) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (lf 119310502125705) (lf 123710025179297) (lf 1148555360443547838)))) (node (node (node (node (lf 1597573) (lf 3391749) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 136351522422836) (lf 792726454291169416) (lf 792726454291169416)) (lf 1925339) (lf 107598678076773038304280612)) (node (node (lf 112710479126669) (lf 3490133) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550840499) (lf 136354475212896) (lf 12550840499) (lf 12550840499)) (lf 6107619411) (lf 909419)) (node (node (lf 5838725143) (lf 3383707) (lf 5838725143) (lf 5838725143)) (lf 106115557187741) (lf 66526426767385) (lf 2007267)) (node (node (lf 53328528793617) (lf 109961766567966) (lf 53328528793617) (lf 53328528793617)) (lf 125908377247941) (lf 69825498701911) (lf 8389615675))) (node (node (node (lf 11074117765) (lf 3522841) (lf 11074117765) (lf 11074117765)) (node (lf 4094009381) (lf 13422362691) (lf 4094009381) (lf 4094009381)) (lf 15906611405) (lf 61029942616103)) (node (node (lf 44531361898505) (lf 3490145) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675319459988) (lf 17046683755) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 119311307530389) (lf 16980484269)) (node (node (lf 32437673631771) (lf 117657408552976) (lf 32437673631771) (lf 32437673631771)) (lf 9298023808194401632412) (lf 1794139) (lf 8121131109)) (node (node (lf 123708011454609) (lf 1335363) (lf 123708011454609) (lf 123708011454609)) (lf 98531217821735768159698950) (lf 123710025162911) (lf 114852675792889672658419804))) (node (node (node (lf 11208351879) (lf 3309867) (lf 11208351879) (lf 11208351879)) (node (lf 7449600047) (lf 16913031292) (lf 7449600047) (lf 7449600047)) (lf 16040714439) (lf 1908841)) (node (node (lf 15944596496403) (lf 3539303) (lf 15944596496403) (lf 15944596496403)) (lf 532505) (lf 103367511432038939215052822) (lf 140203773452463)) (node (node (lf 33537319477269) (lf 14227767320) (lf 33537319477269) (lf 33537319477269)) (lf 4362575905) (lf 68725987057749) (lf 16443547861)) (node (node (lf 55528894275589) (lf 16643981347) (lf 55528894275589) (lf 55528894275589)) (lf 48933166964805) (lf 70925010329693) (lf 70927023825007))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 15772319828) (lf 11879702673) (lf 11879702673)) (lf 15101206735) (lf 15638257865)) (node (node (lf 117108525670533) (lf 3375481) (lf 117108525670533) (lf 117108525670533)) (lf 12685107379) (lf 48934106603545) (lf 974965)) (node (node (lf 88521357615255) (lf 13087506460) (lf 88521357615255) (lf 88521357615255)) (lf 1728707) (lf 123709890928797) (lf 16712130775)) (node (node (lf 6912532487) (lf 11275165736) (lf 6912532487) (lf 6912532487)) (lf 8560262142083443769540) (lf 123709622460577) (lf 70927023841377)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 1044931881915941000) (lf 13087801408) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6241787981) (lf 130307766132933)) (node (node (lf 918828892453707908) (lf 3424599) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 15301697636) (lf 1482805) (lf 1482805)) (lf 14295916691) (lf 1958123)) (node (node (lf 86871553228934) (lf 3539327) (lf 86871553228934) (lf 86871553228934)) (lf 139100906021021) (lf 123709622509769) (lf 2023651)) (node (node (lf 53328528777241) (lf 125354929586206) (lf 53328528777241) (lf 53328528777241)) (lf 8412670170696942895236) (lf 69825498701855) (lf 16980599003))) (node (node (node (lf 13221798021) (lf 3522845) (lf 13221798021) (lf 13221798021)) (node (lf 11879686309) (lf 14362001475) (lf 11879686309) (lf 11879686309)) (lf 5436465223) (lf 108203214782563847118798918)) (node (node (lf 7674638256168252850316) (lf 3342691) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 516119) (lf 139654889193596) (lf 516119) (lf 516119)) (lf 121510330671253) (lf 1957999)) (node (node (lf 87421711769747) (lf 138548129792016) (lf 87421711769747) (lf 87421711769747)) (lf 8523341871) (lf 14967087323) (lf 8389566549)) (node (node (lf 319523) (lf 14227767331) (lf 319523) (lf 319523)) (lf 127008023060679) (lf 140202699612375) (lf 114852565098911132447113276))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819226791) (lf 117661166649416) (lf 12819226791) (lf 12819226791)) (lf 8781650092566125265038) (lf 66527500755017)) (node (node (lf 15944596496389) (lf 3309933) (lf 15944596496389) (lf 15944596496389)) (lf 991257) (lf 122609976533143) (lf 16040960209)) (node (node (lf 88521223397525) (lf 15435874328) (lf 88521223397525) (lf 88521223397525)) (lf 869299194305052832) (lf 68725718556749) (lf 8523817079)) (node (node (lf 99517145063557) (lf 17046683683) (lf 99517145063557) (lf 99517145063557)) (lf 99135754527527676485877828) (lf 70925010313249) (lf 115457138711704186634616894))) (node (node (node (lf 110510650499205) (lf 3244363) (lf 110510650499205) (lf 110510650499205)) (node (lf 106114751766673) (lf 123159664394326) (lf 106114751766673) (lf 106114751766673)) (lf 14027432137) (lf 16712016101)) (node (node (lf 954848892909928580) (lf 3506553) (lf 954848892909928580) (lf 954848892909928580)) (lf 16845889723) (lf 66526426882121) (lf 1007735)) (node (node (lf 105014166282391) (lf 123155772080156) (lf 105014166282391) (lf 105014166282391)) (lf 55530505183301) (lf 139103053717709) (lf 2039929)) (node (node (lf 127004935774343) (lf 139649252048936) (lf 127004935774343) (lf 127004935774343)) (lf 8560262142083443769480) (lf 1013431976714698912) (lf 70927023611969)))) (node (node (node (node (lf 2483101701) (lf 3490067) (lf 2483101701) (lf 2483101701)) (node (lf 1417379) (lf 123158187999296) (lf 1417379) (lf 1417379)) (lf 100344827939109294114897932) (lf 9003074085041039229092)) (node (node (lf 43432789811215) (lf 3391835) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661720085) (lf 139653278580836) (lf 33538661720085) (lf 33538661720085)) (lf 1744981) (lf 68726792429645)) (node (node (lf 1677910037) (lf 10939924496) (lf 1677910037) (lf 1677910037)) (lf 106115557073053) (lf 136904298930389) (lf 2056403)) (node (node (lf 53330676293657) (lf 138549069316126) (lf 53330676293657) (lf 53330676293657)) (lf 56630151028807) (lf 69825364418639) (lf 16846119099))) (node (node (node (lf 2617434119) (lf 3522847) (lf 2617434119) (lf 2617434119)) (node (lf 11611185293) (lf 15301640259) (lf 11611185293) (lf 11611185293)) (lf 6375989319) (lf 128108608413863)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (lf 3422871575) (lf 9002984002601856041108) (lf 13503584176538449985582)) (node (node (lf 120407194820755) (lf 286744) (lf 120407194820755) (lf 120407194820755)) (lf 106115691307167) (lf 1810525) (lf 7852433461)) (node (node (lf 1368227) (lf 15033172003) (lf 1368227) (lf 1368227)) (lf 118211393151111) (lf 122609976598687) (lf 139104127525053))) (node (node (node (lf 40133852209159) (lf 3350935) (lf 40133852209159) (lf 40133852209159)) (node (lf 16040583343) (lf 13422649416) (lf 16040583343) (lf 16040583343)) (lf 53331750412305) (lf 66527500738601)) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 8120606761) (lf 9076798002144061571222) (lf 15906709713)) (node (node (lf 6936696433977169445004) (lf 16912449560) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115624206496) (lf 123709890978005) (lf 8523800679)) (node (node (lf 125906229436549) (lf 11274838056) (lf 125906229436549) (lf 125906229436549)) (lf 99135754527527676485861384) (lf 106390194929471084095471648) (lf 140204578824383))) (node (node (node (lf 900799099506311300) (lf 3391821) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460905) (lf 15772336214) (lf 12953460905) (lf 12953460905)) (lf 15101206729) (lf 136904835899561)) (node (node (lf 2080579607) (lf 3375485) (lf 2080579607) (lf 2080579607)) (lf 68723570860061) (lf 66526963769429) (lf 1007699)) (node (node (lf 8191210140627843072142) (lf 136349911810076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 55531042086981) (lf 8265136760400524181660) (lf 136905708437736)) (node (node (lf 2751782949) (lf 109963242962996) (lf 2751782949) (lf 2751782949)) (lf 1695949) (lf 106993846205060452603936802) (lf 70926620958785))))) (node (node (node (node (node (lf 1106053) (lf 3293443) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 126455917625396) (lf 97318121824393) (lf 97318121824393)) (lf 1794255) (lf 59930162520101)) (node (node (lf 9887797121270329483268) (lf 3391829) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3557187603) (lf 126458870415456) (lf 3557187603) (lf 3557187603)) (lf 5839167571) (lf 136904835670185)) (node (node (lf 47830836371475) (lf 3506557) (lf 47830836371475) (lf 47830836371475)) (lf 68723570745373) (lf 66526963769417) (lf 111830139851395718072385586)) (node (node (lf 53328528793629) (lf 98966650126366) (lf 53328528793629) (lf 53328528793629)) (lf 125908377215173) (lf 69825498701915) (lf 2056315))) (node (node (node (lf 10000343173) (lf 3408153) (lf 10000343173) (lf 10000343173)) (node (lf 1532067) (lf 136352327729216) (lf 1532067) (lf 1532067)) (lf 14832738501) (lf 1892455)) (node (node (lf 96217938911367) (lf 3408225) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319574676) (lf 16643981419) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 102762974726246480931749908) (lf 15906676941)) (node (node (lf 84628054144109948558278664) (lf 13087408144) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100905971869) (lf 1117012018962530504) (lf 9224480056518695862450)) (node (node (lf 123708011454623) (lf 12080930868) (lf 123708011454623) (lf 123708011454623)) (lf 56630687883271) (lf 140202833862875) (lf 68727732019293))) (node (node (node (lf 11208302727) (lf 3162411) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 16643981379) (lf 1433647) (lf 1433647)) (lf 14966989007) (lf 9076843046387410583718)) (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (lf 434201) (lf 103366625961301253300994070) (lf 17114718383)) (node (node (lf 33537319477275) (lf 548888) (lf 33537319477275) (lf 33537319477275)) (lf 864796144299262110) (lf 51133398294557) (lf 16980549861)) (node (node (lf 55528088969221) (lf 15436374118) (lf 55528088969221) (lf 55528088969221)) (lf 8486466157489704943750) (lf 9371954918370892693662) (lf 9335178535360133824700))) (node (node (node (lf 22541666230281) (lf 3375433) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 123159530176596) (lf 11879702697) (lf 11879702697)) (lf 12396576851988690042896) (lf 136904835916005)) (node (node (lf 117108525670547) (lf 3424627) (lf 117108525670547) (lf 117108525670547)) (lf 1531963) (lf 53332287348821) (lf 130857723101360)) (node (node (lf 34636831121435) (lf 98966515908636) (lf 34636831121435) (lf 34636831121435)) (lf 811075) (lf 139103053766813) (lf 974935)) (node (node (lf 6912548903) (lf 123156577386536) (lf 6912548903) (lf 6912548903)) (lf 119311039013061) (lf 123710025113761) (lf 1148555359906676926)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957412) (lf 138550545711156) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1053962173398220994) (lf 107598678058756990325784612)) (node (node (lf 112711552868493) (lf 3539285) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 138553498501216) (lf 12148170899) (lf 12148170899)) (lf 5839151123) (lf 876643)) (node (node (lf 5838659591) (lf 3408255) (lf 5838659591) (lf 5838659591)) (lf 139101174472891) (lf 123709622509781) (lf 2007251)) (node (node (lf 53330676293663) (lf 116558836432926) (lf 53330676293663) (lf 53330676293663)) (lf 125908377182341) (lf 53332690001951) (lf 8523833435))) (node (node (node (lf 13221601413) (lf 3277083) (lf 13221601413) (lf 13221601413)) (node (lf 7315234853) (lf 13423370312) (lf 7315234853) (lf 7315234853)) (lf 14832738445) (lf 57731273252903)) (node (node (lf 44531361882121) (lf 3514795) (lf 44531361882121) (lf 44531361882121)) (node (lf 417831) (lf 17047576702) (lf 417831) (lf 417831)) (lf 121510599237829) (lf 15906480301)) (node (node (lf 50029859676187) (lf 123154966773776) (lf 50029859676187) (lf 50029859676187)) (lf 1564735) (lf 6241869851) (lf 8121131093)) (node (node (lf 864779649745649808) (lf 1597603) (lf 864779649745649808) (lf 864779649745649808)) (lf 118211393167559) (lf 140202833862863) (lf 114852675792889672658419772))) (node (node (node (lf 11208417415) (lf 3326251) (lf 11208417415) (lf 11208417415)) (node (lf 11879702695) (lf 17046683715) (lf 11879702695) (lf 11879702695)) (lf 13893165199) (lf 66527500755045)) (node (node (lf 46730922074131) (lf 3228009) (lf 46730922074131) (lf 46730922074131)) (lf 991297) (lf 103367511432038389123694614) (lf 140203773255855)) (node (node (lf 33537050976269) (lf 14362001432) (lf 33537050976269) (lf 33537050976269)) (lf 106115691421857) (lf 53332555767837) (lf 16443547829)) (node (node (lf 88253503491431971867082756) (lf 16644333688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 48933703852103) (lf 70925010329689) (lf 70927023726687))) (node (node (node (lf 92918464454791) (lf 3490121) (lf 92918464454791) (lf 92918464454791)) (node (lf 106114751766697) (lf 136353669906516) (lf 106114751766697) (lf 106114751766697)) (lf 123709085573265) (lf 15638257833)) (node (node (lf 117110136348821) (lf 3408249) (lf 117110136348821) (lf 117110136348821)) (lf 12685107355) (lf 53332287348809) (lf 1007733)) (node (node (lf 88521357615247) (lf 109961632350236) (lf 88521357615247) (lf 88521357615247)) (lf 1859779) (lf 139103322218701) (lf 17114783975)) (node (node (lf 88859811084653856798556166) (lf 15771959336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7969930299079227113608) (lf 1013431976714764496) (lf 70927023841345)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 483375) (lf 109964048269376) (lf 483375) (lf 483375)) (lf 7315529805) (lf 130307766132901)) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 15772450916) (lf 33538661834773) (lf 33538661834773)) (lf 14698602707) (lf 1925347)) (node (node (lf 117658348609682) (lf 9663873040) (lf 117658348609682) (lf 117658348609682)) (lf 106115557138605) (lf 136904298930391) (lf 2023635)) (node (node (lf 53328528777233) (lf 126454441230366) (lf 53328528777233) (lf 53328528777233)) (lf 8412670172895966150788) (lf 69825364451415) (lf 16980598971))) (node (node (node (lf 1105927) (lf 3408159) (lf 1105927) (lf 1105927)) (node (lf 12685025453) (lf 14362894422) (lf 12685025453) (lf 12685025453)) (lf 6376005711) (lf 108203214782563847118798886)) (node (node (lf 7674638256168252850312) (lf 3375461) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 319511) (lf 9003002018649834406084) (lf 69826438291535)) (node (node (lf 102815008792731) (lf 139647641436176) (lf 102815008792731) (lf 102815008792731)) (lf 8523341855) (lf 16846135515) (lf 8389566517)) (node (node (lf 417827) (lf 14228414548) (lf 417827) (lf 417827)) (lf 118210990497927) (lf 122610245099679) (lf 114852675792886373586534460))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 123158724870216) (lf 11745419407) (lf 11745419407)) (lf 1712209) (lf 66527500754985)) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (lf 4362510377) (lf 135804653068439) (lf 16040960177)) (node (node (lf 103914654638235) (lf 876568) (lf 103914654638235) (lf 103914654638235)) (lf 106115624304816) (lf 51132995575837) (lf 8121147495)) (node (node (lf 125906229469349) (lf 17046986878) (lf 125906229469349) (lf 125906229469349)) (lf 99135164195684672269221896) (lf 106390194929471084095537232) (lf 115457138711704186097745982))) (node (node (node (lf 110512261111941) (lf 3260747) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953460909) (lf 125358687682646) (lf 12953460909) (lf 12953460909)) (lf 15101206733) (lf 15638241481)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 48934106505241) (lf 974931)) (node (node (lf 105014166282383) (lf 125354795368476) (lf 105014166282383) (lf 105014166282383)) (lf 55531042054213) (lf 121510330736797) (lf 113643749955258445950943320)) (node (node (lf 783718705347707014) (lf 105565196386356) (lf 783718705347707014) (lf 783718705347707014)) (lf 8560262142083443753096) (lf 1013431976446263456) (lf 70926889590881)))) (node (node (node (node (lf 2483134469) (lf 3522835) (lf 2483134469) (lf 2483134469)) (node (lf 1532077) (lf 125357211287616) (lf 1532077) (lf 1532077)) (lf 14027432133) (lf 8707908163813707907236)) (node (node (lf 87420906365063) (lf 3440987) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025196665124454420) (lf 15435915366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 102762974726248130400632900) (lf 68726792429613)) (node (node (lf 2214797335) (lf 92368640737296) (lf 2214797335) (lf 2214797335)) (lf 139101174472877) (lf 136903762026697) (lf 2056371)) (node (node (lf 53330676293649) (lf 139648580960286) (lf 53330676293649) (lf 53330676293649)) (lf 56630687899719) (lf 52232641437727) (lf 9372081034554964132026))) (node (node (node (lf 4764917767) (lf 3178789) (lf 4764917767) (lf 4764917767)) (node (lf 15906218149) (lf 15302418532) (lf 15906218149) (lf 15906218149)) (lf 7449731143) (lf 131407143297191)) (node (node (lf 82814444134824463330082835) (lf 3506533) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228177943) (lf 9003002017000365523092) (lf 17114718439)) (node (node (lf 120409073901723) (lf 1335320) (lf 120409073901723) (lf 120409073901723)) (lf 140200686117039) (lf 53332555817045) (lf 16980582645)) (node (node (lf 1466531) (lf 15033720928) (lf 1466531) (lf 1466531)) (lf 127008023044231) (lf 140202699579551) (lf 1139548161054703836))) (node (node (node (lf 40134925950983) (lf 3547567) (lf 40134925950983) (lf 40134925950983)) (node (lf 16040452239) (lf 136352864600136) (lf 16040452239) (lf 16040452239)) (lf 53331750395977) (lf 57731139051561)) (node (node (lf 46731190509573) (lf 3342703) (lf 46731190509573) (lf 46731190509573)) (lf 8120606745) (lf 9076770979996205891734) (lf 15906513073)) (node (node (lf 8117414157133615939732) (lf 17046683672) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115489988768) (lf 139103322218715) (lf 8523800663)) (node (node (lf 6641602578041397330052) (lf 13087604776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 119310502125765) (lf 106390194929471083827036192) (lf 140203773386943))) (node (node (node (lf 15944059559941) (lf 3490125) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879653521) (lf 136353804124246) (lf 11879653521) (lf 11879653521)) (lf 14027399313) (lf 128108474212521)) (node (node (lf 47830836387863) (lf 3391869) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311925) (lf 53332287332377) (lf 1007667)) (node (node (lf 8191210140077751713934) (lf 138548935098396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 55531042021381) (lf 9298167940976811278492) (lf 136905708437720)) (node (node (lf 22542605918217) (lf 116560312827956) (lf 22542605918217) (lf 22542605918217)) (lf 1679555) (lf 15504023779) (lf 3162371))))) (node (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 12080472116) (lf 97318121808009) (lf 97318121808009)) (lf 1925327) (lf 59930430971973)) (node (node (lf 86321394720901) (lf 3424597) (lf 86321394720901) (lf 86321394720901)) (node (lf 483379) (lf 15033262176) (lf 483379) (lf 483379)) (lf 6107603027) (lf 9150634525732254580904)) (node (node (lf 5838659603) (lf 3539325) (lf 5838659603) (lf 5838659603)) (lf 95507501207548606221221916) (lf 53332287234073) (lf 2023669)) (node (node (lf 18144022437905) (lf 105563719991326) (lf 18144022437905) (lf 18144022437905)) (lf 117111478853765) (lf 53332690034719) (lf 8523849851))) (node (node (node (lf 11074084997) (lf 3473689) (lf 11074084997) (lf 11074084997)) (node (lf 1053944579064430754) (lf 138551351017536) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 15906480325) (lf 57731273482279)) (node (node (lf 927837191354310790) (lf 3440993) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1098977826827436180) (lf 16644923512) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 102762974726248130400518164) (lf 15906676909)) (node (node (lf 1269787) (lf 109960827043856) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 1117015867454570696) (lf 2007157)) (node (node (lf 106113677893777) (lf 12885426211) (lf 106113677893777) (lf 106113677893777)) (lf 98530627489893313900199942) (lf 123710025162959) (lf 70926889492573))) (node (node (node (lf 13355786375) (lf 3195179) (lf 13355786375) (lf 13355786375)) (node (lf 4228243495) (lf 16644595832) (lf 4228243495) (lf 4228243495)) (lf 16040730831) (lf 9076870068535266164902)) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 991285) (lf 103367511432038939215151126) (lf 16040714415)) (node (node (lf 33537051025429) (lf 1597464) (lf 33537051025429) (lf 33537051025429)) (lf 1144019321196232862) (lf 68725718605853) (lf 16980549845)) (node (node (lf 55528894341157) (lf 1335403) (lf 55528894341157) (lf 55528894341157)) (lf 1646665) (lf 9371950412022486253726) (lf 1139544861982818492))) (node (node (node (lf 40133852274697) (lf 3408201) (lf 40133852274697) (lf 40133852274697)) (node (lf 106114751783057) (lf 125358553464916) (lf 106114751783057) (lf 106114751783057)) (lf 123709085573321) (lf 128108608659657)) (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (lf 4228358203) (lf 48934106603593) (lf 130857454665904)) (node (node (lf 86441664369572614550798358) (lf 105563585773596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1614019) (lf 123709890928845) (lf 17114800375)) (node (node (lf 3154436103) (lf 125355600674856) (lf 3154436103) (lf 3154436103)) (lf 119310502109321) (lf 123709890961569) (lf 1148553160883421374)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 139650057355316) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1679437) (lf 107598678076771388835266596)) (node (node (lf 918820095555379332) (lf 3359063) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550824083) (lf 139653010145376) (lf 12550824083) (lf 12550824083)) (lf 14430150867) (lf 1007723)) (node (node (lf 118208171532435) (lf 3441023) (lf 118208171532435) (lf 118208171532435)) (lf 103916399665309) (lf 119311441764553) (lf 2007219)) (node (node (lf 18143888220177) (lf 117658348077086) (lf 18143888220177) (lf 18143888220177)) (lf 7822338331541218279556) (lf 69825498701903) (lf 8523833403))) (node (node (node (lf 11074183301) (lf 3391773) (lf 11074183301) (lf 11074183301)) (node (lf 7315365933) (lf 14227767363) (lf 7315365933) (lf 7315365933)) (lf 15906480269) (lf 61029808365639)) (node (node (lf 114909770817673) (lf 3539297) (lf 114909770817673) (lf 114909770817673)) (node (lf 417815) (lf 138555109113976) (lf 417815) (lf 417815)) (lf 121510599237781) (lf 139104127590573)) (node (node (lf 50031738740763) (lf 125353990062096) (lf 50031738740763) (lf 50031738740763)) (lf 8523358271) (lf 6376087579) (lf 8121131061)) (node (node (lf 1008894837821505680) (lf 13422362659) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 127007486189767) (lf 123710025097375) (lf 114852675792889672658288700))) (node (node (node (lf 13355901063) (lf 3522869) (lf 13355901063) (lf 13355901063)) (node (lf 12819243183) (lf 17047249022) (lf 12819243183) (lf 12819243183)) (lf 16040845519) (lf 57731273498697)) (node (node (lf 46731190509587) (lf 3178861) (lf 46731190509587) (lf 46731190509587)) (lf 335897) (lf 122610110881991) (lf 9372022478413690945710)) (node (node (lf 85837127663781805736280084) (lf 15033171992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691323553) (lf 68725987057741) (lf 16443416757)) (node (node (lf 99517413531813) (lf 16912449571) (lf 99517413531813) (lf 99517413531813)) (lf 57729259986953) (lf 70925010329681) (lf 115457138711704186634747998))) (node (node (node (lf 110512261111943) (lf 3162443) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390276241) (lf 138552693194836) (lf 97318390276241) (lf 97318390276241)) (lf 14027448465) (lf 136904835915945)) (node (node (lf 117110136283269) (lf 3424633) (lf 117110136283269) (lf 117110136283269)) (lf 16845873339) (lf 66526963769431) (lf 958563)) (node (node (lf 105014166282395) (lf 116558702215196) (lf 105014166282395) (lf 105014166282395)) (lf 1613893) (lf 123709890863261) (lf 17114783959)) (node (node (lf 96218610196615) (lf 136350717116456) (lf 96218610196615) (lf 96218610196615)) (lf 8560226109437932765320) (lf 8302034753247350751392) (lf 70927023808609)))) (node (node (node (node (lf 873787397950718084) (lf 3490055) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736881380318609442) (lf 116561118134336) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 7315628109) (lf 128108474179749)) (node (node (lf 17043571204103) (lf 3490135) (lf 17043571204103) (lf 17043571204103)) (node (lf 29140480991253) (lf 136354743648356) (lf 29140480991253) (lf 29140480991253)) (lf 14430134419) (lf 2056427)) (node (node (lf 117658348609670) (lf 85771570872336) (lf 117658348609670) (lf 117658348609670)) (lf 106115557138589) (lf 136903762043081) (lf 2023603)) (node (node (lf 53330676293661) (lf 10604077086) (lf 53330676293661) (lf 53330676293661)) (lf 1630279) (lf 52232909938719) (lf 17114816731))) (node (node (node (lf 1006706695) (lf 3440927) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 15033172035) (lf 15906250925) (lf 15906250925)) (lf 7449747535) (lf 108203214755541699262988326)) (node (node (lf 7674638256168252833928) (lf 3391845) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228276263) (lf 8117540287063797563540) (lf 69826438291503)) (node (node (lf 120407060603027) (lf 10469212184) (lf 120407060603027) (lf 120407060603027)) (lf 106115691405471) (lf 14967070875) (lf 7852564565)) (node (node (lf 811043) (lf 14362001443) (lf 811043) (lf 811043)) (lf 127007083520135) (lf 140202699612319) (lf 139105067049149))) (node (node (node (lf 13745036271623) (lf 3522871) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (lf 53331750412361) (lf 57731273269289)) (node (node (lf 46731190542357) (lf 3244399) (lf 46731190542357) (lf 46731190542357)) (lf 4362510361) (lf 9076798002144061571270) (lf 16040927441)) (node (node (lf 121506840682651) (lf 1925144) (lf 121506840682651) (lf 121506840682651)) (lf 106115624304800) (lf 68725718556701) (lf 8121147479)) (node (node (lf 125905424130181) (lf 98967321215016) (lf 125905424130181) (lf 125905424130181)) (lf 99135754527523827993837576) (lf 106389051217826615441096736) (lf 115457138711701987074490430))) (node (node (node (lf 110512261177481) (lf 3293515) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 126458199326806) (lf 11879686289) (lf 11879686289)) (lf 123709085556881) (lf 15638241449)) (node (node (lf 1677910035) (lf 3187075) (lf 1677910035) (lf 1677910035)) (lf 1548349) (lf 66526426882073) (lf 974899)) (node (node (lf 8191210140627843104918) (lf 126454307012636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734143692805) (lf 139103053717661) (lf 136905775456473)) (node (node (lf 1035923583015338118) (lf 12080144436) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 647245) (lf 1013430876934635680) (lf 70926889590849)))) (node (node (node (node (lf 4630683653) (lf 3178773) (lf 4630683653) (lf 4630683653)) (node (lf 1925293) (lf 126456722931776) (lf 1925293) (lf 1925293)) (lf 14832771277) (lf 9003056068993060733092)) (node (node (lf 96216999387271) (lf 3490139) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915996881045) (lf 136354877866086) (lf 103915996881045) (lf 103915996881045)) (lf 102762089264516544363790356) (lf 13429720636300764741676)) (node (node (lf 2214797333) (lf 98965710602256) (lf 2214797333) (lf 2214797333)) (lf 139101174472861) (lf 136904298930377) (lf 1859795)) (node (node (lf 106113677910173) (lf 11274616867) (lf 106113677910173) (lf 106113677910173)) (lf 47833655336967) (lf 69825364418591) (lf 2072701))) (node (node (node (lf 79187223900077411688054791) (lf 3227941) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15906349229) (lf 15435874371) (lf 15906349229) (lf 15906349229)) (lf 7449862223) (lf 9076870068535266394310)) (node (node (lf 10134659219) (lf 3539301) (lf 10134659219) (lf 10134659219)) (lf 11437512784544167936022) (lf 9003002018649834291348) (lf 16040911055)) (node (node (lf 837756402579759250) (lf 11274616856) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117023) (lf 68725987057755) (lf 16712114405)) (node (node (lf 1859747) (lf 15301640227) (lf 1859747) (lf 1859747)) (lf 7896134315035445444742) (lf 140202699514015) (lf 1139548161054703804))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 13745036271621) (lf 13745036271621)) (node (lf 8781505959783715618958) (lf 138551887888456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 44535388905489) (lf 66527500509225)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (lf 4362412057) (lf 9076798002144061472918) (lf 130857723298000)) (node (node (lf 8117414155484147122316) (lf 86871887822876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 565315) (lf 123709890977949) (lf 1040503)) (node (node (lf 8412490009117514285188) (lf 109962437656616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 110514274869385) (lf 106390194929469984315408416) (lf 1148555360443678942))) (node (node (node (lf 24740957921293) (lf 3178833) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953460881) (lf 138552827412566) (lf 12953460881) (lf 12953460881)) (lf 15101206673) (lf 16712016073)) (node (node (lf 1677910023) (lf 3416479) (lf 1677910023) (lf 1677910023)) (lf 68723839311917) (lf 66526426865737) (lf 811091)) (node (node (lf 1318945) (lf 139648446742556) (lf 1318945) (lf 1318945)) (lf 97926681079912863791333380) (lf 9298154428528259072156) (lf 1121531563521933528)) (node (node (lf 2751782921) (lf 117659824472116) (lf 2751782921) (lf 2751782921)) (lf 1794253) (lf 8634112179769926238370) (lf 3187075))))) (node (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 15772057652) (lf 128104447385737) (lf 128104447385737)) (lf 1794243) (lf 107598678076773038304280644)) (node (node (lf 95117487743109) (lf 3473749) (lf 95117487743109) (lf 95117487743109)) (node (lf 417811) (lf 15772418144) (lf 417811) (lf 417811)) (lf 5704933395) (lf 893035)) (node (node (lf 2080563207) (lf 3359103) (lf 2080563207) (lf 2080563207)) (lf 106115557187765) (lf 66526963769369) (lf 2056437)) (node (node (lf 53328528793625) (lf 13087522846) (lf 53328528793625) (lf 53328528793625)) (lf 125907571875973) (lf 53332690001999) (lf 8389615707))) (node (node (node (lf 13221568645) (lf 3490073) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (lf 13758931085) (lf 61029942616135)) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 16912449643) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 121510599237843) (lf 16980484301)) (node (node (lf 17044376608787) (lf 116557896908816) (lf 17044376608787) (lf 17044376608787)) (lf 7084401006900703232156) (lf 1117015867454554312) (lf 8389599349)) (node (node (lf 123708011454621) (lf 12886237248) (lf 123708011454621) (lf 123708011454621)) (lf 98531217785703672605851654) (lf 140202833862871) (lf 70926889492541))) (node (node (node (lf 10134610055) (lf 3244331) (lf 10134610055) (lf 10134610055)) (node (lf 7449468967) (lf 16912449603) (lf 7449468967) (lf 7449468967)) (lf 14966972615) (lf 9076870067985174806694)) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (lf 532521) (lf 103367511405016791359471638) (lf 140203773452495)) (node (node (lf 51129237069845) (lf 13422362648) (lf 51129237069845) (lf 51129237069845)) (lf 1581121) (lf 53332555767885) (lf 16980549813)) (node (node (lf 55528357404677) (lf 1925283) (lf 55528357404677) (lf 55528357404677)) (lf 44535120453701) (lf 1843297) (lf 2089087))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953460911) (lf 126458065109076) (lf 12953460911) (lf 12953460911)) (lf 14027448521) (lf 16712016103)) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (lf 12819341499) (lf 66526426882133) (lf 129757943038128)) (node (node (lf 86441664369572614550765582) (lf 10469531676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1630403) (lf 139103322218709) (lf 16712130791)) (node (node (lf 6912598055) (lf 126455112319016) (lf 6912598055) (lf 6912598055)) (lf 119311039013001) (lf 123709890896033) (lf 70927023841401)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957384) (lf 12885450816) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5436448837) (lf 107598678076773038304034852)) (node (node (lf 918828891648401540) (lf 3408215) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837768498751226002) (lf 126459138850916) (lf 837768498751226002) (lf 837768498751226002)) (lf 14698586323) (lf 1941739)) (node (node (lf 118208171532423) (lf 3506559) (lf 118208171532423) (lf 118208171532423)) (lf 139100906021045) (lf 136903762043093) (lf 2056439)) (node (node (lf 35736342732825) (lf 123155906297886) (lf 35736342732825) (lf 35736342732825)) (lf 8412634141899923931268) (lf 53332689936415) (lf 17114833147))) (node (node (node (lf 13221666949) (lf 3440925) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 14228676692) (lf 7315234829) (lf 7315234829)) (lf 1695823) (lf 61029808365607)) (node (node (lf 7674638247921714299016) (lf 3228003) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 516135) (lf 139654620758136) (lf 516135) (lf 516135)) (lf 119311307415701) (lf 9298226494919463764140)) (node (node (lf 10404369013426501148690) (lf 136349106503696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8523341883) (lf 104576584825608357357961242) (lf 8389566565)) (node (node (lf 303139) (lf 13423108168) (lf 303139) (lf 303139)) (lf 113812943986823) (lf 140202833862815) (lf 114852675792889672121417788))) (node (node (node (lf 13356032135) (lf 3408183) (lf 13356032135) (lf 13356032135)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 16040714383) (lf 57731273498665)) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (lf 991273) (lf 122610110881943) (lf 16040960233)) (node (node (lf 85837127663781805736230924) (lf 15301640216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557105825) (lf 68725987057693) (lf 2023543)) (node (node (lf 125905692598437) (lf 16912769148) (lf 125905692598437) (lf 125905692598437)) (lf 44535120437257) (lf 70925010329633) (lf 115457138711704186634747966))) (node (node (node (lf 92918464454789) (lf 3195211) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686313) (lf 139652204838996) (lf 11879686313) (lf 11879686313)) (lf 123709085556937) (lf 128108608430249)) (node (node (lf 810733704834072708) (lf 3449251) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819325107) (lf 53332287348761) (lf 958547)) (node (node (lf 122606352326811) (lf 117658213859356) (lf 122606352326811) (lf 122606352326811)) (lf 46734412161093) (lf 139103322218653) (lf 16577781975)) (node (node (lf 127005338443943) (lf 138549740404776) (lf 127005338443943) (lf 127005338443943)) (lf 8560262138234951729288) (lf 1013431976714764448) (lf 70927023808577)))) (node (node (node (node (lf 1409359877) (lf 3178765) (lf 1409359877) (lf 1409359877)) (node (lf 1433773) (lf 117660629778496) (lf 1433773) (lf 1433773)) (lf 7315496973) (lf 9003074085041039229124)) (node (node (lf 25840603766799) (lf 3539287) (lf 25840603766799) (lf 25840603766799)) (node (lf 3557072917) (lf 138553766936676) (lf 3557072917) (lf 3557072917)) (lf 14698569875) (lf 1941613)) (node (node (lf 18143619768341) (lf 86871082516496) (lf 18143619768341) (lf 18143619768341)) (lf 139101174472885) (lf 123709622493385) (lf 2056419)) (node (node (lf 53328528744465) (lf 136350046027806) (lf 53328528744465) (lf 53328528744465)) (lf 47834058006599) (lf 69825364451359) (lf 17114816699))) (node (node (node (lf 4764803079) (lf 3490079) (lf 4764803079) (lf 4764803079)) (node (lf 12684992677) (lf 15033983072) (lf 12684992677) (lf 12684992677)) (lf 5436465167) (lf 108203214782563847118569510)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 4228276247) (lf 9003002018649834406036) (lf 13503516619794991923246)) (node (node (lf 102815008776339) (lf 10603446296) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117051) (lf 9224371956933029675162) (lf 7852564533)) (node (node (lf 1351843) (lf 14362632278) (lf 1351843) (lf 1351843)) (lf 127008023109831) (lf 140202699579599) (lf 139104664527069))) (node (node (node (lf 40133315338247) (lf 3178813) (lf 40133315338247) (lf 40133315338247)) (node (lf 12819226767) (lf 126457259802696) (lf 12819226767) (lf 12819226767)) (lf 44535523123217) (lf 66527500738633)) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (lf 3557105689) (lf 8191327264458147414166) (lf 16040927409)) (node (node (lf 121506840682645) (lf 16643981336) (lf 121506840682645) (lf 121506840682645)) (lf 869299194305052832) (lf 68725718491165) (lf 991351)) (node (node (lf 125906229502117) (lf 105564391079976) (lf 125906229502117) (lf 125906229502117)) (lf 99135754527527676485877768) (lf 106390194929471084095537184) (lf 115457101795695841518534718))) (node (node (node (lf 756683911430455428) (lf 3342667) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106114751733905) (lf 14362173526) (lf 106114751733905) (lf 106114751733905)) (lf 14027432081) (lf 136904835899593)) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311931) (lf 53332287332425) (lf 1007715)) (node (node (lf 8191210140627843104910) (lf 10469859356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 55530236715013) (lf 139103053652125) (lf 1121531563521933528)) (node (node (lf 1384489) (lf 13087703092) (lf 1384489) (lf 1384489)) (lf 12175328519692063703106) (lf 6913040483) (lf 70926889394241)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3227925) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1433763) (lf 12885778496) (lf 1433763) (lf 1433763)) (lf 15906513101) (lf 9003074083391570215076)) (node (node (lf 113809185431687) (lf 3318163) (lf 113809185431687) (lf 113809185431687)) (node (lf 846776247694688404) (lf 138553901154406) (lf 846776247694688404) (lf 846776247694688404)) (lf 102762974726248130400632852) (lf 13429788191944845393964)) (node (node (lf 1677893641) (lf 105562780467216) (lf 1677893641) (lf 1677893641)) (lf 103915996946589) (lf 1008925627905638600) (lf 1859763)) (node (node (lf 123705863954589) (lf 11275624488) (lf 123705863954589) (lf 123705863954589)) (lf 56629748359175) (lf 69825364353055) (lf 70926889607277))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 15906218125) (lf 15436636262) (lf 15906218125) (lf 15906218125)) (lf 7449731087) (lf 9076870068535266394278)) (node (node (lf 10403094675) (lf 3359079) (lf 10403094675) (lf 10403094675)) (lf 532533) (lf 1761367) (lf 16040911023)) (node (node (lf 981886983952629915) (lf 12080021528) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551866527) (lf 53332555816989) (lf 16712114389)) (node (node (lf 1351717) (lf 15302156388) (lf 1351717) (lf 1351717)) (lf 8486430125394151096454) (lf 8265145767599913156766) (lf 1139548161054572732))) (node (node (node (lf 40133315338245) (lf 3227975) (lf 40133315338245) (lf 40133315338245)) (node (lf 106114751783081) (lf 139651399532616) (lf 106114751783081) (lf 106114751783081)) (lf 53331750395921) (lf 13282196222757367775272)) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120705049) (lf 9076798001593970114710) (lf 130857723297968)) (node (node (lf 8117414157133615890572) (lf 10940022812) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 581699) (lf 139103053766869) (lf 7986798679)) (node (node (lf 8412526040113556504708) (lf 116559507521576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912455614601) (lf 123710025212065) (lf 1148555360443678910))) (node (node (node (lf 42333143965709) (lf 3211601) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (lf 8265082710607389065360) (lf 16712016041)) (node (node (lf 47830433718279) (lf 3441021) (lf 47830433718279) (lf 47830433718279)) (lf 68723839311901) (lf 48933972287513) (lf 811059)) (node (node (lf 18144022470681) (lf 10940039198) (lf 18144022470681) (lf 18144022470681)) (lf 117111747322053) (lf 1826911) (lf 136905708339416)) (node (node (lf 97318121824421) (lf 123157382692916) (lf 97318121824421) (lf 97318121824421)) (lf 1925325) (lf 1876069) (lf 3227907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ace28184f9149d 0x2ad61cd84eb0981 0xa7e14f870d0551 0x1f4255bc0e703a2) (w 0x1d741998ab98f0a 0x2af624184c49577 0x2afe3d486f90935 0x2b0619b833b0449)) (q (w 0x2b0e37986f90fa1 0x130a562c8fd1169 0x1f02261c4c90de6 0x130a264c7c50e0e) (w 0xa8a3e0c58b09de 0x16dc26a47c5862a 0x24244464ac78eda 0x2aea565c8631593))) (q (q (w 0x23ea566c5910fd2 0x2b464518acf91fa 0x2b562eb8ad38f52 0x188256bc6990a9a) (w 0x2ba30dc61b0e12 0x27e2058091013e 0x1f72310c3430fc5 0xe3a56cc7130e32)) (q (w 0x12cc25b86a1005e 0x123c3a287910f76 0x54405f813c95b7 0x2b76564882082a3) (w 0x2b7e37a87010989 0x12d625e870b0969 0x1d1425ec78f0f75 0x120c272849e95c3)))) (q (q (q (w 0x2b96484890695c7 0x4242634ae791f2 0x2ba6241876309ca 0x135e26b871309b9) (w 0xa8a26ec5a50756 0xe1425c4aeb8e0a 0x1c1c577c0ed15db 0x3ec3e04af18e32)) (q (w 0x283439d84bc8f83 0x280225eca091416 0x2ab2579ca0b0d42 0x1eea57ac7410e8e) (w 0xce41124af78e1e 0x17dc3184af9866a 0x27e428d89fa95f7 0x146c50a4afd9412))) (q (q (w 0x252257fca231426 0x2c064ab89470a36 0x255c4a3851d1299 0x20b647e882c9607) (w 0x2c16483890911d1 0x2202583c78f0f7d 0x288a584c88d1212 0x2c2e54489970346)) (q (w 0x1e063c087050efd 0x17aa586c8f710dd 0xc5c5834b0f88f2 0x25044ac895b0e9a) (w 0x1d1c5834b119292 0x228258ac3171627 0x2c664838b179212 0x1c0a58dcb090941))))) (q (q (q (q (w 0x14246fc81311be 0x23744494b1d8766 0x1a0c3c04b1f918a 0x2c8e37e860a9643) (w 0x228c592c8fd1105 0x2ca633d8616964f 0x130458bcb171119 0x22a645588a89657)) (q (w 0x2212596c73b0ef5 0x128c4178b2f91de 0x240c3d644a3829e 0x2cce1bf84b29663) (w 0x2cd624184e30939 0x135a59bc78f0f79 0xcb43e84b398766 0x2cf633e87809677))) (q (q (w 0x14ae296852b0ba9 0x892296c7150545 0xdfc25a4b3f84d6 0x2d0e13c835a9683) (w 0x2d163a0873b1415 0x1ef25a3c6a10991 0x29aa5a4c70d0e36 0x1b7a5a5c73b0e8a)) (q (w 0x227c43a4b4d84f2 0x2d3e10a83f71092 0x29445a8c7690ef5 0x1cec5044b5394b6) (w 0x1d044fc4b558e8e 0xa2c1514b5794b6 0xd4a5adc0e516b3 0xecc00a4b5d84f2)))) (q (q (q (w 0x2d860e6829e96bf 0x1d1c5b1c3170f7d 0x127437784a496cb 0x854403884a893b) (w 0x2d9e38584da9097 0x1efa5b4c48d096d 0x8925b5c3230e8e 0x2c6455d4b6d8f26)) (q (w 0x106c1f845d98bb2 0x8c41124b6f87de 0x272c522801496e3 0x15dc35384c8948b) (w 0x22e446e888696e7 0x2dde30584a116eb 0x12d25bccb270bb9 0x2dee1bf857301c6))) (q (q (w 0x2222252cb790949 0x15244ac48899156 0x2d7e1b38b5e96f3 0x8325bec2790421) (w 0x23b25bfc1b70372 0x2c944754b8191de 0x22fe48488be9707 0x1e2c3e84b859166)) (q (w 0x2e2635086dc970f 0x17aa5c5c7910a6d 0x212410a4b8d8ad6 0x2e3e3b2877a9093) (w 0x2e463a28567160d 0x2e4e33781f1041d 0x1b325cac56f16d5 0x109436e4b978892)))))) (q (q (q (q (q (w 0x2e6e38687ba9733 0x4d624b81350a6d 0x8425cecb830ee5 0x1b9a5cfc26b039a) (w 0x13125d0c6a904de 0x261c00a4ba39586 0x8ec36f497f92fe 0x83a4c3c6810422)) (q (w 0x23fa5d2c68104f2 0x153c3d64ba791de 0x2eae29987229753 0x27ea5d6c5731681) (w 0x25225d7c9f909ee 0x1e025d8c94709ee 0x1e025d9c4e10c72 0xe0c30e4bb589c2))) (q (q (w 0x1e663cc8722976f 0x2ee639f851b0ef9 0x1adc1fb8b0d11a5 0x2eee4778890961b) (w 0x23bc4334bbd921a 0xf5c5e0c8a5177f 0x2f163c787dc9787 0x244a5e3c109126d)) (q (w 0x239c3ff4bc980ce 0x2f3600088471797 0x2f3e18783210449 0xfdc0008bcb10e1) (w 0x2f4634b87aa9797 0x2f4e40588fb0f59 0x17745eacad10f59 0x1d9c39f877897af)))) (q (q (q (w 0x16242604bd98c72 0x21925eec75b17b7 0x8925efc88311fa 0x1f42188c311064a) (w 0x201c40243259632 0x201e14580c4900b 0xfdc40b88f510d9 0x2f8615f8940902f)) (q (w 0x22d424d86fd0c0d 0x174a5f1c80b1106 0x2b342c8890f1152 0x2f9e455889497cb) (w 0x3845ac4be990a6 0x2fae3c187d096b3 0x1e443914bed8656 0x152c06e849e97df))) (q (q (w 0x1d9c3bc4bf18e72 0x1c0a5fac63917e7 0x127c24d82930c02 0x15243c287ad0f52) (w 0x1cf44ac894f0fd2 0x220439c8bf50e76 0x2384446881311f2 0x1d6c260888f1016)) (q (w 0x120c1ca85891766 0x1de25fbcbd91292 0x2fdc49f8bf98e82 0x1b925fbc6390ece) (w 0x2b442ee4bfb88a6 0x70432d860a95a3 0x2d3634b8b4c97fb 0x24f414b83730c1a))))) (q (q (q (q (w 0x127424d86fd17fa 0x23fc4068885116e 0xafc4a0863b0c72 0x252c1d8894706e6) (w 0x1cf44a7854917ee 0x1cec4ac8741127e 0x25244ad8bf50e4a 0x7ca14bcbb317b2)) (q (w 0x1a5c36f824b04f2 0x13c14b81b90f52 0x25043c2863b0c72 0x24fc3f48549057e) (w 0x1c9439d89590e82 0x2f644a4895b17ea 0x18362668780852f 0x1de45fbc7070fba))) (q (q (w 0x3006241894b17ff 0x2504084833d126d 0x203c42982bf057a 0xcac3b184c1112a) (w 0x2fdc4a5480f8502 0x2ecc0f08395101e 0x24fc5ec89491802 0x1f743ef857f0e82)) (q (w 0xa5c3b38bf50e0e 0x1de214bc6390c76 0x2cac2eb480f8e76 0x2b0413589869657) (w 0xb243c089f307c2 0x281c2238367077a 0x1d9c3bc87410c1a 0x9440f9863b0c72)))) (q (q (q (w 0x284a0f9c04f0372 0x7ca1f0ca1b06e6 0x1d8c26041f38586 0x1c1c3bc460d8906) (w 0x1d9c0f987df17b3 0x7ce14b863b0c72 0x1b7c22086ab0815 0x1f725fac3670dca)) (q (w 0x18e43b381f317b2 0x2f542eb41f38c76 0x1b9411a86dc97ab 0x2fde58b85d697b3) (w 0x300639f850f0eed 0x300e36e8bd90d5d 0x21aa602c7970449 0x2044414486b9156))) (q (q (w 0xd6418c8af89053 0xd52603c19d06b6 0x9ac1128af90612 0x27ea604c19d180e) (w 0x1d0439f8c0b8586 0xa5c31c87670ef2 0x27f41d88b56981b 0x127c24e848306e6)) (q (w 0x3546048962981f 0x22145668983181e 0x23fc409880d120e 0x27cc5a687a911f2) (w 0x280416487e90f0a 0x1cf41618a07141a 0x1d9c3b887790e82 0x2ecc31d86390372))))))) (q (q (q (q (q (q (w 0x241e0f785490e62 0x258a503c3730935 0x114c2ee4b4d81aa 0x304659788fe9813) (w 0x1a5c1b687a9093a 0x304e39886190c3a 0x30563d686f9093d 0x1ffe40087ff0001)) (q (w 0x27c2400c73d0c2d 0xa5c0f9890705ae 0x2c245ed4c17981a 0x3066241875b093e) (w 0x306e128824b06a5 0x1b7260ec2d7052d 0x65c2ee4c1f88a6 0x1b7413e84531236))) (q (q (w 0xbec34b89d70dbe 0x228c47f87ad0f52 0x220c442880b101a 0x15243988373093a) (w 0x1cf43bc488581b2 0x277444289e51843 0x306460e89e10762 0x36460b87e90f0a)) (q (w 0x18ec31c8767072a 0x241c2a487311766 0x221614b81f3181a 0x305e31c87671841) (w 0x196c6078bdf07a9 0x2754500806906e6 0x303e1ca87710e82 0x1b7c372841f0d5d)))) (q (q (q (w 0x305c6078778983b 0x1cc45d986390ece 0x7cc60689070a92 0x2832607c885052e) (w 0x4746044c1797f2 0x22943d486970dba 0x219c405880d11f6 0x1e141b983d510ca)) (q (w 0x2804034865b0fd2 0x1d0439e89d5141a 0x1d9c1ca8c0f0ef2 0x1cc45d9863b0c72) (w 0x7cc60689070a92 0x175a406c885052e 0x223440988a1023a 0x1d6c2c48c1917b6))) (q (q (w 0xec43f489fd0906 0x1dc43a08b57141a 0x15243988bb3072a 0x3034442880d0ef2) (w 0xa5c31c876703e6 0x2036249879883e7 0x204e4fc83731401 0x2152433c4611239)) (q (w 0x7bc11248559022 0x241e19587ce910b 0x852408c8111099 0x2f042ee484d979a) (w 0x211e423821496af 0x2ece3d48c11093d 0x23e424f86f90f51 0x181a5e6c7311102))))) (q (q (q (q (w 0x21c41fb4bdb8dee 0x3036183822490e3 0x303e30581bf053d 0xc7e18f830d0449) (w 0x126c60cc6f90f59 0x23ee405888311f6 0x1862607c6fd181d 0x2b144324c238d42)) (q (w 0x309e06a896a984b 0x27ca614c2370545 0x30b61648c2b8586 0x2d32434c8dd10d1) (w 0x220c24e4b4d81b2 0x1ab430c480b9016 0x6640c889649107 0x30c637d87d0985f))) (q (q (w 0x2619cb251045 0x2d123fdc7fd0ff6 0x1d9c3bc87fd8586 0x7ce14b81f30c72) (w 0x175a14bc54b093d 0x6442eb4c358a96 0x301634a8c04986f 0xd4261ccc33093d)) (q (w 0xb344eb4c3b8342 0xb344f84c3d8592 0x16245fb8bdc987f 0x310e3c787de9883) (w 0x1872622c48317b9 0x2c5c2ed4c478716 0xe2c25a4c498986 0x27842c489f09897)))) (q (q (q (w 0x313e02983d6989b 0x31463048b75093d 0x131a629c48d09b1 0x2fa63b182bd17d2) (w 0x303262ac7410ef9 0x13a44fe4c0d8626 0x27fa62bc93f13f6 0x14745818c598586)) (q (w 0x1f7422383bd078a 0x1dfc5ff87070e82 0xd9c3b387710ef2 0x7cc31d8639009e) (w 0x256c1618c168c77 0x18e63b386390c76 0x18ee30e84250c31 0x2fa23bfc9091165))) (q (q (w 0x1b7a5ffc3330212 0xd1260bc6e5083e 0x86c1ad83530346 0xb40ee8231042e) (w 0x147459e4c5b8546 0x18c437b87d698bb 0xe6c2ce84c298bf 0x1bf43184c6189e6)) (q (w 0x9946064c63898e 0x2b8a632c35906aa 0x12ca633c0d50aaa 0x14642b3877b0e26) (w 0x1ef430982a098d3 0x1e043bd870f0e2a 0x19c43bc46138e82 0xd6c1388ac098d7)))))) (q (q (q (q (q (w 0x144c5a84c6d86aa 0x31be11882a096a3 0x31c611a87bd0e36 0x2b766308add0245) (w 0xd5462d81d715f1 0x99c1ac4c5b8542 0x316c606833918e7 0x31de063812298eb)) (q (w 0x2ca63cc27d06b1 0x155424f4c7b8142 0x4a40958b4e98fb 0x30ce619812298ff) (w 0x320613986cf0481 0x1f5a641c8ef1219 0x1dea642cabd177a 0x1de2643c73f0a32))) (q (q (w 0x1d04644c7670cce 0x2f7e5ef83d89917 0x5fc06a8c330941 0x323e3a08b50991b) (w 0x1352648cba7116d 0x168426a4c938b4a 0x8c414f4c958926 0x3cc0914c9786b6)) (q (w 0x2af4584849e81e7 0x1a403189249933 0x24963988c6680c7 0x15544848881093d) (w 0x120c55e8b4d111a 0x1c9439f89fb18ae 0x89262bc963097e 0xd6a633c3090632)))) (q (q (q (w 0x30e40914c9b84e6 0x327639a84a09873 0x131a64fca1b07c2 0xa8231bc637163e) (w 0x328610d828903ba 0x2b02651c1a706b5 0x32961aa835b04e6 0x329e35986b5169d)) (q (w 0xfca654c6fd0c69 0x199c3c04cab88f2 0x2b2e56583d4995b 0x13945718b09098d) (w 0x2b8e241875f0736 0x132a657c59d1575 0x214444982bd0e02 0x1f5c37d82bc9963))) (q (q (w 0x23bc46e890d10a2 0x2502428c8c3118a 0x68c63a4cb3859a 0x22ac463863498eb) (w 0x2ffc65ac8950dfe 0x24fc63a893715d2 0x1d944ad81e30582 0x13840fb87050e2a)) (q (w 0xe6c32a89551276 0x1d7c2e387711606 0x252c28c89490906 0x7f431a4cb78a26) (w 0x23f443288c107aa 0x17dc1b98bfd116a 0x1cf43a0894f127e 0x1d7c65b87790e4a))))) (q (q (q (q (w 0x252c4a486550736 0x138428985191606 0x7f63b885c70f02 0x22d61cd867d128d) (w 0x1d045fec2c1127d 0x32e6338894e996f 0xd641aa82671819 0x24ec08489370346)) (q (w 0x17dc65c4cbb92aa 0x22ac4638cb98c6a 0x192465d84c7112a 0x1dc4581839b09c2) (w 0x2524241875f0b8e 0x2fa244ac1e30a32 0x32d63af84c7196a 0x2be464dc3131935))) (q (q (w 0x32d408489370346 0xb0449f88950656 0x25241cd848303c6 0x138428c8b031296) (w 0x171c65b877b16a2 0x24ec0fe86490ee2 0xc4c62d489592aa 0x32e262dc1a315f2)) (q (w 0x16746584cb78c92 0x24da658c3330212 0x231446e8cb118ea 0x255449d81f7196e) (w 0x24fc45a81e312b6 0x1d943b4894b0582 0x225438287150e9e 0x11bc2fa41fd83fa)))) (q (q (q (w 0x214431948958ad6 0x22d660887b090a3 0x22ea45bc8ef116d 0x2dd43034c759156) (w 0x320e64188c29963 0xd541ad827315f1 0x231646e88c4996f 0x17ca65cc55515c5)) (q (w 0x78c31a4cbb8b52 0x11a42d285f2997b 0x16842ae85ee997f 0x330e33e8a4e9983) (w 0x31fa662c2c11419 0xb340fe4cc7812e 0x7f616689511966 0x1df245cc8dd1171))) (q (q (w 0x92c1ac48dd8e7a 0xc4c6068af91993 0xd6c1388af89997 0x28412e4ccd86aa) (w 0x30346658af904ca 0xd6a665cccd0626 0xcec5608c0d04e2 0xa8a667c1a918ca)) (q (w 0x334e3df8cd18e36 0x126c2508539018e 0x7f46458bfc99ab 0x2e9c47641fd859a) (w 0x1e143f387730f5a 0x2b2447448ed8e4e 0xe6c3b984c3174f 0x2c143b94bfd89e2)))))))) (q (q (q (q (q (q (q (w 0x1dcc5d384c4960b 0xbca5d3c4e70906 0x2ef455e4cd78266 0x1f9c5828ab8977b) (w 0x142c6294b058ea2 0x8c012829e99b3 0x3376167895699b7 0x127a0fec1fd059a)) (q (w 0x295a5c1c7731706 0x29b266fc65d0ca6 0x1ef2670c7270e56 0x1dfc4464ce38d42) (w 0xe6c1b984c70c16 0x31c14f477f8bee 0x2dc61268b7099cb 0xa8c154828906b6))) (q (q (w 0x16745de8cae8553 0x190a5dec7630212 0xbc46714caf808a 0x2e9e3aa8ba685e3) (w 0x1ea2673c90b0f9d 0x2b046394ce99822 0x1c2438f82a098e7 0x33b635d87dc99d7)) (q (w 0x33be384871f0549 0x1b92678c24f0fbd 0x242679c67308f2 0x2014000442d885a) (w 0x53c03e8c7e900b 0x18fa67ac181029a 0x168426b4cf78ed6 0x31fc1818cf499f3)))) (q (q (q (w 0x59c0b28099012e 0x20be0c0882f106a 0x2ca67dc06707b1 0x7641524cfd8136) (w 0x51c0b24cff8e96 0x220441a84a10936 0x2234448890911de 0x120c2728373098a)) (q (w 0x17dc31941478e6a 0x224661482a4911b 0xe6c484c5f70c69 0x1fac3d64c298ebe) (w 0x30143ef4d018f0a 0x32e606a8cb89a07 0x341623c866907e1 0x2492683cc330939))) (q (q (w 0x13cc52d4c339866 0x209c63a860a9a13 0x1cd464681230dfa 0x30f44a04c7582fe) (w 0x342e1668956991b 0x44e08a800b0225 0x4560d18af906b1 0x3436005800301e1)) (q (w 0x2af20fec2c703f9 0x23bc4614d0f89ca 0x2e9e3958ba69187 0x3012688c567096d) (w 0xc2c1124d13849e 0x1c9c5824d158636 0x345e2ce8982960b 0x346639c80dd18f9))))) (q (q (q (q (w 0x326268dc5fb0c79 0xe6c2604c998906 0x20e642d88389a3b 0x24fa68fc7850f9d) (w 0xed46824d21859a 0x1f843618c049a0b 0x1c5c30f4d238fca 0x89419f87e09a4b)) (q (w 0x1a3c3de4d27980a 0xd5415182a90e36 0x1c3c3f242a9862e 0xdcc54b47e38fc6) (w 0x8e40ee47e594ba 0xcec3f040298052 0xa2694c7070e0a 0x6ec1474029836e))) (q (q (w 0x1a5634a879a851f 0xf0a366c6910d99 0xd9c1df43c386ce 0x17f61b585fc877f) (w 0xe4a1dec3670779 0xd941c6439386ca 0xe3e1b2838e871b 0x13721c8c3650721)) (q (w 0x6e40fa44dd8a22 0xf061b383c083eb 0x772357c68f0d5d 0x6dc0ed41dd836e) (w 0x77e0db81de83b7 0x30023cdc691172d 0x6dc5b84b978ed2 0x1a7e343869e96e3)))) (q (q (q (w 0x2baa34ec6870d39 0x6c40f54aeb8e2a 0xdf61ae837c83d7 0xea21d2c35f0749) (w 0xd7c1d343a986be 0x72e0d781ca874f 0x1ada35cc6890d71 0x1a2c2fc46b78d12)) (q (w 0x2e4e0368b928bf3 0x220a5dbc749176d 0x138c62248838e86 0x31163a48c469803) (w 0x2ad2614c64d1851 0x1d7459d4ab58ebe 0x311e07d8c609677 0x31c2630c73118f9))) (q (q (w 0x1d444764c718642 0x261e137898691db 0x2f9210ec21d17e9 0x88c6504be58fd2) (w 0x31f60d08ccc97eb 0x2b5a56dc40715b5 0x1d7c31b4ad78e5e 0x2ece3988bb28c6f)) (q (w 0x317a5fec75f17f9 0x1a246534c5f8eb2 0x329e0d08cca9943 0x214262bc74118ad) (w 0x3c04f48518ec2 0x31d606a8c74813f 0x1dfa665c74719a9 0x200c000477f8ebe)))))) (q (q (q (q (q (w 0x7e404801e8003 0x2ea01ec8150079 0x206c05d48039032 0x202642182148177) (w 0xfda10ac8450429 0x21bc1fb481590da 0x206e43983f69033 0xfda421c87507ed)) (q (w 0x21e420c43f790ee 0x106643d8418908b 0x14ba436c8990a5d 0x226c297486f913a) (w 0x21ce45785f88a5f 0x1c0a2fcc8b10bf1 0x238c381487591c2 0x1c0e472870290ef))) (q (q (w 0x211200fc8fd003d 0x23f4436484591fa 0x21d647e887490db 0x209a43bc8ef10ed) (w 0x22ac41b48279156 0xf6455803c906f 0x1062401c8ab1005 0x22ac43744199156)) (q (w 0x20c642d883090df 0x202205dc85b0175 0x23d440a480991ea 0x85647b8214902b) (w 0x207a40cc8f71031 0x239c41e481f91ce 0x216e473885c907b 0x232a42ec8e710bd)))) (q (q (q (w 0x239c439485f91ce 0x206e46b881a90e7 0x210a000c89f0001 0x21644204843913e) (w 0x100620080149083 0x521b4c3690029 0xd9c00a436586ca 0xdae1b5801486cf)) (q (w 0x521fdc3fb0029 0x276c00a4407880e 0x21e651d801490b3 0x5243dca2b0029) (w 0x284400a4899945e 0x227652480149137 0x5244fca4d0029 0x28fc00a48ab9466))) (q (q (w 0x22c64a28014915f 0x52465ca370029 0x248c00a48d793ee 0x564b4801491c3) (w 0x102a009c0130815 0x2420548e39356 0x3e007840a8013 0x17f2205c9c711c5)) (q (w 0x6f41b545fd837a 0x17e60da85f886d7 0x2162439c1b510e5 0x26fc43c4859933e) (w 0x21ee4d7887a90f3 0x226a44cc9b31131 0x273c44e489b934e 0x227e4e9889e913b))))) (q (q (q (q (w 0x22ba455c9b71155 0x24ec45848af9386 0x232e4dd88ca9163 0x238246bc9a311ad) (w 0x257c00a48e19232 0x238e39f8c68802b 0x2b6a472c74718e1 0x19445fe48e787fa)) (q (w 0x23d662b8b4491df 0x1dfa04fc003013d 0x704307477f8c9a 0x19cc1c183f28383) (w 0x4c52248f788f2 0x23f65528009001e 0x24662d185ab001d 0xa8a491c23d0f7d))) (q (q (w 0x1c6c3cb88910652 0x74c14582a4928b 0x11e434083f092bf 0x139c2788a4e92d3) (w 0x1cac3948a649357 0x27e41cd8a02938f 0x1f8412c834293b7 0x21124fbc78f178a)) (q (w 0x155c1b8807f08ba 0xdcc52f445d8d32 0x195c52748459532 0x139c55e4a1194ca) (w 0x1c1c4a24a2b8eaa 0x1c9c3948a96928b 0x28ce23485ea945f 0x195c5004a378b56)))) (q (q (q (w 0x1ec2514a3b93f2 0x59a251c73506f6 0x59c04c8165198e 0x29261198d12947f) (w 0x29aa526c33b06b1 0xdb425d4adb89f6 0x315e01682a097fb 0x8945facbf50512)) (q (w 0xd6c1aa88e5049a 0xa40af4c698552 0x12145e5415f853e 0x35424e4c71890e) (w 0x152c06a84a4998f 0x2d5e5ab83d8999b 0x127424d80c7181d 0x2c945628c0f8e6a))) (q (q (w 0x1efc11a8b6c99ab 0x143c3bd4b6d8992 0x1f82689c7690e7e 0x1d1c6344d2b8f1e) (w 0x8ec0ee4c69862e 0x1c6c15082a3005a 0xa8a696c4c90f7e 0x892697c28917ea)) (q (w 0x1ffa132c27104ca 0xcac1a840f581ea 0x2e1e2c18b8684e3 0x2232698c71909b5) (w 0x16142eb4d3383c6 0x34de01780f09a6b 0x1f7269cc28919ad 0x31269dc6b10afe))))))) (q (q (q (q (q (q (w 0xa2c69ec495021a 0x175a098c0e10262 0x14ec2c18b871632 0x35062c185d69a7f) (w 0x16ec6954d438a76 0x1db46954d458eda 0x34d629d8d349a8f 0x2c945728ac3093d)) (q (w 0x35262eb88a31142 0x1efa6a5c5b111f9 0xcf46a34d4d8f26 0x14fc6a04d4f8b76) (w 0x24621380909a83 0x354619985910fa9 0x2b1a6a9c0eb096d 0x157c47e4d558756))) (q (q (w 0x1e3c59b87bf0852 0x35662b88b329aaf 0x23f26adc0ed096d 0x26aec5b90b66) (w 0x4c44d4d5f8192 0x227a6b0c009001e 0x358e5558009001e 0x1c604280710169)) (q (w 0x3d2042c33d06ad 0xcf469540f581fa 0x2ce60878b3881fb 0xc126b2c5490bb9) (w 0x32c3ff430590ae 0x359e34687a890af 0x35a6075850d096d 0xbe46b5c7890f59)))) (q (q (q (w 0x2bbe3a68aee9adb 0x35be086810f1489 0x35c61b0835d0935 0x2b026b9c6b10dc5) (w 0x233434f4d758d52 0x21f26bbc687102a 0x2f3a43ec463102a 0x35e60dc869104aa)) (q (w 0x2f8a6b3c6871acd 0x35aa6bdc69906f2 0x67404242f785ee 0x35ae01d8634810b) (w 0x127c24e837918e1 0x10f43184d7d9ae2 0xc5c18a897a9aff 0x35ae01c8d6a9b03))) (q (q (w 0x181a6c1c6bb0dc9 0x1aa457c4d858bee 0xa9c38d87be9b0f 0x1f326c4c747062e) (w 0x181a6c5c68d0d12 0xec431e4415882a 0x35ae2fb8d6a9b1b 0xfb26c7c48d0975)) (q (w 0x1d4c4844d9188f6 0x364e34b87ba9213 0x35a63a6848d1ad1 0xd925edcbdb0f55) (w 0x11841ec4d958062 0x366635481dc9b2f 0x33f26cdc0ed1139 0x3ac25d4cfd8342))))) (q (q (q (q (w 0x6dc6ca4d9d891a 0x35865108d609b2b 0x367e3fc87f31449 0x3686343868b0c0d) (w 0x15ea6d1c78d0f9d 0x2f126d2c4b90846 0x1aa459b4da78d82 0x241a6d4c7470642)) (q (w 0x4c1b349078d62 0x348c13983569b57 0x1a726d6c33d033a 0x1ada468c84311a2) (w 0x217443848db91b6 0xbf617e884c9b5f 0x21361ab8d870dcd 0x4c004800f1155))) (q (q (w 0x123426f4a7994f2 0x2f0e5e185dc9b0f 0x1f4a6d8c4850935 0x2b943e9c7d50de2) (w 0x36ce64187d28fab 0x348a699c7611a65 0x2b046814db59582 0xf52681c27304ce)) (q (w 0x32443034db786ee 0x1cbc34c840f0f52 0x11ec0d0884c9923 0xcc4424484d84fa) (w 0xbd419583529b73 0x119c23888fc9b77 0x12e4211838e9b7b 0x140728dbf896e)))) (q (q (q (w 0x370e3c987bc9b83 0x126c6e2c6050f51 0x2f1412c8d269b8f 0x1ef26e4cda91a8e) (w 0x372e1128bcf0d52 0x373626a804d0221 0x1e145ea4dcf89b2 0x374e0078d949ba3)) (q (w 0x1aec3ee87170c7d 0x1c5c31e4dd58cce 0x375435d81f30fba 0xd046914dd58cce) (w 0x16342c188709baf 0x376e59284a09bb3 0x2aae55580131ac5 0x17523eac7d51141))) (q (q (w 0x143c25b4bc19782 0x1ac43e94d63891a 0x377e5628da09bbb 0x37862a3845b0ba9) (w 0x30326f1c32316e5 0x31f46538c6504b2 0x15242eb4ca78342 0x151c22f85dc9bcb)) (q (w 0x9cc13382249bcf 0x6ec0db82a09bd3 0x37b66d48ac09bd7 0x3c26f7c71b0549) (w 0x37a41a94df182ae 0x2b0436487e29be7 0x8926fac313181a 0xd4c364871b18de)))))) (q (q (q (q (q (w 0x37d66fa87e30fc2 0x37de5ea87830fbd 0x37e666a88a30ba9 0x37ee66a82f511f5) (w 0x37f607580ed0029 0xd6a6ffcac50c0d 0x329c4964e0184fa 0xecc6d5492d9526)) (q (w 0x3941b34a938756 0x380e2468aee9b57 0x17f26fec0e51bf9 0x9c1f445fd8d26) (w 0x39425c469387e2 0x2c9e593849e9c0b 0x315c1514e078bae 0x382602083ea98af))) (q (q (w 0xda2705c6b11119 0x2c643e64e0d892a 0x1e143e64b198bae 0x38463608c029c1f) (w 0x2b82709c6c30fbd 0x1f7a70ac6a70ae2 0xa8a70bc6c30682 0x1dda70cc0eb063e)) (q (w 0x15fc6fb4e1b8eca 0xc4c6068db50d86 0x26326fbc35305ea 0x34bc6f94e1d81f2) (w 0x315c6cc82a09be7 0x366638787150f7a 0x365a1d4c8610751 0x3546304d9780ca)))) (q (q (q (w 0x38860e5860a9c3f 0x181a6bfc3991afd 0x388e39783710d32 0x3896283850514b5) (w 0x126a713c425071d 0x181c37c88bb1112 0x324620786991922 0x1cbc34c8379157d)) (q (w 0x18c255fcacf164a 0x226a714c4350862 0x1ae2715c06b00de 0x1cbc6fd4e2d91a6) (w 0x2cc01080b09bf7 0x38be2c785da8043 0x1352648c72f1921 0x8ac0e54e318b62))) (q (q (w 0xdec06b849c9c67 0x38de3958c989c6b 0x18fa71ccb810ee5 0x1d943e3863d0c72) (w 0x38ee22483be8c73 0x27c271ec58b1301 0x162c2c889e10eda 0x390645488f09c7f)) (q (w 0x390e40488cd0d39 0x2774722c51b1679 0x176a723c4c30736 0x392e0cb8e4988c2) (w 0x30d2726cce31b31 0x11942f94c3589f2 0x394615f89d69c9f 0x12e2729c4470785))))) (q (q (q (q (w 0x120c5c14e558e7e 0xbc41124b8389ce 0xc5c1ad824d11ca 0xbc63a1899f13d6) (w 0x325e5608313192d 0x1eea154c7470551 0x39663a18e578d42 0x279a178c2f106a9)) (q (w 0xe6c4f34e5b8cce 0x397e27e87729cbb 0x39863b586bb1a05 0x32ba731c37307a9) (w 0xacc31a4caf8086 0x22fc26084c30dfa 0x2c5c2624e659592 0x19f44ee4e678bae))) (q (q (w 0x39ae34b86069cd3 0x2cda736cd150f79 0x1b0c68a83530da6 0x2f4c48546d39886) (w 0x153c1808ab90f0a 0x39be35484c897a7 0x2782738ce410ee5 0x199c3be4e3d9c7a)) (q (w 0x131415887d09ce7 0x39d63b18ac915ca 0x315273bc67711b9 0x399a62ac7690cfa) (w 0x2784626848309c6 0xefa73cc7690eca 0x1e0273dc4d9088e 0x1da45964e7d8ce2)))) (q (q (q (w 0xc5c3388d989cff 0x2e3c4f887e913de 0x3a063a087810ef6 0x37b459b86a11be5) (w 0x27c44f78747062e 0x3a044f687ed0fe6 0xd52740c99f13d6 0x30d2741cc9b1582)) (q (w 0x4245154c359ce2 0x277432889e69457 0x39e63a78e789d0b 0x2f54743c6f91ccd) (w 0x3a2e677861c9d13 0x1eca669c32319a5 0x1bac3e84ad195a2 0x32a455a4e8d8ee6))) (q (q (w 0x1a940eb86189953 0x3a3e0848d0e83af 0xcf448d81891301 0x267c4f5835518da) (w 0x2b246874e9182fa 0x18f40f9863e9d27 0x22843758e7483e7 0x281e39a8a069ceb)) (q (w 0x186274acab51612 0x22e43054e978bf6 0x1d6c55c4e99910e 0x379627d8de49d37) (w 0x2af274ec48d09b5 0x39442c4e9f8ebe 0xd1c61e4ea181da 0x1b4a752c93d1d47))))))))) (q (q (q (q (q (q (q (q (w 0x3a6424f4ea79bda 0x12a44ef854906e6 0x31c39784e10902 0x15241b98df88953) (w 0x11b423b800e9bf3 0x277c0758ea1035a 0x1e5437184531bf2 0x8ec25487230fb2)) (q (w 0x224474882a1037e 0x2b046068de91936 0x171c19d833d066e 0x17f43248e8109c2) (w 0x279c2fb867d13ba 0x31ac4f287790cce 0x1d943a08ea713de 0xb0c4ea82d113da))) (q (q (w 0x267c75289d7127a 0x114c37144a993d6 0x22843d885d50d2e 0x344c4f047d991f2) (w 0xf1c4ef8e651d33 0x22a430385d506e6 0x1ec447f8903116e 0x1d8449e82d113da)) (q (w 0x331a1e3c72f0bee 0xe6c7324cc786e6 0x331c4ef8d1313c2 0x114c2ea88a3164a) (w 0x1f641e386970dc6 0x153c0c887df0f06 0x30344b082670d86 0x13846f982f5062a)))) (q (q (q (w 0x19f44ee86491d02 0x1de433389e70ec2 0x267c75389ef0e5e 0x275c63589e513d6) (w 0xb0c4ea87411d4a 0x24f416889ed0eca 0x5940f38c7e878f 0x20e422a87d9857a)) (q (w 0x225c2ea8e2310aa 0x39943e088a11166 0x3e42fb87610736 0x213c41987d898ff) (w 0x37e466a845b08aa 0x278468989df06e6 0x27a44ec899d18fe 0xb0c4ea82d113da))) (q (q (w 0x1f6649e80f90ec2 0x2b244f0839b0985 0x17544ef88a11a26 0x69448d84611bf2) (w 0x3a944eb87d912c2 0xb0c4ea82d113da 0x22ca3ecc93d01f2 0x6fc1cd86091cca)) (q (w 0x3ac689829f13c2 0x153c3d289df12c2 0x9fc74887d90a92 0x30344c082271936) (w 0xcec19e8ac10952 0x27bc39783c70656 0x27743b085f71d4e 0x31ac33e89e713ca))))) (q (q (q (q (w 0x1de427086490cce 0x27543b287411d02 0x27ac16882c313da 0x3a944eb893d133e) (w 0x57c0d2891a878f 0x275462480eb08c2 0x275c49e82c30202 0xf1c1cd815f9d4a)) (q (w 0x12a675289d71d22 0x396a63fc2d11279 0x1de429c85ff0952 0x344c4f087650e7e) (w 0x153c4b08c7f13da 0x2752254c54913be 0x12a418a8df98586 0x275c2a78961127a))) (q (q (w 0x1dec28d89dd1d4a 0x31fc4f687650e7e 0x37e2254c54913be 0x3aae3bc8ea98e82) (w 0x3ab63b2893d0cfa 0x3aae3b28eab1279 0x24f2754cea91279 0x27ac6f94eaf9bf2)) (q (w 0x277a758c5ff133e 0x9fc3808e19140e 0x199c74189e70fb2 0xcf45608981044e) (w 0x2c94758832b0676 0xc5474885d71146 0x3aac3248ea91d5e 0x267c4f58ead13ba)))) (q (q (q (w 0x12a41e38ea513ae 0x3aae16889ec9d53 0x348a754c93d1d52 0x1c340d682f302de) (w 0x37a413987050e0e 0x3a0c1a98df304fa 0x277a0b7c9eb133e 0x331c56f8e999d32)) (q (w 0x19244f389dd0fb2 0x1d043bc86670cfa 0xb4407c89ed0eca 0xcf45608981044e) (w 0x27ac741816f0656 0x3a944eb85c7133e 0x2b244518b250bfe 0x25840c885d71142))) (q (q (w 0xf1c254893d1d52 0x19243b989ec82df 0x1b0c6fb8c1d0eca 0x1eb419d86f104ce) (w 0x5bc17a8c0d0626 0x17fc3ce899f13d6 0x2e044518acf0e5e 0x25840c885d7114a)) (q (w 0xf1c254893d1d52 0x24f46fc8ea513ae 0x1cc455a8e9882df 0x99460343c78dde) (w 0x246c4b083098612 0x65c0c88e911302 0x24f44cf89eb030e 0x1f6639e8c6a8953)))))) (q (q (q (q (q (w 0x5bc4f28adf8eca 0x1dea0b7c93d1d56 0x27b44ef876d0e7e 0x13bc28384fb13c2) (w 0x2c1a6fbc93d09c2 0x1b4a748c31d0aea 0x267c4f5831b1582 0x1b4a74cc7650e76)) (q (w 0x1cec74c8b371aea 0x27bc4cf89eb0eca 0x3a944eb8df702de 0x175a0b7c93d1d56) (w 0x3aac49e4325864a 0x391e72389de9aeb 0x1da473c86b713c2 0x19c434e877907ea))) (q (q (w 0x27942eb88a11592 0x198c2fd81f287eb 0x17fc6f9469d8ece 0x234c46682b107ea) (w 0xcac12482151012 0x26744f58b191572 0x3a944eb899f13d2 0xbd42eb88a115ca)) (q (w 0x1e145ea8ad5045a 0x27543a0816f13e2 0x1d7455c82e51aea 0x2f542eb88a115ca) (w 0xb0c0b789f10f0a 0xf1c4ee4215927a 0x1ac434e89e71c8a 0x1cbc58c89df13ca)))) (q (q (q (w 0x1e1410a86e90e62 0x2b246ba816f13e2 0x39b210ac5d71142 0x31ac36f870f04ce) (w 0x27ac35886a10ce2 0x13121e3c73b133e 0xfd63b489e10202 0x1de432482af0c65)) (q (w 0x1f3437b86f907ea 0x24f43ac83c70fa6 0x198c3bc43c78e76 0x1cec1e389e70ece) (w 0x4042418e46878f 0xfd44f089e70d3b 0x24f43a787690ece 0x1a7449e43f59592))) (q (q (w 0x1a7455a8e688d3b 0x37cc4ea469d9aea 0x127418e832b01b2 0x281c1b989611586) (w 0x14544ef89dd198e 0x27ac34e89e11a26 0x279439d893d133e 0x5bc4f88d75078e)) (q (w 0x1de472d8ea513ae 0x27bc39d83f5165a 0x2b2445f8ae5042a 0x175c45188a1164a) (w 0x34b46fc42159aea 0x27bc4b0873b063a 0x14e449e85490a96 0xf1e75289d71aea))))) (q (q (q (q (w 0x24f234ec22b1aed 0xc5c69648cd8586 0x14e4466c8cd13aa 0x1cfc723cea513ae) (w 0x8542ff83c713be 0xc544ea4e5b9aea 0x153c4b082c302be 0x27841cd8e5b13de)) (q (w 0x279c1e389df1a26 0x3a944eb893d0cce 0x17fc10a85391aea 0x1e0439f851e82bf) (w 0x171c1fa83c78ef2 0x12fc0af83c51aea 0x130c58f863087eb 0x19342fb839b1cb7))) (q (q (w 0x1ac43b389e70202 0x246c13e86e5078e 0x22842ed8e4b08a6 0x24f425f875b07ea) (w 0x27c475289d70b8e 0x57c1e28d7502de 0x152440789ee87eb 0x27843b48b9713be)) (q (w 0x8546ba815f07ea 0x275407587c482bf 0x19c43bc87150586 0x15242a789df12c2) (w 0x279410a873d127a 0x3a944eb8d7502be 0x1a8457b8c6a87eb 0xfd44f787c58e7a)))) (q (q (q (w 0x14e46ba815f13ca 0xc5c6fc415f842a 0x1cec49e870f0f7e 0x694132835a87eb) (w 0xfd433e87789cdb 0x35d475289d70e76 0x57c4ee82150a72 0x152472289de87eb)) (q (w 0x8546ba83f513de 0x21c20afc15f13ba 0x391a10ac1cb107a 0x1fa44f7873b18d6) (w 0xfd60b789f11aea 0x31ac75288cd13ad 0x57c3f489ef0e76 0x23366ba816f13e2))) (q (q (w 0x95c0ee8cdb015d 0x372c48d86a91c8f 0x1c6c22984610f7a 0xa8c2ea8b710052) (w 0xc5c14f8df31a5e 0xb0c73289d51142 0x147c1cd88cd095a 0x24f44cf89eb13c2)) (q (w 0x1dec75289d70b8e 0x19f44ee864918d6 0x1de433389e70eb2 0x35d43f489ef0e76) (w 0x57c1fa816f13e2 0xd40308bca919b 0x59c09181270256 0x260406a80f902ca))))))) (q (q (q (q (q (q (w 0x11540d28c7d12c2 0x365c2ea8de11236 0x208c41988651146 0x31a46f98cd50656) (w 0x27ac16189d5062e 0x267c4f489d9133a 0x192475289d7127a 0x344c4ef837307ea)) (q (w 0x1de433e89dd119a 0x27bc39d8c6b13ca 0x5bc4f8815f0fd2 0xc5c72640359aea) (w 0xd438782c313aa 0x57c3f489ef0e76 0x27c475289d7127a 0x2e5a01acd7502de))) (q (q (w 0x27844ef89dd0cfa 0x24f427784fb0a0a 0x1d6c64c415f9aea 0x19dc28a877c82df) (w 0xc261848c7c87eb 0x65c48d819112c2 0x57c01a81871302 0x275c4f5899f127a)) (q (w 0x93c63340359d4a 0x67419e83550fc6 0xc7465b415f980e 0x57c4f887e913de) (w 0x23364cf89eb033a 0x275e4cf89eb1949 0x267c4f583191b69 0xf6466a88649797)))) (q (q (q (w 0x19244f2837300ca 0x14543bc8c6b13ba 0x344c740874113be 0xb4416189ed13aa) (w 0x2f2c4eb81a51236 0x38fc2c889e113e2 0x24f446689810b16 0x172c2e685c90afe)) (q (w 0x18410a48cd806a 0x22e4091860b1c46 0x331c66a88871046 0x19244f283730bee) (w 0x27bc39880d513ba 0x277c28a877918d6 0x1d046f6831313ce 0x27546ea8d131d02))) (q (q (w 0xb4416180f913da 0x172449e89e913b2 0x23344b085cb0b9e 0x162c4f0858f0b0a) (w 0x27ac71f8db5044e 0x8564cf80350afe 0x8541a98c0d1bf1 0x38fc6da821704e6)) (q (w 0x15fc49e899f13d6 0x31ac6f94215806a 0x27543b28741181a 0x1b0c16882c313da) (w 0x8544c0833d0fc6 0x15fc49e899f13d6 0x1d946954215806a 0x105c17a814e93af))))) (q (q (q (q (w 0x246c1158d7718fa 0x22e46cb860b0c0e 0x222c443883110d2 0x279c1b98cc70bee) (w 0x1924333873513ba 0x1de44f2851501aa 0x1cec6358b2d13be 0x27b44f787691a26)) (q (w 0x16343f687e91302 0x27c462685910b06 0x27ac4668961042a 0x172449e899f13b2) (w 0x30f401a85cb0b9e 0xdcc5bb4215927a 0x172e61e893c8b93 0x1541be87351af9))) (q (q (w 0x216c07a812300ca 0xdf627d858d1bb2 0x329a2e7c26706a5 0x26042e5899f13d6) (w 0x216e01a89f10b22 0x3604696819d05e1 0x15242a589ef12c2 0xe7c3ff42f18a72)) (q (w 0xdf433180cb13ce 0x20a459289e51bb2 0x228c1ba837306de 0x17745e18b57115a) (w 0x2774230806505e2 0x138428a864913be 0x65c3bd87791a26 0x1da44c0885b1236)))) (q (q (q (w 0x26744f88c4d0b22 0xd449e89e913b2 0x198e3a085cb042a 0x216e3a0876518d5) (w 0x1f8438d88911b69 0x27842c58981067a 0x267c4f58d131d42 0x23363a087650afe)) (q (w 0x258448d84611999 0x267c4f5815f194e 0x85401a857f127a 0x2f2e2e584a91bee) (w 0x221c03088b91c41 0x208c06a8cc70246 0x17dc7368cd512c2 0x86c113831301f2))) (q (q (w 0x37546da883b13ce 0x118422d891b102a 0x267c4f489d913d6 0x37dc148857f127a) (w 0x1d943bc86490952 0x26042c785850e82 0x279439a83731796 0x161601a85cb10b6)) (q (w 0x163e5ab811f0949 0x85449e83730b0a 0x1de432484a91bee 0x1cd43a087650b96) (w 0x1616734885b13ca 0x1de401a88cd13be 0x1d0433187650b96 0x344c0af8e3c902b)))))) (q (q (q (q (q (w 0x15242a789df12c2 0x205429c8b1513de 0x15fc4cf89eb0cc6 0x2f0a331c5cb006a) (w 0x1946fa854f1cba 0x246c3cb89ef08c2 0x329c3f08d2b12c2 0x162c4c0833d02be)) (q (w 0x344c28d89e113ba 0x15fc49e899f13d6 0x2e3c6fb8215006a 0x172c3bc86490952) (w 0x1de20afc7410eca 0x277c3a087650b0a 0x2c544f744a982be 0x277c25485390a92))) (q (q (w 0xbc20afc5cb02be 0x215c1be42f18e82 0xdbc4148b251bb2 0x2d5c45688a306ea) (w 0x65c23080650bba 0x1454324891b13ba 0x27ac3bd8779194e 0x267c4f489d9133a)) (q (w 0x198c0198741042a 0x24f427d8c4d0ed2 0x27c42c8898105e2 0x8562e5803502be) (w 0x8544ef850f18a5 0x16443b48981021e 0x198c0af89f1189a 0x24f46fc80350afe)))) (q (q (q (w 0x3aaa01ac93d1d56 0x12ca0afc93d0e82 0x2da210ac5170706 0x311c4c042f18a16) (w 0xd462e89e286fb 0x2b2445f8c628953 0xddc068801e8b0b 0x20140e3808100c2)) (q (w 0x10fc1fb81e9169e 0x30a4093812b0252 0x5940b38e230c62 0x224c41c8ac5118a) (w 0x16741998897111e 0x17dc4c0817f188e 0x19c413389e5022a 0x40425489dd0736))) (q (q (w 0x1d9c4f8864913ce 0x321c5c787810e9e 0x27a44ec899d0a32 0xc544b08313127a) (w 0x267c4f58c0d0486 0x2d444f0831713de 0x278c0af8c7f13da 0x4541be401f806a)) (q (w 0x322413389dd13ce 0x2b244cf89eb18ba 0x1554241849f1102 0x24f4274873101aa) (w 0xd44f18b5113c2 0x19408081228103 0x147448d89dd031a 0x2044f88b8f199e))))) (q (q (q (q (w 0x120c24f888b1052 0x13a42aa80d50e62 0x2d444f0801f13be 0x25844f78c7f13da) (w 0xc546068313062e 0x278c49e899f13d6 0x1f8a00fc15f006a 0xd541a985e1049e)) (q (w 0x31bc60240818676 0x1b5c3ee41298e36 0x20409487650ef2 0x7c01a89e3171e) (w 0x2082040c99f02be 0x61409187631d26 0x325c4c080c701f6 0x15fc2f085af06aa))) (q (q (w 0x24f403284e9003e 0x267c4f58ccf1236 0x30ca094c03513c6 0x69c4b0810101aa) (w 0xd44f1835b02fa 0x2020e3c93d09d2 0x246c03281c70252 0x2e3c4cf89eb199e)) (q (w 0x24f400f82d113da 0x20601a89e302be 0x27ac0408ea713dd 0x14744ee8765133e) (w 0x27b45a889e1171e 0x278c0af893d05a2 0x14644ef4081806a 0xb444f68b8f0102)))) (q (q (q (w 0x57c01a89e3127a 0x19406a81228103 0x6a40d3891b12c2 0xd44f1893d02fa) (w 0x20842ce8e928253 0x278c0d181291302 0x48a094c75b006a 0x20a40638065030a)) (q (w 0x9f444b82a31236 0x16741a28d0f05de 0x1d6c00f815f02c2 0x24f4080808113e2) (w 0x32dc4c04185849a 0x4a41aa835b030a 0x24f44cf89eb0202 0x14744ee84e1003e))) (q (q (w 0x278c0af8b5113c2 0x71e04089f1006a 0x3aaa1bec59d1931 0x71e49e89df038e) (w 0x8c44ee867703b9 0x27c41aa83530252 0x277c27487810102 0x278c5a889e10202)) (q (w 0x1c541508c57006a 0x24f416889ed0ef6 0x12a60af801f038e 0x4040948c5d13b9) (w 0x2784274808113e2 0x277c01a89e316a2 0x24f40af82d113da 0x19dc0c289dc8253)))))))) (q (q (q (q (q (q (q (w 0x4a41ad823103ba 0xa842548c5b1302 0x278438a84e918ae 0x27b45a8877b0f02) (w 0x27ac4ef81c705a2 0xd44f1893d133e 0x4a6040801f02be 0xa84118867103b9)) (q (w 0x321c3c0871518ae 0x57c01a89e30a32 0x7c1ad81858252 0x71e49e82d113da) (w 0xd12254c86307ad 0x19c45fa81dd042e 0x1c5462b82a30542 0x27b428c8c870f02))) (q (q (w 0xd44f1893d05a2 0x172e2b384c883bb 0x772331c4790dcd 0x4a4040801f02be) (w 0xd44f181c70346 0xd40c28352806b 0x7e49e8eab003e 0x128201acc830f9d)) (q (w 0x7c6fc40819962 0x7e49e8c3d127a 0x1272094c4ff198d 0x61627b815f86e6) (w 0x16040e3c4891ccd 0x11e42f941dd8a7a 0x40426348158a22 0xf4c03289209077)))) (q (q (q (w 0xd741af845308fa 0x216e2fd872290af 0x2336259802f096d 0xccc0b2491b8e7e) (w 0x2b342c889111072 0x26060c885dc92c3 0x35c25b4c2c91285 0x27d25e1c5490e62)) (q (w 0x152c24e4bcb8586 0x32f44ec4bf581aa 0x1924333867f147a 0x30ce462836306be) (w 0xd841af84e91075 0x314e4a18c4d8ec6 0x1fc42a581950bad 0x1f8a62dc4e30b12))) (q (q (w 0x60c7334c638d86 0x17aa635c1090b16 0x250a637c4790a22 0xe1425a4c7f85a2) (w 0x11e45144c8381d2 0x329623c85ec992f 0x1dac36383ad0c79 0x333e0e9829e998f)) (q (w 0x3632676c76b19d9 0x16ac3f14d0f8ede 0x34026bac6c11ae3 0x1d0c6714d7785fe) (w 0x257e3a5895e99c7 0x76a6c6c76f09b5 0xc742644dd58476 0xd8c1af8cbc9bc3))))) (q (q (q (q (w 0x37ce1c184b8997b 0x37d636085bd0fc5 0x1e3c6fbc31b0f79 0x325a710c6ad0e86) (w 0x1d14688485790ae 0x34463c78e16992f 0x136270bc46b0be5 0x386a71ec7690a1e)) (q (w 0x13ec5fa4e3f8cfa 0x12dc21184b89c9b 0x36966d284b69cbb 0x32f63b086551979) (w 0xa8a734c74118ad 0x2b246294e798e82 0x2cea629cbc31102 0x39ca59dc7850fd6))) (q (q (w 0x14643c04e738ece 0x313406c8b1a9d03 0x144c28c8a31145a 0x3a4e1ae836109c2) (w 0x1de274cc67f13b1 0x13426c4ea18eca 0xb3474c404d89aa 0xee426b4e999286)) (q (w 0x143c0264ea5821e 0x2f2a754c769091a 0x1da44a187790e82 0x1cec3b487769d57) (w 0x3a6674c8eaa9d5b 0x1dda755c10f09bd 0x17d2757c7690a26 0x2c245e14eb188e6)))) (q (q (q (w 0x28b452384e30c1a 0x2f0e1af873f0e76 0x3544b383231995 0xd8474989f50942) (w 0x2c9452384e106ba 0x28d44a18c4d111e 0x1ce406c84a09d27 0x18e2759c35d06c2)) (q (w 0x1de438486398d76 0x28e275ac7670cce 0xa940df81d30efe 0x31c33f87790e2a) (w 0xd741b087310942 0x32f44ec87410202 0x3acc4fa8893118a 0x28b4626888f164a))) (q (q (w 0x28a427089430a32 0x1a9c1c74c4d8a3a 0x13bc41d4cbd8d42 0x3ade3b1836106be) (w 0x1b9275cc2cd13b1 0x1ac44908ebb84f6 0xf44318845308c2 0x24861b1835d06be)) (q (w 0x37ca75ec5891675 0x1d146ac4df38e92 0x3afe246850d1ab3 0xfca753c7471d4d) (w 0xed41f74ec188ce 0x1c3c38c804c9d87 0x3b1e14088749d8b 0x2052764c5a91671)))))) (q (q (q (q (q (w 0xc5466748158b4e 0x3b3618a815a9d97 0x2d0a767c2790dcd 0x169c2f54ed1862e) (w 0x3b5624884b69da7 0x98c105825106b1 0x370e3508dc29daf 0x2e2a76cc24d0dc5)) (q (w 0x1d147484b8b8b42 0x168c3ca85369d23 0x12cc38c87ba9db7 0x3b763a2841b083e) (w 0x3b7e3b783b10c89 0x132770c67f0f01 0x3b845214ee38926 0x27660fe89d918fe))) (q (q (w 0x291c6268c891479 0x2c9475989f50e82 0xd7c1b0883b111e 0x250c2898a310ec6) (w 0x27642708519145a 0x220a626cc7f1486 0x1ef411287170462 0x1b9c1278bcf1b86)) (q (w 0x215c35086710dba 0x28e43a08a411352 0x31343ce8e930e6a 0x2c944348eb313ea) (w 0x1d8c41d888f1126 0x14645188a2d1286 0x290c4ec84e10a26 0xd841af85c718fe)))) (q (q (q (w 0x1da428a877a90af 0x27666298a2c9353 0x2cf2520c51518a9 0x146c4ec4c4d8a2a) (w 0x28c442b8a3509c2 0x338a4eccb3d189a 0x19f44074c538f1e 0x31544ec8a4698ab)) (q (w 0x31c59a4c7f8eca 0x2d8c18a82a30a72 0x3acc5fa89f512ce 0x146c3878715145a) (w 0x27645238b3d18aa 0x31fc52585891786 0x3adc277888f164a 0x28c442b8a3506ba))) (q (q (w 0x250c5b48a0f189a 0x276628f878092cf 0x12bc1524a0f8932 0x2cd60e98a478c3a) (w 0x28f4490864d1472 0x1c4438a87670f02 0x2d2490c73f17f2 0x2f2a51cc4770112)) (q (w 0x12fc5078a2d1242 0x224c61988c510d2 0x250c28287631d6e 0x215c51a89671452) (w 0x28c242bc9431d72 0x1b9242bc8571d32 0x111436f492188ce 0x290a507c6e712cf))))) (q (q (q (q (w 0x1b7a42bc85705a2 0x7dc3424a298d8a 0x28d622183ea945b 0x135251ec58b0bad) (w 0x215c4a14b69877e 0x250e5ce849a90af 0x185a5cec49309b1 0x375430b4bc38e3a)) (q (w 0x2f2e385871d0c3a 0x186a5fac72b1cbd 0x1e3c72b4c338d4a 0x14e46c94c7f8e86) (w 0xa5443a4dd58c0e 0x159c3a284b29caf 0x3a4e333880e9cbf 0x18726d3c5ab1b4d))) (q (q (w 0x10941c94e99895e 0x3842349c3e90d26 0x2262708c3f908d2 0x29a400780090026) (w 0x34e619f8d3894d3 0x135c26c83bb1c19 0xa241504e0d8ede 0x97c59f4eb383a6)) (q (w 0x7bc131820e967f 0x112402283c29d6f 0xe4a75cc3e907e6 0x18f2772c02f0962) (w 0x1dbc1de4ee78ed6 0xf52774c63f0c82 0x7ee614839b03f6 0x3bae1978331169d)))) (q (q (q (w 0x1fa42a4878515a9 0xc40ed4eed8e62 0xf5c3268a1a9ddf 0x224c152886903a6) (w 0x130c6168c8d018e 0x194230839b0246 0x2592778c1970202 0x3542968ef38646)) (q (w 0xa5a77ac73b018e 0xc8c50d89650e6a 0x1384152852d03a6 0x120c28e8a190e76) (w 0xa5e38a8515142e 0xa74108824b0419 0x1cd450d452d979e 0xa8429c81d3093e))) (q (q (w 0x14c0914ef78f7e 0x3bdc191852d185e 0x223c4148b25052e 0x3bd42c48e9f112e) (w 0x28746168c8d144e 0x1c543b387750eca 0x138451089a70e1e 0x120c28e8a190e76)) (q (w 0x2c6214bc515142e 0x23ea296c5490f0a 0x4c45847758a92 0x3bd64aa8009001e) (w 0x201e24880e5100d 0x2e2e2ad84931715 0x3bde232846f001d 0x1eec11e82e70449))))))) (q (q (q (q (q (q (w 0x8c1044ef98f7e 0x124c7184efb805a 0xc045d44e318eda 0x212c46d4ba98f0a) (w 0x11840c485da9dfb 0x2cce2b28b329dff 0x16243818be71579 0x6cc24184e30eb6)) (q (w 0x120c3bf4f01836a 0x30a458f84c28eff 0xbfc5ea4f038736 0x3c0c4e04f058a9e) (w 0x6c4341866d135a 0x3c262c885d69e0f 0x380a785c1fd1339 0xdcc3054e038a1a))) (q (q (w 0x3c3e3538b369e1b 0x24e2788c7210549 0xe6c5f44f1385a2 0xd544d684830656) (w 0x179428e81011362 0x26d44e084e10a32 0x1da43b3878116c6 0x6c418b8bf90e1e)) (q (w 0x272449c87470366 0xb244d24f159e26 0x24e432489a59e2a 0x26964d289389e2b) (w 0x238a78bc2cd1271 0x120c30589b106da 0x2b145f3883b0dde 0xe6c27988c1118e)))) (q (q (q (w 0x27044da87611852 0x19b45a889ad137a 0x3c5c4ce86830cf2 0x3c4c4e48f15134a) (w 0x6d40d781b11272 0x162478141af8e8e 0x1d943b389d11382 0xcac15e48e38362)) (q (w 0x274446489d710aa 0x27042bf85891852 0x238c3bc866d1e0e 0x147a464c1b30362) (w 0x1e043888715148e 0x26f433c81d3078e 0x1d1c25f81011192 0x6bc4dc8505078a))) (q (q (w 0x232633f8778878f 0x1d1c1e389b50ed2 0xcac18b8b5c878f 0x215415e82c9052e) (w 0x120c2c484c5112e 0x1d944d8810113a2 0x2fe4270851b136a 0x26b43418b211482)) (q (w 0x26e40d981b1078e 0x19b44e041af835e 0x6c63a787610ef2 0x24e214bc1d31845) (w 0x6be3a381b1035e 0x6be0d78f171339 0x37ca1e3c2cd1339 0x310a4d2c48d0a1a))))) (q (q (q (q (w 0x2722523c6bb0ed6 0x6be0d789c99e26 0xf1a6d9cdb30c65 0x6c649c87410362) (w 0x3c1e358857f0fc5 0x2672789c4250719 0x19fc3be4f158cfe 0xf1e33f83c69e33)) (q (w 0x1de278dc0c71825 0x1da43a08939078e 0x21d4447883a878f 0x26c43c287310906) (w 0x1d94270851913a2 0x6cc3bc87811272 0x6c40d789cd036a 0x270462e89ad0736))) (q (q (w 0xf1c4da87411912 0x6c433f8f0a8363 0x6ce78b8f148363 0x6d63c285890f99) (w 0x1cc43c281011e01 0x1d944d889d11272 0x6bc4e687791c8a 0x26e41e389b50e82)) (q (w 0x26f20d7c1b30362 0x40428f88e3166a 0x26d40d789ad09d6 0x1c543888781078e) (w 0x26e478b899d0ef2 0x24e43a081b30362 0x37ec4758bf4835f 0x3ba20d8c3730cae)))) (q (q (q (w 0x1b7a0d9c6410882 0x6bc4e443c78d7e 0x238e35d8c1c835f 0x26763a583071d65) (w 0x3a0c64d8c731819 0x18fc22483bc935b 0x26d60c38a3c9363 0x2682490c6c11241)) (q (w 0x1e020d7c1af0586 0x6bc49c49a18a3a 0x24e62b787be835f 0x31ea4dcc6c31a29) (w 0x145c2fa426184c2 0x199c31c49bd88f2 0x1b9c22286cc8c73 0xc41c649c18dbe))) (q (q (w 0x1a9c23986e69393 0x274618e8ce2939b 0xe3a51ec31d16e5 0xd8c4394427884e) (w 0xd8e1b185f890e7 0x2cda2fcc4231dc9 0x1cfc6b14b358e76 0x31ee2468e3c98e7)) (q (w 0x2cb26b1c5111d91 0x1d945fc4dfb8eca 0x23de28b88f69c7b 0x24226cec74d1b39) (w 0x1d9c0f949098c96 0x8563a4821483e7 0x1f82741c41d1db9 0x1d0c6e14ec98eca)))))) (q (q (q (q (q (w 0x2d8e3a08b629b87 0x3ada6adc74d1ab5 0x1d2c7594eb78cd6 0x239e2af88e69d67) (w 0x7026a8c75d1aa1 0x1e3c4a241c18e6e 0x37063a68dc0928b 0x365a55fc551157d)) (q (w 0x14147254d978a0a 0x20ee3b1883a9c97 0x2ea2708c4051c21 0x1fa40da4ba98e66) (w 0x1dfe272877e836b 0x23ea6abc7451aad 0x1cd45f148fb8e62 0x35ee3988d7a97c7))) (q (q (w 0x2e0a70cc74d1c31 0x26fc4964b838eaa 0x36663828d98925b 0x34b271bc7551c6d) (w 0x1d7c2c24d2d8e8e 0x128e06d84a28b0b 0x372a666c1911999 0x1cbc5ed4dcb8e8e)) (q (w 0x39963b08e6497b7 0x32425e9c7e917a5 0x13f40d84c918aa2 0x170420185c28363) (w 0x190438886448b83 0x19063278d328b87 0x2ea2322c4911b81 0x1d6c0da4ba98fd2)))) (q (q (q (w 0x1dfe39a877e836b 0x2e0a699c5511af5 0x139c71b4b838e56 0x333627d8ccc9af7) (w 0x37225e9c73317a5 0x1b45224dc18eda 0x1d646d94dc993da 0xc0058df09b67)) (q (w 0x14ec2a383f69be3 0x6bc0688d5e9c6f 0x357e0098dd281a3 0x1d142ba80eb19a5) (w 0x337e66f8e8499a7 0x18e0318bc9128d 0xe6c3188d3b0981 0x230444787070e0a))) (q (q (w 0x211c65088729793 0x1f34116824905ca 0x243c6b387a91d36 0x2f9c567887510da) (w 0x41405c8abd111e 0x1cc43ae8857050e 0x211a05cc1af0906 0x1f34116824905ca)) (q (w 0x243c6b387a91d36 0x131c4478be7159e 0x207c3fd839d0216 0x6bc3ae8857103a) (w 0x8b41728db8903f 0x243c6b387a91d36 0x6bc4478be7159e 0x1ea4116884690e7))))) (q (q (q (w 0x237c48588f91b16 0xadc172833110ea 0x21ba6dcc1af0eba 0xa4c1fb80df028a) (w 0x243c56788751ace 0xd8c6dc87d11216 0x21cc26083970736 0x4043ff8001100a)) (q (w 0x207c3ae88570216 0xcc47214145835e 0x1ea474d822d05ca 0x2f9c567890f1ace) (w 0x2e40a28abd111e 0x139424187310eba 0x6bc1b7837506e6 0x20141b188de8173))) (q (q (w 0xe741cd8105056e 0x2b9426084c51d36 0x6bc3ae88571592 0x1eb405c849e828b) (w 0xdd40a288f91102 0x120c272873106e6 0xcc41168efc8173 0x1eb41cb839b05ca)) (q (w 0x3a6c3e68d8b0f52 0x2b2457289030982 0x2e424d88811112 0x120c27287310eba) (w 0xb9835e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,1376296),(16,7674638256168252850309),(20,125355601207437),(26,108505815248920068880187454),(30,129659876868988179732037639),(38,9076798002144061571207),(49,109960826789897),(56,62871559003799854209179781),(64,19275996696640531701773557191911440404),(66,9408708775685859303581),(72,887303695062114436),(79,38884340957047103400135936313234882695),(92,2596462903820825592755167729197129),(93,130869245464505973024653331),(104,14942159953224739758086),(121,84630378686068663586553864),(122,14647012050794166018052),(126,9408979023552426025119),(137,14362591383),(138,70730462351580472668340383),(148,102762421323924269040902169),(152,968373436358566035),(154,9224371956933029240979),(163,160630060596891669320068071977207424327702),(168,837758051981418645),(175,102762421323925919114010644),(183,2576153250166027710283027342082068),(194,102762421346446116274118676),(215,35),(216,3671433088694405910588113621262409),(217,589329584920792349826102902918),(218,14093884498193632993367),(224,107598382910851808959569961),(227,21270041497080665636306441369171525654),(229,10773132750418941878276),(235,9003056068993060610221),(237,810742502202318980),(238,2596457949944125916191783693582358),(239,1026919682631049348),(245,10847144907794660253702),(249,9187550532977523703905),(250,126455515504774),(253,487338849888236706186831970438570788069413),(254,1843241),(266,8449622216635707965641),(270,8781695134059420057773),(304,62870599741582824055120008),(306,8633945523490613641361),(312,869298093987987519),(327,102266662445202),(331,76473561146694288360775849),(335,103366241058964),(340,9334921795541790883988),(376,9003024538847128756372),(379,114852675792886372512571451),(382,170158797070213366351379405195609278300164),(386,117268165960611931365933084),(388,8633945510295266107537),(392,9335106447525364908189),(399,8633927506343123763357),(402,21270224100671354205007912149505785888),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(446,21103888044648668034536139977004335124),(454,954875284611965060),(455,1026932878649892996),(456,1026937276696404100),(457,1026937276964839556),(466,12027664488512367419398),(467,12027736546106405347334),(468,15053002578593220976646),(478,963883583378350214),(479,1035941177416278150),(480,1035945575462789254),(481,1035945575865442438),(483,1062977070911848623),(496,8412616123095850721344),(506,9187586568371478126793),(507,15053020595190753755202),(509,923326993851793540),(512,932334193106534532),(515,986377388634980484),(517,119860593524899),(522,881448370657337264750505599044),(524,129661279064764051601522700),(531,1026930679424852100),(534,1067447680156934276),(558,126035128835749417312296977),(590,12544200349672429617172),(593,2048751176628746425861783922286597),(594,21270000932260853722454807573319385108),(596,124523196739434889154707464),(602,990910679573102740),(606,71334740735372763992096820),(609,12617996333166656798742),(612,139104060407996),(619,999917878962077846),(622,1013428127551529110),(661,106389051204313616998465563),(662,21270224108098994920349051613742800928),(663,126941712488478997090025498),(706,1022571721747150195846537592854),(711,1427405601006142763248360267896271204685971481),(736,1144037465621446814),(737,1071984270166769830),(740,19275915559573569796066474858685693972),(741,1139540463198052540),(743,106115624304815),(748,2596462903819903255551481781420063),(764,125359158239381),(766,15436906723),(774,12617996333166656921670),(777,9335174023512826806453),(781,1062977070777794724),(784,631424986680919938290595250334),(795,2231322579062941979623303044972566),(796,140204444541154),(797,9003056068993060806820),(800,1612349146651205673),(802,8412688192242479177875),(817,1062977070509400240),(841,586853704731496090487578239174),(842,1144052860663316666),(846,37480722203628425615786021),(847,1639378441399271468),(855,1135037413527748780),(859,1648378493358686254),(860,1648386740299874350),(870,1144045712428351662),(873,631425893670531656723845333154),(897,129359564235807841105625138),(954,8458081755156015568616188358983740),(959,31133566489239492302766102),(960,16712007896),(972,74357940935341590908985522),(973,1144045712428294318),(992,12618009843414641926169),(994,139104932896988),(1001,14093889002892771967038),(1002,13023977846617617973310),(1004,16712122597),(1009,140203706269886),(1010,9298185943824139460677),(1021,14351864145614343290884),(1022,136905640345625),(1023,14647012050793696116740),(1024,9187541525778134745284),(1025,129660319644891343849947155),(1026,15089733908562725355524),(1027,959366236768223379),(1028,14352044302795457003554),(1029,15384998937023700566036),(1030,74357940935341591244529842),(1031,139104933036264),(1032,3547445),(1033,8412616116498780954676),(1034,1148541614467653792),(1035,9924825742699498405954),(1036,14499618272979467206722),(1037,14794766178158820032578),(1043,3514649),(1044,3547417),(1046,3416349),(1047,314292731255246468189317730161955249549109068986220561),(1048,3547421),(1051,3514655),(1052,3547423),(1053,12617969311018801217561),(1054,3252517),(1056,3350823),(1057,14942340130748496445506),(1058,9371972920119111884869),(1059,14610298719827390726178),(1060,14905446625006743552034),(1061,15089914065743839068194),(1062,5132029055787372173291523786662033),(1064,2576138397908276708165766120521750),(1066,3547447),(1067,67),(1068,756685010740740136),(1069,75566940623003906559590578),(1070,3252551),(1071,3252585),(1075,6641476438213530296372),(1076,3481929),(1077,3514697),(1078,126035018123768025208995866),(1080,14610298737421724516418),(1082,126035018231867610875183154),(1083,127243944051482240049889330),(1084,1026900988382969956),(1085,900800198816596040),(1086,262470492148165809933201719312),(1089,9335097462319832473764),(1090,70730683680981960566825122),(1092,3514709),(1094,108203214782563847118823462),(1096,1098977826827509908),(1098,9335065929974206242976),(1100,954843394345042004),(1101,864771401797632064),(1102,1134987379439861884),(1103,1143994578694602878),(1108,3514721),(1109,963850593599782998),(1111,1035908187637710950),(1112,80273342496792),(1114,103065538357668497993728060),(1115,3449189),(1116,3481957),(1119,3383655),(1121,3449191),(1122,3481959),(1124,136905708437673),(1125,1008886589873487968),(1126,9003002018649834406021),(1128,269902968788186869195566759980),(1131,810728206269186100),(1133,1837529677708247086),(1134,1121531562716602584),(1135,124826092412252981700476978),(1136,657604719426961424),(1137,631425590996300850455075225772),(1138,139100369068205),(1139,1139531116745236680),(1142,38388007003775639376035900),(1143,316949224343209240451831373846),(1146,5050926629080976591855696627310614),(1147,1031448024021803144),(1149,1032480683002335215376782622780),(1150,1117012568181407864),(1155,115461234177122225445879926),(1156,13208413748962578186278),(1164,9408893443614701092999),(1165,9187469459386929922181),(1168,1148545462221480112),(1169,9335178535360200933549),(1170,102763306745121808962527257),(1174,8412584591856111484944),(1180,9335178535359395365021),(1185,21270102396309607776037926585672286276),(1186,9408969986663605567636),(1199,1031423831812767891),(1200,38388006895649661806395414),(1203,1062977069435707568),(1204,8302007721203017785480),(1215,711649014467035166),(1216,871548476862218111511825719321),(1219,1071967223843987592),(1230,1031430430090764457),(1232,136904768757961),(1234,1031442526463664276),(1236,136905573982409),(1237,954873080286224471),(1238,9408893426019696132256),(1240,4990047236500344315685013342699654),(1242,871548476862218111512295497753),(1244,77078356129422873676193954),(1246,1013430876733251744),(1248,9372008966515296960686),(1251,125358553636981),(1252,954875284611965093),(1254,1139538264174731440),(1256,1139548160047718557),(1259,1148557009912316094),(1260,9187523506980572004552),(1261,8486403092793753395252),(1275,77078356160941473930887326),(1283,102762421323925919114084425),(1287,129757943029936),(1288,8412670170691841892436),(1300,1062977069301235887),(1301,12618117933655130808351),(1302,9150634525732254580777),(1303,138553766912117),(1305,1013431976714764495),(1306,67405584369311056089612424),(1307,1148541614803321039),(1308,7563957791726800871560),(1309,8412616116501197168692),(1310,139101979811997),(1311,26125523834744210752942738446213621525698821931025),(1312,136903627710645),(1314,1116972980930379896),(1315,140204712976574),(1316,9408970012502665863330),(1318,1148524019664150688),(1332,981901280825409620),(1340,981902380337037398),(1353,579421832775745762476176982148),(1365,1144034165945630846),(1369,954873080286290009),(1370,103366958043230825345597513),(1371,846776247090651269),(1372,115457138711705835902058558),(1373,14093889002893778599967),(1374,103367511432038939215175702),(1375,126035239624313445773123661),(1376,9408893426020367302818),(1377,14093889002891698135102),(1378,3416421),(1379,9408812373322977894598),(1380,3383639),(1381,103669226351078687398985736),(1382,1720444885033295903),(1383,3416445),(1384,21270183520993844115684454984462073888),(1385,106692426510490925729153116),(1386,21270183535851542844599138460688384032),(1387,2596457951153199336783898911285280),(1388,140203706269907),(1389,9150539889658148102169),(1390,172880557991349938983517529779463591723016),(1391,17114800357),(1392,1148557009039884501),(1393,287233222348656069942127542292),(1394,3383679),(1395,3137917),(1396,12617964806319058239519),(1397,135802303979668),(1398,73752444949314405024301189),(1399,7969952822025367494789),(1400,9261238419633185661061),(1401,1067452076055625780),(1402,134702322122872),(1403,1139546511787262172),(1404,8633945526239057166495),(1405,108203214782563847118823494),(1406,8006697641899207491636),(1407,8006751685094735937600),(1408,977347095474798616),(1409,977347096280104984),(1410,38388007003775639510253630),(1411,1148557009576755388),(1412,2810197),(1413,9150310206077084893214),(1414,274854729019115366590001463342),(1415,1013431976714764489),(1416,66497598367681015873798168),(1417,1148557007965880501),(1418,1148557007965921461),(1419,2892119),(1420,21270224100671354684636769964616515616),(1421,103669669072943054303297556),(1422,64987179143083960426365063),(1423,2941271),(1424,136903694819497),(1425,107598678058756989319151652),(1426,3416405),(1427,106691983639995675218427924),(1428,73753182891143743537709225),(1429,21270041497080665636292930020198367264),(1430,139104933036248),(1431,3449173),(1432,129359785628265222754762812),(1433,73752777004220180550230217),(1434,1148557009912430780),(1435,1148557009576886460),(1436,8191327264457543114887),(1437,1720444885033271361),(1438,16711876809),(1439,8633945523490613698722),(1440,8117540287063462060180),(1441,106115489931424),(1442,136905640345652),(1443,139103590645948),(1444,139104060145843),(1445,139104663568468),(1446,810733700538114069),(1447,2150158270771006118241827568320546),(1448,136905574064343),(1449,9002983995448989761608),(1450,139104663568436),(1451,21269757543345609902387198359876403208),(1452,1098981675319402643),(1453,1098995419684708499),(1454,106115624304809),(1455,7933005284632488460420),(1456,846776247359185044),(1457,9335178538107838931125),(1458,1139548159443738805),(1459,9076901584935490994326),(1460,4990042282019735149658621567631494),(1461,1139548159443640477),(1462,626471412987466033258678304930),(1463,8560262140434176327816),(1464,1053947328648847525),(1465,139101979771037),(1466,2924885),(1467,19275915559573569796066474858350149652),(1468,1134960438653132824),(1469,7969952819276588228755),(1470,1044941227764777096),(1471,127554691555464),(1472,3449209),(1473,38690090808158915922665492),(1474,2941285),(1475,115457138711701986202050622),(1476,1139541563179573456),(1477,1139534415481462938),(1478,9335065933273479381197),(1479,140204444647640),(1480,1148557008301629628),(1481,1040442026653720711),(1482,1139548159779184797),(1483,136904768676053),(1484,1071984268623323333),(1485,1139548160517701811),(1486,9076798003793396162710),(1487,8560158544446727987336),(1488,1139538263033618601),(1489,63477573699765219608126880083576602646),(1490,905329639316308104),(1491,38690090808160015434293270),(1492,14020097521897922011165),(1493,74357940935342691024781490),(1494,7969952819276588228756),(1495,7822320306140880773172),(1496,954873078675611672),(1497,2596457951153457568679633971986452),(1498,16712007769),(1499,8560320698775009566884),(1500,1121531562716471497),(1501,3449175),(1502,38690312263661193588809759),(1503,3449161),(1504,99437727755042497686536224),(1505,9003074085041039106244),(1506,1148557009711120606),(1507,86867257262103),(1508,566272232668289785576306539889152041304137),(1509,70126147096801536703266948),(1510,1020101282609553472421054029844),(1511,9335106447525834768546),(1512,114856697196610189892943932),(1513,314474553264218049226603929629),(1514,21270183535851542438757256940415844384),(1515,21270183535851542438748247541600976928),(1516,130857454665901),(1517,7708197101385844351988185782845500),(1518,103367843486943064869191750),(1519,103064763441275221303656456),(1520,12885336088),(1521,1032474637598514425730978979908),(1522,38388006895682650980876319),(1523,3514711),(1524,217903744076384860717294338070),(1525,115461676615252667590754366),(1526,115461676898979994475085918),(1527,76473634987712128990462130),(1528,102762273731957281459183645),(1529,136905574121703),(1530,113643749955258445145481289),(1531,103670111835338168452448288),(1532,136905708339381),(1533,130857454403665),(1534,9003002017000365129797),(1535,314463369556620914147390177311),(1536,12618144956902162473030),(1537,76171108339870595209101516),(1538,1148555905367113890),(1539,8633945517992048844957),(1540,106393183441624262758826016),(1541,116560312827929),(1542,8633945525140149616802),(1543,59157542297214160414181783057531052100),(1544,3121493),(1545,2721006734310974264158116904353992429816946708),(1546,63145226135999178799854289615189409812),(1547,130857454641328),(1548,114852675792886372512718908),(1549,106115489980583),(1550,76171108339870595208839340),(1551,130857723297873),(1552,136905708339429),(1553,9335151507164830122148),(1554,2924873),(1555,7379400237759766667285),(1556,13208332683068834390054),(1557,105565196386329),(1558,12886376473),(1559,864776896871931929),(1560,115457138711701986000486451),(1561,1044961020786090148),(1562,174244678830568306901487189053811697385501),(1563,871548476862227120910640586777),(1564,19275672138467955724088101795205906440),(1565,7121298999746992791697),(1566,12886278169),(1567,139649252048921),(1568,2596462895357238023783994054197280),(1569,1148557009711120574),(1570,8560320698775009263749),(1571,103367843513964111937658905),(1572,2596388618048038957796489825615894),(1573,8449599696438547349637),(1574,16711868617),(1575,99136972084698533870510150),(1576,157908964938879235701076567981177285410836),(1577,140204712960188),(1578,139104933036233),(1579,1098981675319574661),(1580,123157382692889),(1581,106390158035979087915786269),(1582,16711950537),(1583,7748766872050519959116362566647870),(1584,102763306749625409193877524),(1585,140202632265903),(1586,70729281746451704482889873),(1587,8633945525139679756445),(1588,626468390451434466762393141408),(1589,2596440612436530886939045869641757),(1590,77077654945957199006138513),(1591,1013431976714756297),(1592,2150145892881844370974053398265860),(1593,1121517267924459668),(1594,141574247927619700844751997859378682314760),(1595,84630304899092368748363784),(1596,106115624075409),(1597,1121518367436087446),(1598,8633945524589118611601),(1599,140204712960220),(1600,72241914774010535626440844),(1601,8117540287063193264261),(1602,21103969179244283185913056284169977878),(1603,136905708282069),(1604,16712106215),(1605,16711999669),(1606,12886278208),(1607,136904298913973),(1608,2596457945713033153018368516300877),(1609,74357239914028594649227462),(1610,9076811514592278274246),(1611,9335065929974743187604),(1612,2393611563733162676467502080507924),(1613,106115020202144),(1614,102762421305909871135719444),(1615,6896583826352857004366684597256212),(1616,2576140873485644109582156943425570),(1617,1013416031648350365),(1618,8302034753247350694048),(1619,8633945520740827914385),(1620,487341176321185540725606491530273262977062),(1621,8560302678878136598664),(1622,16711999704),(1623,9076843046387410083975),(1624,103065206253218178899132484),(1625,12885426217),(1626,2109625641027444646751467171266582),(1627,8633945524589118619807),(1628,2535588433678622982608812165505046),(1629,8302007728900270194847),(1630,1139541011276013700),(1631,1013428677844263072),(1632,8302021240249377882269),(1633,1121524414547656776),(1634,139650057355305),(1635,9408884439714182586569),(1636,869299193432563872),(1637,6896645719727638112269359454502980),(1638,316947712484877374873250537497),(1639,1031427680908943508),(1640,1130537659506532500),(1641,139102516584605),(1642,8458230324885248585012813404741700),(1643,75564874335441879278280861),(1644,9076811516241478590614),(1645,103366240837765),(1646,16643334168),(1647,1035937876733272169),(1648,138552693170293),(1649,139105000005820),(1650,103366241058837),(1651,125733008178428534619750462),(1652,103065649051647038205034588),(1653,124807187701924),(1654,140204511650014),(1655,124806717800596),(1656,9408965512751396298927),(1657,1071982620496699568),(1658,25942836127355921462632720756362311845709443399697),(1659,9408911461862038323366),(1660,8302021240249378193558),(1661,812120101089506725772176728081),(1662,62871263855894124295159943),(1663,1031423832416747653),(1664,114852638899398225093468220),(1665,77078097870502242115002530),(1666,8523409190730717003911),(1667,1866199586675050474065357273464840),(1668,9150485846462082768921),(1669,16643981353),(1670,116558702747783),(1671,8781695141208057897161),(1672,1148557009710604447),(1673,16711868629),(1674,9335106449725394895010),(1675,6641539505101927538740),(1676,102763306749625409194074141),(1677,9076870068535266418886),(1678,846786653983331405525146026057),(1679,115457138711705835902189630),(1680,12080021545),(1681,9408947485158747242658),(1682,9261364533069014925476),(1683,631423777607526361175199858847),(1684,1148552610053628079),(1685,1148557009710989502),(1686,9335079442970970595496),(1687,9003038032051945513128),(1688,9261373529272213880982),(1689,126035128849273411341033549),(1690,871548476862213607912533917727),(1691,954871433368084626),(1692,77078245219249011094184093),(1693,1148555360442638431),(1694,7932901679850289528979),(1695,2596462901704283057712883156107296),(1696,871548477969045275582340005917),(1697,871548477969045275582340440096),(1698,1148557007630352543),(1699,1148557008100319422),(1700,174245675710953281637096638110207630901268),(1701,77078171589914098054824056),(1702,1139544860908814523),(1703,1148557007630377119),(1704,14093889002892771991583),(1705,73752592536779443454517405),(1706,9408812373322977894601),(1707,77078356169943726322843768),(1708,9335025395928628043977),(1709,8117540287063797440645),(1710,9150589481488032718968),(1711,8634058124478226407589),(1712,981897982156210240),(1713,1013428127148531847),(1714,871548477895258297638033424416),(1716,8117535783463566090397),(1717,108203214755541699463929863),(1718,114852675792886372512522269),(1719,9150553421901131186296),(1720,1148548761964372158),(1721,129756332163183),(1722,140202833731774),(1723,114852638899398225093468189),(1724,1139542110049312935),(1725,36573474445607390108893204),(1726,3791284592382776944835789979695616435442204676),(1727,886400735277397600364078424137),(1728,869298644079050780),(1729,1148545463832150192),(1730,107598678076773038438522948),(1731,9076798001594171441302),(1732,9335043399330074755220),(1734,8523368657784919343254),(1735,9003002018100078477460),(1736,8560194582591139094664),(1737,1139548161054572653),(1738,108312969494662),(1739,99135754568056224505602065),(1740,9335165015761937146024),(1741,76170185763930494244798588),(1742,8117535783463230546077),(1743,1135012667871666273),(1744,13134604256868827963460),(1745,115457138711701987074228283),(1746,5111771402567281864138860839272596),(1747,1148557009711014095),(1748,140204712566957),(1749,64382642513860942950875268),(1750,631423777164673906712887156893),(1751,12064648055249806393410),(1752,102762974726249779869425732),(1753,2596462899286689726949350430982182),(1754,77078097852481246535712930),(1755,812120101569158100485777981445),(1757,106114683756605),(1758,1117012568382709880),(1759,604183655912936430039030988932),(1760,631425893227710709316847943839),(1761,139103590383803),(1762,7707632599821125209436764418834501),(1763,4237604393010014409053639395205983208064327762),(1764,74960817064825511073480744),(1765,76473782516606729610182818),(1766,609133602681357536391301619858),(1767,74357129233564152391516306),(1768,21270224108098389977810386484313161760),(1770,59155777881102248614636357660047024196),(1771,77078097798412211074646175),(1772,119688342092277903713206338),(1773,126034796735813694035361812),(1774,14094388903002306756670),(1775,15385107033861393260612),(1776,1139540462862344349),(1777,139101979713693),(1778,871548477895258300936567914521),(1779,871548476862200095463847493649),(1780,1053948428160475298),(1781,134153036538019),(1782,77078356106882335416688802),(1783,1130537659036631188),(1784,995412076687171719),(1785,8449581680390569533588),(1786,140201625632927),(1787,9335178535360133603501),(1788,98967321116697),(1789,140204713124056),(1790,959366236432547868),(1791,126034796825896133218549828),(1792,106115489857681),(1793,968391031363379333),(1794,73752444949314404689027219),(1795,21270000932261458332952081026183856148),(1796,65289669010057028514799751),(1797,108207678930658481849278502),(1798,69823657410009289765077124),(1799,115457138711705835902189662),(1800,9408974512256620175567),(1801,1148555360443285679),(1802,140204712829133),(1803,8302034751047723122833),(1804,70730019575680607756501149),(1805,1148554810553598168),(1806,963857187447447575),(1807,102763306749625409193877529),(1808,1148557008569901229),(1809,107599010100150317097787465),(1810,1117002665260949529),(1811,1067478469435760772),(1812,108203214755541699263078479),(1813,7084310912915574169664),(1814,1765480330611507246),(1815,871548476862200092715202641951),(1816,1148538315999994054),(1817,10773389459995748507652),(1818,102762421323925919113617413),(1819,123314344747336099095494722),(1820,127244165425923024166387800),(1821,1076486768202145926),(1822,140204444549301),(1823,1148554810553467081),(1824,3088737),(1826,16711852233),(1827,2542568099300901199494519804879232591740412044),(1828,871548476862227118710610722833),(1829,106390194929471082819952657),(1830,12544222866020157857817),(1831,8302034751047723458720),(1832,105564390989864),(1833,1035950524204638342),(1834,9187451443338951557268),(1835,8458066897759923964227587458506773),(1836,139105000005852),(1837,19608344260406572436277187413438677014),(1838,9002984002601856114836),(1839,9335065929974743187652),(1840,9408893446911222489250),(1841,812120101569158107083049582600),(1842,124825428261900238447108166),(1843,21270041497080665636292930020198055958),(1844,1121499673456427141),(1845,107603142224867673034735684),(1846,70729281737447254007193745),(1847,139102986404013),(1848,106692426492474328196382808),(1849,136905574113496),(1850,874024358047706109773953556562),(1851,1121531562515169481),(1852,1121499673456427156),(1853,4990042280206309504225034221305990),(1854,16711983320),(1855,139104932790487),(1856,136904768757973),(1857,1139529467276435661),(1859,21270142961123072312800723517537779734),(1860,1427417853497886287820331148575534319357132822),(1861,73753035317174659844440212),(1862,63478263301691743875709853919997526078),(1863,103367511432038389325045791),(1864,1148557007496159389),(1865,139104933036263),(1866,17115859209289541455071325853751853129),(1867,9003074085041173471396),(1868,604184865318429941228973097109),(1869,115457138711705834291388478),(1870,9076770979996407218326),(1871,103366958029716727928627222),(1872,140204444647656),(1873,11274821657),(1874,8191327264457945768071),(1875,77078356160948071067721890),(1876,1121518367436087431),(1877,74357129229057803179778183),(1878,1139547610493419735),(1879,1121530463204942039),(1880,1013430876934611104),(1881,1031427681311695017),(1882,17114800359),(1883,127005338443912),(1884,591805464962424588981524570308),(1885,1071984268623028369),(1886,14093884498192760496193),(1887,1139528917520589001),(1888,8560262141533687939208),(1889,70126220906298579530875015),(1890,1130525566757953671),(1891,126035018231867610875183157),(1892,1148555360644874430),(1893,8449478080004202143892),(1894,66498041337256560517398676),(1895,1062977069368484009),(1896,1139516820744904864),(1897,9408852908468806017232),(1898,9003002018649833898131),(1899,8560158541147924627616),(1900,1071986467646464175),(1901,9408852908469007302810),(1903,8781695141207319584934),(1904,16711876777),(1905,9076798003793396162695),(1907,9408911461862038323398),(1909,2576128490155799620174094440693794),(1910,314474552895283167754157989920),(1911,887308094182588581),(1912,25578999605571457012103084204955221352731623235601),(1913,9334917296341484306460),(1914,119860593524760),(1915,8634089656273023344775),(1916,626473226745193404664540151970),(1917,792726454291046533),(1919,871548476862227118710610714641),(1921,255046176938117856474140295190),(1922,21270183535851542438757254739848855581),(1923,140200484135007),(1924,871548477969045276132095819807),(1926,881448370657337264749968695332),(1927,1148557009576632508),(1928,1098994319703179412),(1929,1067469673342738564),(1932,1121531563521802409),(1933,2721006734310974264164463875600960967066452053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755181,get4 s2755181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13941b98bdf0935 0x344469341458906 0x289c4c287651b52 0x269c2bf85890b16) (w 0x74c64643639442 0xdb450d86a10c36 0x2c9464c849d0e6a 0x25040808abd111e)) (q (w 0x1c3c3bc481f8ec6 0x152c4b28b6b10df 0xd8c39d881f0a72 0x19f4270851d1432) (w 0xf1457f8515142e 0x158c5b548738ee2 0x19fc4074d678f22 0x2d1c3878d2d1b17))) (q (q (w 0x32326dcc32316d6 0xd8c40f4dd38cfe 0x13845758a17018e 0x374c3bc87810ed2) (w 0x286450a83230e76 0x36e429c856f0aea 0x22e40fd860a903f 0x220444388bf10d2)) (q (w 0x17dc2728483140e 0x10942644db98e6a 0x286a742c38f1c87 0x8440f081d31852) (w 0x1ac45fd4edd841e 0x193472d83d717f7 0x3944af8a1b0bee 0x9ec76e80531c56)))) (q (q (q (w 0x21a44628ef1123e 0x130c44b88931052 0x1d9c5098a1d0736 0x32345fc8e450e2a) (w 0xd8c27787630202 0x3a045cb8a19142e 0xd8e4a08dd30e76 0x223c5928297193d)) (q (w 0x284c1cd84831076 0x13844398a1d142e 0x1e0438887670ed2 0x3546e9873b17f2) (w 0x207c4b28363142a 0x272214bcc8d1282 0x1f1430b86190846 0x3dc26343638d42))) (q (q (w 0x1d7c1cd84f30916 0x17c423c8522903f 0x40457145238bde 0xc430a838e90e7) (w 0xe6c31846159cba 0x2ff2646c5f70c63 0x2b2426083d10902 0x1206478886b11d2)) (q (w 0xc8635483210991 0x2ff623c85170bd5 0x327e3b98e410bb9 0x131a6e9c2d112b5) (w 0x36aa715c75f0736 0xf6c25b4dab81da 0x137a1edcdab0976 0xbf2720c76d0926))))) (q (q (q (q (w 0x127c24d87ad003a 0xbf60d78acf164a 0x6bc3fd881d01bd 0x1fee2308c9e81bf) (w 0x12ea40ec2790411 0x162c53f4e81871e 0x16244cd4edd8b22 0x29ea76ecedd131a)) (q (w 0x2e8a772c7570ec6 0x2e8e084859d0666 0x3ba62ce83331609 0x245e48b819312b9) (w 0x245c0c181891229 0x3bc6167801e922f 0x404082810b01bd 0x3c062858e5e9dfb))) (q (q (w 0x3c2e025804f09ad 0x3c56020804509ad 0x32563b783b11929 0x3c5e07d85950989) (w 0x175a430c861074d 0x20ba78ec5db0822 0x6bc67a482f835e 0x32860d78ca099eb)) (q (w 0x2012638c1af18e1 0x6bc3ff4805835e 0x60d780008fff 0x28fa424c1af1091) (w 0x6bc4254a3f835e 0x211e0d788469097 0x35f2404c1af1011 0x6bc5a74d7d835e)))) (q (q (q (w 0x3d60d780f4969f 0x1b9a0d7c1af1dd5 0x1bd46184eeb88a6 0x255c287894a8deb) (w 0x2ed633f8bb49863 0x7a78fc67f003d 0x19cc5db42d385a6 0x3c8e00088489e43)) (q (w 0x30c63b88c311291 0x3c9652e84611261 0x296a793c6cd0dc1 0x8c43704f298d02) (w 0x1d945e24f2b8476 0x3cbe2898b2c9e5b 0x2a822e4c5f70b91 0x232a798c7650ece))) (q (q (w 0x2a1c0098009001e 0x1a9c23886dc950f 0x21d414980de9e67 0x52430080b70076) (w 0x1ea42608abd003a 0x2eec24f849b0f5a 0x242c4868b25159e 0x215c3c2852d036a)) (q (w 0x1d6c2c487350906 0x3cd640283f68c03 0xde405b803b0862 0x130455e85d3003a) (w 0x2eec454849f0936 0x242c486890f164a 0x1d6c2c487350906 0x15dc2b18ef49e6f)))))) (q (q (q (q (q (w 0x336c14588b09e73 0x319c6514f3b8542 0x3cf65ae893c9947 0x310c298844d1de9) (w 0x2cdc58a84291b6a 0x24ec6f683170e8e 0x7dc6cc8da912aa 0x24ec4aa8ded1e7a)) (q (w 0xc5c3c78ce3062e 0x38e63778e389e7f 0x390a7a0c183126d 0x26e46214e438846) (w 0x3d0e03988b09373 0x3d1610780250415 0x29aa5cdc71b1735 0x25b27a3c50909fe))) (q (q (w 0x2212069c0d901a6 0x3d262e188858372 0x135a7a5c4e91579 0x37a7a6ce0d077e) (w 0x13f45304f4f816e 0x3cd24d5c9ab14a2 0x8c1f54f5186de 0x3bd27a9c385096a)) (q (w 0x102420283ff059a 0x3d5e1618ef49eab 0x18fa1dec0450779 0x21741d34f598cc2) (w 0xeec75543a790e2 0x3aae3f98b8290bb 0x2e63c285890171 0x27aa7adcca10f9d)))) (q (q (q (w 0x102477a8279059a 0xfd21ffc3ff080a 0x2da21fac7690e7a 0x10163b48ea9091a) (w 0x27aa204c6771341 0xb4455246779eaa 0x27ae08084c29343 0x1ea2430c80510c1)) (q (w 0x236a552c7850fce 0xbc1c6484b9096 0x3d5608284c491b7 0xd9a7aec1fd003d) (w 0x21c27afc02f017e 0x1ffc06f85430aa6 0x3c062468f009ec3 0x159c3a2848d1199))) (q (q (w 0x8a411686089ec7 0x3d9614582a08453 0x2d3a7b3c765101d 0xb244aa4f698492) (w 0x2da21ffc3ff1442 0xe6c6544a21809a 0x1c1438a82a09953 0x2b2445f8ca89ed7)) (q (w 0x3db602783be9953 0x3dbe2a484e30bad 0x1eaa6dcc6551b71 0x1a4436f47ab8f0a) (w 0x8421ffc3ff0d1e 0x1bf4318468f837e 0x24345dd88c3156a 0x1a463ac8589036a))))) (q (q (q (q (w 0xffe1ff867f0ced 0x19de3038c2507a1 0x1ea47b8cc11140d 0xffe1ff89a09ee7) (w 0x25524d0c6751eb9 0x16244f543ff87fe 0x27ae2a481b092ab 0x181a347c0530d1d)) (q (w 0x17b2719c60b1c66 0x17b62b485a90a16 0x36c61b985411b61 0x1ffa034c06907b1) (w 0x3fc4024f758916 0x153c61b40f781ee 0x30de1b883d081ff 0x312a7bbc5470bb9))) (q (q (w 0x92431940e981d2 0x9c1c64245848a 0x1ffc467869e804f 0x233e33a81de8d3f) (w 0x1862591c3731645 0xec7a74c4b8e86 0x3de608588049e9f 0x3dc40283a3098d)) (q (w 0x3df619189389ef7 0x10561bc84150935 0x2cc225809b0785 0xc5c779444b87da) (w 0x3dfe3f38e0e9de7 0x263a7c0c2e1003d 0x1f3a7c1c19d034e 0xc646914f85865a)))) (q (q (q (w 0x11e41f44dad9b5a 0x19cc3734f878cd2 0x168c77a4f898d42 0xdd41cb8f349f17) (w 0x3e3e18b835a9f1b 0x24fc4ac8f3f12b5 0x1efc5f683549f23 0x150c2a98f3497db)) (q (w 0x1a2c46f4f9381b6 0x2dac49a4f958d1a 0xfda7ccc78f1f2f 0x1f4c3e8843b0f16) (w 0x3e7635f86469f37 0x1f4204dc09b00a1 0x186a7cfc78d05ca 0x282a7d0c6a10ce6))) (q (q (w 0x27444b14fa398fe 0x130400e8f4e9f4b 0x23a45928ac90936 0x1cac3b98ba711d6) (w 0x215c27384830eaa 0x3e9e18b8ce29e9f 0x3e361b7839d1f19 0x1dac2fd86bb1eb1)) (q (w 0x148e291894c9eb3 0x40e09381031005 0x3e4a401c7170c2d 0x198430b4fa9819a) (w 0x747c688609f57 0x3eae2fd8faa90c3 0x892560c3ff1581 0xffc04f422587fe))))))) (q (q (q (q (q (q (w 0x2be61ff8af8813f 0x3072603c3ff180d 0xffc1884c1d87fe 0xc7e1ff831e8623) (w 0x319a606c3ff1819 0xffc6014c6787fe 0x32de1ff8cb69807 0x31f25b8c3ff16e1)) (q (w 0xffc08a4c7d87fe 0x34561ff8d14822b 0x349a5e7c3ff179d 0xffc6324d2787fe) (w 0x261ff800898cb 0x31b2634c3ff18d1 0xffc5b64c6d87fe 0x9961ff826496db))) (q (q (w 0x4a007c3ff001d 0xffc48c401387fe 0x21361ff884c9233 0x340a6e0c3ff1b81) (w 0xffc6e54d0387fe 0x36d61ff8db49b97 0x3a9a70cc3ff1c31 0xffc3694ea787fe)) (q (w 0x329e1ff8ca68da7 0x26b26f4c3ff1bd1 0xffc6f649ad87fe 0x39861ff8e609bdb) (w 0xc22549c3ff1525 0xffc736430987fe 0x3be61ff8ef89cdb 0x3bda59fc3ff167d)))) (q (q (q (w 0xffc6af4ef787fe 0x238e1ff88e29abf 0x3d22651c3ff1945 0xffc4424f4987fe) (w 0xffe1ff89b8910b 0x250a4dcc28511bd 0x250e39585490fe6 0x26fc4e98f591385)) (q (w 0x1e244dc4f598372 0x25340d189368f13 0x3aae2a48eaa9373 0xc127d6c00911ad) (w 0x4c44e43059012 0x4c00788ae9013 0x1b0c6064faf8012 0xcf43f18f3d1f63))) (q (q (w 0x24ec4a0895b126e 0x3ece2bf82cf05a2 0xd641aa8307167d 0x256c49b89b9067a) (w 0x1ffa7dac93b1282 0x131c06d80cd0746 0x34cc564849f10e2 0x120c47588e9164a)) (q (w 0x34ce27387550e56 0x1ac41d181e90c6d 0x1a0443886e50ffe 0x3344a3837908f2) (w 0x120c24f8a070936 0x215c77884e70e56 0x2ee09380ba8c6f 0xde443887ff019a))))) (q (q (q (q (w 0x22e426386070746 0x222c44088871592 0x1e843cf84a30c6e 0x1dcc2fb84830df6) (w 0x1cac42b81091a66 0x18da251c75509ce 0x1cac241849f01b6 0x1ac4372463789ce)) (q (w 0x251c44684790d02 0x22fc46f8e2b0556 0x128c31b88811592 0x1d5439584830bee) (w 0x128e0848ef109ce 0x1f7460b87951de9 0x1dac33586bb1c22 0x24d448984a312a2))) (q (q (w 0x26b40be81a70352 0x24ec4ac85ff04f2 0x128e4a0894d1de2 0xfb45cf84250d5d) (w 0x9e423c86810dce 0xc540d38b428c6f 0x15fc16884a28df7 0x3ecc2ca859b0b16)) (q (w 0x18dc1ca84c68947 0x128e2518dd28c6f 0xb443cfc2c5127d 0xf42251c4a30f43) (w 0x452699c4390866 0xd4a7d9c2791936 0xc4c5604fb19f62 0x3ee61ac835b1f6f)))) (q (q (q (w 0x9ac6068ac106a9 0x38aa7dccfb904be 0x1d2c7454b099612 0x25ca745c1d30cea) (w 0x264406a8fb9033a 0xdb4745894f137e 0x139c3aa84831286 0x3eee063858b1de2)) (q (w 0x256466780d51b01 0x3bc40638fbb152e 0x3ef616889589f77 0x3a2a7ddcfbb1d56) (w 0x250c755836d018e 0x120c7dd8ab11532 0x3bc425184e70eaa 0x25c40d1895c9287))) (q (q (w 0x1c546da495d9f06 0x1d2c66782a50626 0xb4449d894f03a6 0x1b0c6794f839ba6) (w 0x10c79d8079181a 0x6a410582110046 0x74c3a5867504f2 0x24ec4a7894d1f72)) (q (w 0x250c6e98f8305a2 0x128e77884a30afe 0x250e009800f1f59 0xd541ad826b1581) (w 0x128e25187a09f07 0x30ce33a81cf1865 0x3eb60e98ed71819 0x128c7ddc2d11281)))))) (q (q (q (q (q (w 0x3efe1688f908947 0x128e25182c50f3a 0x3f0657c8b3f06a1 0x25f40e68289033a) (w 0x31c06a829f0546 0x37b45ae4fc393a6 0x3f163a383171bd6 0x318a251c4a31f75)) (q (w 0x3f1e5e783418682 0x3f2638a828913ed 0x2562251c2cb0945 0x3c4044fcb85be) (w 0x3644ff48098012 0xe742634fcd929a 0x6ec0db82a4873b 0x3f462fb860a9f9f))) (q (q (w 0x313a7e9c1ed0419 0x37449f4c4f88a6 0xe727eacb4d126a 0x1a04331439d8216) (w 0x3eec16f8f989faf 0x152429c8fbd162a 0x3eea7ccc4a30a96 0x3f1c5894fd98596)) (q (w 0x3f6e0d38fb89f8f 0x69c7eec2cb1281 0x1264168894d0a46 0x14e42bf8771097e) (w 0xb4449a45238946 0x15547de45238a46 0x3f62291c4a30a46 0x128c29c8523162a)))) (q (q (q (w 0xb4449f44a39f32 0x27ca251c4a30a47 0x2c945e44f9985be 0x3f8616d894c9fbf) (w 0x3f8e131826f0449 0x128e6e982c50945 0x3dba7bec71b1ef9 0x1d5439587f31ce2)) (q (w 0x3e444a04e7189ce 0x3f9e0be89ac9fcb 0x24ec4a08fe51ce2 0xb2c16882c5127e) (w 0x11243ee4fe98946 0x111e1e184471fd7 0x34ac621844d0b7d 0x3fbe2b18d609fdb))) (q (q (w 0x1ef4373824f179d 0x1d1c35384711e66 0xa7c0df8608849f 0x1b0c4a88c0d0bee) (w 0x1b9c37286970d76 0x281c4a3868108f2 0x31c1b68e8b129e 0x155463082790936)) (q (w 0x69c5928ac5126a 0x3ed45158fb9111e 0x24ec49f8fe51282 0x120c77882d1129a) (w 0x3fa425184e70e56 0x1dac3648c428947 0x38407388b09e67 0x1e1c4364fe9926a))))) (q (q (q (q (w 0x21b603683ec8f0f 0x3fc623c86810dc9 0x128a7f9c5af1f8d 0xa0c05d44a38596) (w 0x374c16284a28177 0x128e1bd8f348507 0xfda7fac2df12b5 0x350c78e80f70862)) (q (w 0x162408b80d70bb6 0x52447640f786be 0x139c2a48e711e9e 0xd4a08bc7ed0b12) (w 0x73459f843195f2 0xc5c151829f0512 0x24dc08b89590e8e 0x24ec49f89411456))) (q (q (w 0x2e9c77880c701ee 0x2f7447888a90b12 0x1fb43b988e91592 0x120c14187550e56) (w 0x6745f6411789ce 0x24d449b8d810e8e 0x28ac49f894112b2 0x3aac29c854b05a2)) (q (w 0x2b245728117093e 0x1dcc47588e9164a 0x1cac24185890fda 0x45e14184e70eaa) (w 0x24ec49b89b91f65 0x3bc41688bed929a 0x3eec141859d022e 0x5dc02381749ce3)))) (q (q (q (w 0x4ce0998fc0808f 0x11e0998af9008d 0x148a0adc13302b5 0xbd45e841759ce2) (w 0x9dc04741778c32 0x56c0ac83510856 0xa8a047c13315f2 0x3b444ac41339efa)) (q (w 0x1a0475c8ff082b3 0x28ac5f6415b84f2 0x1dcc4748ac905a2 0x139c3aa872b0fce) (w 0x1b45d2442b8506 0x89445889471836 0x253c0e681d1028e 0x42449a82890516))) (q (q (w 0xa8c667829f0666 0xc5c0be89b9034e 0x24ec4ac81590e8e 0x31c21582d1129a) (w 0x5d408b82830eaa 0x18b41d3442b9de2 0x41415b8f8d11be 0x1f341ae803b0876)) (q (w 0x2b2457284a10982 0x23a42a88541164a 0x1dcc5c18ba711d6 0x120c3f38785160a) (w 0xa0c27387550e56 0xc5c6688b64856f 0x1a5c62843a78e8e 0x128c4a745518a72)))))))) (q (q (q (q (q (q (q (w 0x2d1c0938099012a 0x150c0b281670942 0x20e459285390aa6 0x42444b888f02de) (w 0x244c49a8a2b0666 0x69c18b817d1372 0x25344ac81590352 0x10ac15b82d110ae)) (q (w 0xa0c273872b0906 0x3eec0ba81171de2 0x2cfc10841178a46 0x5660e9899d0cf6) (w 0x4520bac26b15f1 0xa0e18d830b167e 0xade10488cf041d 0x3d420f5c24703d5))) (q (q (w 0x1a6c0e5437586ea 0x32c06b88048857 0xa7c67781768947 0x17dc20a41778e96) (w 0x4ca316cac5164a 0xb2c08b41338646 0x17c623485f0822f 0x200a3e6c279180d)) (q (w 0x396433a86a10e86 0x233e4ac894f1007 0xd5a515c4670d99 0xb1408b4b839bd2) (w 0x2e9e0d18fb2822f 0x45e08b82d112a5 0x22d25e8c25f18cd 0x22d668c85550602)))) (q (q (q (w 0x2c7e7158b1f1851 0x190a5f6cc5d13f1 0x255a4d8c66d1362 0x2c82628c97901aa) (w 0x1cf47504cd18a3a 0x3544ad4d198cf2 0x3544a64e7192fa 0x3dc2604eab92e2)) (q (w 0x120c5f388a9157a 0x3f7c50340f78eb6 0x3d3e75a8a029e3b 0x924182c22d0609) (w 0x1eb43d482e51ea3 0x1e142a48ab91c1e 0x316c2a58b269efb 0xdd42504b278906))) (q (q (w 0x3ece5858fb29f1b 0x3f0633f82631e89 0x27fc2508cd11025 0x32644478549164a) (w 0x1cf4241875f1d3e 0x2f9c74f4fdf968a 0x3e365928f8c9fef 0x19fc1a989070dbd)) (q (w 0x1a5c3d682f504f2 0x22245d98ae51206 0x155463087851102 0x3262483c9f3168a) (w 0x19b45f94ff98a96 0x3ff60e788829ff7 0x45c7ffc2c912ad 0x2cec0a48f7ca003))))) (q (q (q (q (w 0x2f9c567890f0f5a 0x326455e8e67111e 0x1e1424185890a92 0x2adc5b0808e9efb) (w 0x1afc31f408f862a 0x15762ae88fc96c3 0x3df4801c10112ad 0x1bec54450059512)) (q (w 0x40144e58ba6a00f 0x2ef44cb90011446 0x401625f8ee5022e 0x11ae235847511f9) (w 0x34e223ac05307a9 0x288a69cc225180a 0x2abc7ed90099ffe 0x402e80281171396))) (q (q (w 0xd44135825f1a71 0x34e618a833d033a 0x255a806c1ed041d 0x4242c58e67030e) (w 0x40045118d39132e 0x120c8058a890a92 0x2abc25f8ee51396 0x296a69cc117200a)) (q (w 0x14c0328ac90c6e 0x24bc6308c391102 0x6a40848c5112ae 0x288c7dc817d1616) (w 0x272c24185c72002 0x1e742ff84bf1dca 0x25e42aa9005155e 0x3f9a31bc1171a72)))) (q (q (q (w 0x3ec43f14fe79396 0x402e2bf8fb184f2 0x272c2418fe71cce 0x45c54489790aaa) (w 0x3f9e08b9003067a 0x288c7f38c6b132d 0x155431b8a892002 0x40145578d3912f2)) (q (w 0x12fc77281170906 0x31ae2d685f08c6f 0x13243c886a711f9 0x3f9e36286e29a73) (w 0x3e6a802c5b511f9 0x20145928ac5082a 0x1f4406d88a30dee 0x34fc2c48f371882))) (q (q (w 0x120c1968b2718b6 0x25e27cdc1950a96 0x403e29c854b16d6 0x2c262418b09140d) (w 0x296c4878ddd1fe1 0x167455e814717ce 0x3f1413c8aaf0666 0x3b440d3897902fa)) (q (w 0x2a247688b0b0212 0x243c5f54ddd9446 0x2af47338be7201e 0x2d0c2c4832b02fa) (w 0x3f1413c8aaf06a6 0x265a5f5c3170906 0x31440be8187011e 0x120c64c8e67018e)))))) (q (q (q (q (q (w 0x288a807c9571396 0x400c5568ddd17d6 0x3b9408b86372002 0x10c5224637897e) (w 0x7dc6e4815897d7 0xa7c0708ab71396 0x34da6eec1d3062a 0x33ac150861f0516)) (q (w 0x1eb434b82f5053e 0x187e3a584991766 0x14c032815914b5 0x5f40d48c39125e) (w 0x187c3c28aaf1f72 0x155463088891206 0x120c37d897918a2 0x255c54a81d31396))) (q (q (w 0xcf47d84d37822e 0x2abc2bf858b132e 0x2a242a48f7d201e 0x12fc77289cb1a6e) (w 0x45c8008a230c6e 0x288a69bc1172006 0x255c5b290118592 0x15bc19182a10e36)) (q (w 0x1862809ca950e96 0x89280ac6a10cea 0x3c43568efb04a2 0xd4c38d828b0f7a) (w 0x267459f829f0542 0x404c7ff8a23062e 0x74c3a589cb0932 0x3bee08b8aad152a)))) (q (q (q (w 0x392c104806b125d 0x89452d8a4503da 0x25e43568ddd156e 0x14e42a588a10f86) (w 0x255c55e900f1592 0x1c6c4ce89cb167e 0x1d2c18b82a10516 0x3f44cb4ddd83a6)) (q (w 0x15fc2c4858b155e 0x288c18b8f6b1bba 0x3b9477d8a892002 0x2ab454a81d3097e) (w 0x220c11240fd822e 0x392e211838c9bbb 0x18dc69b900301f9 0xff42e240fd822e))) (q (q (w 0x34de27489568c6f 0x377207ec11701fa 0x92c5e78eb319d6 0x40426eec20d0422) (w 0x405277dc957062e 0x45c0e98efb19d6 0x8946e48fd29df7 0x220c145802f06ca)) (q (w 0xa7c67582a10c3a 0x74c4e581f71d66 0x1c9477d48838cf6 0x1cd454a8731155a) (w 0x1eb207ec0fd022e 0x152405c4eb39ee2 0x3bee3b288c88173 0x297a7b8c741151a))))) (q (q (q (q (w 0x3bec5584fd39df6 0xa9438a8778a007 0x403e0e986790e82 0x2a0405c8efb1531) (w 0xa9438a8d8aa027 0x34cc00b8f60a02f 0x222430683d5140e 0x22cc45d8ac910d6)) (q (w 0x1dfc30581050216 0x120c2fb839b0b92 0x37722e4c3730e6a 0x2fe2699c1d316fe) (w 0x3d8607e8ddd8cfe 0x20280cc1e10419 0x4047be40818e6a 0x1ac460f501b94a6))) (q (q (w 0x307e1cd8c8d07a2 0x1f3c18f82430d6d 0x210c0d7897511b2 0x3acc1cb85550a82) (w 0x270c4a887851076 0x1a6c34c8c1f1e62 0x215c2418bdb0d2e 0x1cd417a87670e9e)) (q (w 0xe6c41d46b786e6 0x1adc4ac8a9f11b3 0x2b9443488b91206 0x221c4448ac9117e) (w 0x120c1b984a11102 0x45235bc7350ece 0x9e4189820b0372 0x2ef44c482c91426)))) (q (q (q (w 0x1adc4a38a5d14be 0x31c7b587650cfe 0x3d843a08715054a 0xb241f046b781fa) (w 0x2c944b984a1062a 0x38ac439888f0aaa 0x253c54787310202 0x31c2418a55152e)) (q (w 0x253446c8a829d67 0x3cc4439895a91b3 0x40763b280b90a92 0x2ac454f839b1801) (w 0x220456488d9203a 0x1d9424183730942 0x297a46cc7350ece 0x23644a38a5d2036))) (q (q (w 0x31c75987350d6e 0x1d943b38f6b054a 0x1d047b087150e9e 0x17244a846b781fa) (w 0x3ace25183f691b3 0x25d418a82c91439 0x406e06380d515d6 0x21043e781eb0579)) (q (w 0x1a6c34c83f7035e 0x3d2c30783970b26 0x2b9445c839d1076 0x221c37f88551592) (w 0x12845bb888b1102 0x1dfc79887852036 0x215c24188d90202 0x1cd43b3874f037e))))))) (q (q (q (q (q (q (w 0x4043bf41eb86e6 0x6fc0f58959153e 0xb2450941eb8ece 0x2bac4b58315072f) (w 0x25aa37fc0c701aa 0xb246308a130df6 0x3dec14388df1102 0x3d2c1d0859307ee)) (q (w 0x1e1408084831076 0x32847c28a129083 0x25ac2a0869b0df6 0x318424f8609050a) (w 0x2c945628875121e 0xdec420888f17ce 0x17dc37f8b7706f2 0x297452f8a570f0a))) (q (q (w 0x120c39a81eb128e 0x1adc0df885703ee 0x3d843b387650e9e 0xb2450d46ff81fa) (w 0x24944b986fb1083 0x404715888f164a 0x295454b894f151e 0x120c7b087670dfe)) (q (w 0x7ac78c46ff81fa 0x1adc07e874103ee 0x126425f86ff0a3e 0x4047be8fd283d7) (w 0x251c52e8a530ec6 0x3f43a0873503d6 0x404c54b41eb8dfe 0x1d0437f81eb14aa)))) (q (q (q (w 0x147c77041eb81fa 0x28740d18ed08d6f 0x2b945d189930592 0x35425088811592) (w 0x1c3c7988b9512ea 0x1d047fd87630906 0xdcc39a89511b16 0x405a37fc7411ff6)) (q (w 0x1a7a46cc741018e 0xf4408280190826 0x21a41ce8e2b07aa 0x2204443822b1592) (w 0x6fc46c84a10102 0x1cd43ce84830b92 0xe6c2fb876306e6 0x8ae42b80fd0dfe))) (q (q (w 0x31c34b8b9b0549 0x2c9456284a10c0e 0x2c2444781bf0a72 0x8ac080883b0efe) (w 0x120c37f85f70736 0xdcc39a80fd0e82 0x3f425f84990d6e 0x4cc4b5422b83d6)) (q (w 0xe763a080c701aa 0x284c76885e516c5 0x3b846c5870f0592 0x8ac4a386b70b93) (w 0x7ac07e84bf0932 0x35409989728457 0x2102099c741018e 0x3b44420469f96c6))))) (q (q (q (q (w 0x362c387869f0bca 0x8ac4a786b71dc2 0x3f425f849903d6 0x18640178f1283d7) (w 0x1c44464402f8c3a 0x19e43a0900f005e 0x1a7e24c822b83a6 0x1c4438a802f0549)) (q (w 0x3f434f81ea8dff 0xe8c0f48cb483d7 0x3f462e81ea8d3f 0x1d047fd89509083) (w 0x2b3c17b82fc91b3 0xbde3c28b3b1216 0x307437283e7173d 0xbdc4a082791642))) (q (q (w 0x42c35888d90d6a 0x3df42c48601020a 0x7ac34188570906 0x253c39a876301fa) (w 0x21044a689590a92 0xbdc77d895a85ef 0x399a17bc0fd0e82 0x3340ca8f9b0216)) (q (w 0x1cd43b184830a96 0x1d9c6c540cd8b12 0x18065758d8a85fb 0x31c06689350646) (w 0xebc233886c819b 0x2bac1c98ef51fd2 0x1a0c6c58de31ace 0x21b649a8323156e)))) (q (q (q (w 0x1cd424c80cd164e 0x5f46a448d9929e 0x3cf45a185390656 0x1c3c57587bf018e) (w 0x23644a0831717f2 0x1a0c3a081f70b12 0x256a46cc94f0e6a 0x253417b88d91c7a)) (q (w 0x3f40f5868310ae 0x73411242f79082 0x2366151829f0512 0x25740474b9b863e) (w 0x26ec06380d51d56 0x6bc7ad4cb5931e 0x1a6c34c8ae50f12 0x2ecc44085990b26))) (q (q (w 0x17dc2aa8c611932 0x3fec6038a8312e2 0x26ec3ad848304f2 0x2ef44c787850e62) (w 0x2a0450c8bbd196a 0xb2408087411516 0x1d6c3988f7c8f13 0x2274036900c996b)) (q (w 0x2adc5cd828b04be 0x3f3c6c0897b0546 0x2a7a5cdc0c701aa 0x3fec60e81e11c16) (w 0x2a5c3418279174a 0x22740368de3973e 0x36044bd8ab716b2 0x1cd45cd8c990a96)))))) (q (q (q (q (q (w 0x231465a8a97144a 0x1e242c48f4b1126 0x215c3ad81010592 0x3f40f586830e82) (w 0xbda3c4c2f71082 0x3cc45fc4f138592 0x61c7334f198d06 0x3f0c76e899b1e7b)) (q (w 0x12fc4be8a27062a 0x3bec7adc0d50906 0x4043b187410a92 0x3d845cd8a249ec3) (w 0x11a7b0c6830e82 0x2d6444f806d173e 0x274c18a819d156e 0x20400c842a808f))) (q (q (w 0x21c41b6883d16ee 0x14c2298c9107da 0x25f40c88c390bba 0x3b7478c85f7008e) (w 0x7dc25f8a99144e 0x161c2bf86830e82 0x1d8c0808c990b02 0x20ec1ca8b251146)) (q (w 0x152424f88811592 0x21047b88f131ec2 0x215c07e81eb0f12 0x3bec24182f70e62) (w 0x2ac2023c0fd0e82 0x1a0c3c480471c7a 0x1542023c0fd03d6 0x1ef45b181bf018e)))) (q (q (q (w 0x1c3c7b58aeb0bee 0x3fec3bc83171506 0x1d045408a190e6a 0x35477986008857) (w 0x21bc5b14551818e 0x14e414b86018e82 0x24b44c847898d06 0x26d439a81971436)) (q (w 0x2c94241849f1cce 0x3d2c56488a1111e 0x16242a881010f12 0x10c476e45518eb6) (w 0x3d6c64c8279039a 0x18043bc85391ed6 0x1cd43b18101062e 0x154454c89d3144e))) (q (q (w 0x11c71e82c90856 0x120c25f884105ee 0x3f40f586830e82 0x127c0638176808f) (w 0x3a6c4858b25159e 0x120c19687850b12 0x2fe20bbc5490e62 0x2b7c4ad42f78d06)) (q (w 0x25644a681770863 0x5de62e81d30d06 0x1d04152871505ed 0x1d449842f783a6) (w 0x5de16481768aa3 0x1e1448180e10c3d 0x1cc4ad88891162 0x56471e849f00da))))) (q (q (q (q (w 0x25344a087310a92 0x74c341893b12b2 0x187e17b80c718ba 0x25c42aa818d1871) (w 0x1d4465892b01c2 0x564029806d00e6 0x26ec50c87310202 0x1e2606384831516)) (q (w 0x2adc5ac806d1139 0x28946c0897b02b2 0x21062a4854b139e 0x399c0ac81970aa1) (w 0x32d42c489cf144a 0x154608087630906 0x1d461c81971265 0x289c398815900a6))) (q (q (w 0x2b7c437cab113a6 0x1e2442081010aa2 0xbdc06381770c3e 0x7ac3a0848318ba) (w 0x2c9a0bbc04701fa 0x25342c48c5b1cea 0xc5c0638fe91282 0x256c4588f3b12be)) (q (w 0x28622a8c1d30906 0xa2c15083170592 0x226a30fc1d31196 0x1804779896516b2) (w 0x21063a085390a96 0x2382496c3171ec9 0x65c779891516b2 0x24b444f48e18322)))) (q (q (q (w 0x23847338589144e 0xb2442087630202 0x1d466885510c3e 0x34cc71e806d00e6) (w 0x1a0c02381d302ee 0x3f43a0848303d6 0x253462e8946808f 0x5de27484e309ca)) (q (w 0x280a023c0fd008e 0x11c49f40fd8c72 0xb2413c89f283d7 0x8dc1ad461f8422) (w 0x77a420c1a3022a 0x7fc11889b10006 0x280c16489f31082 0x12fc30f81bf0efe))) (q (q (w 0x40450089f91346 0x2ef44c187090e0a 0x2b2c715461f941a 0x23864fc8a0313b6) (w 0x241e4b18b4d120d 0x32bc4d88203180d 0xb244f988e1120e 0x2ef44c1861f00a6)) (q (w 0x1d8c4d184bf141a 0x204c0f581010cfe 0x11c08b8a090e62 0x80e38487050906) (w 0x1dfc58f81bf2031 0x19fc07e861f8906 0x27e450081eb0202 0x28244ff82030e12))))))))) (q (q (q (q (q (q (q (q (w 0x238207ec117008e 0x80c07e80530c72 0x204c0f581010e12 0x27fc24181171412) (w 0x322450140fd808e 0x2824080867f0c3e 0x2382101c047022e 0x3f410180531912)) (q (w 0x280440981eb0202 0x45c5048a0b13f2 0x276207ec483008e 0x126433f80fd0b8e) (w 0x11c08b8a09097e 0x80e16481ea81fb 0x2c9449287cd12c5 0x3fec5018e2b111e))) (q (q (w 0x2ef44c1820313e6 0x268c2418d19141a 0x3f439e89f91416 0x7ac08081171412) (w 0x32c424d40fd808e 0x45c62e8a08920f 0x24fa496c04701fa 0xcf476449318592)) (q (w 0x15fc4d8c98312bf 0x2b244518abd136a 0x3cf2565c881164a 0x2f441aa4b638b16) (w 0x3f5419e8c07033a 0x1de43838acb093e 0x2d8c4c187651346 0x27ca565c483127e)))) (q (q (q (w 0x32d45068acb0406 0x40449689ff0a92 0x1cc407e8683127e 0x1d8c08b8a091416) (w 0x19fc10640fd808e 0x23840df81e100a6 0x2804409877f163e 0x27e408b8a090906)) (q (w 0x47c25042039406 0x223c592810111c2 0x120c4ed893f1076 0xdb45798800841b) (w 0x24b62ff81171412 0x1bb431886b11711 0x24b41e8820d08a6 0x80c33c87790e22))) (q (q (w 0x20ec4498869118a 0x280c4ed893f0202 0x120c66889f91ff6 0x3f439d879d0ec6) (w 0x83608b80471412 0x282407e82fd0405 0x392a101c047022e 0x1c4480a880103aa)) (q (w 0x1e7457987c50fb2 0x1bb633c85ff0e76 0x80e0f581010405 0x24b639a8dd50935) (w 0x2b2e4b1831d13e5 0x14e42a587bf0592 0x27cc184891c963f 0x260c7ea8199032e))))) (q (q (q (q (w 0x2c7c5b1816f1cce 0x268c2418d8b0e1e 0x1cd408b8a090e76 0x283408087630b12) (w 0x280410186831ece 0x27fc08b8a0901fa 0x80e02381eb041a 0x3e9429c81911ccd)) (q (w 0x30b43bc870f0f8a 0x19e47b38a0d0b12 0x27fc0f581010406 0x120c07e873b041a) (w 0x11c3b181171412 0x45c0238a09176a 0x23f43628ff0808f 0x1e443538fe3044a))) (q (q (w 0x272c3df84c90f26 0x3f634084791742 0x2cd20f5cdd71a4d 0x243c62f42038d52) (w 0x13044498be7118a 0x8361d085990d66 0xc262fb84831e39 0x3ec5b1c59d02dd)) (q (w 0x2f463d28dfe96ef 0x120c2fb83091792 0x241a184c3730e62 0xdcc2fb8c1f0d2e) (w 0x221c4348881117e 0x265a5e4c483140e 0x288c54489cb1f66 0x2e7c0328f2898b7)))) (q (q (q (w 0x3ec40d48ac1125e 0x30e455780531f72 0x32642bf817f0b3a 0x120c4ab8c510202) (w 0x155439889cb0ec6 0x316c69b86fb12f2 0x45c8008a231512 0x15ac36388fc98b7)) (q (w 0x2c543c787dd0ab6 0x167454e8aaf0ed6 0x2b2455e8e2b0afe 0x120c03281231042) (w 0x14e45b14caf89d2 0x13a47e280fd155e 0x3b440d38c5112ae 0xc5c4418a950e6a))) (q (q (w 0x49c04c8f3496c7 0x5940b3805d00aa 0x154c41488390246 0x2af40b788970a86) (w 0x215c3b183330b3a 0x296a02ec10109d2 0x31444978caf16c6 0x2c2c0d381a90202)) (q (w 0x288c768895702fa 0x316c57a8aad2002 0x26608b8a890ec6 0x186a2a9c56d0ab9) (w 0x23f22aec6a30702 0x2e7a2b6c5a30b56 0x238c372892f015a 0x21a433586bb1b2e)))))) (q (q (q (q (q (w 0x281c5848887153a 0x138c2418a9506e6 0x9e408b89cb1f72 0x31c7658c50815b) (w 0x19d410880531872 0x316e4ab827903a6 0x2b0464c81cd19c9 0xc544cb83530b16)) (q (w 0x272c7dc84e3033a 0x3ec45cf8ac0995f 0x326461c857f00a6 0x296c3408caf18a2) (w 0x255c0808c5b015a 0x2abc7dc827902fa 0x1fdc3f485491446 0x1d8c241879d0e62))) (q (q (w 0x2b627181171396 0x15e262dc5bd2009 0x3f145574caf8a62 0x1cd41b98cca9963) (w 0x333c675802e996b 0x2a540e9867519cb 0xc5c24c8a5b196a 0x36f46e483f2996b)) (q (w 0x7dc6b38ab716b2 0x31447fc4ab78d02 0x332c1b68ab712f2 0x32d44418a950e6a) (w 0x16247a5888f164a 0x255c18b84e30906 0x171c24c84bf0a42 0x255c0808cb1156f)))) (q (q (q (w 0x2bd455690011446 0x11c08b8099015a 0x11d430f40998ec6 0x21a41cd8a970fca) (w 0x120c52e8e2b1126 0x74c017900e815b 0x19fc38880ad08eb 0x334446484e90202)) (q (w 0x1fac5458959153e 0x1f963a08ffb0932 0x281c2fb87a50c0d 0x297c3988a99108a) (w 0x223c5928ac508ea 0x4046688a5f1c56 0x13844ad8ab1151a 0x1e0438887651e62))) (q (q (w 0x1d04241849917f2 0x181e5e8888e88eb 0x1f963f2867f08e9 0x1a7c4478fa91bb5) (w 0x24d41068bc91c56 0x215c3b1848312a2 0xcb416483730e6a 0x14e46c98080908b)) (q (w 0x8342fb8bc91f26 0x4140858951126a 0x120c1b988450202 0x1cd419688570ec6) (w 0x42c2e489468217 0x138433f87411ff6 0x126425f851f172a 0x42e6c5870f1dc2))))) (q (q (q (q (w 0x42c2e4c2c9129d 0xf141648b028217 0x42e77081170216 0x1c4408581d32029) (w 0x2643f287411b16 0xb244ad410b808e 0x42c04c867f1c7a 0x16745d389928217)) (q (w 0x25d42aa80d502de 0x28744e181010df6 0x24d23f2c951153e 0x25644a085550df6) (w 0x20ec30380ac908b 0x17dc5e488450202 0x1cd41b987e50736 0x25ca056c7630906))) (q (q (w 0x1cc437d81011972 0x2a5c50d894f151e 0xaac44640ad815a 0x22043e588bf11be) (w 0x35424f860782de 0x1cc43c2896b0aaa 0x295408085f70df6 0x251c52b8a1314ba)) (q (w 0x1264668822b015a 0x1d047fd87630906 0x2b633f878109c2 0x1ac45d281e110a1) (w 0xcac2ce8c1d00da 0xd4c4c781cd1196 0x301c7348f6b16b2 0x19fc5fc8715062a)))) (q (q (q (w 0x17dc2ff82791376 0x1f963a08ffb1506 0x3aac2aa860718c1 0x120c2fb87e512e2) (w 0x3fec54184e10ec6 0x126425f851f0e82 0x2a2c3c287310f02 0x2534080867f08ea)) (q (w 0x2a043c482f68c0f 0x253450c851f0c0e 0x1e042708475015a 0x2b625f84990cfe) (w 0x11a17bc373120d 0x2b60858099015a 0x2d0c67185e50855 0x138438783170c02))) (q (q (w 0x19fc7708d8b052e 0x264241810b015a 0x16741998146815b 0x69c0d189751326) (w 0x28740808ed102fa 0x1d8c52b8951151e 0x51e0e98f6a8217 0x174409180531bc5)) (q (w 0x138c54b873502de 0x289433f87411736 0x225c41487f10fd2 0x16247a58893118a) (w 0x18741f281588857 0x147c080842b03a6 0x2fe43c0871112b2 0x1fa44e78a250cfe))))))) (q (q (q (q (q (q (w 0x11c25f84990fe2 0x171c04c87410ec6 0x1fdc80143e5815a 0x12fc24c86b68857) (w 0x3b740638c9888eb 0xc546038aeb0ba3 0x3072303c4e3097e 0x7844378a991c16)) (q (w 0x14c45f8ba5173e 0x6446308c391102 0x9e4303897d01aa 0x256c39885490202) (w 0x3cc45588a2713a6 0x11d43418bf90eca 0x11c24183e50856 0x171c04c87410ec6))) (q (q (w 0x36421f2c0ad09c6 0x100c0d683c300ea 0x37c42fc857915f2 0x338c0ab84290d52) (w 0xd4c3de8deb15d6 0x147c387831706b6 0x362c14b82790c02 0x1d047fd867f1dc2)) (q (w 0x12fc24c87f10857 0xb2421544758b8e 0x256c2e384bf0932 0x11d435b86831c7a) (w 0x26405685c707ca 0x26602384bf0932 0x2b61ac825116c1 0x1c2438281a718ce)))) (q (q (q (w 0x14c229814487cb 0x210411e82110dce 0x15542ce8983022a 0x268c1f2896311ea) (w 0x33444fc82790e62 0x19fc49f875b0202 0x23d20a2c1171412 0x1d6c0d381a31a2e)) (q (w 0x2384029861e87cb 0x28044fc84831406 0xf941ad44759026 0x280423a8c89028a) (w 0x3b842708cd104f2 0x282433f893f0202 0x313c3724145822e 0x9641288fc1056e))) (q (q (w 0x69c6518359042e 0x2c94434892512c6 0x276c715888f1126 0x51439e8ffb1406) (w 0x27e4270893f0202 0x9e433f8cd11dc2 0x1fa43f589ff13e6 0x268c08b8a090906)) (q (w 0x280c3af8308828b 0x28043b28eb51192 0x33444fc84e51a32 0x45c5048145141a) (w 0xc643618c1c8613 0x162c4d843e598ce 0x4b41fb45f98afe 0x128c00080971092))))) (q (q (q (q (w 0x5940b382271c52 0x2b042ea891d0d3e 0x22840c381a50656 0xd4c41c862d118a) (w 0x224c56489831f06 0x301c1f28897111e 0x23d47a580cb01ae 0x24fc08085f91fbe)) (q (w 0x2804383875f0bee 0x3ad456f88c91406 0x15244f982790cfe 0xc244ff84e30fee) (w 0x1cc44d189f50906 0x282c0a28a0d0eca 0x45c04c8a09008e 0x4b60808474812f))) (q (q (w 0x27fc668893f0dda 0x3d9c2708a0d0fe2 0x1cec24c8ffb1dc2 0x51608b8a090cfe) (w 0x1e4c112888516c1 0x51402342278e2e 0x24fa023c099012e 0x45c5048cd1025a)) (q (w 0x10c60d81f4825b 0x18240df820b0422 0x3f5418e87bd0d2e 0x223c5628b1f02de) (w 0x162449f81011e96 0x1cd42fb812d13fe 0x280c13c87631402 0x1cec3bc870f1ff6)))) (q (q (q (w 0x3d9c5068ee109c2 0x19fc04b804713e6 0x4b604c81171412 0x51637383e31001) (w 0x1c4409686ed0d42 0x27cc13c87791dc2 0x1cec24c867f008e 0x45c04c8a09012e)) (q (w 0xd543568af8808f 0x25e0d182830f7a 0x21d425082950c15 0x26639c8b25158a) (w 0xf0a096c2bf008d 0xa0e1f783f30882 0x1d6c2cc83a11cb5 0xc2623788fc852b))) (q (q (w 0x18721d0c8751181 0x2f521f1c7050e22 0xd444644758de2 0x181e2418e94806b) (w 0x9c230fc67911b9 0x2b9c75e427185ea 0x1fa405c462d9a02 0x1ab608b89568173)) (q (w 0x1ab2376c4710dcd 0x1e02378c0470586 0x19fc60f47898cda 0x1fae33c8c208fcb) (w 0x3baa422c5551269 0xf1435b48518d2e 0x21be25f84990d6f 0x23260db81b90415)))))) (q (q (q (q (q (w 0x11a46ec1bf0535 0xb0c4ac48e18586 0x18e638486389363 0x3c8a00cc01907a9) (w 0x15ac47e41c98392 0x1aa411249c38ab6 0x112e03a844a95eb 0x24b25cdcb031dc1)) (q (w 0x2c9456280990f06 0x15fc3588bc48133 0x223c460860d191a 0x120c2fb83730132) (w 0xe6c3b287630e76 0x230434b87e48c1b 0xdcc04c808110ca 0x26639d84830bee))) (q (q (w 0x40522bbc5771fdd 0x171c43747e5836e 0x24b657c835490df 0x338c80a82f511b9) (w 0x222c40887110e1e 0x274449a8fd517e2 0xa0439c82910906 0x96468a48dd8e1e)) (q (w 0x114c1ad83590dca 0x274670385d302fa 0x27443e482b30c65 0x237c451873904f2) (w 0x32644408b25117e 0x24d47ea854b17e2 0x1d8c39c82910906 0x162449d80470502)))) (q (q (q (w 0x1b47a147c98bee 0x55c3cd80c507da 0x1b94089825902aa 0x119c603835306b6) (w 0x5561b6893b04f2 0x14e479c8697120e 0x1f2418e87bf0f7a 0x1c5446e894f0bee)) (q (w 0x1de44ad870f0e26 0x25044a386831ece 0x120c25f886f12a2 0x1cec7fd80470e72) (w 0x21be3b88b9a8f93 0x3e3204cc7630131 0x225c44785430176 0x2ba4571869f041a))) (q (q (w 0x25c49b81090666 0x2644a787eb0e1e 0xa4424189351faa 0x1d8c42b80470e72) (w 0x3fec4a8839b1276 0x1e4c59f40978e76 0xc740d3893906b6 0x18344a740998e76)) (q (w 0x26404b895b1a32 0x24ec4a0894d12a2 0x1f24437873b1ff6 0x5d41aa4097808e) (w 0x25a05dc1a306b6 0x24f204bc0470586 0x2db20bac0970582 0xc7449c420d849a))))) (q (q (q (q (w 0x18362308cfa8a87 0x340a34fce211581 0x113469546d78dae 0x1c8a3e4c78f0fbe) (w 0x31544a348dd85de 0x1c3c6718d98920f 0x24fc18b89071273 0x34b2483c175012e)) (q (w 0x274618b8c690bca 0x3e3c1aa88e515f1 0x147c3ec89d091cb 0x24ec1e284bf165a) (w 0x241c49f83171272 0x241e0ba80970932 0x241c49cc29713e5 0xb5c00f417582ea))) (q (q (w 0xd761ae8374920f 0x25c1bac2cd003d 0xc5c6cc409782ea 0x150e39d854282eb) (w 0x274618b8deb1d4d 0x27a2040c3730101 0x254c28f8683059a 0x2cb425f84990b8e)) (q (w 0x2b8e04b873b0ef2 0x25dc54880d50101 0x2643f5895314b2 0x2b8c5428f5d0a3a) (w 0x27143438483165a 0x20604b8a1f0d16 0x131431982bb0fad 0x26644788c11216)))) (q (q (q (w 0x27a2571c7391d8d 0x1cd454882cd03a6 0x3dac4a980c7093e 0xc5c5b2853915d6) (w 0x2645928ae3140a 0x1a2434684830b12 0x2aa43a7870f0d16 0x2ba63b38a9b0eca)) (q (w 0x14e428e81a30bdd 0x167424f8a59132a 0x26444086310afe 0x2b8c06e8f951182) (w 0x1a3424187390502 0x24b204cc68b0d12 0xccc64240dd8346 0x40406e89950b3a))) (q (q (w 0x3dac3de823b12a6 0x25dc04c8a05062e 0x2a6c5748a850a86 0x1d3c3b287671552) (w 0x1a2450f80810e1e 0x1cec04b89c50d1a 0x25e35e85c28103 0x2b0204cc39307d9)) (q (w 0x192440740dd8d52 0x1d413045438102 0x278c28e89dc84c3 0x2542318c64f0c9a) (w 0xc6c0ef468b8ece 0x3ce40aa849a8d1b 0x24d418e87bf0a72 0x55624184bf17e2)))))))) (q (q (q (q (q (q (w 0x1ef41a986a915f1 0x90c0e281c8901f 0x203c17a8d150536 0x41449b8c071faa) (w 0x13143c683a30212 0x204456488df17ba 0x9e40aa888b1102 0x24ec4ad851f0b12)) (q (w 0x12fc24c82910502 0x1c4c387873b0906 0x1d9c3b2874f0e2a 0x17dc2e3873510ae) (w 0x193c3248781127a 0x4162a180810d16 0x24f4082842b127d 0x12642e3868b0c9e))) (q (q (w 0x4162a18081097e 0x25443268b030f01 0x2043248771020a 0xd8a082c5430ece) (w 0xc5c77741558e76 0x338c40086190636 0x1c3c39d894f0d42 0x71632481f70e22)) (q (w 0x51635082790289 0x12fc24c851f129e 0x24f43c085c70e22 0x150c0408649038a) (w 0xf140aa41c5820a 0x7144a787811606 0x19243b88499020a 0x4162a187110102)))) (q (q (q (w 0xb0c501842b02e9 0x1d9c25f84990b8e 0x42c1618a02838b 0x147452b865b13ce) (w 0x3cc40e28a830f02 0x150c3b380810c92 0x37e2085c5ff020a 0x1e2c3eb41c582ea)) (q (w 0x1b9425186b107ee 0xde42298459012a 0x126c2ea8167123a 0x260c29c832b034a) (w 0x301c3df835306b6 0x1cec08e8b4d063a 0x32620e4c9a30e6a 0x120c13c81c9163e))) (q (q (w 0x20e439a86490e76 0x22844478b25112e 0x2af45f3890f1592 0x10ac50681010b12) (w 0x12642e381c50586 0x1d943a7870f097e 0x42c32785ff10ae 0x7160408543020a)) (q (w 0x10aa0e4cbed13fd 0xc5c3008b430bca 0x18c416181c906c7 0x42c3268781038a) (w 0x20432484bf0932 0x7dc483410b820a 0x1e040a28154838b 0x7261618104828b))))) (q (q (q (q (w 0x1c3c4f28fa713a9 0x1e041b18a008c63 0x12fc24c8631028a 0x72438880810c92) (w 0x150c082810b059a 0x30aa085c941020b 0x416082810b052e 0x334421582c31409)) (q (w 0x19343278a5913d2 0x42e24c8953097e 0x2a441618fa71409 0x2a6c3bc870f0216) (w 0x41450f895317e6 0x20639d80810c92 0x37a4082c6bd0dc9 0x1e443c988fd1b7a))) (q (q (w 0xc6c721410b9396 0x18640188eef071a 0x1d0c35086610c2e 0x20435641458bf6) (w 0x291c06e86de8393 0x187206ece610d76 0xe321b1c38703b2 0x18c60ec85439c86)) (q (w 0xb14345c08112ad 0x357c23386e68d5b 0x185c3c88de90702 0x1d0c611478d8c32) (w 0x267c32c89bf125b 0x25de32481b7037a 0x26565bf8b3f041d 0x338c6e187170f19)))) (q (q (q (w 0x18fa3c6c6a10e86 0x19644a746c98d92 0x19244a3893d0f1a 0x19644ea497792ee) (w 0x10ec43049bf9402 0x2b943e98d3f1996 0x228401d80b7164a 0x175c6208e071146)) (q (w 0x120c2c487ed1cce 0x72201dc72b0eaa 0xf1a430c68b12ee 0x26fc68a86a11bd2) (w 0x218418583171346 0x1ab434581c90c92 0x152c7f483a6878f 0xee42b803b0a72))) (q (q (w 0x3bd43c9855b16c9 0x2e8435e86bf044a 0x253423c89cd1fe2 0x5f44a38b930076) (w 0x9e41a9832b1686 0x1a2c0e48649127e 0x9e446483c70d5a 0xee1e381c90c92)) (q (w 0x1ab401d8317127d 0x1e743568fe512a2 0x185c18b86308077 0x17ec35081450c32) (w 0x192466f89e50e86 0x7542a18616828b 0x1d0c2fd90150d42 0x192424c894f078f)))))) (q (q (q (q (w 0x197432b814512a2 0x253a2a1c499078a 0x345435f86df0d42 0x280a318c2791192) (w 0xc5c3188861858a 0x197432b81450a86 0x192424c803b078a 0xee4a9868b0392)) (q (w 0x24ec4a3878d129d 0x192c08b86490393 0x150e01d868b022e 0x18c60a7807f19e9) (w 0x150c18b86ad127d 0x1a2c32881168a87 0x37201dc03b0a86 0xea06ecaaf0cd2))) (q (q (w 0x148434945438586 0x23f43de8b95075a 0x19a451e8dbd0216 0xb3401d410b9ace) (w 0x42e441810a8d17 0x5f4585805d125d 0x2adc5448ed10352 0x204551803b0202)) (q (w 0x314402ec75b0e6a 0x12fc24c810b12f2 0x3740408883152a 0x2d54504868b13da) (w 0x2a7452d89cb0a86 0x2b0479940dd8102 0x2822085cd150636 0x37418b86ad8586)))) (q (q (q (w 0x1e3206ec0810076 0x2d8c585478d8ce6 0x2d0c0808ab71512 0xec2a18b551412) (w 0x20434589ed0ebe 0xb0c7e28a089107 0x1a2c4f68883155e 0x20452d80810076)) (q (w 0x11e47c440dd81ba 0x150e2a18a089107 0x37604080dd062e 0xbca4bbcaf91705) (w 0x9e446442f38a6a 0x374168803a8a6b 0x26fe16d89a281bb 0x34522a1c0810a85))) (q (q (w 0x9e41e386df0d7e 0x268c51d8a0315e6 0x51416d86490f3a 0x45c32e86570ca2) (w 0xf1401d84990a86 0x370c6f443c781ba 0x2a240808ab68a87 0x31c62882a9034e)) (w 0x27364e587470eb6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,812120101089475198925517660165),(15,1376296),(16,7674638256168252850309),(19,954875284611965065),(20,125355601207437),(23,604184865318429938479321612437),(26,21270224100671354684668300110414200870),(29,76471678930202348856279064),(30,129659876868988179732037639),(35,6235476935654773530676),(38,9076798002144061571207),(46,189339366145533440856308591402329286768665802158874644),(49,109960826789897),(52,812120101089506725772176728089),(56,62871559003799854209179781),(64,9335173945988599160896),(66,9408708775685859303581),(71,477899565293223516106281689236),(72,887303695062114436),(75,1044962121036120230),(76,4706083592785844875715963922743428),(77,59847953106111429574983815),(79,4422080338314117699579800034803847),(86,609136625549358425426785329312),(92,4686035998007800537161),(93,8301904131262816469151),(102,104090668346876416528391203772768652595323573547846007688700035093),(104,14942159953224739758086),(105,954848886466486293),(110,76471678930202348856344640),(111,163423802254450952530827460612),(116,8449599696438547423365),(121,84630378686068663586553864),(122,1787965337627713540),(123,583945811860391454229127441630674815229973),(126,5132063721736135188102985054232696),(127,871548477895258300936769216537),(129,1062178850868924119162109984787),(130,1044962121103302832),(133,9408979015304142626978),(137,14362591383),(138,8301904124665948029087),(139,66527433515093),(148,102762421323924269040902169),(150,6235476935654773530689),(152,968373436358566035),(153,5132066192780510304709100435611669),(154,9224371956933029240979),(162,5131974576753941799110387325239336),(163,1112515014659842217),(168,837758051981418645),(170,76473745614135025456545992),(172,69218419633349396719222920),(173,4665511347147453021144332090482857),(175,102762421323925919114010644),(183,2576153250166027710283027342082068),(186,9335165015762272690344),(187,136895171059797),(194,102762421346446116274118676),(215,314468809833471633322033012780),(216,3671433088694405910588113621262409),(217,589329584920792349826102902918),(218,14093884498193632993367),(224,107598382910851808959569961),(226,3557105689),(227,21270041497080665636306441369171525654),(228,76473118249173585419108376),(229,10773132750418941878276),(235,9003056068993060610221),(237,810742502202318980),(238,2596457949944125916191783693582358),(239,1026919682631049348),(245,9408947485157539201183),(249,9187550532977523703905),(250,126455515504774),(253,487338849888236706186831970438570788069413),(254,1843241),(257,1148557009912037549),(262,76473561092630199561232546),(266,8449622216635707965641),(270,8781695134059420057773),(274,102266259734690),(275,626473529050426283463456137378),(276,107598678058756990325727277),(277,9187509989583680348329),(290,108203214755541699262930991),(295,76473782507609977058140322),(304,62871558999301202585575569),(306,869296994543485073),(312,869291495843684413),(321,574473699433001609407595872390),(327,102266662445202),(330,2576138397908276708162469263695894),(331,1139547607808778304),(335,103366241058964),(340,9334921795541790883988),(347,54408155911284314405404804),(361,11274821685),(376,9003024538847128756372),(377,75566091960163982495932594),(379,19275996696640531701791573239889805385),(382,139104932913321),(386,269902967459890680502558244892),(388,74961702832839809687953528),(392,1139514621251829917),(399,851279847053607069),(400,139102986346669),(402,21270224100671354205007912149505785888),(416,140202632143007),(430,262470492295739760873408970758),(433,73753035317191153861173381),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(442,1376281),(446,21103888044648668034536139977004335124),(454,954875284611965060),(455,1026932878649892996),(456,1026937276696404100),(457,1026937276964839556),(459,109964048269337),(462,5132066191872893602786195867377685),(464,108505593847455487841943602),(466,12027664488512367419398),(467,1139531664957284500),(468,15053002578593220976646),(478,963883583378350217),(479,1035941177416278150),(480,1035945575462789254),(481,1035945575865442438),(483,76471679344534064464568384),(493,4949452701291341583086985149694086),(496,8412616123095850721344),(497,1112516666678870180),(498,5172638440837085912009845668855965),(506,136904567349449),(507,15053020595190753755202),(509,923326993851793540),(511,77078356160925530878091426),(512,932334193106534532),(514,616563660990074482535658275016),(515,986377388634980484),(516,136904567431369),(517,119860593524899),(522,59157542118927522824365464420080042061),(524,129661279064764051601522700),(531,1026930679424852100),(533,626472923775778661667599360064),(534,1067447680156934276),(536,136904566620184),(547,77078245480481431196590214),(549,315820256148460409418912161107197832716433),(558,126035128835749417312296977),(565,9150598490336890331256),(570,21270183528423902203044975291021099040),(576,34439353320007497334100019086650666873569285840966),(590,12544200349672429617172),(593,15089819494548301324294),(594,21270000932260853722454807573319385108),(596,124523196739434889154707464),(602,990910679573102740),(606,71334740735372763992096820),(609,12617996333166656798742),(612,139104060407996),(619,999917878962077846),(622,1013428127551529110),(657,12080586804),(661,106389051204313616998465563),(662,21270224108098994920349051613742800928),(663,126941712488478997090025498),(666,127556302217379),(673,9335083931727190958242),(680,1557204808886290085477072243691060482249474156846148919320),(681,9150598491985956544632),(686,1044961021390299300),(694,9408956494009484279928),(699,9335047910077265846336),(706,1022571721747150195846537592854),(711,1427405601006142763248360267896271204685971481),(736,1144037465621446814),(737,1071984270166769830),(740,15301640257),(741,1139540463198052540),(743,106115624304815),(744,2832485948174748750271705157234960057808625686),(748,2596462903819903255551481781420063),(758,68010010412655666762342557),(760,1013431976714690720),(764,5172633494213572173168382269120564),(766,15436906723),(768,9335174025162362724533),(771,2089338282383977228402261456756809),(774,812120101421584147895967621137),(777,9335174023512826806453),(778,4949484888639168088682494141178004),(781,1062977070777794724),(783,1121531562515169449),(784,631424986680919938290595250334),(790,314474553190431071833931915324),(792,3166850113202627106908418604445470220431294481),(795,9371950409822926119070),(796,140204444655847),(797,9003056068993060806820),(800,1612349146651205673),(802,8412688192242479177875),(817,1062977070509400240),(827,19275996696640531701773554442528407620),(837,76471678930202348856279081),(838,76472970675221550867980420),(839,1044931881914900489),(840,314474552969101674194794111049),(841,586853704731496090487578239174),(842,1144052860663316666),(846,37480722203628425615786021),(847,9408979014204631015586),(854,136351522422809),(855,1135037413527748780),(859,9187487472685860331593),(860,1648386740299874350),(868,77078097843478997297914022),(870,1144045712428351662),(873,77078356160953568625934498),(875,9408947491206262562978),(886,1062977069167222960),(888,9150346227178059522133),(890,14093889002891697963059),(893,1013416031178530973),(895,611616132442295039257380036772),(897,129359564235807841105625138),(954,8458081755156015568616188358983740),(959,31133566489239492302766102),(960,16712007896),(963,126035128804232467466305562),(964,136904701575337),(966,9335083936125573103778),(972,74357940935341590908985522),(973,1144045712428294318),(975,12080586776),(976,1474681),(981,114852675801898521180602428),(992,12618009843414641926169),(994,139104932896988),(996,1148557009710866622),(998,869287647687991453),(1001,14093889002892771967038),(1002,13023977846617617973310),(1004,16712122597),(1009,140203706269886),(1010,9335151505515360886947),(1013,136905708314793),(1021,174244678830568306901487180046611637338129),(1022,136905640345625),(1023,1787965337157812228),(1024,9187541525778134745284),(1025,1139536614571671721),(1026,1842008532686258180),(1027,959366236768223379),(1028,1135026966690889852),(1029,15384998937023700566036),(1030,74357940935341591244529842),(1031,626473226745008739486625185951),(1032,3547445),(1033,8412616116498780954676),(1034,1148541614467653792),(1035,9924825742699498405954),(1036,14499618272979467206722),(1037,14794766178158820032578),(1038,869287647956467848),(1039,12618036865012607426579),(1043,3514649),(1044,3547417),(1046,3416349),(1047,38365811920806453636391324482660539411576364630033),(1048,3547421),(1051,3514655),(1052,3547423),(1053,12617969311018801217561),(1054,3252517),(1056,8301904124665478267039),(1057,14942340130748496445506),(1058,702630267588354072),(1059,1783483730447679532),(1060,1819512527466643500),(1061,33551602663459632861003820),(1062,626467784992400483315378020497),(1064,127555160875089),(1066,3547447),(1067,67),(1068,756685010740740136),(1069,75566940623003906559590578),(1070,74357461301979076927676551),(1071,3252585),(1072,126455917781094),(1075,6641476438213530296372),(1076,3481929),(1077,3514697),(1078,5132066192780030779479712392773656),(1079,1121489222390841368),(1080,14610298737421724516418),(1081,287233222348656069942127566868),(1082,126035018231867610875183154),(1083,127243944051482240049889330),(1084,1026900988382969956),(1085,900800198816596040),(1086,262470492148165809933201719312),(1089,1139536614907257008),(1090,1040433780048076967),(1092,3514709),(1094,108203214782563847118823462),(1096,1098977826827509908),(1098,9335065929974206242976),(1100,954843394345042004),(1101,864771401797632064),(1102,1134987379439861884),(1103,1143994578694602878),(1108,3514721),(1109,963850593599782998),(1111,1035908187637710950),(1112,80273342496792),(1114,2535603292888878097688151082835997),(1115,3449189),(1116,3481957),(1119,3383655),(1121,3449191),(1122,3481959),(1124,127555161366691),(1125,1008886589873487968),(1126,9003002018649834406021),(1127,8117450190876222193688),(1128,269902968788186869195566759980),(1131,810728206269186100),(1132,73751411787511295856885908),(1133,954875284611965077),(1134,75566940623001156505297083),(1135,124826092412252981700476978),(1136,6235476935654773530649),(1137,77078319204407881946759340),(1138,76471679380613993808003231),(1139,1139531116745236680),(1142,38388007003775639376035900),(1143,316949224343209240451831373846),(1146,5050926629080976591855696627310614),(1147,1031448024021803144),(1149,1032480683002335215376782622780),(1150,1117012568181407864),(1155,11274723353),(1156,13208413748962578186278),(1163,711654512695975969),(1164,1148541615004549255),(1165,9187469459386929922181),(1168,1148545462221480112),(1169,9335178535360200933549),(1170,102763306745121808962527257),(1174,1139538264443338916),(1176,12080128052),(1180,1139547607807819828),(1185,981897982156111924),(1186,9408969986663605567636),(1194,103367843486943064869093401),(1198,869283245211238428),(1199,9408965514402811355295),(1200,38388006895649661806395414),(1203,1062977069435707568),(1204,8302007721203017785480),(1211,58337607609941672034828447),(1215,711649014467035166),(1216,871548476862218111511825719321),(1219,1071967223843987592),(1226,8560158547195238596744),(1230,1031430430090764457),(1232,15638241505),(1234,1031442526463664276),(1236,136905573982409),(1237,963886881912594521),(1238,1148524019999588512),(1240,16912449589),(1242,871548476862218111512295497753),(1244,869283245211238424),(1246,1013430876733251744),(1247,98966986235929),(1248,9372008966515296960686),(1249,9335169517714511872120),(1251,125358553636981),(1252,954875284611965093),(1254,344406965306812296297790712413745704017941),(1256,9408979023553902420149),(1259,1148557009912316094),(1260,9187523506980572004552),(1261,8486403092793753395252),(1269,3671433088694405910588113956806729),(1275,77078356160941473930887326),(1283,102762421323925919114084425),(1287,129757943029936),(1288,8412670170691841892436),(1296,609136020754362200886062203080),(1300,1062977069301235887),(1301,9372022476213258363054),(1302,9150634525732254580777),(1303,138553766912117),(1305,1013431976714764495),(1306,67405584369311056089612424),(1307,1148541614803321039),(1308,7563957791726800871560),(1310,139101979811997),(1311,3189150858733424164177580376726053472253952017),(1312,136903627710645),(1314,1116972980930379896),(1315,140204712976574),(1316,9408970012502665863330),(1318,1148524019664150688),(1332,981901280825409620),(1340,981902380337037398),(1347,1008926177124515936),(1353,65894390187793823386845316),(1362,114852638899400975483502684),(1365,1144034165945630846),(1369,954873080286290009),(1370,103366958043230825345597513),(1371,23112760264847181603134168664132782931494371500054),(1372,115457138711705835902058558),(1373,14093889002893778599967),(1374,103367511432038939215175702),(1375,126035239624313445773123661),(1376,1148524020670759074),(1377,14093889002891698135102),(1378,3416421),(1379,9408812373322977894598),(1380,3383639),(1381,9334903780586948034588),(1382,1720444885033295903),(1383,3416445),(1384,21270183520993844115684454984462073888),(1385,106692426510490925729153116),(1386,21270183535851542844599138460688384032),(1387,2596457951153199336783898911285280),(1388,140203706269907),(1389,9150539889658148102169),(1390,172880557991349938983517529779463591723016),(1391,17114800357),(1392,1148557009039884501),(1393,126035018231857714398117941),(1394,3383679),(1395,3137917),(1397,135802303979668),(1398,73752444949314405024301189),(1399,7969952822025367494789),(1400,9261238419633185661061),(1401,1067452076055625780),(1402,1139541010336301218),(1403,1139546511787262172),(1404,869299742987010207),(1405,108203214782563847118823494),(1406,8006697641899207491636),(1407,8006751685094735937600),(1408,977347095474798616),(1409,977347096280104984),(1410,38388007003775639510253630),(1411,1148557009576755388),(1412,255046176864330880180107681814),(1413,9150310206077084893214),(1414,274854729019115366590001463342),(1415,1013431976714764489),(1416,66497598367681015873798168),(1417,1148557007965880501),(1418,1148557007965921461),(1419,2892119),(1420,21270224100671354684636769964616515616),(1421,103669669072943054303297556),(1422,64987179143083960426365063),(1424,136903694819497),(1425,881448370657337257603008897060),(1426,3416405),(1427,2576153251072574496536709065580564),(1428,73753182891143743537709225),(1429,21270041497080665636292930020198367264),(1430,139104933036248),(1431,3449173),(1432,129359785628265222754762812),(1433,73752777004220180550230217),(1434,1148557009912430780),(1435,1148557009576886460),(1436,8191327264457543114887),(1437,1720444885033271361),(1438,16711876809),(1439,869296994543542434),(1440,8117540287063462060180),(1441,106115489931424),(1442,136905640345652),(1443,139103590645948),(1444,139104060145843),(1445,139104663568468),(1446,810733700538114069),(1447,262470492037476332793191841836),(1448,136905574064343),(1449,9002983995448989761608),(1451,21269757543345609902387198359876403208),(1452,1098981675319402643),(1453,1098995419684708499),(1454,106115624304809),(1455,7933005284632488460420),(1456,9076843046387410395302),(1458,1139548159443738805),(1459,9076901584935490994326),(1460,4990042282019735149658621567631494),(1461,1139548159443640477),(1462,76473561092628549555568802),(1463,8560262140434176327816),(1464,105015844151461),(1465,139101979771037),(1466,2924885),(1467,2576153249561417222018420315463700),(1468,1134960438653132824),(1469,7969952819276588228755),(1470,1044941227764777096),(1472,3449209),(1474,2941285),(1475,115457138711701986202050622),(1476,1139541563179573456),(1477,1139534415481462938),(1478,9335065933273479381197),(1479,140204444647640),(1480,1148557008301629628),(1482,1139548159779184797),(1483,136904768676053),(1484,1071984268623323333),(1485,9187239723021523025944),(1486,9076798003793396162710),(1487,8560158544446727987336),(1489,945889557894546085716781883423),(1490,905329639316308104),(1491,8301904127414525771935),(1492,14020097521897922011165),(1493,74357940935342691024781490),(1494,7969952819276588228756),(1495,7822320306140880773172),(1496,954873078675611672),(1497,2596457951153457568679633971986452),(1498,16711491673),(1499,8560320698775009566884),(1500,1121531562716471497),(1501,3449175),(1502,38690312263661193588809759),(1503,3449161),(1504,99437727755042497686536224),(1505,9003074085041039106244),(1506,1148557009711120606),(1507,86867257262103),(1509,70126147096801536703266948),(1510,1020101282609553472421054029844),(1511,1139514621721690274),(1513,314474553264218049226603929629),(1514,21270183535851542438757256940415844384),(1515,21270183535851542438748247541600976928),(1516,130857454665901),(1517,7708197101385844351988185782845500),(1519,103064763441275221303656456),(1520,12885336088),(1521,1032474637598514425730978979908),(1522,38388006895682650980876319),(1523,3514711),(1524,217903744076384860717294338070),(1525,9150337241971252297848),(1527,76473634987712128990462130),(1528,102762273731957281459183645),(1530,113643749955258445145481289),(1531,103670111835338168452448288),(1532,136905708339381),(1533,127555160891473),(1534,1013431976714739913),(1535,314463369556620914147390177311),(1536,12618144956902162473030),(1537,9298230997419579539660),(1538,1148555905367113890),(1539,869291495978688669),(1540,106393183441624262758826016),(1541,116560312827929),(1542,869298644079460514),(1543,59157542297214160414181783057531052100),(1544,3121493),(1545,2721006734310974264158116904353992429816946708),(1546,63145226135999178799854289615189409812),(1547,130857454641328),(1548,114852675792886372512718908),(1549,106115489980583),(1550,9298230997419579277484),(1554,2924873),(1555,7379400237759766667285),(1556,13208332683068834390054),(1558,12886376473),(1559,864776896871931929),(1560,1121515609998917656),(1561,125907236135081),(1562,174244678830568306901487189053811697385501),(1563,812120101569158104334538973254),(1564,19275672138467955724088101795205906440),(1565,7121298999746992791697),(1566,12886278169),(1567,139649252048921),(1568,2596462895357238023783994054197280),(1569,1148557009711120574),(1570,8560320698775009263749),(1571,103367843513964111937658905),(1572,2596388618048038957796489825615894),(1573,9335115478367811158180),(1574,16711868617),(1576,1116978477548609557),(1577,140204712960188),(1578,139104933036233),(1579,1098981675319574661),(1580,123157382692889),(1581,9408956492908697215096),(1582,16711950537),(1583,7748766872050519959116362566647870),(1584,102763306749625409193877524),(1585,140202632265903),(1586,7121298995897762578577),(1587,869298643609600157),(1588,76472970675217152016138400),(1589,1013430876330262687),(1590,9408708775684919787665),(1591,1013431976714756297),(1592,262468981064678267941168398340),(1593,1121517267924459668),(1594,141574247927619700844751997859378682314760),(1595,84630304899092368748363784),(1596,106115624075409),(1597,1121518367436087446),(1598,869298093048455313),(1599,140204712960220),(1600,72241914774010535626440844),(1601,8117540287063193264261),(1602,21103969179244283185913056284169977878),(1603,136905708282069),(1604,16712106215),(1605,16711999669),(1606,886400735498763035597402202185),(1607,136904298913973),(1608,2596457945713033153018368516300877),(1609,74357239914028594649227462),(1610,8523409192380991725769),(1611,9335065929974743187604),(1612,2393611563733162676467502080507924),(1613,106115020202144),(1614,102762421305909871135719444),(1615,21270102396309607776060446783033704480),(1616,314470321470415540720478142508),(1617,8301904124666082246813),(1618,8302034753247350694048),(1619,869294244757758097),(1620,8376927351593283010995480424947750),(1621,8560302678878136598664),(1622,16711999704),(1623,8265145769249046364316),(1625,12885426217),(1627,869298093048463519),(1629,8302007728900270194847),(1630,1139541011276013700),(1631,1013428677844263072),(1632,8302021240249377882269),(1633,1121524414547656776),(1634,139650057355305),(1635,9408884439714182586569),(1636,869299193432563872),(1638,316947712484877374873250537497),(1639,1031427680908943508),(1640,136904298799273),(1641,139102516584605),(1642,8458230324885248585012813404741700),(1643,75564874335441879278280861),(1644,9076811516241478590614),(1645,103366240837765),(1646,16643334168),(1648,138552693170293),(1649,139105000005820),(1650,4949482416688061493138747324440740),(1651,125733008178428534619750462),(1652,103065649051647038205034588),(1653,124807187701924),(1654,140204511650014),(1655,124806717800596),(1656,9408965512751396298927),(1657,1071982620496699568),(1659,9408911461862038323366),(1660,8302021240249378193558),(1662,62871263855894124295159943),(1663,1031423832416747653),(1666,8523409190730717003911),(1667,1866199586675050474065357273464840),(1668,9150485846462082768921),(1669,16643981353),(1670,116558702747783),(1671,8781695141208057897161),(1672,1148557009710604447),(1673,16711868629),(1674,1139516821281816738),(1677,9076870068535266418886),(1678,846786653983331405525146026057),(1679,115457138711705835902189630),(1680,12080021545),(1681,9408947485158747242658),(1682,9261364533069014925476),(1683,77078097798411661318832287),(1684,1148552610053628079),(1685,1148557009710989502),(1686,9335079442970970595496),(1687,9003038032051945513128),(1688,9261373529272213880982),(1689,9335097462316812542088),(1690,871548476862213607912533917727),(1691,1116958684258951253),(1692,76473819473163965187981432),(1693,1148555360442638431),(1694,7932901679850289528979),(1696,871548477969045275582340005917),(1697,871548477969045275582340440096),(1698,1148557007630352543),(1699,1148557008100319422),(1700,174245675710953281637096638110207630901268),(1701,77078171589914098054824056),(1702,1139544860908814523),(1703,1148557007630377119),(1704,14093889002892771991583),(1705,73752592536779443454517405),(1706,9408812373322977894601),(1707,77078356169943726322843768),(1708,9335025395928628043977),(1709,8117540287063797440645),(1710,9150589481488032718968),(1712,981897982156210240),(1713,1013428127148531847),(1714,871548477895258297638033424416),(1715,139102919237789),(1716,8117535783463566090397),(1717,108203214755541699463929863),(1718,114852675792886372512522269),(1719,9150553421901131186296),(1720,1148548761964372158),(1721,129756332163183),(1722,140202833731774),(1723,114852638899398225093468189),(1724,1139542110049312935),(1725,36573474445607390108893204),(1726,462803294968600701273900144005811613515780),(1727,886400735277397600364078424137),(1728,869298644079050780),(1729,1148545463832150192),(1730,107598678076773038438522948),(1731,9076798001594171441302),(1732,9335043399330074755220),(1733,139104933036201),(1734,8523368657784919343254),(1735,9003002018100078477460),(1736,8560194582591139094664),(1738,108312969494662),(1739,99135754568056224505602065),(1740,9335165015761937146024),(1741,76170185763930494244798588),(1742,8117535783463230546077),(1743,1135012667871666273),(1744,13134604256868827963460),(1745,115457138711701987074228283),(1746,5111771402567281864138860839272596),(1747,1148557009711014095),(1748,140204712566957),(1749,7859209291242790887558),(1750,631423777164673907812398784669),(1751,12064648055249806393410),(1752,841837009926021082789779775561),(1753,2596462899286689726949350430982182),(1754,9408947485158948569250),(1755,812120101569158100485777981445),(1756,255046176864326375480163336233),(1757,106114683756605),(1758,1117012568382709880),(1759,604183655912936430039030988932),(1760,77078356052851233844904095),(1762,7707632599821125209436764418834501),(1763,4237604393010014409053639395205983208064327762),(1764,74960817064825511073480744),(1765,9335178503470605254818),(1766,609133602681357536391301619858),(1767,74357129233564152391516306),(1768,21270224108098389977810386484313161760),(1769,17046683769),(1772,119688342092277903713206338),(1774,136905707921577),(1775,15385107033861393260612),(1776,1139540462862344349),(1778,871548477895258300936567914521),(1779,871548476862200095463847493649),(1780,106115355779234),(1781,134153036538019),(1782,9408978994413287415970),(1783,1130537659036631188),(1785,8449581680390569533588),(1786,140201625632927),(1787,9335178535360133603501),(1789,140204713124056),(1790,959366236432547868),(1792,106115489857681),(1793,968391031363379333),(1794,73752444949314404689027219),(1795,21270000932261458332952081026183856148),(1796,65289669010057028514799751),(1798,69823657410009289765077124),(1799,115457138711705835902189662),(1800,9408974512256620175567),(1801,1148555360443285679),(1802,140204712829133),(1803,8302034751047723122833),(1804,7859128224801036189853),(1805,1148554810553598168),(1806,963857187447447575),(1807,102763306749625409193877529),(1809,107599010100150317097787465),(1810,1117002665260949529),(1811,1067478469435760772),(1812,108203214755541699263078479),(1813,103366958002694580072947734),(1814,1765480330611507246),(1815,871548476862200092715202641951),(1816,1148538315999994054),(1817,59156568563266547544185103954687098884),(1818,102762421323925919113617413),(1819,123314344747336099095494722),(1820,127244165425923023360950355),(1821,1076486768202145926),(1822,140204444549301),(1823,1148554810553467081),(1824,9408839397120100843670),(1825,139101979844796),(1826,16711852233),(1827,2542568099300901199494519804879232591740412044),(1828,871548476862227118710610722833),(1830,12544222866020157857817),(1831,8302034751047723458720),(1832,105564390989864),(1833,1035950524204638342),(1834,9187451443338951557268),(1835,8458066897759923964227587458506773),(1836,139105000005852),(1837,19608344260406572436277187413438677014),(1838,9002984002601856114836),(1839,9335065929974743187652),(1840,1148544911525945506),(1841,812120101569158107083049582600),(1842,124825428261900238447108166),(1843,21270041497080665636292930020198055958),(1845,107603142224867673034735684),(1846,7121289991447286882449),(1847,139102986404013),(1848,1144000075715485717),(1849,136905574113496),(1851,1121531562515169481),(1852,1121499673456427156),(1853,4990042280206309504225034221305990),(1854,16711983320),(1855,139104932790487),(1856,4949472510447701054496573549084804),(1857,1139529467276435661),(1858,76472970796824789261975684),(1859,21270142961123072312800723517537779734),(1860,1427417853497886287820331148575534319357132822),(1861,1031432078955454612),(1862,63478263301691743875709853919997526078),(1863,103367511432038389325045791),(1864,1148557007496159389),(1865,139104933036263),(1867,9003074085041173471396),(1868,604184865318429941228973097109),(1869,115457138711705834291388478),(1870,9076770979996407218326),(1871,103366958029716727928627222),(1872,140204444647656),(1873,11274821657),(1874,8191327264457945768071),(1875,9408979023550479769762),(1876,1121518367436087431),(1877,1008892084881104917),(1878,1139547610493419735),(1879,1121530463204942039),(1880,1013430876934611104),(1881,2150158272886700134584116373004294),(1882,17114800359),(1883,127005338443912),(1884,591805464962424588981524570308),(1885,1071984268623028369),(1887,1139528917520589001),(1888,8560262141533687939208),(1889,70126220906298579530875015),(1890,1130525566757953671),(1892,1148555360644874430),(1894,66498041337256560517398676),(1895,1062977069368484009),(1896,1139516820744904864),(1897,9408852908468806017232),(1898,9003002018649833898131),(1899,8560158541147924627616),(1900,1071986467646464175),(1901,9408852908469007302810),(1902,1144031963700273247),(1903,8781695141207319584934),(1904,16711876777),(1905,9076798003793396162695),(1906,16644751479),(1907,9408911461862038323398),(1908,38388007003775639107592223),(1910,314474552895283167754157989920),(1912,1376377),(1913,1139514621720789020),(1914,119860593524760),(1915,1013429776953188487),(1916,76473782561661418252648610),(1917,140204444647593),(1918,26296571781038489540403204),(1919,871548476862227118710610714641),(1920,1139534415213011140),(1921,255046176938117856474140295190),(1922,21270183535851542438757254739848855581),(1923,140200484135007),(1924,871548477969045276132095819807),(1925,999917878961823879),(1926,881448370657337264749968695332),(1927,1148557009576632508),(1928,1098994319703179412),(1930,999917878961578119),(1931,846786653540582525608260788249),(1933,2721006734310974264164463875600960967066452053),(1935,16712015912),(1936,1031448573777617060),(1938,9298059812248247607377),(1939,628944875140655635248625090734),(1941,1071984268623061157),(1942,1148557009912447198),(1943,1139547611433017559),(1946,262470492037476332790507159556),(1947,4270766951194122470694117637802793984787652674),(1949,73751411787505796151033880),(1951,1148557006153883672),(1952,711622069653315608),(1954,1044931881915957381),(1955,1117009261793714201),(1956,71939646596761015184359593),(1957,103367511432038389324652566),(1958,4503229787095005882048728666259588),(1959,1148554806257565748),(1960,2251617368972795316747496375877660),(1961,66498890031625530464845957),(1962,103367511432038939215151123),(1963,119860593524789),(1964,89618654216292),(1966,1843368),(1967,7342691439533838475398),(1969,9335065929974877429893),(1971,140204713124072),(1972,2251609936497372893390938420232236),(1973,135802303979684),(1974,1035941177416278183),(1975,871548477895258300936702566432),(1977,174245343525695838983103707213150439489609),(1978,14647106653327127003140),(1979,871548476862200095464049188896),(1980,15089828501747421822980),(1983,115457101809208290205089886),(1984,11275280409),(1987,8523409190730717511876),(1989,9408852910117402279960),(1992,869264005636980760),(1995,9335178522162301730840),(1996,864790092622233625),(1998,9076838540037124907174),(1999,115457138711701986000478267),(2000,1139536613296603300),(2001,9408870922864898834484),(2005,1099008066954502340),(2006,574473396352883877372050555040),(2007,1035947774888738918),(2010,54710128904565217885929496),(2011,9408708777335999340706),(2012,9408708771837098868896),(2013,12885893184),(2014,16912449657),(2015,869264005637546036),(2018,1148557006153883817),(2019,77078356052853982623973535),(2020,77078356052838589461323934),(2021,138546787590209),(2022,1008905279020638229),(2023,134152566628500),(2024,107598678058758090038738980),(2026,98966516178965),(2027,1062973220607885481),(2028,1572985),(2029,77077322904560024413290653),(2030,12885893144),(2032,123153423269941),(2033,102266461036706),(2034,567521727064997912),(2035,1062963875161702575),(2036,815233455163146264),(2037,9408965512753544028359),(2038,631425893670441575936614187166),(2040,1071980419862626473),(2041,77078356066364781506085023),(2042,139646433435713),(2043,129661094606334912478486550),(2045,136905574113449),(2046,9335097462319832473769),(2047,16643981377),(2051,74960522074563912542388320),(2052,16644571256),(2053,77076142299428508119875679),(2056,136352327729177),(2058,9335151505515360886948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x401a4f2c1d319c9 0x40402e8979156e 0x2a5401d89cd0eb6 0x1d1c18b864913ca) (w 0x37424c83c5078e 0x2a8c34589ed0de2 0x17601d82d10102 0x1ab41668fc513d9)) (q (w 0x17401d8081155e 0x27947e28a988077 0x5141e38747062e 0x45c32e86570c92) (w 0x3741e2805d0076 0xeb404b403b8932 0x89444286c880bb 0x119c08240978ed6))) (q (q (w 0x41635386e681bb 0xec0408fbb1445 0x1efa040c2c70077 0x1a4c37341458ac6) (w 0x19763588b18878f 0x1a2e35482330dbd 0x2aaa356c24b0dbd 0x1b1436e46c98d4e)) (q (w 0x1ab612a86ac8de3 0x25c2429cff710a5 0x390c4e4418f831e 0x338c38b88010c32) (w 0x272633886a10e76 0x3a5a040c081003d 0x16b42f549cd8cc2 0x11642ed45ad88ca)))) (q (q (q (w 0x27963af8d1c88b3 0x2424f3c2e7064d 0x1cec787402b8056 0x27a62888c948123) (w 0x3cba51dc5b11c81 0x142c7b14a858ed2 0x1576339855c9553 0x3dfa02ec66900b9)) (q (w 0x1c9c5524aab8ea2 0x67e0cf85ec954b 0x1f922f6c7432029 0x1d2c1b147e5837a) (w 0x2ade1b08c7086c7 0x26d2574c5bb1b81 0x122478b49b589de 0x37e42b80de963f))) (q (q (w 0x10125aac75f1919 0x13bc4aa44058a1e 0x2d8e39a8db092ab 0x2c22081c48b0205) (w 0x6dc4204b0989ca 0x23666f588d89083 0xf6a3bac7310ee9 0x1d6c5d143db8e9a)) (q (w 0x2e0e3af8ca896ff 0x24f2593c4e3164d 0x1ccc45a4b939f6a 0x181e2718606916b) (w 0x55237fc7050dfd 0x1fa429641558ce2 0x2e863af8e5a8a5b 0x10524f5c7f313d5))))) (q (q (q (q (w 0xcf46d644158e6a 0x2f2639a8d7c9747 0x28fa0fdc64d03f5 0xc8c5ac4a3f8302) (w 0x39141c74bd18e8e 0x10943c086111236 0x1eec28c87130966 0x1cec643870f0ace)) (q (w 0x1f963a187e497bb 0x36e25aac64d16a9 0x6740474bed86e6 0xf9618e83e4811f) (w 0x32725f9c7671d25 0x1c440aa4c1f86e6 0x152c7cb41558fb2 0x1cd45934c218a72))) (q (q (w 0x1a0c52c812c964f 0x1e4c57a4c238c92 0xc4457ac7bf0992 0x119c36286e49857) (w 0x31c6164803a989f 0x31c449f82bf0075 0x38f4638895a990f 0x204643803b1846)) (q (w 0x32560e985ec991b 0x12644368b27129d 0x1b40398550964f 0x38f439d8b271a66) (w 0xec3f885c71846 0x32346388b9b128e 0x4b22a8c081190e 0x2fcc5014b279b42)))) (q (q (q (w 0xec32682bf1737 0x307c44388b9164e 0xec24183730e6a 0x55415f8a0098e3) (w 0x31c41e2803b0932 0x2542638c0810aa2 0x2c9c01d864d0592 0x1cd460f88871172)) (q (w 0x172401d848306e6 0xf14638822b1ff6 0x126401d80810aa2 0x7f44a645518e76) (w 0x5de0bb85508b93 0x138c27484e510dd 0x5dc7ff803a8aa3 0x24d20bbc1771a6e))) (q (q (w 0x25320ccc1950332 0x20604084e909c6 0x4c0078d2712fd 0x1b04361840b0012) (w 0x34ba4bfc765178a 0x253a593c747061e 0x309c4a341338266 0x2067ae8080984f)) (q (w 0x321a130c47b04c1 0x1f4a2a8c0810aa2 0x310429486271e6e 0x25440668ef5032a) (w 0xcb44a9886d1842 0x253c62785890fe2 0x3f8c7558e710592 0xc3c1918bcf03a6)))))) (q (q (q (q (q (w 0x1c54575824f054a 0x126462a8bf30e1e 0x31c39d8fcf0906 0xec6118e3d02ee) (w 0x33642b80810aa2 0xec06682c9128d 0x20424c84bf0d6e 0x5dc1ce886e819b)) (q (w 0x3342a88cd10b8e 0x3544ba424f8102 0x4044a9430f92a2 0x4cc326877f025a) (w 0x2e5415281bf061e 0x31c5fc870f0e2a 0x1264115803b02ee 0x15440668ffb19a2))) (q (q (w 0x4ce127873b0102 0x1cd41b98ddf1181 0x1a2454d8a9116aa 0x93c0998649025a) (w 0x334668822b1ff6 0x154439d84990076 0x2060408bb50102 0x20469b803b1ffe)) (q (w 0x24f432989508103 0x139c165803a819b 0x87404b403b8102 0x192c50140979fc6) (w 0x3024373412d9402 0x253c32589508267 0x2f3c6a6822482ef 0x192c52b421d8e8e)))) (q (q (q (w 0x1944547424f8cae 0x33da127c24f14aa 0x6e40de89d30d76 0x3adc1de8f48861f) (w 0xdaa191c2210d7e 0xe7600780130012 0xef638b87090f7d 0x139e4ea865b1401)) (q (w 0xb4c00f82dd127d 0x15462ba8de085a7 0x1b92085c10b160d 0xb425a46278d7e) (w 0x1ade1c58c450ca7 0x1d143c7892315c1 0x30ac13383568eff 0x10ec7b44357863a))) (q (q (w 0x17ec3328bb68fa7 0xd54106835a90db 0x3d1411d81de841b 0x15c447e486f8416) (w 0x93411249238abe 0x1e446ac88fc972b 0xb545114bb58e32 0x308611b82249813)) (q (w 0x164c244878b0a5d 0x1e2e20d838e8a5f 0x2d2c1618ffb1411 0x37a2611c03b05a2) (w 0xb344ea4c2b8616 0x255a611cc230586 0x308e611893f058a 0x2522620c8951de9))))) (q (q (q (q (w 0x2fcc6114c7197ba 0x18de1fc86369847 0xd92643c4f51a11 0xe24205800f0026) (w 0xb6c60443898716 0x30260d3820c8717 0x3022646c40f07a9 0x63448e4c09863a)) (q (w 0x32a62de8f2c993b 0x32c62af85711285 0x25da65ac48b1ea9 0x1efc26487930d52) (w 0x32e61c78e5e92ef 0x3452665c977132d 0x337e1ac835b04a2 0x339627684ef12ad))) (q (q (w 0xe0c3398bc31be5 0x28325e1c7450d42 0x39144a34cf58fe2 0x339627784eb19ca) (w 0x1d142af848f0965 0x33ee161895699ef 0x6744bb4d01858a 0x288a4bbc7450aea)) (q (w 0x289a681caaf0fe2 0x340e68187f90fda 0x2e0a684c1090985 0x116c61b4d1783c6) (w 0x34661688fe4986f 0xef410e870f1f39 0x347618b8b650642 0x1fe4680879d1a31)))) (q (q (q (w 0x7341504d278fda 0x203c57c871b1a67 0x34de18b827916ba 0x1f2219fc33f1be9) (w 0xc5c6ab8ce31b32 0x1e3c4e58ded1f8a 0x24bc0328a5a9a7f 0x282469f90089a9b)) (q (w 0x27b269fcd271a02 0x355e4ab89ed859a 0xc5c4918d3916c9 0x2914035809e9a73) (w 0xc841d380e501da 0x100c1fc827919a6 0x27a6accd3908da 0x11445228d5f808a))) (q (q (w 0x96412b828b03a2 0x2364151829f042e 0xd126bec40307f2 0x27c6c9c2170436) (w 0x3940768a4500d6 0xfe4201846d1afa 0x2d0c5ae81ad1a72 0x170418b8d5704f2)) (q (w 0x1d1425f8d3f1a06 0x349c5048cd30b8e 0xcfc11245c19a02 0x316c7e383411246) (w 0x28244e58e151b52 0xcfe2e08d011a4e 0xcfc6818d371aad 0x349c4e58a090b82))))))) (q (q (q (q (q (q (w 0xffa19fc7451a02 0x1c8a1a0c31b1582 0x6ec0de840b091e 0x2b042df8d2287ff) (w 0x2cd458386a90abe 0x1e3c3a283ff0682 0x24ea2e0ce150eca 0x80c5604b078586)) (q (w 0x268a101c7650682 0x17043e48203160e 0xcfc3b285c7097e 0x27dc1b488dc8b83) (w 0x16fc0098009001e 0x3fb43c7874507fe 0x38c71384ba91bb 0xba41478327000a))) (q (q (w 0x123c3bf8ae10e46 0x2b7c2fe88dd0abe 0x1e3c3a28bf318aa 0x171c25f8e150eca) (w 0xba61748722851f 0xa3c3df855f1ead 0xa3e70a878f0e8a 0x1b9433f82c11ca1)) (q (w 0xb9c126c343049a 0x3cb422187650f92 0x932193c28f0d82 0x17f4253872305de) (w 0x1d943e48bf31bf6 0xa3c3608f2d0886 0x1e3c19387bf19c6 0x9362e0833f0e8a)))) (q (q (q (w 0x934147cc2d127d 0xb0400f424d8b82 0x4240808936864f 0x129e58b87c08687) (w 0x3c112836905d1 0x17f420580130012 0x275c5238df50b6a 0xba63b28d110f1e)) (q (w 0xffc20185bd12fd 0x1dfc3df82e91df2 0x5843c7874518fe 0xba63b28d111c2a) (w 0x32a21ffc6c11e59 0x157c7ab85c18d82 0x17044a18e1505d2 0xcfc70a82e90abe))) (q (q (w 0x34844ea424d849a 0x27ca2e0c32705d3 0x1a343de48dd99ea 0x1a36437820b1e8a) (w 0x256a4bfc2c3129d 0x1a3c3044a478586 0x1ab4230869707ae 0x203c0d08d151226)) (q (w 0x218c4598109126e 0x19341cd8b831e06 0x1dc43a2803b1602 0x7846c5870f1dc2) (w 0x9e433f88c919be 0x291c2c482c30bee 0x1d14346897f0e6e 0x362c387867f04f2))))) (q (q (q (q (w 0x1f1425588008d1f 0xb0c4a844ab8d42 0x1c442558ffb0d1e 0x19fc3a28d8b1dc2) (w 0x16240808f028d1f 0x28345cd89f9127e 0x1a340f0868f1402 0x362c38787110956)) (q (w 0x19fc13c8e451dc2 0x934523468f8e8a 0x1fc461689408e6f 0x934672868f0e6e) (w 0xe2239bc33f0b82 0x1f1672c88030f22 0x1704347873711b9 0x936126833f19ca))) (q (q (w 0x3e42347c51b1641 0x157c77a47378f3a 0xa5c163893c9003 0x274239bc2910e6e) (w 0x1cdc3a28c3d0eca 0xcfc1268737187e 0x1dec30981748e6f 0x391c0d64613862e)) (q (w 0x203c6e586a90db2 0xa7c38d80290f7a 0x37a425683531cf2 0x5d45938d2d17f2) (w 0x37ac3098cd318d2 0x12aa014c745062e 0xa433887d90e22 0xa63a282970c26)))) (q (q (q (w 0xcfc2e387370fe2 0x12b473c4613849a 0x289a39bc3170c02 0x203e4ad88038592) (w 0x1cdc40787f1052d 0x3bec7708d8b0e2a 0x184c12687450cfe 0xb6c4ad424d867e)) (q (w 0xcfe38c84b2852f 0xc2c68a8de91fcd 0x203e2d18cec8c27 0x2a2246ec1e31851) (w 0x274612689e3059e 0x26e649b89b918d5 0x272c1a38b0b1995 0x27467ae89d095c3))) (q (q (w 0x196c0e183770c15 0x2bd668a8af4960f 0x2a2458bc2d11299 0xfc259ac24d164f) (w 0x15c45434c3d88ce 0x316e3e28c558abe 0x3ff47f18a290449 0x19d435087170f26)) (q (w 0x9e45148d1498d3 0x3bd416189429453 0x1b0c19d87e30b46 0x159c57a8e151f8a) (w 0x1e443644c6b8e8a 0x283418b8b650b96 0xa5e2b38c6b052e 0x374c364c33b1ae1)))))) (q (q (q (q (q (w 0x159c57a82970d8a 0xb4477a42978e8a 0x2d942e587910d4e 0x2cd42b387a1062e) (w 0x13d4278894698d7 0x3994459860898ff 0x2544394859d0bee 0xe54168894f1372)) (q (w 0x10040df820700a2 0x95c07280ed0542 0xe9c60d81130e36 0xc5c69b8b6516ba) (w 0x19243358c7f0f42 0x1b8c3728ff10d2e 0xa5c63584690d8a 0x9343a284bf15ea))) (q (q (w 0x2cd44e882790ace 0x81e4df893a8227 0x6dc0dd83170541 0x1d140898207052f) (w 0x81e67d8a088227 0x208454e8ac9188d 0x19437281230cd6 0x1b1452d8c87018e)) (q (w 0x404497817d08d2 0x2abc07e8ae1074e 0xc5c6ac8ed11a72 0x255c57a82071f8a) (w 0x1d1413c81131396 0x2cd42b389d1049a 0x1e7c16d8f9881fb 0x140728e808227)))) (q (q (q (w 0x81e2478edb027a 0x3c00982df1161 0x3fcc1038d610012 0x88466987451c2a) (w 0x81e2b38321043a 0x81c4dccff5144d 0x3fc436189b8840f 0xc8410e8263040e)) (q (w 0xb2c4d342078ace 0x81e0898207137f 0x81c3f7c7ef1f75 0x11446af83c0840f) (w 0x1f8c2f881ab04ae 0x100c1fc85ab1fe6 0xc8410e86c508d2 0x1b14372866b1372))) (q (q (w 0x11a425f821d04c6 0xf0422849b98642 0x1dac31085f102e6 0x369c36085ab0fc6) (w 0x87c11189d30f1e 0x44c66989b9001a 0x44e2348567097e 0x9ec5b683110355)) (q (w 0x11344e98ff104c6 0x26f45fe8a370b5a 0x159c3a281130a2e 0x1d144668cb88227) (w 0x1fbc08941738ace 0x274459a9009040e 0x31a43e240fd81fa 0x3f43f281139cb2))))) (q (q (q (q (w 0x3f64e88b350ace 0x1b220a3c317028d 0x122479a42078d96 0x74c38d82a08783) (w 0x142228c31716ca 0x11942f54051813a 0x16b605e80ee813b 0x278a2f8c2c91299)) (q (w 0x1cdc62c4621859a 0x19fc7708d8b0e2a 0x3f450c894d0c42 0x9342f84621849a) (w 0x102c1b4424d8c42 0x3f45ee824c8c43 0xec16789de81fb 0xb144fd424d81fa))) (q (q (w 0x285412686c99f8a 0xec3f68a6f0ff2 0xc9c4fd46cb81fa 0x277c16689488e6f) (w 0x1fbe07e803b0f8b 0x1fbc33f84bf13b1 0xec53186cb14d6 0x26e67ae86cb81fa)) (q (w 0x25224e8c2cb1429 0x3f401d8ae185a2 0xec07e8a6b166b 0x3166190821c96db) (w 0x9e46c5870f0d19 0x1802346c67f0e76 0x3b8433f8ed10bca 0xb241618a1513f6)))) (q (q (q (w 0x1b2c5b689b91292 0x2522365c03b01fa 0x5d45fc49b98586 0x9345358cc30e6e) (w 0x3f401d86cb078a 0x1e3418b873682eb 0x1b2c01d80fd1366 0x330c7b3417582ea)) (q (w 0x1fe43f88a6b14de 0xf140ba824d942a 0x3f401d8a630d96 0x1fb43648a6e82eb) (w 0x3f40ba8a6314d6 0x10ac60546c98076 0xec25f86c91292 0x9341a3817501fa))) (q (q (w 0xf1401d80fd14c6 0x334453541758d96 0x1b2c07e803b166a 0x25da07ec7ef02ea) (w 0x6444a84175863a 0x60c49a424d92ea 0x372215c5d7136a 0xdfc54340dd8cd2)) (q (w 0x9a613482248d93 0x1b2e49a81931225 0xd861af83610981 0x1efa260cef31595) (w 0x268a19fc745067e 0x32d47bc47379bd6 0x1ac4370436186c2 0x1fc656189e48fdf)))))))) (q (q (q (q (q (q (q (w 0x14e437286bf15e9 0x25de2ed85d708a6 0x1fc24dac17d06b1 0x2a6a3f8cac915ca) (w 0x38b2565c68916aa 0x2d546148819048e 0xb0c4a042479596 0x1e741628d18966b)) (q (w 0x24325b6c2cb0f8e 0x1d545bf84c51c72 0x243c74644c58212 0x13145648be711d2) (w 0x34dc5ae89370656 0xc5c49d875501fa 0x256c2c482c5127e 0x3bc427687451282))) (q (q (w 0x2132262c2d116da 0x5d436582611a2a 0x5d649d817d0d02 0x25f450680eb011d) (w 0x23e4cd89d3144e 0xfb2130c2cb0989 0x2e92262c67b0706 0x11c4400484d8d5a)) (q (w 0xe0c7678a29119e 0x5dc4a381c90d42 0x24ec32586230f3a 0x3bc413086510c92) (w 0x308c4a841c99282 0x72616582d10392 0x107e20f841b0c2d 0x32544a0831719d5)))) (q (q (q (w 0xb2c400c94f03a6 0xb44130864b1de2 0x2dfa514c1c9119f 0x25dc4508ac915ca) (w 0x34dc13c8589126e 0x254449d89411fca 0x13b43a280fd0f3a 0xa4413086491de2)) (q (w 0xb2c1688a290392 0x984162812c8393 0x25de3288946825b 0x11ec48b4a2984c2) (w 0x25040ba8ecf0aa2 0x98432488611452 0x2186778812d0d42 0x245e509855112d5))) (q (q (w 0x93650e85510499 0x3b3c2a8847b1229 0x9ec23d844a922b 0xe0c48a8985123e) (w 0x65c1268651122e 0x1a844308191030e 0x192477884bf025a 0x2542096c17d04c2)) (q (w 0x72409688cf05a2 0x5d47a08934825b 0x195c66989471282 0x9840e48c231002) (w 0xb2c168812d1de2 0x31641318626825b 0x7264bb895082eb 0x68c3c88c4f0b89))))) (q (q (q (q (w 0x9365b28b1504ce 0x9861f9804507d1 0x24da225c12d1299 0x1e7c5d38b1116fe) (w 0x1dcc4748ac915ca 0x3f401d879d18fe 0x250449d85670eaa 0x1e822e2c94f0e52)) (q (w 0x1a044de8bfd049a 0x24ec4a08af50b8a 0x3bc43a284bf02ee 0x936168844b0ace) (w 0x9322e2c2971345 0x3b4458424d8596 0x119c23880088c4f 0x200620683f68f3f))) (q (q (w 0x44a430c0611b6d 0x279a089c7e50ace 0x112a345c6c10d16 0x1f961268ef10226) (w 0x9e4767896718b5 0x4b450c86750d42 0x9343f2811305be 0x9dc61d41139de2)) (q (w 0x936168844a825b 0x3162225cc230225 0x1e23f2c2230442 0x34740d48f45008a) (w 0x17147688279132a 0xc843f288851f76 0x159c08987450cd6 0x3bc42258291049a)))) (q (q (q (w 0xa5e14b89a68b8b 0x1f96337847902e9 0x44c3a285c5052e 0x3bc4225824d0ace) (w 0x5d42348322852f 0xc84335893b18b2 0x44c25f82df0ace 0xa5c778844b049a)) (q (w 0x159c49d87e482eb 0x3bc414b817505be 0x44e12681130896 0xb1c014417592ae) (w 0x5d62e0893d02ea 0x9360ba811313d9 0x5d41268ea30051 0x251a014cf5d0b82))) (q (q (w 0x36120bac4eb09de 0x142c26a424d96ea 0x3b847ae4297891a 0x1a047ae43218a26) (w 0x112e1b98da08647 0x13522e2c6bd1a35 0xc045ea47e58e16 0x20e20b8082919f)) (q (w 0xefa0cdc19b0bb5 0x105e26c84db0b72 0x1d7419881e70069 0x1c3c38a8cd6806b) (w 0x1d742ce8e8e922b 0x24f61838de8922f 0x259e64d8cb7022a 0x4f24bbc2511991)))))) (q (q (q (q (q (w 0x5a406182eb02a6 0x239e23c88e6930b 0x29aa4cac55b161d 0x1a5c33b49bd91ce) (w 0x1cd41b9864d0bee 0xe5454a87bb153a 0x3d1c72c87050ede 0x5a452d8b9d09ae)) (q (w 0xec53d8b8b132a 0x1e444ab89bd0932 0x156c2f785eb08a6 0x1eec36c87808cef) (w 0x26f63c8855b0e76 0x19de2ad85eb0cee 0x274601d811313a1 0x8924f3c2df1295))) (q (q (w 0x3db41df825d001a 0x100c5ce84d70ede 0x279e4f38a1693db 0x265436d86d113da) (w 0x4ec0b4816d02d6 0x17bc0d1867713a2 0x1eec3df823d0bd6 0x279a09dc7910ab6)) (q (w 0x19dc4e8813b1716 0x4ee2ad85ef0346 0x14dc0b484d913cd 0x274409d87050e16) (w 0x17bc3c881a30cee 0x88c09e413b8ab6 0x135c00583be82d7 0x4f61758985027a)))) (q (q (q (w 0x28820b6c04d077d 0x4f609e87bf0e0a 0x1efc3828dcd1739 0x17bc2498b8b02a6) (w 0x156c3c881350276 0x54c01d89e682a7 0x11f409d85ef0356 0x251a33bc55b0bd6)) (q (w 0x4424c2c50109fa 0x1dbc5ce804d0186 0x4f62498b8b027a 0xec09d84031296) (w 0x19dc0d38791132a 0x4f24e8c55b0bde 0x69c09d87910806 0x27f209ec55b0bde))) (q (q (w 0x2d944e8813d05b6 0xec2ad87910cee 0x4f40d54677932a 0x156c2f585ef08fa) (w 0x29ea09ec1530276 0x156c2f5813d137a 0x17ac23c86770076 0xe9c4fd41538ab6)) (q (w 0xb7c16d80c7142a 0x1dcc47988290246 0x1d5407e89c71422 0x26ac72c80fb00ca) (w 0x25244938a61149e 0x156c3c888e71316 0x17bc0be85eb08fa 0x4f40a9813b0ab6))))) (q (q (q (q (w 0x14dc17581508357 0x156c3c8848f192e 0x17ac36c877682a3 0x2b0c26542eb8f76) (w 0x20d441b8bbb121e 0x1674084839b02ca 0x29bc53381250666 0x1d3c3b287670a6e)) (q (w 0x29ac07e82eb0e26 0x5444c58a61149e 0x4f40d58b4b0f7e 0x156c2f7817d0f22) (w 0x17ac23c81530276 0x6f4391413b8ab6 0x440b5413d8376 0x54e18d8e6e82a3))) (q (q (w 0x5ae4fd803b13f9 0x20653d80811695 0x13520d5cc7112ad 0x169404e42eb8756) (w 0x14047a38a5a813b 0x1e410744cb8932 0xdcc6c246779e8a 0x169428882ea8db3)) (q (w 0x14442d28e4e85d7 0xd945498f868eef 0x3c00980091f5e 0xec53448358a22) (w 0x1db45e2483794f2 0x110400783be91cf 0x26ae2398942932b 0x2bda4dec5a51c2d)))) (q (q (q (w 0x168409d49c78e0a 0x1f9638287e493a3 0x22c24f3c5a90221 0x279c26d49ed85a2) (w 0x27b447e876909aa 0x14444e88a930802 0xfc433983929423 0x159c510cf1507d6)) (q (w 0x3bdc007809d0b4a 0x14444e88a931422 0x13740d181109423 0x28a6006840b0eee) (w 0x3bdc00785a51441 0x2a4c508848d06d2 0x284628889d11452 0xd3c0ef82091eb9))) (q (q (w 0x390c1c0831b062e 0x11bc020804b07d6 0x28861d98511112a 0x1eea514c70f1a61) (w 0x1a9c51489c716ce 0x14442b583b31442 0x362416188d6938f 0x271c1fd88b1036e)) (q (w 0x3afc44a81a701e2 0x22562888a110ad6 0x44246bc0130012 0x284644a89c78006) (w 0x288607e87e91559 0x1ebe3d786eb0f65 0x1b1e36383b71dcd 0x34aa3d9c50715b5))))))) (q (q (q (q (q (q (w 0x2ca534c76d0b4e 0x1dcc58040b38352 0xc6c57c4a7989c2 0x89e335822695b7) (w 0x7660ec8cef1889 0xbc63a680eb05e1 0x2bde38a872109a9 0x2c3e1b3836909a9)) (q (w 0x130a588c4fd1cc5 0x2d2e56485851a76 0x2d9e0d38c6706a9 0x164e244859313c9) (w 0x3b825b6c1e11e05 0x106c7934b7f8a26 0x44c5314b8b87f2 0x19fc5be4c0b8076))) (q (q (w 0x236660688d896fb 0x27e44ea84e700d1 0x190a034c9fb1026 0x1dbc1d881b9037a) (w 0x16c44a144e7936e 0x19fc46446438b6e 0x30ee18a80f09193 0x23ba273c66909cd)) (q (w 0xe641e84c458576 0x2d3a627ce290733 0x121c24f4c598872 0x232613c88c898b7) (w 0x31a60de81b71e41 0x2912635c1931c91 0x11041df4c71858a 0xc5c3a38736992b)))) (q (q (q (w 0x6dc31d47379346 0x37f4152463b837a 0x325e0db800d0376 0x32a64d18dfd054d) (w 0x101409e84030d29 0x101624682230ed2 0xe9265ac32f1b45 0x1cdc4d343a59b5e)) (q (w 0x330e16f82db1973 0x2162664c3151cf1 0x340038011059a 0x146c4db89b311c2) (w 0x336242cc9c50a2a 0x168434a49c58b4e 0x123409e8223080a 0x68c65d413d8ed2))) (q (q (w 0xbec17f8ca88447 0x6dc00681bb05ea 0x16842ac85ee85ff 0xbc62b482f0880b) (w 0x1a562b285590815 0x32a63b4851309a9 0x32e06580d70001 0xd6a06bc50f1ca9)) (q (w 0x12ca5b8c35516e2 0x1d342594cbb8a16 0x163e282858e9997 0xd52654c5a71951) (w 0x29263f183591492 0x2e3a66bc51b0965 0x1cc47b94cdf8a32 0x33d62d2804c99cb))))) (q (q (q (q (w 0x3b9a681c5a10099 0x1c5c3ca8797012e 0x25e67686bb0cd6 0x344601d87311559) (w 0xb9c10b833b0651 0x110c2398f8a8653 0x1bdc37582f69a33 0x15540d842f78df2)) (q (w 0xec2a48ab08363 0x2b14591849a9a37 0x24ca591c735164a 0x48c5138065194e) (w 0x4044e988270592 0xdc412348278322 0x209c45d83718c16 0x10f437784891dba))) (q (q (w 0x22fc2c2883b0986 0x17dc3118a4b1592 0x29fc080839b0c9a 0x3b7419a812c904f) (w 0x7b47818c0d044a 0x9dc33f820f03c2 0x289c02980651266 0x209c41082c90246)) (q (w 0x297c2708a9913a6 0x143c53f81010a36 0x4b628c8a8d0322 0x2e8433b8ca71db9) (w 0x97c60e86b104aa 0x274c33f88d9062e 0x19342fb84e10e7e 0x143c53f839b1532)))) (q (q (q (w 0x1464546851b14be 0x39414582a31006 0x40439f812d113e 0x4b62878a7f12b6) (w 0xf3c295843f048d 0x388c305816502ce 0x231445082af0246 0x2e844148839158a)) (q (w 0x223c4498ac91e06 0x61c3e0858b112e 0x2ac439782c9011e 0x292c096897d19a6) (w 0x146454684e1141a 0x2a6432685f70c46 0x40428d8a5f0736 0x23e2878a7f12b6))) (q (q (w 0x329c3588edd1741 0x1184499867f0dca 0x29fc1cd89d308a6 0x1bbc2448370825b) (w 0x22fc41d84c31afe 0x21944318ac51592 0x97c096811f07ae 0x292c4e98a2711b2)) (q (w 0x2a342708a0d0e7e 0x19342fb86230a32 0x297c1cd875f1532 0x143c53f81010a36) (w 0x256c04782c9018e 0x1cfc7fd408f94de 0x23c5508aaf025b 0x74c0e881cd1dc2)))))) (q (q (q (q (q (w 0x2abc5068a6f037e 0xabe61f895a811f 0xcd622d854d0bb9 0x27021b8c3b70b89) (w 0x8c610b82310476 0xaba1e7c671172d 0x185425c408f811e 0x10fe0188652855f)) (q (w 0x14ae6f983831795 0x3b822e2c79f07e5 0x123406b46158a32 0x23e523808e81af) (w 0x17cc2ac85651329 0x113426b46538bde 0x9643cd46778892 0x15cc2b080089007))) (q (q (w 0x1dbc1db8c92904f 0x24ce3a68e0491b3 0x327a525c5651d61 0x12444994c3f8fe6) (w 0x23e168808e9267 0x17742eb843308c5 0x1c9c2a787fa88c7 0xae11c802a8ff7)) (q (w 0x1fea047c08f12b5 0x37a20c9c7f30326 0x16845ce42399a5e 0x324e13c820a8ff7) (w 0x12da68ec3b11f0d 0x122c1e04d218ac2 0x124407284b68783 0x1e344e4448b8e9a)))) (q (q (q (w 0x145433e8eac9393 0xb406083669a47 0x1bb635586ec8183 0x349e1fc84030af5) (w 0x34ae3f485891ba1 0x2c62697c4fb1ac9 0xeac0044d319d0e 0x96c0524a939526)) (q (w 0x34e602389fa84b7 0x1f1c3b886cf0979 0x1f2465887811886 0x2e8225eca0b0eca) (w 0x276c2fb864d0202 0x146c49f8c231406 0x1ac425e84e115fa 0x1dc44eb8c430afe))) (q (q (w 0x27f424c8a0b0eca 0x30b225eca011a26 0x1b3e4d1877f1582 0x16f42eb84a71305) (w 0x258c0c883ff0afe 0x1b3c29c85751962 0x27fc49f8c2313b6 0x3f427085190a36)) (q (w 0x12f45058d1313fa 0x1e0433f802887ff 0x344c4fe8a0b07fe 0x338a253cfa307ff) (w 0x1f2434f86710d16 0x268c25385751962 0xffc505878f0eca 0x129e12c822487ff))))) (q (q (q (q (w 0x282c14789a30405 0x1d944d183408407 0x80c4eb86430122 0x12f650583ff02d6) (w 0x17dc36c869d1e19 0x17540958b9b08aa 0x20c445c88a3029a 0x4a44458887164a)) (q (w 0xc444b18fd50a96 0x2ebc49f86490d86 0x268c4d48f6713f2 0x280439a8b4513ea) (w 0x1d9462189fb15be 0x24417a840d0afe 0x27cc0c589d70c86 0x27fc6a28983097a))) (q (q (w 0xffc0b5820314d2 0x348c0b540919416 0x62e4fc8a0b0932 0x80e4fd8e4513f1) (w 0x2db4346418b8316 0x1c4408084ab1402 0x3b846c5867f127e 0x62c2758c231406)) (q (w 0x5ac0488a0d0b12 0x282c49889f3097e 0x282c25f816b0052 0x41623b81048623) (w 0x1cd4326824d0251 0x1a5c3508af31026 0x282a126c3c51416 0x27f41ffc7691b16)))) (q (q (q (w 0x2e6c50544bd8622 0x223413e8d728b7b 0x365c22981f9123a 0x1a439a85f71e1a) (w 0x1f644f98a011026 0x22fc43488b905ba 0x1da41e28881110e 0x1264282831113fa)) (q (w 0x19540488a0d0eb2 0x1a60c584bd13aa 0x1a472681551025 0xf1450585bd049a) (w 0x258c2a584990316 0x7e600180ee80d3 0x2cb2126c5ad1b7d 0x282c03489fb0a1e))) (q (q (w 0x24fc18889fd0ed2 0x16f6282893e80d3 0x2722321cbf31415 0x282c034831d1346) (w 0x2e5c30885508d17 0x143c24685750966 0x27f45a28a0b0d16 0xb4a2a8c0690622)) (q (w 0x15462a889f3097a 0x260a2bac1a51c01 0x37a42ea8c070b22 0x1ef426487930a72) (w 0x2b1445386d90d2e 0x1184306886510d2 0x13042ba891d032e 0x28345a289a313e6))))))))) (q (q (q (q (q (q (q (q (w 0x1a42de81410122 0x27543218a030caa 0x204c49f8a0b097a 0x27ec39a818b078a) (w 0x280418889fd0a1e 0x2cb425e82d30aa2 0x282c18889fd0ed2 0x24623489aa80d3)) (q (w 0x50603481fd13fd 0x5060a083ff13a9 0x282c0a08bdd02d5 0x1dea034c06913fe) (w 0x5062d387dd0e0e 0x38ea0b5c6391ce5 0x1c2c0b587e5009a 0x1da40a085a716a2))) (q (q (w 0x334417441418a26 0x19344fc41418282 0x27ec5028cd1008e 0x5ae39e8a010e7e) (w 0xd720c5c67f1eb9 0x1e429482870066 0x11f40488bff07a6 0x14c31486b308a6)) (q (w 0x75415b87d70dca 0x25dc199859d04b2 0x260c1ac82171dae 0x258c3e681a71946) (w 0x21a44878279124a 0x224c5f38a01164a 0x11c41d864d111e 0x13cc28c89fb0906)))) (q (q (q (w 0x33444fc89db0f02 0x280c3ac8a051346 0x27f449f80690f0a 0x2467ae818b0642) (w 0x1b9c372823d094d 0xe7c1ea418b85ce 0x146469c89fc856f 0x27f2169ca050a26)) (q (w 0x280c0a08b8f02d6 0x24450641418f12 0x280a0a0c7890282 0x27f47508eb502d6) (w 0x50416986490a26 0x69c0568ca282d7 0x48c23e8c9c815b 0x20ec1ac83cd0316))) (q (q (w 0x20a456481a30176 0x167444588811306 0x258c5a688f5124a 0x1d9c3848101015a) (w 0x2834048875b1912 0x1924241827902d6 0x146416989fd13f6 0x24fc0a084e10a26)) (q (w 0x24603489a31eba 0x1f3c59786f30935 0x23ec3d6890b11fe 0xd6c1ac82f50656) (w 0x228c09940ad8f0a 0x126c6728b250d2e 0x2ee1b987e90f0a 0x24fc0d088671999))))) (q (q (q (q (w 0x1bcc58c85911306 0x1ac4056817d0176 0x28040f989fb06e6 0x1f6438487250e7e) (w 0x1fa43c287671ff6 0x19fc3c084e104f2 0x1b62099c0690a9e 0x114c45c86e70d2e)) (q (w 0x39340c8858f110e 0x27ec3268373127e 0x1c9439e873f1402 0x506034854f0cfe) (w 0x24fc4aa819117ed 0x1da44fe858913b6 0x4cc50181410ef2 0x27fc3f483c50a9e))) (q (q (w 0x138413c80690122 0x3422099c67f0f02 0x24344fe8bbb13b6 0x3fec3bc8acd0ed2) (w 0x16443c084e100d2 0x163c5fd852c82d7 0x1d64326893f030e 0x16443c084e10fd2)) (q (w 0xb4e034854906e6 0x5f405d86f30a59 0x280c0f986b1015a 0x27ec1b9854905a6) (w 0x1c9439e873f1402 0x260c2c8816b0e12 0x13840998963180e 0x268c33f82790f02)))) (q (q (q (w 0x2444ff87e9078a 0x163a056ca0900d2 0x15d40c3891d08c2 0x258c60383e51306) (w 0x19fc39789a30282 0x2444ff854904f2 0x24fc1e2881300d2 0x193477d873f13f6)) (q (w 0x1fac5008eb51406 0x1bcc50340bb8eca 0x22ec46088890c66 0x21bc36c8be303c2) (w 0x1b9437386b10d2e 0x1752099c5f70c9a 0x219445183d90242 0x4745e083d88243))) (q (q (w 0x4845928185023e 0x204c49f813308a6 0x280c4fd864d0a92 0x3bec75a84e10e7e) (w 0xf1433f82791dc2 0x2804397809113fe 0x48603487650fd6 0x34a4099c04303e9)) (q (w 0x9e477d8b7d0416 0x188c59181bf0cfe 0x1a42a48a010c9a 0x1d943f5881309ee) (w 0x6fc7864141878a 0x6144438b7d1172 0x21941ec8053023e 0x4842bf872f0282)))))) (q (q (q (q (q (w 0x152450085f70c9a 0x2444ff84f700d2 0xf143b287eb1026 0x1cfc77d411f927e) (w 0x27ec08f8f4e8283 0x173405d411f8282 0x2b45068121023e 0x246504809113fe)) (q (w 0x199c3bc870903e5 0x2442e040ad8ece 0x1cc4271816e8123 0x39144fd40bb8b12) (w 0x28240488202823f 0x47608e8e668243 0x2ee2a484830176 0x1d6c03487e90242))) (q (q (w 0x31744ff893f09de 0x486504809113f2 0x152439884831c0d 0x46c08c811f0283) (w 0x1a43f484ef0242 0x27e462e89ff127e 0x27f208cca090122 0x27e408c811b989a)) (q (w 0x46a08cca090122 0x31744ff81190b12 0x466504809113f2 0x6746f482f30b7d) (w 0x1f841aa83530d82 0xde4759411b8fbe 0x126c2ea8437012a 0x20e459288a102ce)))) (q (q (q (w 0x14a444b888f1592 0x24844a18c991e96 0x37a44c186ed0202 0xcac19b833d1582) (w 0x15d448e81970236 0x27fc4d18a0513ea 0xf9208dc9fd0906 0x23d408d8c6704ce)) (q (w 0x27f42fc875f0202 0x152439887070e1a 0x280450184e10a2a 0x2cf449f89fb0ef2) (w 0x391433e8adf1d6a 0x27fc08c8a0d0eca 0x268c04889f918ba 0x2c82048ca0900d2))) (q (q (w 0x1afc60e41198a2a 0x47e63383190237 0x67465b826718cd 0x34542a14121980e) (w 0x140c0c9416b84ce 0x65e3b783708327 0xefa0f9c6a31f55 0x96a101ce311dc6)) (q (w 0x1643ff425b889e 0x16442ec42d380c2 0x110456c8ac685d3 0x24414742f3888a) (w 0x123426a40918a46 0x3aea147c7690a1e 0x239a188c47b0d02 0x65a18cc6c10b6e))))) (q (q (q (q (w 0x3d4455541978cc2 0xb945678ae50f52 0x2c1447688eb11d2 0xd763a887850ee6) (w 0x36321b8c76d1b69 0xebc262439f8776 0x3dd443843cd80da 0x16243598ab507ff)) (q (w 0x31ec05e83668883 0x34f2147c28f1d52 0x2c0fc4137826e 0x12cc7af853683f3) (w 0x113e3838536888b 0x1eaa253c1391a79 0x1cfc66b44bd8e4e 0x3be412c8bc48983))) (q (q (w 0x31ca262c78f0fc2 0x1234287891b051e 0x148e22a8e2e851f 0x233a294c7450989) (w 0x1e142a787e90e66 0x2b145678bda8a87 0xb9c1198b948aa3 0x163e7a389488467)) (q (w 0x3c12123c623048d 0x35ac22045bd832a 0x279426183770912 0x2eec4618e230c16) (w 0x1d64485890d158a 0xe6c2fb872f0b12 0x622dfc64d0d22 0xe4244844106ee)))) (q (q (q (w 0x27945aa84c31c46 0xe6c2df864d1852 0x2eec4858ac50b12 0x17dc48688c3177e) (w 0x2af415c88768033 0x2c0201cca790906 0xe4325862b1802 0x138439787e90f0a)) (q (w 0x2eec5c0875b0b12 0x37a01cc5f7121a 0x2dc149837b0292 0x127c43b849b0f5a) (w 0x3dbc55e85490746 0x1cbc53c86350906 0x242c5678b2509c2 0x24344618bbb1702))) (q (q (w 0x2de2fb890f1152 0x2c0424185491b8d 0x1e1401c80b70c96 0x1624270872f0fd2) (w 0x242c5678b250eb6 0xe456580188073 0x230c27088570c46 0x195c3b94019921a)) (q (w 0x2de24b8baa8073 0x75a06fc4970f31 0x124c5f741498e96 0x31fc2848a5083af) (w 0x252a149cc8714f6 0x185a15cc9490076 0x29ea1d1c7490712 0x7e2220ca6b0076))))))) (q (q (q (q (q (q (w 0x123c25c84b30ac2 0x12142a08786892f 0x12e60728626890b 0x26f2182c2e50609) (w 0xc5c47245418352 0xb3c4cf45bf8346 0x1766168893a8b9b 0x1d344d145f99582)) (q (w 0x312a17dc2ff05f6 0x6f40db86a10ce6 0xbfe16f89a6837b 0x2712305c74910b5) (w 0x92470746278eda 0x159447e462b9d36 0x1cec04046338ab2 0x18d63958d108103))) (q (q (w 0x20a31cc56718a9 0x1d3464b4083845e 0x190e3a68b5a845f 0x30209dc5a30275) (w 0xa3409b40c1836e 0x192e1898d32826f 0x2cca0ecc0ed03b1 0x1cd4225468b8a2e)) (q (w 0x276288809c8897 0x3472249c4931a05 0x1d7465a468d8a22 0xbce2db82f28d3f) (w 0x114225ec7e70979 0x15bc60444518e8e 0x1bb632b8b108d9f 0x3c3236cc7350db1)))) (q (q (q (w 0x1c3c11346f38e6a 0x62e119818a844f 0x212a119c6870609 0x1acc14a43058d12) (w 0xd863b18360852b 0x2e2a386c40b1069 0x138c0a04725884a 0x1dee1b98b228283)) (q (w 0x16f2174c7e905d1 0x162c21545bd8fee 0x4f639f813c8857 0x18c207bc4e301ed) (w 0x2b9c55541818302 0x3fc434b86b1154a 0x251c2aa859d1fae 0x2e9c32b8935126e))) (q (q (w 0x45c4a786fb04f2 0x18c601d89591276 0x25443288cf3128d 0xc4c606888504aa) (w 0x194649d899d167e 0x84432880431e75 0x1d2c0e98b3f0416 0x24ec4a08631133a)) (q (w 0xb2c7ae81170c92 0x34646c1463185a2 0x7d41688097812e 0x7345cf820b0086) (w 0x3ee4560833b069a 0x18c47dd85351ba6 0x3d7408b86490596 0x1dfe8058d7a8df7))))) (q (q (q (q (w 0x333c59f86510415 0x192429a81d3133a 0x398404b46519eba 0x1dfc063865102ee) (w 0x2e4c49a81090aaa 0xa440fe85c71fca 0x192429a8fdb0df6 0x18c47dd8dd31eba)) (q (w 0x1e8416881170596 0x7ce1c081f2812f 0x300a318c795101d 0x92c31f46519732) (w 0x92e3b58717180a 0x65c4f483810e19 0x299231fc6230d1a 0x1c3653986fb8076))) (q (q (w 0x3bf23bfc45b1eed 0x2c9424d801d057e 0x3dbc7038e671146 0x152427184830fee) (w 0x285404b8a16803b 0x10d4182449b9446 0x2aac2e98ca10492 0x1872124c7f3160a)) (q (w 0x338a182c665070e 0xe1e3a186a11a4a 0x1d0e3b685a70099 0x3aba3ccc0e31da9) (w 0xb344ee47a18ce2 0x135423783be8f57 0x1c3c1fc85eb1d8a 0x1694519446f8e32)))) (q (q (q (w 0x10e421d8aaa8f93 0x10d42198aaa8873 0x10d633e8eae8867 0x10ee2418b1b1c55) (w 0x27ba0b6c16d0fc9 0x139460f47cd99a2 0x1ff44ac47eb8906 0x8ac1618a0a8ffb)) (q (w 0x29744ac864d152e 0x1f346448a9f11c2 0x27bc5538a6d12b2 0x27bc30a8a7d0ffa) (w 0x18560fe89ef16fe 0x85624785590429 0x1f3630a80971559 0x1ff64ac82d11559))) (q (q (w 0x25622e0cbf90b81 0x2892407c9ef059a 0x1bac19248138592 0x20ee16b8958906b) (w 0x212e3ca85b50fc1 0x5f40c88d8106b5 0xdb423383ec90b7 0x95425086cd0f36)) (q (w 0x56454b8c1d0e6a 0x273c0918053174a 0x360473c44a184f2 0x216c25080c701aa) (w 0x225c4478829164a 0x12fc080851f1e96 0x1d6c27184830932 0x2a2c71e8ab10b12)))))) (q (q (q (q (q (w 0x1e043b382790f9a 0x192c55380470c92 0x203c5a28ddd0e2a 0x25643fe89b100d2) (w 0x2894164895880d3 0x1c1c6f7406980d2 0x1d443f68bf48943 0xea625183a88f9b)) (q (w 0x12f23fec73f1c7d 0x2b3c562869b0452 0x23b40a1835c8453 0x2e0429e852f0bae) (w 0x162427688f11152 0x12f62c4862a86bb 0xf5a297c1a106b1 0x235440c82d3191a))) (q (q (w 0x9a2169c6b911a6 0x1cf43d0426984ea 0x5b6385816c84eb 0x1c745e58025176d) (w 0x2a9411987ac8c57 0x8ce3f387850e4e 0x1ea235cc54f1301 0x104e2a685d30826)) (q (w 0x12122a6c0fb0985 0x31145c141438286 0x8fe11f842c8ba7 0xd62216c40b1525) (w 0x8e2385c355127a 0x9e418b874702d6 0x1e865a38d2c8473 0xc4c13c8fad1839)))) (q (q (q (w 0x184e30987bc901f 0x252a0b5c16b1105 0xb6c4a5485b85a2 0x21c64d6809090cf) (w 0x56a43bcc0d0121 0xb0c4a5415b88f2 0x221618b80909107 0x366a467c1131f79)) (q (w 0x33d400748d381ca 0x19840a448d58926 0x142c20241498bf6 0x33ac74c829e880b) (w 0x12b410646618e9a 0x83618b874d0552 0xaa64b685491b01 0xaa42a7854b14d9))) (q (q (w 0x1bee08986fa8553 0xe3a176c2ed0449 0x1cfc25b84bb0a36 0x23962db8d4a91c3) (w 0x2f5a473c9450121 0x1cc41808bf10df2 0x15242ee88a3164a 0x23ee6ee87aa91eb)) (q (w 0x246e4a3851f0ed2 0x2d0c60e82591819 0x1eac13c867f0456 0x246c6478a510076) (w 0x251c3858c9b149e 0x25ac0758ecc923b 0xc9409285390a9e 0x61c3c287e912c2))))) (q (q (q (q (w 0x8345298edd14ba 0x138448e85190a1e 0x26b452f875d0656 0x1c2c57c898901f2) (w 0x1eaa106c9471936 0x83448ec7810cfe 0x203c5a1420d928e 0xb343eb89e30d62)) (q (w 0x1e1474f8be7121e 0x2a2c53181090b3a 0x203e5388a83131e 0xb3418a8b4313bd) (w 0xc942a7854912da 0x24960c387850fd2 0x24c653e806914d9 0x24345dd81011d3d))) (q (q (w 0x2ae44c6898b1326 0x3b7449887e9124a 0x8e41ad480f901e 0x33247384925862e) (w 0x162c3988c99018e 0x29bc68d899b0212 0x32244078a7f151a 0x2be419589ad0e82)) (q (w 0x1d3c38a8c9b0e16 0x1d3e492893117f2 0x252c49b87e91779 0x1d3c4ad894d1602) (w 0x19f427089251262 0x2cf428e85150a36 0x1c2c4d68af9041a 0x30ea106cc9b0ee2)))) (q (q (q (w 0x37ac7e78b3d0a36 0x8340088007135e 0x127a106c0910e82 0x944610449f8a92) (w 0x62c1f38ba516fa 0x2c841ac835b05ce 0xb9e33e82790a6a 0x83228ec5bb12bd)) (q (w 0xc9c106470b8586 0x836385894705ce 0x502173c25103e9 0x1b7a0a0c7e90b12) (w 0x1aba385c6e71456 0x11c41f386d1130e 0x1b40ef8b7c8e9f 0xf9c426480f8006))) (q (q (w 0x1c2e13c86e70e16 0xfb2426c06d03e9 0x203c729893d884a 0x2df411d8db50d5e) (w 0x21bc3728255109a 0x19f429a82790e9e 0x2b7c3b28b210232 0x212c0d6480f9d6a)) (q (w 0x77c1a9879f18ce 0xaf23cfc47b1582 0x24dc084858b10a6 0xd4c195833d0502) (w 0x2df40f0879f046e 0x1d7c1f386c3174a 0x203c4a886e70dbe 0xa443b28adf1d6a)))))))) (q (q (q (q (q (q (q (w 0x253413c867d1276 0xae44a5894919a2 0x2c84270868f0232 0x34ac6dd8324846f) (w 0x1fa42c4875b0f0a 0x1a42a4823712b6 0x252c15c84e10e72 0x4644a68b211292)) (q (w 0x5f466882790d1e 0x8341618947064e 0x31c17a8e788233 0x15240a087311a56) (w 0x256c38a8069046f 0x252415c84e11606 0x2cf471e8bf91296 0x251c33e8a411c8a))) (q (q (w 0x2be45ae43e78ee2 0xb342ce801f131e 0x307239cc9bb1932 0x9e40e987d70d62) (w 0xb345f3801f121e 0x25742ce83331e96 0x31c11887390aaa 0x1cc43c282a30542)) (q (w 0x56412a8c1c8e73 0xb34029801f174a 0x3aac4b885551872 0xd3c18a8313181a) (w 0x8dc08089bb0e72 0x5f41f384830e62 0x2cf42708e3d18ba 0x1c543a08c890ec6)))) (q (q (q (w 0x3914498867d17f2 0x1bbc7334237897e 0xbd418a82a91a56 0x162425f89310fd2) (w 0x1ce616689de8553 0x1e7e3978a6503a6 0x48c0b380a90bb5 0x243c41488391152)) (q (w 0x249c1998acd1222 0x5f40ce81a51316 0x1c2c39c40a98fd2 0x25b42a78ad50d2e) (w 0xa84063879f0152 0x1fa42c482a90546 0x1e1411b8a630202 0x38f462e817d07ce))) (q (q (w 0x32243b18b3d09c2 0x19f45fc87150e82 0x2a625f8e451262 0x1abc3a783951279) (w 0x5645cf870b098e 0x2204029801f1592 0x39c46308c39059a 0x120c4e984e112fa)) (q (w 0x40454685490e62 0x6742e882a2846f 0x15240808237062a 0x2a45378a8d0e62) (w 0x12fc0be83e71262 0x138471e8c5d1c8a 0x1d046448763167a 0x2a633e8bf90e2a))))) (q (q (q (q (w 0x162473386f90649 0x29bc531832b046f 0x3f41a985390202 0xc5c11c8b650076) (w 0x1d8c38780a90e6e 0x317471e8bf909c2 0xf9c33e8e45167a 0x1802054c17d0122)) (q (w 0x8dc29c87a10cfe 0x8e407e83530656 0x2bac47d42a9862e 0x2772263c31501d6) (w 0x2f5416682f516ba 0x399c19286ef0656 0x1fa4263896b0a9e 0x4041548a5d0f0a))) (q (q (w 0x295c3af89af02fa 0x162427087411912 0xf9a154c51914a6 0x2dda263c17d123a) (w 0x25ac61389890aaa 0x1a439881a70346 0xaa4527851f0076 0x5f41f384c709c2)) (q (w 0x3bec3d542a9897e 0xaa40be83e714be 0x2443a0820d0152 0x344c48d40a98232) (w 0x1dc45288b53191e 0x1a7c09742a98e82 0x206c0a686b11056 0x114c22f88310dca)))) (q (q (q (w 0x2f5c5728905090e 0x1ea45d985830b1a 0x1fa477682f5179a 0x3542a587850e62) (w 0x25bc498892916ba 0x67469b8ca715f2 0x29dc4db817d02c2 0x4be13c8a611462)) (q (w 0x100c0b0c2590d99 0x55c0d685790622 0x18043538b5d0546 0x3b747768931062e) (w 0x1c2c3258697025e 0x29fc38a82cd13c2 0x2fe453084e114e2 0x391459e8c5d1c7a))) (q (q (w 0x2a4154867d1482 0x2443a08c8907ce 0x2a6106817d0232 0x1e542d8813516bd) (w 0x69c2b485ee8233 0x4d62b28b40825f 0x30d20abc3af07d1 0x10a4357420d89f2)) (q (w 0x1d543a98a748553 0x26cc04b89b68623 0x25bc04b896c862f 0x1fe03f8418875f) (w 0x3d7209ac5170269 0x9f405943e792d2 0x9f66088ba88167 0x104c12481630909)))))) (q (q (q (q (q (w 0x16445828f9f0bae 0x22a44748ae50f0a 0x2b3c552822d11e2 0x1d44395877311d6) (w 0x2420b1c54909f2 0x233c498422d9b96 0x1cac106445f94fa 0x22a42098248841b)) (q (w 0x23c41ae8acf15ca 0xc0c17c88eb11d2 0x1d4427688ed0ee6 0x153c3c287270fda) (w 0x2c1413888ec8493 0x141c27c894884e3 0x1216011840086bb 0x29ca263cc0b14e1))) (q (q (w 0x37c00945798df6 0x174630a8a8a81bf 0x130a2f7c03b14e1 0x43c1cf469f97ee) (w 0x25b401d896e873f 0x24345dd84c28df7 0x1ce60e289348e17 0x29923a7c1c51281)) (q (w 0x2423cfc7310e5e 0x203e16a87ab97f2 0x24440dc7411ff5 0x138c24f482b948e) (w 0xec03487310906 0x27c46458cc49097 0x144c3c4482b9056 0x2136166895a8f13)))) (q (q (q (w 0x2a2429cddd0121 0x8f4357486f878a 0xa2c07282a6847b 0x4b60968948919f) (w 0x3ad441580b90151 0x126417e89311296 0x180c14d48fb825a 0x222c440881111be)) (q (w 0x24d43f58301116a 0x139424187311faa 0x47c1ad429b8122 0x253c140829b034e) (w 0x2fe413c87d90122 0x4b43b380a9129a 0x1d74336853505fa 0xbf4498882b0f0a))) (q (q (w 0x23ec4a5812d0932 0x2f84048411f9d6a 0x24208fc11f1916 0xd2400e429b857e) (w 0x1d8c42b85890c5a 0xa6a00ec5490e62 0x1384656429b9036 0x244c23088f48693)) (q (w 0x24dc60381a1126a 0x24ec0be852d0b22 0x1dd467346038fd2 0xd6c1ac82f50656) (w 0x1d743c287e90c06 0x253c41586b106e6 0x1f6475a8091015a 0x14544a38bf904f2))))) (q (q (q (q (w 0x25644a68349195a 0x1d9c4a082fd0f12 0xa6c08f812d0cda 0x1d9c33385c0815b) (w 0x17bc53140ad815a 0x18343bd8864823f 0xa6e6078090825b 0x164419981830649)) (q (w 0x3edc63242fd8eba 0x123c690434998da 0x17be73c80908b83 0x152466a82f50ee9) (w 0x18b602185c28c07 0x199e2aa80d51765 0x1882336c1011c39 0x10fc78846218012))) (q (q (w 0x293a21fcd5b01da 0x2423b3c4fb0a0a 0xb2450a47899916 0x28642898a169023) (w 0x188600786209037 0x71e2c0853f038d 0x175a29fc2c915fd 0xb0c3c447d58faa)) (q (w 0xa3406f40ad815a 0xa360548a1281bf 0x1c1c3f28feb02d9 0x251a3c4c5a702db) (w 0xe5e0548c5d072e 0x242010c2690041 0x111c7a94269862a 0x1da424682ea862b)))) (q (q (q (w 0x4040c88d30888f 0x242415c58909de 0x37a404248b598ae 0x15240b188ec810b) (w 0x3b7a0b1c4f90fda 0x30ac1aa48f58cd2 0xbc404848fb86b2 0x3ae075809085e3)) (q (w 0x1f7e3618ed90fbd 0x80a0f5c5bb03d5 0x242101c4030b62 0x241460a428b8516) (w 0x53a201c7311116 0x100e2aa84031062 0x2420e6c1cd0121 0xa9404842a18542))) (q (q (w 0xa8e1518090854b 0x242183c3070121 0xa9c04843138626 0xa7e14f8090854f) (w 0x242077c29101dd 0x38404840e781ce 0x396072809081c3 0x242076c0ed0121)) (q (w 0x1d1c04847418e82 0x1d363a680908e8f 0x2423a5c74b0121 0xa2404841d183a2) (w 0xc3618680908513 0x2420e9c1d30121 0xa440ed491b95e2 0x77e14881de83b7))))))) (q (q (q (q (q (w 0x24214ec29d0121 0xa44616491d96d6 0xc7e18f8090924f 0x24249ecc9b0121) (w 0x2244048493f99b6 0x250e5e780909123 0x2424a2ccff0121 0x33bc048495d99d6)) (q (w 0x4c6098809092bf 0x2424b1ccd50121 0x2ba4048496b9b52 0x25f6589809092db) (w 0x2424c0cd9d0121 0x2bbc04846458c8a 0x261e58a80909307 0x2424c4cd790121))) (q (q (w 0x3a9c048499b9c32 0x267e6538090933b 0x2424d1cd990121 0x35a404849a99bda) (w 0x26b65b280909357 0x2f2a403c8070121 0x380c04849b38522 0x27165758090937b)) (q (w 0x2421edc3db0121 0x334c04849c99ace 0x275e6d5809093ab 0x2424edce3d0121) (w 0x3cfc04849dd9e76 0x278e7b5809093bf 0x3f324f2c9eb0121 0x3f2404849e98522)))) (q (q (q (w 0x5660ac809093d7 0x2424f7c2911fa9 0x3a2c04849f19fd2 0x27d6768809093e7) (w 0x2421d3c3a70121 0x180404849f99f9e 0x1bfe37f80908c03 0x2424fdcb590121)) (q (w 0x2f44048422b8456 0xd8e1b1809093fb 0x2420a3c1470121 0xa44611445188a2) (w 0x87610e809093ff 0x242325c64b0121 0x259c04841d983b2 0x8be117809092cf))) (q (q (w 0x2422d6c2910b59 0x332c048448b8916 0x280e64780909403 0x242499c9330121) (w 0xa4412646438c86 0x16fe2df8090849b 0x24224bc291092d 0xa440fc44b98972)) (q (w 0x1286250809083f3 0x242315c2910c55 0x249404841b18362 0x19863308090924b) (w 0x242467c8cf0121 0x8e404848d391a6 0x1e863d080908473 0x242148c2910a55))))) (q (w 0xd2404841498292 0x14ae30180908693 0x24221fc43f0121 0x2b453340919aa6) (w 0x60394d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,7768700182563646550120300613918744),(14,38388006895679902000357404),(15,1376296),(16,62871005538427247334113413),(19,954875284611965065),(20,139102516478039),(21,108312969576589),(23,604184865318429938479321612437),(26,316951037953331121976131756079),(28,930969599633477189229926350921),(29,16979255381),(30,129659876868988179732037639),(35,6235476935654773530676),(38,9076798002144061571207),(40,59848285179029953738506375),(46,127007486189734),(49,109960826789897),(52,138546787311701),(56,62871559003799854209179781),(63,1062185198098547110719674097681),(64,139104664338552),(65,1207024624592855044),(66,77076142290424057174417565),(71,139649050722388),(72,73752592536779443454320692),(75,123703179010133),(76,4706083592785844875715963922743428),(77,59847953106111429574983815),(78,1013430876867518665),(79,4422080338314117699579800034803847),(84,16711688264),(86,2040039),(89,8301971688004395319432),(91,74357940935342691024519315),(92,4686035998007800537161),(93,174245675893546962458379809585646430003222),(96,896314743211597958),(101,14942245541958624911366),(102,1035920281392979992),(104,14942159953224739758086),(105,954848886466486293),(107,1121514519011033236),(110,127007486189744),(111,74357940935334443680751763),(112,86321663205428),(114,117107988783156),(115,86321663090740),(116,8449599696438547423365),(117,117108525670452),(118,117107988668468),(119,702643465285042229),(121,84630378686068663586553864),(122,1787965337627713540),(123,71282447736864191190079032852291461141),(126,16979599447),(127,871548477895258300936769216537),(129,129660504112334830194294803),(130,1139538262832316561),(133,77078356151939224357576866),(137,139102516093015),(138,8301904124665948029087),(139,66527433515093),(140,5172559208745083154613084496306308),(141,76170886965428709299183788),(142,174244179944084812892511682725462004645909),(143,1139533865390080096),(144,106113745019037),(148,102762421323924269040902169),(150,141574248110178724484604095163747841376273),(151,8302034751048126046365),(152,968361341596360756),(153,126455515504777),(154,1013427027905683604),(155,968376734893375635),(157,1148557008301678808),(158,5152356036371442906053851458633891),(160,38388006895679902000087060),(161,1032479775164267866584403681309),(162,9335178535358992711837),(163,9335165016312028405812),(164,127008962355252),(168,89620802142363),(169,139102986444973),(170,1139547610292060360),(171,70125667467950870096281735),(172,69218419633342799179481140),(173,569520428118585570021531459753),(175,102762421323925919114010644),(176,1144045712428351679),(177,314474553374930040517063884831),(181,9335083949320249548962),(182,631423778013390785985061249224),(183,2576153250166027710283027342082068),(185,626466576952128180762808254664),(186,109957673066583),(187,1035953266741813272),(192,386578382959305066761281567924922548912145),(194,102762421346446116274118676),(197,1044949475578585250),(199,8264843959344669401113),(201,309521584181288440345229762577),(203,127008962699471),(204,85768417058849),(205,871548476862227118711080755217),(207,8302003224201131188381),(213,1139534408836612120),(215,314468809833471633322033012780),(216,2596457950851595089188197442682909),(217,589329584920792349826102902918),(218,14093884498193632993367),(222,139103590490275),(224,107598382910851808959569961),(226,3557105689),(227,2596440612436493993450895095078934),(228,1035937873579024408),(229,10773132750418941878276),(230,95119098552372),(232,92919806599220),(233,125905424130100),(235,76473634987712128990503090),(236,1044961021926613044),(237,774711505958502453),(238,2596457949944125916191783693582358),(239,1026915284114505781),(245,9408947481309248503967),(249,1099005318041018569),(250,126455515504774),(252,85771907293237),(253,59489605696771159777096836939048624165),(254,1843241),(257,77078097834465200302645448),(259,1148541613930717359),(262,2596448046424069914591512599199773),(266,1031448024424554697),(270,9335043388884110295092),(273,8302007728900270465183),(274,102266259734690),(275,9335183031808640229538),(276,8458079279276121550873565743300653),(277,9187509989583680249908),(278,9335178503470135394356),(279,117108927528988),(280,1144041864137384101),(281,63140905975324750946952262498361131036),(283,21270224090761486845677428061761699862),(284,1139516820476411956),(286,1135037413527748797),(287,130302598029444),(290,108203214755541699262930991),(291,59485508650031222213458178638443257922),(292,1416267481396878667904937543216394284772524061),(293,631425288912419899384035377314),(294,40546078795684046724134849727345754165),(295,1035953272043544681),(301,131402243891334),(304,8560262142083443753095),(306,869296994543485073),(308,106115556941876),(312,32071195498580538706124423652719689816),(314,136904567431383),(318,12581251484148576985117),(321,574473699433001609407595872390),(324,12550823988),(325,12013690932),(326,136902620020800),(327,9187478468785342161058),(328,4706086069875033720002935811768373),(329,1117010368754556953),(330,314468205850267250514920595478),(331,9076811516241478590662),(333,59157542297190888481433202407789592628),(334,103914923008052),(335,103365100077108),(336,1098981675118133300),(337,1098981675118002228),(338,1098976176620339252),(339,9002857882567748780084),(340,1135037413527888044),(343,604185167070210948325499510932),(347,812120101642945076780481970183),(348,139102583947288),(361,245450249530032148855748512318098840220237321203818514),(371,126456656355462),(372,38388006895682650443612191),(373,9076811512392852299977),(374,1130507421997170850),(376,1013428127953821748),(377,1148536666665394383),(379,304565894498710824090293936201),(381,959356339216719933),(382,316951037953272568582898966557),(383,105564056002585),(386,73752998423703006441930885),(387,106115557187636),(388,74961702832839809687953528),(390,103916399468596),(391,127558852305022),(392,126458199482487),(393,106115557072948),(394,2843685336058001758363177606352028393706406021),(395,1013427578130948217),(396,140204712845519),(399,851275997957562420),(400,16711950551),(401,15638208713),(402,21270224100671354205007912149505785888),(403,1376309),(404,9408974489714014150812),(410,871548477895258297637496496160),(415,9335043411976606220476),(416,9408979023550479835298),(417,10603913239),(420,9408708761391134285876),(427,626471412470835603103376736413),(430,116556353511513),(432,123625283051928999770120196),(433,8560320698774203703348),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(440,9408839394919600980130),(442,1376281),(446,21103888044648668034536139977004335124),(451,1139536612960993444),(452,1031444175731146949),(453,136352327180313),(454,954875284611965060),(455,1026932878649892996),(456,1026937276696404100),(457,1026937276964839556),(459,16711950408),(460,812120101642945080629511397444),(462,124809201172684),(463,8523368657784919023751),(464,108505593847455487841943602),(465,71335183677961896652873934),(466,2150158273188931589491075288940550),(467,1139531664957014068),(468,2069018730951779147328130038013958),(471,8301998720048258031644),(478,139103456428220),(479,1035941177416278150),(480,262469585527588075255755751428),(481,1035945575865442438),(483,574473094970082798742380527792),(486,69218862422775455957721223),(487,136904567349461),(493,544758000333999643854560608308),(496,8412616123095850721344),(497,1112516666678870180),(498,631419546145666184945985667229),(499,1013428676904665224),(506,136904567349449),(507,15053020595190753755202),(509,923326993851793540),(511,2150158273491347520844867620093956),(512,932334193106534532),(513,2596457940876739407581917187571724),(514,1013430327111753888),(515,986377388634980484),(516,136904567431369),(517,119860593524899),(521,63145469524914422841368397206182887501),(522,7221379649562506723196548432937037),(523,4990042280206309504225031536951430),(524,129661279064764051601522700),(527,9003056068993060839629),(531,1026930679424852100),(533,871556940486676066683738316831),(534,8043748803320638677191),(536,136904566620184),(537,14093884498194371059791),(538,1121530462735098057),(540,14093884498194371043399),(541,2353014556271264705351282738774036),(543,9003002018649833775156),(544,1139547059529613432),(546,2787925302296982284059550938786404027631575174),(547,9187491976835310936265),(549,13134563722822712729673),(551,9039904516195934159002),(552,9335083946570933411892),(556,871548476862227118711013376017),(558,126035128835749417312296977),(559,138552827412601),(561,58492847021105095271810230176469745680),(565,9150598490336890331256),(567,621515421257923492424256774349),(570,21270183528423902203044975291021099040),(576,34439353320007497334100019086650666873569285840966),(578,7637681711578803675270),(581,990910679572701236),(585,9076811514592278274183),(587,73752555643291295095513141),(589,9150598488138068787264),(590,12544200349672429617172),(591,841837009926003066741801500692),(592,137999716352052),(593,15089819494548301324294),(594,21270000932260853722454807573319385108),(595,8080642276071874658451),(596,124523196739434889154707464),(597,76473745614135025456586965),(602,990910679573102740),(604,959348643239198744),(606,945824880326294207709865238575),(608,9187469457737461080260),(609,12617996333166656798742),(610,77078356160953570572337314),(611,1139533865389334624),(612,139104060407996),(613,1117002664724045849),(619,999917878962077846),(622,1013428127551529110),(627,127007083225174),(654,9408965514402341593247),(657,871548476862200092165044174879),(660,77078356160941475810156706),(661,69288605738234452908259457786001784884),(662,2576175540340953888138649257287712),(663,869299193499607185),(666,127556302217379),(671,8006751685094735937561),(672,8302007728900203356305),(673,314474552489441284032781615133),(678,103366625961301252495368217),(680,1032480683002407281767987314748),(681,9150598491985956544632),(686,125907840344228),(694,9408956494009484279928),(698,106115489833105),(699,9335047910077265846336),(700,1139536064412590180),(706,1022571721747150195846537592854),(711,1117009261793804361),(713,103367843513966311968006217),(726,702644564997996597),(734,309521886338924840862033125405),(735,9335065917326936498228),(736,9002997515050206601364),(737,1071984270166769830),(738,70125741290952663082532997),(740,6442786840),(741,1139540463198052540),(742,11275624569),(743,106115624304815),(744,138555176222816),(745,562167740255781695862299418072029023772735),(748,1335417),(758,1139536614974103716),(759,1121499673254854708),(760,15033172033),(764,1148524020670759033),(766,15436906723),(768,9335174025162362724404),(769,116556286443604),(771,255046177048825345263880806473),(773,75566940564456010818404530),(774,812120101421584147895967621137),(777,626473226745202405267799023778),(778,138555177050236),(781,1062977070777794724),(783,1121531562515169449),(784,981900731069595794),(787,1148541614467752086),(789,4706086068968265568331063597539381),(790,8781695141206178209927),(792,140203236532443),(793,9150598491986426708088),(794,136347294294101),(795,1144036915261579422),(796,1139532216055480416),(797,1099005867796832419),(799,1040457423105220809),(800,1612349146651205673),(801,117110606028852),(802,8412688192242478899252),(805,9002880400566489784372),(808,9298230997419579539653),(809,569520428339955512702639071392),(814,39713282836977275686668839430776356896),(816,70126147123832480853164084),(817,1062977070509400240),(819,2596457951153457550663585993302041),(822,117658347577367),(827,1076479072627450006),(837,9003024534998502449353),(838,1040455223410761924),(839,136903493492905),(840,314474552969101674194794111049),(841,586853704731496090487578239174),(842,1013431426489106595),(846,37480722203628425615786021),(847,2596388618048186536256527420096534),(854,129757942767783),(855,1135037413527748780),(859,70126147164368727669645445),(860,871548477895258297637697462297),(867,9408884439714182652111),(868,67707889638215354966122592),(869,702640713216827416),(870,1144045712428351662),(871,9335151503314122981533),(873,77078356160953568625934498),(875,9408947491206262562978),(876,107598382910852910686052425),(886,99136381775375726545518600),(888,1062977069368598703),(889,107598235323386772274618404),(890,14093889002891697963059),(893,1139528367697264668),(895,74659729681894429093560372),(897,129359564235807841105625138),(901,14130629347210840031254),(902,1139536064413335652),(914,76775349870719781284741294),(923,139101174259764),(924,85765464072220),(928,16712114228),(929,9408852906269715611783),(931,16980549684),(933,16443547700),(934,16443416628),(935,105557411668009),(947,954873078675611673),(954,1032480683002357733374919475260),(955,1013428127551529120),(957,1032473428561973812063675949092),(959,871548476862200095463847829536),(960,16712007896),(963,126035128804232467466305562),(964,631423778013390787634328690888),(965,1026935627428962436),(966,9335083936125573103778),(972,9003002018649833971859),(973,1144045712428294318),(975,125358553669749),(976,1139531664621633588),(981,136905708339252),(983,14020102025498287898684),(985,1117009262330716185),(992,12618009843414641926169),(994,14228455508),(996,1013430876934693071),(998,113643713061762600675221577),(1001,2251609936497299083896645445173292),(1002,2596462899286431431996622913388576),(1004,16712122597),(1007,9408965512754483560623),(1009,140203706269886),(1010,1103503968993730758),(1013,12544240881519320178708),(1015,1062977069368344687),(1016,8376952117345392167870998744997950),(1021,9076811514592278274198),(1022,1148554808674394313),(1023,1787965337157812228),(1024,15053466460350761779266),(1025,1144045712428294335),(1026,1842008532686258180),(1027,959351393092788276),(1028,1135026966690889852),(1029,15384998937023700566036),(1030,74357940935341591244529842),(1031,1121531562715258905),(1032,116561118134297),(1033,138551351017497),(1034,1148541614467653792),(1035,9924825742699498405954),(1036,14499618272979467206722),(1037,9187455935386055524416),(1038,869287647956467848),(1039,12618036865012607426579),(1043,995412629462950021),(1044,3547417),(1045,2596462901704762700082596525875225),(1046,3416349),(1047,38365811920806453636391324482660539411576364630033),(1048,3547421),(1050,21270224090767531659269966293019115552),(1051,9335034403677772824780),(1052,3547423),(1053,138546787033129),(1054,3252517),(1056,1013416030842953887),(1057,14942340130748496445506),(1058,702630267588354072),(1059,1783483730447679532),(1060,1819512527466643500),(1061,1531277205459083284),(1062,17046683689),(1064,127555160875089),(1065,136905707823156),(1066,3547447),(1067,67),(1068,9187455940338354290713),(1069,14362288214),(1070,74357461301979076927676551),(1071,3252585),(1072,812120101569158100485778120709),(1075,117655865049141),(1076,3481929),(1077,3514697),(1078,1040457422299799716),(1079,16711753921),(1080,1148524018724503604),(1081,287233222348656069942127566868),(1082,126035018231867610875183154),(1083,869298643609600052),(1084,1026900988382969956),(1085,900800198816596040),(1086,262470492148165809933201719312),(1089,14362001461),(1090,139101174472756),(1092,3514709),(1094,108203214782563847118823462),(1096,1098976177224319028),(1098,76472860093842898354847876),(1100,954843394345042004),(1101,864771401797632064),(1102,1134987379439861884),(1103,1143994578694602878),(1108,3514721),(1109,963850593599782998),(1111,1035908187637710950),(1112,80273342496792),(1114,1098981675117879348),(1115,3449189),(1116,3481957),(1119,3383655),(1121,3449191),(1122,3481959),(1124,136902151053475),(1125,1008886589873487968),(1126,9003002018649834406021),(1127,9002970478055991173172),(1128,269902968788186869195566759980),(1129,9298118361792853803060),(1130,74357239914028594649202823),(1131,626465669999504545310672756929),(1132,8523409190731657134287),(1133,954875284611965077),(1134,13208332683068834390057),(1135,124826092412252981700476978),(1136,616563056453364185377967079556),(1137,77078319204407881946759340),(1138,9408956492909435781240),(1139,9408969986661927780404),(1142,38388007003775639376035900),(1143,316949224343209240451831373846),(1146,1071983719337238694),(1147,1031448024021803144),(1149,1139516821348827296),(1150,1117012568181407864),(1155,11274723353),(1156,13208413748962578186278),(1162,9113547359708362563741),(1163,12618144951404470018079),(1164,1148541615004549255),(1165,9261238419633185267764),(1166,1139548159443443764),(1168,1148545462221480112),(1169,9335169515514951745656),(1170,1139516819469762612),(1171,12885336089),(1174,1139538264443338916),(1176,138552828133500),(1177,972894630654926900),(1180,1139547607807819828),(1182,106114483224628),(1183,103363288014900),(1185,1139514621251829812),(1186,1031422181135917108),(1194,12618144956902162350105),(1198,124807187562548),(1199,124805576818740),(1200,38388006895649661806395414),(1201,8458230301613315836432163663282228),(1203,8301904116968561303604),(1204,8302007721203017785480),(1205,140204712501300),(1206,9408979006505968984116),(1211,106114617499808),(1214,1148557007965880372),(1215,15301640245),(1216,8117535783463230349364),(1217,7969952822025367101492),(1218,109959283679317),(1219,1148557007965921332),(1220,1139542110049198132),(1226,8486484173537817460935),(1229,7859114711802325475380),(1230,9408979023550479614004),(1231,869283799195852852),(1232,15638241505),(1233,9335165015761937039412),(1234,1031442526463664276),(1236,9408978994413287260212),(1237,8117535783463565893684),(1238,1139548159443738676),(1240,16912449589),(1241,70126147096801535897665589),(1242,106115624206369),(1244,14227767349),(1246,968391031362986036),(1247,12886237305),(1248,9372008966515296960686),(1249,9335169517714511872120),(1250,135802303709236),(1251,86871553228933),(1252,139102919041076),(1254,1099008066954502308),(1256,1139534415481471191),(1258,139102516387892),(1259,7859209280796557885492),(1260,9187523506980572004552),(1261,140204444549172),(1262,73751411710929758876762136),(1263,1148557006152826904),(1265,135802303840308),(1266,309521584181274929547153317940),(1267,8302039254093836468358),(1268,1008859098793811989),(1269,77078356052838589326934068),(1270,80273342496889),(1271,85767611654165),(1272,671110015247155224),(1273,1031432078149976116),(1274,1139516819939524660),(1275,77078356160941473930887326),(1276,134151358545972),(1277,1098981673708707892),(1278,139098758209588),(1279,139103723774005),(1280,8117540287063797563444),(1281,136904298913844),(1283,102762421323925919114084425),(1287,129757943029936),(1288,626465669888761023323719262354),(1296,9150166094738910617687),(1300,1130522268155822230),(1302,9150634525732254580777),(1303,138553766912117),(1306,67405584369311056089612424),(1307,1148541614803321039),(1308,7563957791726800871560),(1309,1148538315932745878),(1310,139101979811997),(1311,389300641935232441916208542080267184160785),(1314,1116972980930379896),(1315,17046683701),(1316,77078282265862844982771872),(1317,1013428677710028960),(1318,1148524019664150688),(1346,139104932864215),(1347,1008926177124515936),(1353,8043748802220925706402),(1362,14020097521899533074524),(1364,1139534415213011077),(1369,954873080286290009),(1371,32039670540121858879045636),(1372,115457138711705835902058558),(1373,14093889002893778599967),(1375,126035239624313445773123661),(1376,1148524020670759074),(1377,14093889002891698135102),(1378,3416421),(1380,3383639),(1382,1720444885033295903),(1383,3416445),(1384,21270183520993844115684454984462073888),(1385,106692426510490925729153116),(1386,21270183535851542844599138460688384032),(1387,2596457951153199336783898911285280),(1389,9334921801041160978591),(1390,172880557991349938983517529779463591723016),(1391,17114800357),(1392,14228070484),(1393,126035018231857714398117941),(1394,3383679),(1395,3137917),(1398,73752444949314405024301189),(1402,9335151500565344010402),(1403,999917878962077875),(1404,869299742987010207),(1405,108203214782563847118823494),(1408,977347095474798616),(1410,38388007003775639510253630),(1411,107598678045244540498288645),(1412,31133566511758590756855830),(1413,9150310206077084893214),(1414,274854729019115366590001463342),(1415,609133602681357510002217107588),(1419,15033376864),(1420,21270224100671354684636769964616515616),(1422,64987179143083960426365063),(1423,103367511418528140332621849),(1426,3416405),(1427,16644833376),(1428,73753182891143743537709225),(1429,21270041497080665636292930020198367264),(1431,3449173),(1432,129359785628265222754762812),(1434,12885426229),(1435,1148557009576886460),(1436,8191327264457543114887),(1437,1720444885033271361),(1438,16711876809),(1439,869296994543542434),(1443,139103590645948),(1444,139104060145843),(1445,68626567915889585532600269657413828630),(1447,262470492037476332793191841836),(1448,136905574064343),(1449,9002983995448989761608),(1450,13208364209366677250121),(1451,21269757543345609902387198359876403208),(1454,106115624304809),(1455,7933005284632488460420),(1456,9076843046387410395302),(1457,102763306808175503287689289),(1459,8301904132362663641245),(1460,4990042282019735149658621567631494),(1463,8560262140434176327816),(1464,869298094659117216),(1465,139101979771037),(1466,2924885),(1468,1134960438653132824),(1469,7969952819276588228755),(1472,3449209),(1473,1022569908321500267456127115302),(1474,2941285),(1475,115457138711701986202050622),(1476,1139541563179573456),(1478,9335065933273479381197),(1479,140204444647640),(1480,1148557008301629628),(1483,136904768676053),(1486,9076798003793396162710),(1488,2231322579063310946033274303594518),(1489,77078097798422106008182941),(1490,905329639316308104),(1494,7969952819276588228756),(1496,954873078675611672),(1498,626473529124141192270933729400),(1499,8560320698775009566884),(1500,1121531562716471497),(1502,38690312263661193588809759),(1503,3449161),(1505,9335083944373252595860),(1507,86867257262103),(1508,56494340006368608151984496294695583748),(1513,314474553264218049226603929629),(1514,21270183535851542438757256940415844384),(1515,21270183535851542438748247541600976928),(1516,130857454665901),(1518,139104932864213),(1519,103064763441275221303656456),(1520,12885336088),(1521,1032474637598514425730978979908),(1522,38388006895682650980876319),(1523,3514711),(1524,217903744076384860717294338070),(1525,9150337241971252297848),(1526,31133566511758590756855849),(1533,127555160891473),(1534,1013431976714739913),(1539,869291495978688669),(1541,1139533859148005463),(1545,2721006734310974264158116904353992429816946708),(1547,130857454641328),(1548,114852675792886372512718908),(1549,106115489980583),(1550,9298230997419579277484),(1551,102762421305909871135760404),(1554,2924873),(1556,13208332683068834390054),(1559,864776896871931929),(1560,1121515609998917656),(1561,125907236135081),(1563,812120101569198641129231818822),(1564,19275672138467955724088101795205906440),(1566,8560262141533687955592),(1567,20771641897890264323721519135428575264),(1568,626465669999509048910098464792),(1571,103367843513964111937658905),(1572,2596388618048038957796489825615894),(1575,59489605733910268203474826212166672452),(1576,1116978477548609557),(1577,140204712960188),(1580,2150170653798176453410861072367660),(1581,102762974726248130400124947),(1582,16711950537),(1583,7748766872050519959116362566647870),(1585,140202632265903),(1587,869298643609600157),(1588,125908377215139),(1589,871548476862227118710610698257),(1591,1013431976714756297),(1592,1116972980930379829),(1593,1121517267924459668),(1594,141574247927619700844751997859378682314760),(1595,84630304899092368748363784),(1596,106115624075409),(1598,869298093048455313),(1599,109959283679319),(1600,72241914774010535626440844),(1601,8117540287063193264261),(1602,21103969179244283185913056284169977878),(1603,1117002664724062233),(1608,2596457945713033153018368516300877),(1609,1044941227764793508),(1610,1035942826683719814),(1612,2393611563733162676467502080507924),(1615,21270102396309607776060446783033704480),(1616,314470321470415540720478142508),(1617,8301904124666082246813),(1618,8302034753247350694048),(1620,9408960997608574828742),(1621,8560302678878136598664),(1623,8265145769249046364316),(1625,12885426217),(1627,869298093048463519),(1628,139099160182836),(1629,73752777022235678772707524),(1630,1139541011276013700),(1631,1013428677844263072),(1632,8302021240249377882269),(1633,139099160649753),(1635,9408884439714182586569),(1638,316947712484877374873250537497),(1644,9076811516241478590614),(1646,16643334168),(1647,1148554810553540821),(1648,138552693170293),(1649,139105000005820),(1652,103065649051647038205034588),(1654,140204511650014),(1656,9408965512751396298927),(1657,1071982620496699568),(1659,1139531116745236676),(1660,8302021240249378193558),(1661,16643981365),(1662,62871263855894124295159943),(1664,2031669),(1666,8523409190730717003911),(1667,1866199586675050474065357273464840),(1669,16643981353),(1670,116558702747783),(1671,8781695141208057897161),(1673,16711868629),(1674,1139516821281816738),(1675,1022569908321500267456127115305),(1679,115457138711705835902189630),(1681,139104932782281),(1683,1135030266232430748),(1685,2576175539736011340464121482543136),(1687,871548477895258295988430045209),(1690,871548476862213607912533917727),(1696,871548477969045275582340005917),(1697,871548477969045275582340440096),(1699,1148557008100319422),(1700,174245675710953281637096638110207630901268),(1702,9150485859658302169097),(1703,1148557007630377119),(1704,14093889002892771991583),(1706,9408812373322977894601),(1707,16644374648),(1710,9150589481488032718968),(1712,981897982156210240),(1713,1013428127148531847),(1718,114852675792886372512522269),(1719,9150553421901131186296),(1722,140202833731774),(1723,114852638899398225093468189),(1729,1148545463832150192),(1730,107598678076773038438522948),(1731,9076798001594171441302),(1733,139104933036201),(1735,9003002018100078477460),(1736,8560194582591139094664),(1737,139650795937950),(1738,108312969494662),(1739,99135754568056224505602065),(1743,1135012667871666273),(1746,5111771402567281864138860839272596),(1753,2596462899286689726949350430982182),(1754,9408947485158948569250),(1758,1117012568382709880),(1759,604183655912936430039030988932),(1762,7707632599821125209436764418834501),(1764,74960817064825511073480744),(1767,74357129233564152391516306),(1769,17046683769),(1772,119688342092277903713206338),(1776,1139540462862344349),(1778,871548477895258300936567914521),(1779,871548476862200095463847493649),(1785,8449581680390569533588),(1787,9335178535360133603501),(1795,21270000932261458332952081026183856148),(1796,65289669010057028514799751),(1798,69823657410009289765077124),(1799,115457138711705835902189662),(1800,9408974512256620175567),(1801,1148555360443285679),(1802,140204712829133),(1805,1148554810553598168),(1807,102763306749625409193877529),(1809,107599010100150317097787465),(1810,1117002665260949529),(1811,1067478469435760772),(1812,108203214755541699263078479),(1813,103366958002694580072947734),(1816,1148538315999994054),(1817,59156568563266547544185103954687098884),(1818,102762421323925919113617413),(1819,123314344747336099095494722),(1823,1148554810553467081),(1825,139101979844796),(1826,16711852233),(1830,12544222866020157857817),(1833,1035950524204638342),(1835,8458066897759923964227587458506773),(1836,139105000005852),(1838,9002984002601856114836),(1842,124825428261900238447108166),(1843,21270041497080665636292930020198055958),(1845,107603142224867673034735684),(1846,7121289991447286882449),(1851,1121531562515169481),(1853,4990042280206309504225034221305990),(1854,16711983320),(1855,139104932790487),(1857,1139529467276435661),(1858,76472970796824789261975684),(1860,1427417853497886287820331148575534319357132822),(1864,1148557007496159389),(1869,115457138711705834291388478),(1870,9076770979996407218326),(1872,140204444647656),(1874,8191327264457945768071),(1879,1121530463204942039),(1884,591805464962424588981524570308),(1887,1139528917520589001),(1888,8560262141533687939208),(1889,70126220906298579530875015),(1892,1148555360644874430),(1897,9408852908468806017232),(1904,16711876777),(1906,16644751479),(1908,38388007003775639107592223),(1910,314474552895283167754157989920),(1912,1376377),(1914,119860593524760),(1917,140204444647593),(1918,26296571781038489540403204),(1919,871548476862227118710610714641),(1920,1139534415213011140),(1921,255046176938117856474140295190),(1923,140200484135007),(1924,871548477969045276132095819807),(1925,999917878961823879),(1927,1148557009576632508),(1930,999917878961578119),(1933,2721006734310974264164463875600960967066452053),(1935,16712015912),(1938,9298059812248247607377),(1941,1071984268623061157),(1946,262470492037476332790507159556),(1955,1117009261793714201),(1957,103367511432038389324652566),(1958,4503229787095005882048728666259588),(1964,89618654216292),(1966,1843368),(1974,1035941177416278183),(1984,11275280409),(1992,869264005636980760),(2000,1139536613296603300),(2007,1035947774888738918),(2013,12885893184),(2014,16912449657),(2015,869264005637546036),(2021,138546787590209),(2024,107598678058758090038738980),(2027,1062973220607885481),(2028,1572985),(2030,12885893144),(2032,123153423269941),(2034,567521727064997912),(2040,1071980419862626473),(2052,16644571256),(2056,136352327729177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28167ae82c513e9 0x186a182c5fb0609 0x282635186e70836 0x14e436c8b750251) (w 0x282e3de87bf0d2e 0x28364c5803b1319 0x1c8e3cb82890e45 0x28ae27484831c3d)) (q (w 0x154c66083090be9 0x361a184c7770a22 0x169431945538eda 0x12342868d549467) (w 0x1bbc37c85bc9483 0x10d639f84348b7b 0x14441bf82c51401 0x382474e46ef891a))) (q (q (w 0x13043778cfa8df3 0x14441bf848d1402 0x233422780088983 0xbac66c85ad02d2) (w 0x5a6260848d0a22 0x135c00884450025 0x23342d680ef09ba 0x123428887050e1e)) (q (w 0x5a465244458982 0x113e1688a4482d3 0x136a377c4b9086a 0x235408887fb085a) (w 0x14da216c51105d6 0x13740a8840b0b42 0x10b4387811106ca 0x137467c800e82a3)))) (q (q (q (w 0x2ff226dc3b30a22 0x544269c4db09a6 0x10b438288cd0966 0x546260848d0a22) (w 0x4c2d084451739 0x2c24580bd09ba 0x12e226dc4c10a22 0x11144668a4505a2)) (q (w 0x123428887050ed2 0x136c0a885a91ac6 0x358c4de86ee888b 0x5442d4844502d2) (w 0x134a0a8c51109b6 0xb0c45841698982 0x14446418169088b 0x5a60a880e305e2))) (q (q (w 0x5a42168479033d 0x1304246815101c6 0xe146398c7082a3 0x1c1446a874d096a) (w 0x13042468151096e 0x30c29b41698a22 0x5a400985a1173a 0x12dc382870705d6)) (q (w 0x123428884c102a2 0x8f41028fd68187 0x3d7432182a512d2 0x26943f28d0115ee) (w 0x111c2d284dd017a 0x15942ac8a930026 0x144406185670022 0x5a613c8fd682a3))))) (q (q (q (q (w 0x12c41f58f150909 0x44402083e6833f 0x14441d584dd02a2 0x67c5768400847b) (w 0x67e1d587e5091a 0x169411e8d630bb2 0x1444061815108f2 0x8f46b1819f1396)) (q (w 0x11e40a880c30a22 0xfa20cfc5a5086a 0x241b383650646 0x11e40cf800f0d2a) (w 0x30c2ac856502a2 0x11e411140c38a22 0x125450841518a22 0x67e28888d909ba))) (q (q (w 0x1f7201cc7290071 0x8f63b687950b62 0x214c25f82c31861 0x162c78142f19dc2) (w 0x1da417841098212 0x236c15342f18f8a 0x1e341c384230e36 0x1d2c4428b4719c6)) (q (w 0x2aa465e8f008647 0x1a21c3c0c30b96 0xb4451140698076 0x1c1438a82a487cf) (w 0xebe1d78978885b 0x10d645d88890939 0xe0435186730c2d 0x19ec0e9861a8703)))) (q (q (q (w 0xba60c182e8888f 0x32da242c6730b89 0xe4a260c8fb15b6 0x22e47e844d38e4a) (w 0x14de2fc87e289b7 0x1d944a582c310a5 0x171616689e08b53 0x252c42d8a7b0b52)) (q (w 0x17660d189668b53 0x3b0a34ac41d0af5 0x1a841d146658cca 0x2b421cec57b073a) (w 0x1cb416d83010d96 0x1bbe16d89348747 0x1bbc1d182db12b1 0x367c29b808e8747))) (q (q (w 0x219c27683a30fda 0x1b443478cfb1fc2 0x12645948bb70d2e 0x11e422986730e92) (w 0xe8e1c18c3308f6 0x249a29bce7719f5 0xb1429b468f8152 0x16b426b83a30e22)) (q (w 0x157c6f9802300ee 0x119c1ce848f0a62 0xfa420e847908f6 0x14e4339838307de) (w 0x37cc01180768747 0x56c2f9862b0352 0x11e433983831ca6 0x18ac6f9415b91ee)))))) (q (q (q (q (q (w 0x14de1c180730046 0x33ea102c20503b5 0x16b61628673172e 0x17ce1fc81f30785) (w 0xf0c693815b0715 0x255c2d683a302b7 0x1dac305438b858a 0x37cc69580c1011e)) (q (w 0x123c29984ef0322 0xeb4319839d1512 0x2ab439983010716 0x17cc29c86730932) (w 0x25e44ab87490746 0x3062d682c514f6 0xa0c79582050dc1 0x27fc6de802d0892))) (q (q (w 0x33dc5e186a11246 0xe8c33983830182 0xb62d682c514f6 0xb44368fa102b5) (w 0xb141d1838312ae 0x2e24693402d8b5a 0xf0c1ef844918ba 0x16b401680ad0506)) (q (w 0xb633983830746 0x1b41c088f70af5 0x37cc5e182910e3a 0xb400181f9092e) (w 0xb633983830e92 0x1c7424886b701dd 0x1d2401684b3096a 0x3a016c6730706)))) (q (q (q (w 0xda41c0806d1d82 0x1e6438e848f1366 0x1d2463484b301d2 0x30601686730706) (w 0x26cc1b484670799 0xe0c63484910c42 0x119c0ab40e98ce6 0xb6c5224157801e)) (q (w 0x38c4588e4502b7 0x15840ab80e91be6 0x19cc01680c10ae6 0x14dc24240e38706) (w 0xb4060856101c6 0x1002016c6730706 0x1c74310815706c6 0x3ac5d68df30b82))) (q (q (w 0x24cc339874918d2 0xe72060c383005a 0xda41f48a0108f2 0x31a41b383fb0802) (w 0xe0c01689330ce6 0x11c413040e38182 0x1c744c140e982ae 0x3a4071415786c6)) (q (w 0x19cc01681570706 0x3a67788d5681c7 0x1b2c2768727187d 0x252c4a68959019a) (w 0x8167c080cd8622 0x3a422386db041d 0x1c443be8045009e 0x31a40ab840704c2))))) (q (q (q (q (w 0x19cc01680e31266 0x332074c7490706 0x1b400f8d0b05c2 0x1343be80e907de) (w 0x3043a487110bf6 0x14c429c8cf7042a 0x11ec229848f1402 0x55c071840704c2)) (q (w 0x19cc016893318d2 0x3c541f740cd8706 0x18b433240e98766 0xd6c6174283876a) (w 0xa0c102429182fa 0x1b4472280e91aae 0x3345db861703a6 0x14c4130845308f6))) (q (q (w 0x33dc2038a010a72 0x55c0718215091e 0x31a401689330182 0xb633983830e92) (w 0x27cc0ac806d0971 0x31a416282d11fb2 0x2f1a060cef10706 0x37240ac40cd8cda)) (q (w 0x2c046348d0b06ea 0xb428d8499078a 0x14fc001800b0182 0x30424c83c51602) (w 0x39415240e3805a 0x29120abc71f01d3 0x1d24071815703b2 0x2edc016851b0182)))) (q (q (q (w 0x8fc05740e38ce6 0x38c0e98d5682af 0x38e016851b0182 0x1b820acc6f11285) (w 0xb0c58042058d8a 0xb40608499078a 0x1624124402d81c6 0xde01b88048183)) (q (w 0x3c22071c4610335 0x116c1e8419b8306 0x11bc4ca421586de 0x92638c84d50bd6) (w 0xa0e2cb859f07ed 0xa9a00ec01d00d1 0x39ac3e14301818e 0x2aba188c7830dee))) (q (q (w 0x2c3a1b1cd2305a2 0x4c205800f0012 0x1db42d38319171a 0x14444e8847906c6) (w 0x44c1cb8aae86c7 0xf1453f803b14de 0xc541b4436f86c6 0x1a2c0fc87130922)) (q (w 0x81c47e8e83026a 0x261c0858d150276 0x159c5c885171d22 0x2043c784411396) (w 0xec42d408190de 0xdbc16880808217 0x44c4a5408186c6 0x3bd209ac10b1292))))))) (q (q (q (q (q (q (w 0x274423c8319171a 0x255a09dc5110b4e 0x256c09d813518ba 0x2a44ab40818102) (w 0xf144a582b90226 0x27443bb8c40826b 0x230c57d413b8a22 0x3fc4401869283f3)) (q (w 0x22145ae868102d2 0x11e41628ef10472 0x177c26a416b82d6 0x1ef4264870f0e32) (w 0x348c0b58956862b 0x30c49d87c70c46 0x20604081350a22 0x1a9c331834f1c85))) (q (q (w 0x67c77a86690d1a 0x4ec0d1808112a2 0x20609a851113a2 0x4d628889d111ad) (w 0x2c1f5868100ed 0x1a4c2a088950726 0x144409a84650756 0x144e3413b8186)) (q (w 0x51e1618146800b 0x1dc1f5861107e1 0x2c24a82eb028e 0x88c00288950276) (w 0xeac23284dd0a82 0x144404086a7026a 0x1ed400886128017 0x1f940028315112a)))) (q (q (q (w 0x16943bb809d0446 0x14441d5846509ba 0xb0c44240778016 0x4d42b584c9013b) (w 0x2e040800b00ee 0x110203bc2d10101 0xf1400580770152 0x3fc4226800e8017)) (q (w 0x32e413c836517fa 0x1e4448d837f1eba 0x221424589ad067e 0x2c28b8567068e) (w 0x2c16180808017 0x1de5428a948017 0x20647e80ad1f5d 0x6aa09ac5c51295))) (q (q (w 0x4ee441803b0586 0x33ea0a3c5a111f9 0x163a09dc13b150a 0x293a0b5c77109fa) (w 0x25220b5c16b130a 0x2a42069c0d313de 0x4ea0cfca590896 0x1794300413b858a)) (q (w 0xb442208ee10cfe 0x4ec166801f13ea 0x2b8453541ab9292 0x6ae09d81ab1406) (w 0x22140d189f50f41 0x4d2111c5670276 0x216c53d42eb8052 0x353456e8a9c862b))))) (q (q (q (q (w 0x3344ab899714b6 0x31c04783150226 0x5f40d483a70542 0xbac65c89f5044e) (w 0x2d1c0b984e10a32 0xd1c1c381530d4e 0x2e442e587470016 0x26b438d8719110a)) (q (w 0x6ac111813b0ace 0x169446c8248819b 0x255a0b9c7190e1e 0x28a20d5c9850996) (w 0x102c1b38b0f13ce 0x1a9c46a80090026 0x1324387871902e6 0x4ec442800b135a))) (q (q (w 0x28144e1417393a2 0x4ec50185a50bbe 0x4447a6422382e6 0x3c00480130816) (w 0x6ec0db82a68223 0xa8a0dbc40101e2 0xa2c113c747110a 0x1c3c67189a28493)) (q (w 0x3612153c88509b2 0x253c4a88373086a 0xbae39582d1128e 0x25e452d8a0b1539) (w 0x19241758a9512ae 0x1a5c15382790dca 0x19dc3878ce30f7a 0x92406380bd09b2)))) (q (q (q (w 0x1d1c442849511b2 0x33409d8a030356 0x444234856f0a72 0x27440b9856b0446) (w 0x2bdc15142498016 0x92407881b70772 0x126409d8747110a 0x88c088856f019a)) (q (w 0x2c4e881730ad6 0x24fc173881c836f 0x1a843428b5d03a2 0xedc11c86e50dc6) (w 0xc00284d70cee 0x44423481b7000e 0x280c442800b0446 0x5cc2b589d10276))) (q (q (w 0x68c4fa8f5c8223 0x2ada088c13b0222 0x15c02f841108ae 0x1bb41e8849d183e) (w 0x183c45d886b1112 0x254c489894f06e6 0x15e168872b128e 0x2a5407c837318e9)) (q (w 0x25e44cb8a5b1a9a 0x19241ca805712ae 0x306c05e820f09be 0x87403c80f1037e) (w 0x192c45a82a1167e 0x1c6438d87930d2e 0x11440638d0d0e1e 0x17841d389ad0992)))))) (q (q (q (q (q (w 0x69c0d481a30bca 0x22141a38cb913ea 0x280c0d584990e8e 0x44400580cd0276) (w 0x8ac7ae40579eba 0x4ec08584410016 0x44602b80cd0932 0x6fc494806518e9)) (q (w 0x1c6c4fa82a10352 0xdcc3268a0b003e 0x1bec088870d059a 0x16fc3678a0d0cda) (w 0x110427f80ad14ea 0xae40858a51136e 0x33424c803b00ae 0x2c09d88850e8e))) (q (q (w 0x255a02bcfd90017 0x15c16482b917ba 0x28545ee8a22819b 0x2c01d8057019a) (w 0x42e164894a819b 0x2c0668111942e 0x193426d8886819b 0x4ee39a818506e6)) (q (w 0x291205cc0b900d1 0x5ce00f806f00d6 0x6de4a78657128d 0xda111c64d0db1) (w 0x5e1ec83d1002e 0x252c00582c9142d 0x271425687be806f 0x1712115c70f0e76)))) (q (q (q (w 0x252c3df870f1b16 0x42c50b809d0e76 0x22142f7409d9296 0x1c5428f84ad0586) (w 0x252c01b8d8b1dc2 0x42c50b80a9078a 0x14ba01bc135013a 0x16a453f409d84ca)) (q (w 0x846108801e826b 0x2cda124c269053d 0x1d1c44289870852 0xa9e5ae801e84cb) (w 0xae6384871f0545 0x7a175c279003d 0x99c1ad41d383a6 0xd8e14582a4869f))) (q (q (w 0x221c0df88b90de5 0xdd639b892486df 0x12921c0c90b1599 0x1cd427b837308c2) (w 0x13dc1b9812c870f 0x22dc14d412d8cb6 0x1624582438b965e 0x1c6c151439d89da)) (q (w 0x33c41a943a38e0e 0x7a1d3cac1044a 0x153c17e43ab8c3e 0x1fa43c2899712f2) (w 0x1e143f48324875b 0x16642198480864b 0xede4748ae509e2 0x3b221e6c741171d))))) (q (q (q (q (w 0x189462f43d19492 0x2b8c462890f0c5e 0xf7e447889317ce 0x1b8a193cee1064d) (w 0x157c00744118d4a 0x2e9400f44338ae2 0x1b1c38b8cec886b 0x2b459344478b6e)) (q (w 0x1146166894c8897 0x902232c6bf11e9 0x2ed43df446f84e6 0x1aa46fb44819246) (w 0x1b9c13186cc890b 0x6445eb448f8dba 0x2b453a44918a9e 0x12963a68cde892f))) (q (q (w 0x63e0cc818f1299 0x12341fc83bf1951 0x9d41c8838f027a 0x5a417f413d815a) (w 0x24ec0618393084a 0x1b320cccf5d06ca 0x19f432885eb0b4e 0x108c0cc89cb1a46)) (q (w 0x139c10f839307f2 0x14440618365097e 0x14d444d419988f2 0xefe7c082df05ff) (w 0x66413a8673148a 0xd920ccc3651276 0x24ec13a8a45077e 0x2912211c9a106ca)))) (q (q (q (w 0xd943ce813d13da 0x39fc227413d8332 0x142c09e89cf1276 0xd940cc84230722) (w 0x66616f8a44827b 0x24ec16fc2c9134d 0x113a265c3650847 0x3d7413c86e70cfe)) (q (w 0x106c21284cb1162 0xe3c33a853484f3 0xd947ae8279078a 0xb435781688837) (w 0x8647ae841b135e 0x5a6005827906ca 0xf1449d83970331 0xd940b489a7071e))) (q (q (w 0xd920ccce7d04f2 0x14640cc4279937e 0xd940b482791396 0x18ec62e838c82d3) (w 0x25c4e586710e7a 0x4f445581691132 0x31741c8419986ca 0x226404b89cb0332)) (q (w 0xd9409e88ab02d2 0x1b343b2880e827b 0x24ec33e821f0dba 0xf1405489a7015a) (w 0xfe41c8847106ca 0xefa0b4c393084a 0x24ec170801f0d02 0x5a4522839106ca)))))))) (q (q (q (q (q (q (q (w 0x6661df893a82d3 0xb3410fc93b06c9 0xe46168821e84f3 0x1e2c71383f9091d) (w 0x9e400f867f071e 0xd941c889cb015a 0x2a416f438f8f8e 0x272c10f838f078a)) (q (w 0x274a10fc3650722 0x272c39f821f1df6 0xd9413c801f0722 0x6641b2416982d2) (w 0x14d416f421f8c92 0x24ec4578655003e 0x21ec10f89cb015a 0x5a4324836518d2))) (q (q (w 0x31c06c82a484f3 0x1cf449d84fb1826 0x1e143f483650376 0x4f446588990a92) (w 0x36540b4892d113a 0x66452242df86d6 0x19241b2827905be 0x87c56f89ca8333)) (q (w 0x5a41b2819913a6 0x241c16a82fe8333 0xd9449d81690ce2 0x27e42578780843f) (w 0x5a41b286710e7a 0x216471f421f843e 0x87c16f838d13a6 0x19c439e893b0c76)))) (q (q (q (w 0x87e0cc816906ca 0x1dd424e82f50601 0x3d6213cc549164a 0x24ea16ac7510ea6) (w 0x9e416fc49d01b2 0x15243b988eb164a 0x17fc16a81bb0fe6 0x17320ddc72b09f2)) (q (w 0xdac13cc9cf0bda 0x29141b281691b2a 0x2c9416f42ff843e 0x6ec3b9874b11d6) (w 0x1cac17f87f30a92 0x36541b6889909f2 0xb540cc813d1196 0x5a42ff821f148a))) (q (q (w 0x87c0ad41bb86ca 0x8be2a7822e82b7 0x269c34b82fb0f5d 0x6e433a8c930c32) (w 0x56c1178f810e92 0xd940dd8d9506d6 0x4f446587f302d2 0x24ec567821f148a)) (q (w 0x6643f9877311d6 0x21ec28185ff05aa 0x5a41b281bb18d2 0x87c522813d1196) (w 0xd946ca836b04f2 0x4f610f8a4502d2 0x291409e872704f1 0x36541b28169043e))))) (q (q (q (q (w 0x330c522413d86d6 0x71439b415b9192 0x5a40ad801e82d3 0x56e44e84231162) (w 0x121456087650da5 0x5a644e815b0f1e 0x44c455876d0da5 0x12145608169148a)) (q (w 0x22743a2815b0f1e 0x227416189d482d3 0xe6c080869e8333 0x22ac29c80fd0b12) (w 0xda409e80d70976 0x2040b4889f0e8a 0xb4447e80a90a0a 0x56c1fd8401080e))) (q (q (w 0x232c0cc80150322 0x3b8200ac89d0016 0x22ac01488530456 0x5407788851a26) (w 0x100416888fd0332 0x22740ad83fb080e 0xfec20384011dea 0xb2444d401582b6)) (q (w 0x5645880150053 0x7a06bc681003d 0xb3445840ef9b16 0x1da46c5801f02d3) (w 0xfec2038015106e 0x5644e815b0802 0x56a0ccc0fd006d 0x1d9c5d8415b8022)))) (q (q (q (w 0x6ee3f68a208373 0x3a9210fc74d119d 0x28ac034422b8b72 0x6f60de878c845f) (w 0x2ca0a0c14100d1 0x1cdc11c40b388fa 0x2463a680908473 0x10fa101c76d0405)) (q (w 0xcec2e742798e9a 0xb7e19d8e1285ab 0x267217dcbbd00d1 0x13dc3bf42ff8e6e) (w 0xd963ad84bc8603 0x7aa1b4c731093d 0x1c01041eb8eda 0x85627b82148043))) (q (q (w 0x10ea01ac6b50069 0xd7c1d4438d89ca 0xe3e32a8d1686bf 0x2c32114c7290451) (w 0x1a1c46843918d12 0x5b6382816c872f 0x4221d4c76d0f11 0x162407b410989d6)) (q (w 0x8de3ad823681ef 0x5621dfc75b1055 0x1bac18841598f72 0x224417683a28623) (w 0x395a176c71b0e0e 0x1d7c58482230f46 0x7ec00f80470bee 0x67c44988c510d2)))))) (q (q (q (q (q (w 0x3f441c683c50bfe 0x1394715888f158a 0x1a4398864d0906 0x9ac00f404786e6) (w 0x7ee136801e833f 0x7a135c26f003d 0x97c00f41cd839a 0x9b613b801e84bf)) (q (w 0x7a137c679003d 0x19d400f42778d06 0xe8e33d801e871b 0x7a1fcc66b003d) (w 0x9ec00f43fb8cde 0x7fe0ff801e84f7 0x7a131c263003d 0x1bc00f407580ea))) (q (q (w 0x1ae035801e80df 0x7a036c06d003d 0x7b400f41d183a2 0x7be0f7801e83db) (w 0x7a0f8c1f1003d 0x75400f41cf839e 0x1ce039801e83ab 0x7a100c201003d)) (q (w 0x82400f420b8416 0x7e107801e8413 0xeda0edc1f703b5 0x1a2416941f78eaa) (w 0x22c400a844e841f 0x1d2c0e9861c802b 0xede3b487d885a7 0x100606b80751b21)))) (q (q (q (w 0x17dc6148b850de5 0xb4e1c682d2880f 0x1dec3ba82990309 0xa661b98549164a) (w 0x91a20dcf1f0f01 0xd9c31e4215842a 0x227c1b586bb061e 0x88c42883d8861f)) (q (w 0xd9e10888b900a6 0xc3e3b583f9061d 0x21e4211c101008d 0x317443d816905a6) (w 0x1114458836b027a 0x227a0b4c0ad115e 0x1d0478f8ea10172 0xb340b488cb088a))) (q (q (w 0x2a401441699162 0x82a014c8b102d2 0x78436f8c1d0476 0x1a4478181698d62) (w 0x226c17580a90c9a 0x21e444f82c90b12 0x4f478f82d31d42 0x1d0400a879d06d6)) (q (w 0x40405688af088a 0x22c416688b109de 0x4f6166841a802b 0x22c400a88cb0a32) (w 0x5652280291132 0x1da42228f1f0f55 0xb3452280151156 0x227a00ac9ed1162))))) (q (q (q (q (w 0x35c1084029861e 0x1bc05a42d385d6 0x2037c08703f6 0x284a000c0cb18b6) (w 0x2a45128a171a46 0x1e4418e8144810f 0x51605689508197 0x8920fdc26b0421)) (q (w 0x1532187c26b04c6 0x296c53d82930736 0x51e2d2814686d7 0x1b9a21dc48d1975) (w 0x1f8a21fc2eb071a 0x2abc2bf86b11582 0x3ec623854d0b0a 0x1116564839b1396))) (q (q (w 0x10fe23986a3087d 0x113e05a803f0161 0x2522124c0eb0491 0x3bd2242c9590226) (w 0x12d2247c5590aca 0x2a1c4658531017a 0x11c4233806d00e6 0x232a1f7c3e907de)) (q (w 0x320a238c9bd1266 0x35c5b7449f904e 0x2eb42e08a86895f 0x46225ac74d01d6) (w 0x290424f8e310ac2 0x290416d84b48233 0x14245318a7114a6 0x2534270850109ea)))) (q (q (q (w 0xc9e19383cc85b7 0xb6e27082db1512 0xed61da81f10b85 0xfaa1e6ce7b1d39) (w 0x3afc1bf8a010d2a 0x29042468e31150e 0xec42fe80b687d7 0xb431c828b1b4a)) (q (w 0xecc1ed8b5f13ae 0x26ec3a6898307d6 0xb0c520848d0eda 0xfba1f5ca53129a) (w 0x38c474e84d50d92 0x35c520848d0eda 0xf747f0847087df 0x294c03684e107de))) (q (q (w 0x25346898a890a12 0x344c544850907d6 0xb6e4a682db09c2 0x286443782e11511) (w 0x14246898a8885c3 0x253416d82e114a6 0xf7627087fc85c3 0x253417082dd05b5)) (q (w 0x13cc1ee8a5285b7 0xb6c53884f51512 0x2cf452942db929a 0x298c28084ff1512) (w 0xb6e270894d05b6 0x140427f80a91511 0x13cc53842e19432 0x298c50c80a91a26))))))) (q (q (q (q (q (q (w 0xb4454442e185c2 0xb2c170c94d05c2 0xb84163841a87bb 0xb8627083dd1512) (w 0x3a721e6c48d0799 0x106a020c041008a 0x9dc5dc43dd89c2 0xfae78f8ea084ef)) (q (w 0x2bec707824518b1 0x1d642fb8ca10f9e 0x1db41a042458f0a 0x250c20e87de8683) (w 0x1e3c3538f0f0f76 0x1b0c11e43ef8e8e 0x1db41f789431ac2 0xb14238c3410632))) (q (q (w 0x340ad44b598a6 0x149c101415b800e 0x1db416283ee897b 0x1f6c293816c8997) (w 0x1b9c35d80d706a6 0x99226cc2eb0dc6 0x132420e84d905b2 0x1dc470a86a71e1e)) (q (w 0x9967dd815b0682 0x23423781ad16e1 0xb6406b86e708f6 0x1aa42b1855f097a) (w 0x26a419b815304e6 0x16c46a38ced06e2 0x353c1a082650026 0x1e3c3b880151f76)))) (q (q (q (w 0x1a72132c15b0632 0x17dc1118fd1189e 0x75c1b889ea84e7 0x25ac1f780090b62) (w 0x17f4162896d0e8e 0x56c25a83190eda 0x1fcc07e885b04ca 0x2216ccb170ff2)) (q (w 0xb6435d823d0996 0x3f442d831904ca 0x2c5c3fc87f302b6 0x8f4265800e84cb) (w 0x26a216cc3190d76 0x3c2d88d47058a 0x216c13283190996 0x2c5c3f9815b01fa))) (q (q (w 0x351c17789f68683 0x7ac0078caf03ae 0x1db435486a70f6e 0x16c400741d78632) (w 0x1d1470a8433098a 0x75a177c3190eda 0x11c44be8b370aee 0xd0417782c50e8e)) (q (w 0x12d413282d90bfa 0x1fe407e885b0632 0x3f658b87f302b6 0x3ef20ebc1cd0bf1) (w 0x3f658b80fd0fe6 0x99606b86bb0769 0x10c11281cd0421 0x149c17942d983da))))) (q (q (q (q (w 0x8f460b88091242 0xbac35d83f91b06 0xbcc37242ef9262 0x73410542f38d82) (w 0x21dc1a981f50bf2 0x734150434185d6 0xdc40b6871b0626 0x1db436085b70fba)) (q (w 0xd4c0eb829e876b 0x90421086e2883b 0x10410442418d56 0x1efc11681ed095a) (w 0x3b438d8289002a 0x87c4f1829f0542 0x8b61758745110a 0x10861fc81ef16c1))) (q (q (w 0x2c5c3f680fd1ba5 0x10ce34b8de081fb 0x2400780130029 0x3e2b5855b0013) (w 0xc3a009c00b1429 0x11be36e86e3145a 0x24b202bc05701f9 0xe340e9815912ba)) (q (w 0x76a0acc79d02b6 0x205c04140318062 0x5340a7812b0036 0xe340e9861a8037) (w 0x169c3a18b688107 0x1fd47e5414f8eda 0x20a0adcfbb00ae 0x92a041c3890d46)))) (q (q (q (w 0x76e35d8d8317b2 0xd22125c02300f1 0xbb43ee43498352 0x1d0c22489d7040e) (w 0x12342858297029e 0x53a103c5a70eda 0x142c14b87e30892 0x21da176c5a7091a)) (q (w 0x1f841a987950816 0x1db42d38d7518c6 0x24fc03c438985d6 0xa7c68681f50412) (w 0x73418983491946 0x3f42fc833b0432 0x102e162815b05d6 0x4400380f113f1))) (q (q (w 0xd4c383826910ee 0xbac2058c630fc2 0x3f42d3815b058a 0x102e07e81fd0eda) (w 0x102c42d809715c1 0x934103440b81fa 0xd3410c80050822 0x17e419e8c950d82)) (q (w 0x1d0c0a7812f0ca6 0x189c14b82ed02da 0x169c3b6848d0a16 0x4be205815b01fa) (w 0x12cc389871905bd 0x178477a86e3084a 0x1b0c63185a30bc6 0x1d3449d848f10ee)))))) (q (q (q (q (q (w 0xd4c1ac82d11aea 0xb1407e840b05d6 0xb64105434d82b6 0x246464087dc85b3) (w 0x17c1ea408d811a 0x40c1fb880506ee 0x231c43185950b36 0x17dc5aa8b4b1742)) (q (w 0x24d4489894f0736 0x254c4a88947126e 0x19241a18c7f05a2 0x23420682410d62) (w 0x1c6c01982d9071a 0x31c076801504fe 0x278c20e821f0542 0xc4c0e68ca30692))) (q (q (w 0xcdc19e833b0432 0xb143a6834d0bf2 0x215c0ad80fd05d6 0x7f4097885b0816) (w 0x11a4004405f81fa 0xfe41758d83182e 0x7f4046c6bb0c62 0x17e07e815b00be)) (q (w 0x15c4ac87e712b5 0x4be52580088207 0x17c081c2d10205 0x32fc202812e80bf) (w 0x2824004412f8a16 0x10842fd8c1c843f 0x24f41ad88770d7e 0x7a120c2eb07f2)))) (q (q (q (w 0x7bc0d985c3008a 0x21dc0c587110d7e 0xfe41ac835b0482 0x8641a0404585d6) (w 0x15f41c484930bf2 0x205476981a70852 0xb1402b876d0a22 0x1b943618663011a)) (q (w 0x17c07e847901ae 0xd020c5c15b05d6 0x21dc651841d1a1a 0x1b94361818b062e) (w 0x11e406b82eb011a 0x56c162805f01fa 0x40e08180fd03fa 0x86c0e682d90681))) (q (q (w 0x3ae41bf86af0432 0xb428b808d0d86 0xbac33184790dca 0x3f408180c301ae) (w 0x56c02f82c500ae 0x5443b86428317 0x844021825500e6 0x62c04789d30416)) (q (w 0x11e406b82eb0dca 0x56c02b845f0fce 0x40c0618499058a 0x3f40fe80fd00be) (w 0x8d411d821080af 0x1c006801480bf 0x17e41aa40078022 0xb147df400d833e))))) (q (q (q (q (w 0x74c10f40118f8e 0x24ec4a783b5071a 0x2794168820305d6 0x149c0088757058a) (w 0x251a008cfd90ee2 0x4658b801105a2 0x69c134800d06b5 0xb9c1258208801b)) (q (w 0xd241a9841d1a1a 0xbac0068313039a 0x1c1b882c51fb2 0x2b847ec80110b4e) (w 0x45c16881c8801b 0x36570800d0b52 0x7ea008c4f905b5 0x30641b440fd839a))) (q (q (w 0x40e2a48b25159e 0x25620adc2cb0935 0x8420c5c999030e 0x2d9a0d9c26d00ea) (w 0x7ee0d3835904be 0x844105806d03e9 0x75c17580d705aa 0x6b20ebc2eb06a6)) (q (w 0x33cc004847b0b6a 0x318c60e8c170dca 0x21c443b83290d86 0xc4c13488851242) (w 0x35c17581d70407 0x1c0068fd9058a 0x1b1c2398008801b 0x169c676871703b6)))) (q (q (q (w 0x111c00441d78c62 0x220edc6bb047a 0xc641f78219847a 0x89414482a4843f) (w 0x74c3a58421005e 0xfe400385fb0292 0x98c0f7801e846b 0x37c014423d87f2)) (q (w 0xc142108cc7044a 0x5240e9874b03e6 0xfe43b587c70bf6 0x305c0ed402984ca) (w 0x37e17586bb07f2 0x7ce00681db9fb2 0x2c9420e80c71095 0x177456888a305ea))) (q (q (w 0xbbc22986970a92 0x16a46c186df02fa 0xfe4225887105fe 0x3f640f982eb0d76) (w 0x1c02b87710022 0xb14395800d0ed6 0x1ac087809a8023 0x56a04dc3bb03e2)) (q (w 0x1c3b883f903ae 0x440468011001a 0x2032006cae1001a 0x121c46f40118512) (w 0x148c421415b850e 0x320f9cd350602 0x1b0c4a1400d859e 0x87e3b68c53043e))))))))) (q (q (q (q (q (q (q (q (w 0x14a4120c55f0011 0x92e3b68e150632 0x9967b6804b09bd 0x842103c007040d) (w 0x75603983a303aa 0xa1e2818507128d 0x4645af8b7b1525 0x1c520850d093e)) (q (w 0xa2c05b8da48233 0x2d7c4eb811907b6 0x26f402684d50bfa 0x12343b6850d005a) (w 0x2de003874d0496 0x1ac36082650411 0x3b438d80150fba 0x107412482a1035a))) (q (q (w 0xc4c0e6893d0c86 0x1db47ec82eb1b6a 0xb1405b874d091a 0xd4a05bc007001a) (w 0xbac6da833d0626 0xb143b680b71fb2 0x93205bc1db000e 0xc3c179838d000a)) (q (w 0x5c43ee85690f2e 0x5b417686c1146e 0x189c061848d029e 0x1c097876d0a16) (w 0x1c1fc81d68233 0x239a08cc11902db 0x15a408c83b513ae 0x53c3608a370fba)))) (q (q (q (w 0x142c3a1829702da 0x12343b680b70186 0x2de1678007001a 0x16c40048e150019) (w 0x4667de80b70b6e 0x113c0588a4d0149 0x244c23b8089034a 0x22617589371dfe)) (q (w 0x29605b85a7162d 0x153c16880891269 0x1dcc47888a90bae 0x21c4127875702fa) (w 0x15c281808301be 0x1c9c1e285bb0afe 0x16dc2d880090232 0xb147ec800d016e))) (q (q (w 0x20e16780a5000e 0x12e45af86950df1 0x39744998a0101d6 0x14344de8ebf06fe) (w 0x1db4162874d128e 0x242d3800d091a 0x20c05b85b70b62 0x1302041c2d1000e)) (q (w 0x7144894089800e 0x2c63b480ee814b 0x1c5c362841f0011 0x239205bc6e70dbe) (w 0x1c3b685291c2a 0x1cf413787788233 0x24b40188616829f 0x19c43508e590e2e))))) (q (q (q (q (w 0x7144a640318e76 0x1e0416b8f1e82db 0x28920b8cd131292 0x5b20d2ca190a92) (w 0x5c420d883b0a92 0x1d3c07741719cfe 0xb5c61841c58ed2 0x70461283d883af)) (q (w 0x2944bf846106e6 0x1924736806303ae 0x24221844d0dca 0x378451e80cb0d2e) (w 0x145427084bf063a 0x1cec57a82670442 0xc600381530062 0xc40eb854b0e71))) (q (q (w 0x12fc15f879d010e 0x714077816d0a72 0xc60b88769057e 0x26c2052c1a51429) (w 0x2532065c2f10a92 0xc4065c0cb0586 0x2da018c1710a1e 0xd5a05bce590d42)) (q (w 0x1c0a9819d15f2 0x1da416080ee82a7 0x14e4018828f0196 0x2de44a44031800e) (w 0x5b639f83ea8197 0x39641c68791016d 0x2de0038af505d6 0x2172018c03119f5)))) (q (q (q (w 0xf2457d41718ede 0x4860038120834b 0x33ea0e0c8451291 0x248a018c0310642) (w 0x2dc1c686a1141e 0x2205bc74505d6 0x4620e2c5730ac2 0xe5a08cc3191246)) (q (w 0x17746a1840f0b1a 0x22b424e87a91bca 0x208c4148b25159e 0x11ac2fa41d78f0a) (w 0x142c2a084050c66 0x1c56041db8352 0x89600382248497 0x301a126c00715f1))) (q (q (w 0x1c18f4265800e 0xa3e003887684cf 0x31f214bc00718cd 0x1c08a42d7800e) (w 0xb6e0038d14822b 0x21c2176c0071335 0x1c4d442ef800e 0xbfe0038a9285e7)) (q (w 0x328a180c0071c19 0x1c5d14305800e 0xc5e00383e4861f 0x2bd210ec0070439) (w 0x1c36b4319800e 0xc7e0038370863b 0x267a0f5c00703d5 0x1c0424329800e)))))) (q (q (q (q (q (w 0xcde00385d8810b 0x2d7a191c0070645 0x1c1e84341800e 0x276003809c869b) (w 0x7ea1abc007074d 0x1c10141fb800e 0x11600380448407 0x11ba16cc00705b1)) (q (w 0x1c1164369800e 0xd260038348845b 0x87a014c0070051 0x36546554007800e) (w 0x35c00a80730422 0xc260d38308843f 0xd521b8c4550731 0x9940ce819f049a))) (q (q (w 0xe5e5ef849c8713 0xb8453189e902bd 0xe662b2800882bf 0x43ff815b1101) (w 0x1c94013400190ae 0x1a940e782110c36 0x512013c21704d6 0x2c44d8415b8586)) (q (w 0x24d413e8184839f 0x291c06982c31862 0xbac20d80a904ca 0x3c7c25f8b97166a) (w 0xc41db81cf12fe 0xa641c040d399f6 0x1fa41618c31126e 0x2cd420d80a90c9a)))) (q (q (q (w 0x34c5cb81b9148e 0x12fc0ad81cf12fe 0x34e67d83b71e3e 0x73e05680ef153d) (w 0xd9a135c0ef1449 0x4ec44381bf10d2 0x9f606c8373030a 0x1a5c10586ad1381)) (q (w 0x22e47e88223037e 0x57c3268373110e 0x144c5408a8314c6 0xbac20d80a9172e) (w 0x1e0214ccf1f015a 0x174439982991036 0x12fc1db80d30162 0x2c667d8f1f0062))) (q (q (w 0x2a5c536864d04f9 0xbac0a780ef12b2 0x21c0e7826b1e3e 0x2e5c0dc8769097e) (w 0x4cc10840879e3e 0x200423f40d38416 0x1b7c37380170d82 0x92c489823b08c2)) (q (w 0xdc41a9857516c6 0x21944a983171112 0x3644f780cf1176 0x6fc09d86f30ef6) (w 0x1934178837301a6 0x215c0ad897f0bee 0x2e5c0dc85c7015a 0x53c05482eb010e))))) (q (q (q (q (w 0x3a84383876905be 0x14c1cb40179e3e 0x9ec373821108a6 0x365c111891f0d2e) (w 0x221c0df88691172 0xf8432681850276 0x285406c87d91436 0x5c5098941143a)) (q (w 0x2e5c3b480ad0372 0xdbc06940179e3e 0xb7c0af85f70c9a 0x1c1c5408a8314c6) (w 0x2a40a78ea10a26 0x1da405682eb0836 0x386a043cf1f172e 0x21c40d8a190752))) (q (q (w 0x12fc78f80b1002e 0xb0467d80ad0062 0x1a3c67d4017857e 0x2f82018c017078a) (w 0xc41e280878152 0x48a00bccfb002e 0xc64978d4d031a 0x9941c4825f052d)) (q (w 0x33e23a8e888163 0x1aec471805f0dbd 0x97c16d405f85d6 0x12a206cc35506b2) (w 0x19c1cd8655071e 0x2454187406788c2 0x162c4cb833d010a 0x16f459540858afe)))) (q (q (q (w 0x1e1a099c1950a9e 0x288a0afc5950256 0x5ea0e7caad0016 0xc6c126423b84a6) (w 0x29f206cc0d905ae 0x1b400a4265806e 0x67c182407380e6 0x7ee0fd824b0676)) (q (w 0x210408a821701a5 0x3660d080d884d7 0x24b213ec32b1369 0xb8214bce590e2e) (w 0x11dc004429989de 0xec009811e85b7 0x47e0ad8cfa8077 0x1f6438884ab0f01))) (q (q (w 0x150c13e8bd282b7 0x24d40ad895904fb 0x3c7c4a082eb0242 0xb0c4a5858919f6) (w 0xaec5c142f1802e 0x31ac62488a10fe2 0x3640be891308c2 0x16241cd81990112)) (q (w 0x9f44ac8121126a 0x19341758121126a 0x1624178894f1282 0x1d7c67d894912b6) (w 0x5c161894b023e 0x8c401281de8113 0x2564105801f02b6 0x243c15e8acd03c2))))))) (q (q (q (q (q (q (w 0x130c44b8be710aa 0xbac14083430666 0x24dc78f80ad1282 0x256c2c481450ebe) (w 0x5c161894b19f6 0x25240a280890736 0x33ec00b82c31296 0x2522012c2c1057e)) (q (w 0x33ec161802502da 0x2d5478385d4804b 0x218c43488bf114e 0x244c2a7846107ae) (w 0x4840d0893500c6 0x5f41cd8655078a 0x9616080248113 0x3662c08587048d))) (q (q (w 0x94580841b19f5 0x106a012c2c10586 0x33ec161894d0a32 0xb0c012894d03fa) (w 0x2e44ad40259372 0x9400b82c31296 0x22fc4348214823f 0x220444385810b0e)) (q (w 0xe6c3268a070c0e 0x120c42b8145129e 0x47c56f80690a92 0xb0c4a580b919f6) (w 0x2fa208fc025002e 0x1674199891707be 0x1e1449b83430502 0x2b7c013895b022a)))) (q (q (q (w 0x9424180690932 0xe6c3af8f1f078a 0xbac4a580ad12a2 0x5c08f894d1282) (w 0xd0a013c2c319f6 0x253c023811584d6 0x252c4a082eb004e 0x25344a88f1f004a)) (q (w 0x33ec0568017023e 0x25340fe82bf0586 0xb0c04382c3023e 0xb0467d83dd19f6) (w 0xfa413083c2802f 0xc6c126809c804b 0x285a013c2d70616 0x4c53640878016))) (q (q (w 0x21e0438a7c8027 0x5a04ecc0b1515 0x15c41204017858a 0x21e0438a70823f) (w 0x21c04b81130025 0x345374013898e 0x5b617586e4810f 0x2ff470885590731)) (q (w 0x520efc0d7005a 0x1cc6558d05070a 0x121210ac51701ae 0x16c15b423180d2) (w 0x4600b801080b7 0x234c120c3630029 0x76410582110086 0x74c3a5838d05d6))))) (q (q (q (q (w 0x8b2130ca25002e 0x5c0e9822d802e 0xb447de8fdd059e 0x9ae7de811310b6) (w 0x9f628787690755 0x5c0e9838d052d 0x56e338815a8503 0x74c1c183e304ed)) (q (w 0x288a14bc01704de 0x255c16482cd016e 0x98205bc26b155a 0x256416689590592) (w 0x255a05bc0b702b6 0x10e40fb415b9fba 0x14f41c888e915ca 0x24d411980eb0a72))) (q (q (w 0x3041b281b50826 0x254c3c28589073a 0x23ac567872700ae 0x23c445488e915ca) (w 0x12e412041b5802e 0x82412f828e83ef 0x13478a8f0b13c6 0x10c0fb404d802e)) (q (w 0xbac0ec820b0422 0x5c0e9874b071a 0x7de4ab82cf1fb2 0x57e244854502bd) (w 0x922074c28b01d1 0x5c0744233802e 0x8445f5820a81d3 0x3a41c682eb03b2)))) (q (q (q (w 0x288c00b874b03a6 0x92600b83488483 0xb4416482cd0481 0x10c00a41f783ee) (w 0xbac108820b03b2 0x1d2c0e980e9071a 0x9bc3c04241802e 0x90450b426183ee)) (q (w 0x256a135c1f704fa 0x98c16c42b787d6 0x99e00b8267061a 0x286215dc2411281) (w 0x7dc12082610a32 0x7dc13e810a857f 0x9f61e7894a8217 0x42e0fb810b05ba))) (q (q (w 0x162409982671269 0x251c15b839b0fee 0x2b43b180b712a2 0x54085829702ea) (w 0x19840ec874b01d2 0x7dc137826103a6 0x42e16382c9002e 0x7da099c54f05d1)) (q (w 0x42c13582cd04fa 0x9ae08582ba82eb 0x24dc1a1870b1599 0x19c4a089130652) (w 0x256c275839b0b12 0x2dc0168adf051a 0x9ac00b81f7028a 0x1a7a016c1750216)))))) (q (q (q (q (q (w 0x1fa42c480678a9e 0x30bc4b2839b0202 0x99c1468a1d144e 0x2b405b824115be) (w 0x5d401684ef0216 0x541308661052e 0x7643a581d301d2 0x2de00b81f704de)) (q (w 0x2da033c19100cd 0x17c2016c02d059a 0xb40fb82610a32 0x7f422840b7858e) (w 0xb601680b7057e 0xfc205bc2cb12ad 0xc8c4a0410b8682 0x5c0e9802d02eb))) (q (q (w 0x24dc2bf817a83b3 0x2fc05e82fd17aa 0x24d4365825104a6 0xbd4134828f054a) (w 0x1b403989dd0516 0xbac0d982110416 0x1e141ae80cb1282 0x1d2c0ec895919c2)) (q (w 0xe340e98057005a 0x10c4ee40bd802e 0x23b4108820b05ea 0x32c4a081c905d6) (w 0x8d4559874b12b2 0xb41c681d30dfe 0xb405e8175002e 0x344ad801703a6)))) (q (q (q (w 0x22140de40bd805a 0x2dc16780bc82eb 0x65419240bd92ae 0x138c2c4832d003a) (w 0x2f200ec0690a92 0x24fc00a417b85a2 0x65600b826913f6 0x6f614f895d1e35)) (q (w 0x8440ca806d005d 0x9a4175829f12ba 0xe340e9802d0e96 0x656808802f802e) (w 0x6f600b874b0379 0x5ec05e8d0b0329 0x2ab40038a7a832b 0x5c0168a6b00d2))) (q (q (w 0x5d600b8174800f 0x7d46b780bf0475 0x257c036807305ce 0x82c0ea8d5d0bf6) (w 0xbac2ae8c130422 0xb4535874b03a6 0x5c0ba8aad0ce6 0x75c1818102817f)) (q (w 0x1cc40c8854b1046 0x1e1468580be83ab 0x1ecc0ba8aad075a 0x29ec1648a230a96) (w 0x31444bc81910282 0xb453580bd032a 0xb340e940bf82f6 0x75e00b802d0646))))) (q (q (q (q (w 0x14c02180f3082d 0x82c37f871d0bf6 0xe341758c130422 0x5c016874b03a6) (w 0xeb43c281d51a16 0x2fc29381d7155a 0x171c2ff814114f6 0x288c0c8854b0f66)) (q (w 0xb45358c510592 0x215c05e819512f2 0x80c16a40bf82f6 0x74c01482eb01a6) (w 0xa668580170ce6 0x2abc05e82c91446 0x29ea079c17b017e 0xb9c4398c6311ca))) (q (q (w 0x10c11a8a9d01a6 0x2824108820b0dfe 0x1cc40e9838d05d6 0x296c0168a6b000e) (w 0x3cc003cd0b002e 0x288c2a580bf155e 0xb45358c510592 0x5ec05e819512f2)) (q (w 0x1fa40148aae817f 0xb245118175155a 0xa605f817b017a 0x2ab43f48007155d) (w 0x288c05f802903ae 0x25e4628854b0592 0xb453580bd032a 0x4dc00a400782f6)))) (q (q (q (w 0x2f601689488053 0x1d8c4a0801d12b5 0x1c1fa8adf1296 0x1c1e280a9017a) (w 0x3ce3b487aa817f 0x19c44a480b91296 0x251c00b802d000e 0x2fe0038431017e)) (q (w 0x2a409bc02d1021 0xfd41324141878a 0x2fc003814100d2 0xb40aa8a6c8283) (w 0x1a4079826482ab 0x50400b867102aa 0x3dc59840f3800e 0x4040de8c9905ea))) (q (q (w 0x285c3f487850b12 0x74c1f583f5144e 0x1cc427d86710e96 0x28743b08a1f0a92) (w 0xb241668017015a 0x2fc1e280a9026e 0x276205fc0f3000e 0x3ce00b87ab0ed2)) (q (w 0xb42e380070ce2 0x1a41324007817e 0x3c2348158817f 0x5c003894d0502) (w 0x3de00b82a0801f 0xa8a09bc0170549 0x5c1834141802e 0x56600b831282ab)))))))) (q (q (q (q (q (q (w 0x3aa0bac017053d 0x5c07240eb802e 0x3b600b80ec81cb 0x72a0bdc0170515) (w 0x5c3a04195802e 0x72e00b8746837b 0x1d2a0eac0170e99 0x5c14441d7802e)) (q (w 0x7d600b829c83b3 0x24720fbc0171109 0x5c147423b802e 0x94e00b893c8483) (w 0x2512130c0171121 0x5c0984267802e 0x9ae00b829a8263 0x2602137c01712c5))) (q (q (w 0x5c322427d802e 0xa2600b89888503 0xbba145c01705d9 0x5c45a428f802e) (w 0xa6e00b82f2852f 0x26b214ec0171355 0x5c403429f802e 0xa8e00b89bc8543)) (q (w 0x2722152c0171389 0x5c77e42b7802e 0xafe00b89d48577 0x276a160c0171271) (w 0x5c4ee42c3802e 0xb5e00b89de858b 0x3e4216ec01713c9 0x5c7f242e7802e)))) (q (q (q (w 0xbb600b89f085d3 0x1bfa177c0170c01 0x5c4fd42f1802e 0xc1e00b89fc85e7) (w 0x122a10ec0170439 0x5c500430b802e 0xc3e00b8642861b 0x12e2189c0171c65)) (q (w 0x5c2504317802e 0x6c600b81b08637 0x1eaa191c01706e9 0x5c11c433b802e) (w 0x52600b81488473 0x242060c0170181 0x5c0704091802e 0xd2600b852a81c3))) (q (q (w 0x9e2194c0170651 0x5c1344279802e 0x39e00b80e684d3 0x1c8a19bc017066d) (w 0x5c2164355802e 0x74e00b81d286b3 0x89a1aec0170715 0x5c15c4227802e)) (q (w 0x74600b81d08573 0x7321b1c0170949 0x5c10141cd802e 0x3f600b80fc8407) (w 0xb62022c0170089 0x5c10342d9802e 0x5e00b8234840f 0x1722007c00f12b1))))) (q (q (q (q (w 0x2da007c00f000e 0x1c4a681d71d5e 0x7244764235871a 0x306c67982f502d6) (w 0x82c06981c104aa 0x8d44a082eb005e 0x3abc4ab800d12b6 0x74c311802d03ae)) (q (w 0x1c007894d071a 0x53c20482f0801f 0x3c4a5809712ae 0xb40e9838d129a) (w 0x1c2e480bd000e 0x5ae003894c801f 0x1dbc0fe802d002d 0x255c04b894b0c7e))) (q (q (w 0x3c05e8951015a 0x2f6168800f82d6 0x17c20b5c7690675 0xf1407941c9800e) (w 0x19c40e48a190152 0x1c01680bd1512 0x1a8c0088080800f 0x1dbc21089cd044a)) (q (w 0x2a742fd8149032e 0x52008c1d303ae 0x9fc09b408181ce 0xb4178814e81cf) (w 0x3a0a4c38d03a6 0x954105414f8592 0x65e175816d01a6 0x17a457b802304cd)))) (q (q (q (w 0x11e423e8c9500f2 0x51c0cb804312ee 0x188c105821101a6 0x288c00882eb087e) (w 0x53c0e9838d017a 0x3c166800704ea 0x8e62e81488023 0x10e016849b059a)) (q (w 0x14c2aa817f1871 0x321c2418079932e 0xebc62884790c6a 0x29ac19b81150422) (w 0xbac017819714f6 0x24c40e9838d0046 0xb34011c02d0016 0x4416886230086))) (q (q (w 0x10e0078007029e 0x2f650e80ad0935 0x8441d78c5100f1 0x74c175802f066e) (w 0x13a42418731005a 0x29ec08082cd14f6 0x24c41e286730152 0xb430180bd0016)) (q (w 0xbc400b402f85a2 0xb40e9838d0046 0x10c05e802f059a 0x53c00882d1005a) (w 0x502003c00f000e 0x1744556400f84d2 0x5e1908a6a8023 0x1102011c3211539)))))) (q (q (q (q (q (w 0x29ea016c931017e 0x21c535402f892e 0x255c006895a8087 0xcf40d1834c80f3) (w 0x13e417040878b5e 0x52627d82e0822b 0x2be057846d05b5 0x53e6a486e91069)) (q (w 0x12020d1c72f1aed 0xd046e483f108ce 0x35c15181d50616 0x372461e89228393) (w 0xa8c06b81c90682 0xf9a0e4c4e11c4a 0x520e9c15b0592 0x75e151850d1672))) (q (q (w 0x5211ac2c902b5 0x4da12ac0e501da 0x4de0ea80ed03a2 0x7a133c58d08b1) (w 0x1384143804101ae 0x674126835084eb 0x2d840bb419d84d2 0x16441998b050c92)) (q (w 0x7b413a819d126e 0x540ec822504be 0x50415282b912b2 0xafc0e681d1061e) (w 0x754075823304d2 0x28d408f425f800e 0x28a4152829f0962 0xd040398e9d09ae)))) (q (q (q (w 0x9d615181f7061e 0x67e0cf81cd0411 0x5413a804b0869 0xa1c151827580e6) (w 0x25640fb830f09c2 0xa8c286827484ff 0xa7a13ac1f7061e 0x1f440cd87830a72)) (q (w 0x23a44788ae51152 0xccc13a81b70ee6 0x1d4402b89370b22 0x97c49a894f0e52) (w 0x7dc153419b800e 0x9d40e6824c84eb 0x7440ba422d845a 0xc5c16dc015054f))) (q (q (w 0x8b40cd42f1861e 0x42a0cdc95904fe 0x1eb417a830f00e6 0x242c2298acf01ae) (w 0x153c3c28acd0266 0x12bc004410b8546 0xd040eb822b0b66 0xa8c18782f100e6)) (q (w 0x1b40f684348457 0x36940bd84a6845b 0x12340ea8317002a 0x7b40518b1c84ff) (w 0x90413f806d021e 0x66c3ce825f0456 0x28e14382a309c2 0xa1c051810b126d))))) (q (q (q (q (w 0x253c394805709c2 0x1c0cd825f126a 0xe7c0bb88ec8147 0x1434115827f05ea) (w 0x153c3ce848d0546 0x912085c007126a 0x9c44a886990b06 0x684136809b0f52)) (q (w 0x2b3c45f8ae505e2 0xbd418182f91226 0x23b40c988eb11d2 0x42c0db89470ee6) (w 0x153c05182fd126e 0x97c49a819b0f0a 0x25244a789530e52 0x1c3a8805710ae))) (q (q (w 0x28e09c8da48137 0x934085c1cd01a5 0x3b4153410f8672 0xb4404d4139802a) (w 0x8b4112409b83a6 0x3ac0a081d9039a 0xbcc11981d1002a 0x3a0cdc1d504d2)) (q (w 0x4e2007c1d501d6 0x26c58b4139861e 0xe94484409b859e 0xbb415c422b8d66) (w 0x25440f883fb1a1e 0x78415e81070456 0x1ac437b8415086a 0x2e1c3e886f51586)))) (q (w 0x2b1445f8ae51aa2 0x23ac4748855164a 0x1d4402b877311e6 0x254c4a788570e56) (w 0x9a41e283330b22 0x83c007126a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4516441291374242183725871939367033549873004548),(2,10604437637),(3,229),(4,14631420108),(5,16980385985),(6,17114497145),(7,117110941827229),(8,138546787582048),(9,9335016339795132284992),(10,9798992004),(11,1013428127886409812),(12,7768700182563646550120300613918744),(13,212523987742980980700956184073507477238047535863595024),(14,4686004472810408943681),(15,1044931881714384936),(16,7674683292164526555269),(17,1035951623782727782),(18,574473699433001613256558190788),(19,139101174227089),(20,7932942212246533095556),(21,108312969576589),(22,963886876812312661),(23,117655798071382),(24,46528010385273302637171533040167600148),(26,38690312250159191873593391),(27,139104932773974),(28,113643749955258444944179273),(29,9335016388171966111808),(30,129659876868988179732037639),(32,9076770979996406718599),(33,136353669955668),(34,9298199454627652698152),(35,3800484190580992712726),(38,549710667370013845761379328040),(40,59848285179029953738506375),(43,1056889),(45,812120101642945076780482240519),(46,127007486189734),(47,631425590922509368908993069096),(49,109960826789897),(51,21270183473947891050407432112247611414),(52,8322211925),(53,79723788034088),(54,110510113611816),(55,7674624745369370665000),(56,62871559003799854209179781),(57,110510717607976),(58,110510650499112),(59,9335079445721561104484),(60,136353669955608),(63,1062185198098547110719674097681),(64,86321663197318),(65,17114521721),(66,5172628525528268986031590219702359),(67,1148554809278210207),(68,190831285252212951142772178995932681923463200173793304),(70,1148544913673560104),(71,139649050722388),(72,990910679573217437),(75,123703179010133),(76,4706083592785844875715963922743428),(77,9150593985082492395604),(78,1008874494372872279),(79,4422080338314117699579800034803847),(81,343045171853972016803198872797576244134035),(82,9298167936027263213632),(84,16711688264),(86,2040039),(87,8043573129395905331336),(88,106113543675944),(89,1013416028762390664),(91,16643530776),(92,572010484829167689),(93,174245675893546962458379809585646430003222),(94,8301998720050673795136),(95,136903559970901),(96,21104030033899525819792409015706189853),(97,123709488275657),(101,1135023660840230936),(102,16980386006),(103,174245343403954335408128412159541938225174),(104,14942159953224739758086),(105,8560325174884228694056),(107,15638011944),(108,59485508650031222471748629415198269506),(110,127007486189744),(111,1148544913002471464),(112,10537312403),(113,871548476862227118710610993169),(114,14295408787),(115,134151425654835),(116,134154714120339),(117,14295474325),(118,14295408773),(119,139104933036072),(121,1121523865598197960),(122,1787965337627713540),(123,134153036513444),(126,127554959769640),(127,871548477895258300936769216537),(129,8458081755156015568616188358918164),(130,1139538262832316561),(131,1318096588832045539930362233052115158421251341039935127576),(132,31133566534276588088115231),(133,8560325174884228767784),(135,70126183909222141782122536),(136,14362869846),(137,139102516093015),(138,123153423212629),(139,66527433515093),(140,9408979024651468054648),(141,76170886965428709299183788),(142,174244179944084812892511682725462004645909),(143,139103053717710),(144,12953313437),(148,102762421323924269040902169),(150,250093207781356225952919879697),(151,123709488275616),(152,118208171581587),(153,4686035998007330332701),(154,14362329174),(155,117109934825512),(156,117110605922344),(157,255046177048816334215395442708),(158,16711876633),(160,134153036513428),(161,1032479775164267866584403681309),(162,16710942744),(163,9150598493086072537208),(164,123151275696153),(167,21270224038767098501326744444605825044),(168,1013428127148810399),(169,9335151500565343887517),(170,12953559227),(171,586846449257846766231025156228),(172,12953559213),(173,16644571160),(175,15385147557460805148701),(176,1144045712428351679),(177,314474553374930040517063884831),(180,76170886951889318751567911),(181,16712007895),(182,1071984268623224872),(183,2576153250166027710283027342082068),(184,8523395679382683246727),(185,9150242665829321605160),(186,12617810068),(187,1035953266741813272),(189,1466515),(192,386578382959305066761281567924922548912145),(194,102762421346446116274118676),(197,1134993975838253089),(199,123155771826209),(201,309521584181288440345229762577),(202,1315075283132653572),(203,8560325192477689806888),(204,139104932774017),(205,959377234501804072),(206,869291496649777309),(207,869289846979493928),(209,114852638899389978756259869),(210,7261394825205866787613918974517317),(213,136352864346197),(215,314468809833471633322033012780),(216,316950433453563853660668633117),(217,8560194579840212541480),(218,2311185877559965687893194603566136134099028972017786814488),(219,1026930674324283416),(220,116561655111769),(221,1116963634611494999),(222,2040053),(224,954848891298881560),(226,121510330744989),(227,2596440612436493993450895095078934),(228,344406965753104541483740345527966145773593),(229,2072821),(230,11611185192),(231,1117016410968490048),(232,11074052136),(233,2031808),(234,2007253),(235,8191322759758404116626),(236,1532083),(237,74961702819331208956223608),(238,2596457949944125916191783693582358),(239,77078319172877735746412584),(245,140202162356383),(246,96218475716648),(247,127005338427432),(248,127004801294376),(249,551315923040145748984515081891478914727967),(250,12684927125),(251,16980123837),(252,127243796441494256620445766),(253,1148541612990898216),(254,1843241),(255,97317987590184),(256,128104313167912),(257,9408884423219293429936),(258,8707908152267560583343),(259,77077507516134644235436225),(260,792724804889280552),(261,1044931881714614312),(262,2596448046424069914591512599199773),(263,29962188663333669954910102857332641433136474038290),(264,1044931881580167208),(266,8523409189081449644072),(268,1148548761293275340),(270,139102986289324),(271,68010047252083025527226408),(273,13134568225872584286281),(274,12483674284),(275,139101174382740),(276,1032480380771010924905849700397),(278,905329639718707240),(279,1531271707766267929),(280,68177841807384),(281,117110941712541),(282,16644571201),(283,2596462895357238023783992711708694),(284,16980123825),(285,139104999932061),(286,127005338173480),(287,130302598029444),(288,12953559214),(290,285879038762283172226437646647798217747787434057744428),(291,59485508650031222213458178638443257922),(292,140202833617041),(293,140200686117036),(294,106115691282591),(295,1035953272043544681),(297,12953428128),(298,14295408774),(301,131402243891334),(304,134152365383828),(305,11879702568),(306,136903559970902),(307,871548477969045273932468584465),(308,12953559197),(309,7221379674950059629081201465794628),(311,1032498816114906718314473103428),(313,17979801889247713653753705176914877562318742765005438741676098),(314,139101174480936),(315,1121531561441304616),(316,120960776315013),(317,11879456808),(318,990910129817288861),(320,1026939476592099475),(321,123315119551120690450546719),(324,139104261480615),(325,117109935161501),(326,136902620020800),(327,17114341536),(328,6936768491017625411609),(329,1117010368754556953),(330,314468205850267250514920595478),(331,134153036513413),(332,123151275712537),(333,140204712665279),(334,990910129817329821),(335,139104999932097),(336,117108324352147),(337,118211795820677),(338,16577429652),(340,1135037413527888044),(343,604185167070210948325499510932),(347,16980336797),(348,15235252372),(349,3210030721795574898692),(351,16980287645),(352,139104932593728),(353,17114800360),(354,9002857874869355331608),(361,905329638980517928),(362,140200686092463),(363,140204712665112),(364,8560127016499953066024),(365,846758103605100584),(366,37783396506503287298236489),(367,1148555360443310255),(368,15033172057),(371,106111328813080),(372,69277554573336),(373,12953460776),(375,1139547610493452481),(376,959370083715842072),(379,304565894498710824090293936201),(381,4722938488406672056351),(382,316951037953272568582898966557),(383,981902929958609095),(384,8523395679932774531204),(386,1013416030843027613),(387,16979828883),(388,74961702819324611886555256),(389,120960776315027),(390,990910679573217476),(391,14295728275),(392,7221164290312465483973489165377604),(393,7221260810945623479514783197495300),(394,16644751446),(396,1139544860908855470),(397,16845668500),(398,1148553160547639473),(399,1148539965200146604),(400,16711950551),(401,16980123808),(402,2576175540340474259280834415018016),(403,17114800344),(404,12953313425),(410,871548477895258297637496496160),(411,15101075615),(413,16712122600),(415,9335043411976606220476),(416,968384434159108228),(417,10603913239),(420,8458081755155572864777765843017796),(423,106115489980576),(426,9408947497255791378619),(427,77078245480461088486539436),(428,16577233044),(430,1042402336429189760513666097220),(431,252565763055637102942576877574),(432,123625283051928999770120196),(433,140204444491989),(436,614090199279714842849350058170),(437,6937198167393267421107041014636569),(440,812120101642985617424204243012),(446,21103888044648668034536139977004335124),(451,2596398522475195170491200480378897),(455,124825391341390493196558377),(456,33551455035463848864268334),(457,1026937276964839556),(459,2109598406346506572403574967533576),(464,108505593847455487841943602),(470,614066017811379571079953260632),(471,9150598488138068492316),(478,139103456428220),(479,316951037510550710813802602521),(480,262469585527588075255755751428),(483,574473094970082798742380527792),(486,609136020532996767301737037958),(494,16710836264),(499,136352327270425),(501,140204444647464),(507,15053020595190753755202),(508,15638257704),(509,128108608430120),(511,2150158273491347520844867620093956),(512,905332389907144744),(513,2596457940876739407581917187571724),(515,257522661737848336671320621092),(524,129661279064764051601522700),(525,16711876648),(528,1108012517094187048),(529,3800484190580992712729),(531,1026930679424852100),(533,871556940486676066683738316831),(537,1139531664957087853),(538,905329639114735656),(541,9003024538847128756420),(544,1139547059529613432),(546,4605441475675673519582850312256613340898648089),(558,126035128835749417312296977),(559,138552827412601),(561,58492847021105095271810230176469745680),(562,1040449724912885926),(583,1013431426489106456),(584,21270183535851542438730228743702552601),(589,9150598488138068787264),(590,12544200349672429617172),(593,15089819494548301324294),(612,139104060407996),(617,5152306513027400002140378831896708),(654,9408965514402341593247),(662,2576175540340953888138649257287712),(680,1032480683002407281767987314748),(681,9408839394920943370390),(694,9408956494009484279928),(698,106115489833105),(700,1139536064412590180),(706,1022571721747150195846537592854),(713,103367843513966311968006217),(724,17114513494),(737,1071984270166769830),(745,562167740255781695862299418072029023772735),(760,15033172033),(764,1148524020670759033),(766,15436906723),(769,116556286443604),(774,812120101421584147895967621137),(778,138555177050236),(793,9150598491986426708088),(795,1144036915261579422),(800,1612349146651205673),(814,39713282836977275686668839430776356896),(817,1062977070509400240),(819,2596457951153457550663585993302041),(822,117658347577367),(840,314474552969101674194794111049),(841,586853704731496090487578239174),(847,2596388618048186536256527420096534),(855,1135037413527748780),(860,871548477895258297637697462297),(869,702640713216827416),(889,107598235323386772274618404),(897,129359564235807841105625138),(902,1139536064413335652),(965,1026935627428962436),(973,1144045712428294318),(975,125358553669749),(985,1117009262330716185),(992,12618009843414641926169),(996,1013430876934693071),(998,113643713061762600675221577),(1001,2251609936497299083896645445173292),(1002,2596462899286431431996622913388576),(1013,12544240881519320178708),(1015,1062977069368344687),(1016,8376952117345392167870998744997950),(1026,1842008532686258180),(1029,15384998937023700566036),(1033,138551351017497),(1036,14499618272979467206722),(1039,12618036865012607426579),(1044,3547417),(1046,3416349),(1047,38365811920806453636391324482660539411576364630033),(1048,3547421),(1052,3547423),(1054,3252517),(1059,1783483730447679532),(1060,1819512527466643500),(1062,17046683689),(1066,3547447),(1067,67),(1069,14362288214),(1071,3252585),(1072,812120101569158100485778120709),(1076,3481929),(1079,16711753921),(1082,126035018231867610875183154),(1086,262470492148165809933201719312),(1092,3514709),(1094,108203214782563847118823462),(1108,3514721),(1115,3449189),(1116,3481957),(1119,3383655),(1121,3449191),(1122,3481959),(1134,13208332683068834390057),(1136,616563056453364185377967079556),(1137,77078319204407881946759340),(1138,9408956492909435781240),(1142,38388007003775639376035900),(1143,316949224343209240451831373846),(1176,138552828133500),(1194,12618144956902162350105),(1200,38388006895649661806395414),(1283,102762421323925919114084425),(1303,138553766912117),(1305,74961702855364405498650744),(1308,7563957791726800871560),(1309,1148538315932745878),(1310,139101979811997),(1311,389300641935232441916208542080267184160785),(1362,14020097521899533074524),(1371,32039670540121858879045636),(1372,115457138711705835902058558),(1373,14093889002893778599967),(1375,126035239624313445773123661),(1378,3416421),(1380,3383639),(1382,1720444885033295903),(1383,3416445),(1385,106692426510490925729153116),(1386,21270183535851542844599138460688384032),(1387,2596457951153199336783898911285280),(1394,3383679),(1395,3137917),(1405,108203214782563847118823494),(1408,977347095474798616),(1410,38388007003775639510253630),(1411,107598678045244540498288645),(1413,9150310206077084893214),(1419,15033376864),(1420,21270224100671354684636769964616515616),(1423,103367511418528140332621849),(1426,3416405),(1427,16644833376),(1437,1720444885033271361),(1444,139104060145843),(1447,262470492037476332793191841836),(1448,136905574064343),(1449,9002983995448989761608),(1450,13208364209366677250121),(1451,21269757543345609902387198359876403208),(1463,8560262140434176327816),(1465,139101979771037),(1472,3449209),(1479,140204444647640),(1488,2231322579063310946033274303594518),(1503,3449161),(1508,56494340006368608151984496294695583748),(1514,21270183535851542438757256940415844384),(1518,139104932864213),(1521,1032474637598514425730978979908),(1522,38388006895682650980876319),(1523,3514711),(1526,31133566511758590756855849),(1533,127555160891473),(1534,1013431976714739913),(1549,106115489980583),(1550,9298230997419579277484),(1556,13208332683068834390054),(1559,864776896871931929),(1560,1121515609998917656),(1563,812120101569198641129231818822),(1572,2596388618048038957796489825615894),(1575,59489605733910268203474826212166672452),(1576,1116978477548609557),(1582,16711950537),(1589,871548476862227118710610698257),(1591,1013431976714756297),(1595,84630304899092368748363784),(1596,106115624075409),(1599,109959283679319),(1602,21103969179244283185913056284169977878),(1603,1117002664724062233),(1608,2596457945713033153018368516300877),(1615,21270102396309607776060446783033704480),(1616,314470321470415540720478142508),(1625,12885426217),(1638,316947712484877374873250537497),(1646,16643334168),(1652,103065649051647038205034588),(1662,62871263855894124295159943),(1667,1866199586675050474065357273464840),(1671,8781695141208057897161),(1673,16711868629),(1679,115457138711705835902189630),(1685,2576175539736011340464121482543136),(1687,871548477895258295988430045209),(1696,871548477969045275582340005917),(1697,871548477969045275582340440096),(1702,9150485859658302169097),(1710,9150589481488032718968),(1718,114852675792886372512522269),(1719,9150553421901131186296),(1730,107598678076773038438522948),(1735,9003002018100078477460),(1737,139650795937950),(1739,99135754568056224505602065),(1753,2596462899286689726949350430982182),(1759,604183655912936430039030988932),(1762,7707632599821125209436764418834501),(1764,74960817064825511073480744),(1767,74357129233564152391516306),(1769,17046683769),(1772,119688342092277903713206338),(1779,871548476862200095463847493649),(1795,21270000932261458332952081026183856148),(1807,102763306749625409193877529),(1809,107599010100150317097787465),(1810,1117002665260949529),(1811,1067478469435760772),(1812,108203214755541699263078479),(1813,103366958002694580072947734),(1818,102762421323925919113617413),(1819,123314344747336099095494722),(1830,12544222866020157857817),(1842,124825428261900238447108166),(1843,21270041497080665636292930020198055958),(1858,76472970796824789261975684),(1869,115457138711705834291388478),(1906,16644751479),(1908,38388007003775639107592223),(1910,314474552895283167754157989920),(1914,119860593524760),(1921,255046176938117856474140295190),(1935,16712015912),(1938,9298059812248247607377),(1946,262470492037476332790507159556),(1955,1117009261793714201),(1957,103367511432038389324652566),(2024,107598678058758090038738980),(2028,1572985),(2030,12885893144),(2052,16644571256),(2056,136352327729177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755181 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x28f406e82b71de9 0x1cc083817705d6 0x3760038935060e 0x1d42008a390725) (w 0xbac1d8891300e2 0x5dc0be818908a6 0x32c0b1832517ca 0x1d4449a80dd12b2)) (q (w 0xccc2c888570932 0x1c7c6874071800e 0x31c4ac86b1044e 0xc943ea864902ee) (w 0x152c0c1820d029e 0x16443a8805700e2 0xc42038c0070666 0x7dc3e8826f0a72))) (q (q (w 0x25645628ae50396 0x58c1b988eb11d2 0x1c40db89470f9a 0x1d4402b85910666) (w 0x1c6003894f10ae 0xbac06b80fd0339 0x50a06ec13100e6 0x347a083cd430b06)) (q (w 0x327c0d784530fde 0x100448986cb04ce 0x41c12289510762 0xdb417580d70d2e) (w 0x22fc57288a90f52 0xbe45678abf0692 0x23ac47488f10606 0x1d4402b877311da)))) (q (q (q (w 0x254c4a788570e56 0x41e00389350f0a 0x4c603681f10869 0x74421080290449) (w 0x1dbc0ba82b9039a 0x50e0f784648053 0x2b5445186051015 0x371424e414f8bae)) (q (w 0x3c20b1cb25159e 0x1c7414b84df021a 0x100a078c7090e3e 0x6bc03ec30300fa) (w 0xd440d089131bce 0x347c4a988570656 0x16340788d0f0d62 0x1d440a7857f0b06))) (q (q (w 0x1dbc32489350932 0x242c45181770762 0x253c3c280c702c6 0x43600380570e56) (w 0xd4403a80fd0499 0xa4086817d0d96 0xbac09881430482 0x374083864902ee)) (q (w 0x45424c89590196 0x35c08740dd800e 0x24dc083c2eb04ea 0xb1407e410d80e2) (w 0x9d4098824d039a 0x4341fd81f70396 0x24dc06e8071126e 0x74c04d811500e2))))) (q (q (q (q (w 0x152c0a9893481bb 0x72c0fb826b0a72 0x23ac4ac8b25158a 0x251c3e6837305ba) (w 0x1c449b80dd036e 0x26c08a8751129e 0x1c6168800703a6 0x7343548b4901ed)) (q (w 0x7dc0e58275049a 0x20607080808137 0x240e884670131 0x28f415b821105fe) (w 0xc1c03982eb01ae 0x1c458b4099800e 0x21f2038c85b059e 0x10dc34d8699147e))) (q (q (w 0x20e456781670f52 0x2584488890b0256 0x3e41998acd0266 0x1fa439787850b22) (w 0x357206ec54f0322 0x37240eb834116de 0x28c15040f78546 0x28e6b780f701ca)) (q (w 0x66c4bc80dd132e 0x2a545518a4301ae 0x75428284e1155a 0x1ecc71282a3091a) (w 0x74c0038a8912ae 0x255c166807114f6 0x74421340dd80e2 0x8cc14e827d02ba)))) (q (q (q (w 0x14e42a48a6b01d6 0xccc4b08325024a 0x255c0c3859101f2 0x3de00382690eba) (w 0x2a2407b80b1132d 0x35c05140b1955a 0x12340ea82a30a1a 0x1a6456983348147)) (q (w 0xac401840f78e5e 0xd4442481a101a2 0xcbc198869b1052 0xc9456a88ad0656) (w 0x1e145518a4301fe 0x1d743f48a950e5e 0xcc2a789570322 0x5cc67e40d1800e))) (q (q (w 0x4362298461125e 0x160c0b882451539 0x2a8c52180d10afe 0x6442a78a5b01ee) (w 0x2a543c287e912ae 0x19742e140d1800e 0xeec0b881f10afe 0x344324864d153a)) (q (w 0xc0c17c88bf15ca 0x43435c84911142 0x1cbc3c2830f0272 0x6443ae87e9152a) (w 0x296c246854f12ae 0x35bc0bc40d1800e 0x24bc0d080a10042 0xce422984610afe)))))) (q (q (q (q (q (w 0x9040aa849117aa 0x28c52d80d105ea 0x1fa454a872f0f0a 0x255c0c883ad05d6) (w 0x2a2405889790a9e 0x48a010c007155a 0x407a892f00aa 0x21244238e3508f6)) (q (w 0xcc44148b250dc2 0x1a6c35886fd065e 0xc9445688a30d2e 0x3fc776852d1c0e) (w 0x1cbc3c28aa31486 0x6443ae87e9152a 0xfb2000c0070a9e 0xecc098822d09a6))) (q (q (w 0x35c175800300da 0x1bf43334055800e 0xa2050c6991922 0x1dbc1d88d0f01e2) (w 0x347c35a86b1153a 0x2a8c52181af169e 0x1822014c0d70eba 0x1ec45b8697032a)) (q (w 0x100c47f86e10bee 0xbe46b686b10722 0x6bc0148d1f0426 0x376443e883d00fa) (w 0x1f1c22980550142 0x1cbc3c28aa31486 0xeb43ae87e9152a 0x15fc1e2854f0322)))) (q (q (q (w 0x35c000858d0b06 0xbac4bc8a6b18a2 0x2f22050c00712ae 0xbe459280290066) (w 0xde41bd88a30606 0x2846668d2f0922 0x2a5439787851546 0x153c0c883ad0fd2)) (q (w 0x42c685830afe 0x25e45358c5101ae 0x286003895705d6 0x2d3c0d781e50579) (w 0x376418180f50e02 0x38d470f8bc91ada 0x2c945678abf0206 0x1cbc488890b10aa))) (q (q (w 0x160c2a7875d0fd2 0x33a472640a38b1a 0x153c39783790d32 0xaf403d80f481a3) (w 0xa1417c86290806 0x1540d780291a3e 0x1ae4231845300fa 0x58c32f884f1146)) (q (w 0x1d7439787c70142 0xf142a78191075a 0x376442f80a30afe 0x1fa4068881910fe) (w 0x16342c18a950f0a 0x29ac62880d70002 0x2a8c4ab82eb12f2 0x48a014c0071486))))) (q (q (q (q (w 0x2ac03d882301ea 0x1244201810310fa 0x16346ec802905ea 0xf1406b80010b06) (w 0xbac3978aa31486 0x29ac0688c510322 0x255c3c287e912f2 0xc02000c007152a)) (q (w 0x32840378a9d1ade 0x6bc1a88d1f049a 0x1eb42bf869b05ea 0x3fc6a08d6d0f52) (w 0x68457288a31206 0x2c94444845308aa 0x4a4666892f1102 0x296c2938373070e))) (q (q (w 0x29ac62880d10002 0xeb40c8854f0042 0x290c17580b112f2 0x1cbc3c289571546) (w 0x2a2455687e9152a 0x37416680070eba 0x74c038895714f6 0x7dc18781c88003)) (q (w 0xb3454489570f66 0x4038895714f6 0x1934139402183a6 0x2a7456288bf10d2) (w 0x191c4118821104a 0x306c362870f0246 0xc6411d83bd0946 0x14e42a3853b1c6e)))) (q (q (q (w 0x1e744ab8aa31486 0xc8c0be87350396 0x7dc5b98009085e 0x1c54a8373056e) (w 0x19341af83d28053 0x20a41378bbf0246 0x175445688a3114a 0x255c01983b90052)) (q (w 0x24217832302fa 0x24bc23082b716e6 0x2a541b981f70aea 0x1c53d82bf14d6) (w 0x2404082da8013 0x353452d859101f2 0x4842ba8099132e 0x2a2415f83070eba))) (q (q (w 0x7dc038895714f6 0x260e980210002 0x1ac410e85390fa9 0x364c00f86e504a2) (w 0x1f1c06b807508f6 0x9d4195809b05d6 0x157c236809e8053 0x2ba037c11f0ae2)) (q (w 0x132412b8791047e 0x1ac0378319053e 0x72c09c8d930006 0x26c13a82eb03ee) (w 0x1ee063803080df 0x1b9c0e8825b02ad 0x11ec0d986e500aa 0x1f617580d700ea))))))) (q (q (q (q (q (q (w 0x4ac093845b1e69 0x175402c8061086e 0x228c091816702ca 0x222c59288291072) (w 0x3e403e8a5b0252 0x1bc535854b18a2 0xcac4cb81ad0b22 0x64413a809b0646)) (q (w 0x290c3e3800912f2 0x29ec5448a951546 0x40e9807112ae 0x255c16680070042) (w 0x3c7c0b5400180e2 0x8608880098002 0x31da02ccf1f0675 0x20a4152884701ea))) (q (q (w 0xbd418182f906ee 0x17742488b57115a 0xca4494846100ca 0x153c0c882fd131a) (w 0x1c54007803512de 0x193420d80590a3e 0x252c05483c50a0a 0x1dc40178a310042)) (q (w 0x29c43f4878514ee 0x29cc00082650e5e 0x2004c0070012 0xb1c00440219a26) (w 0x32a017c0091966 0x9bc11185390866 0x244c3068865158a 0x25442ba864f06e6)))) (q (q (q (w 0x6e40568949129e 0x1c13480a9078a 0x244a037c2cd006b 0x219449b860d0652) (w 0x1e143f4834905fa 0x1c2a5894f06e6 0x61406d8ab680e3 0x88c45d8889140e)) (q (w 0x114c22d86e30d2e 0xca449b85910baa 0x16c32089130d62 0x219446083710c1a) (w 0xd74137817d114a 0x25640fb83230472 0xdcc327895300e2 0x24d4003854b129e))) (q (q (w 0x6e4056894912a2 0xbc03780a9078a 0xb3400080090042 0xb3400440018012) (w 0x252a000c001129a 0x60008009059a 0x399a004c2cb1435 0x16243ad83250562)) (q (w 0x7d4105402189da 0x41437288e10512 0x114c48987bf04f6 0x175c2ed80e30a72) (w 0x25440c787f11142 0x1c541968b01026e 0xb0420d870f0e26 0x2b42c48f1f01de))))) (q (q (q (q (w 0x12fc0cc81bd0ee2 0xf7400382bf0002 0x12fc0e980bf12b2 0xb24160402f8002) (w 0xbe0e9802f1026 0xbc50a82c91291 0x425f81d3017e 0xaa42338204805f)) (q (w 0x9846df8263038a 0x4dc075828b0122 0x153c49a406f800e 0x253c0d1893480e3) (w 0x2cec4858acf000e 0x1bc03880010b12 0x1df4389879d0e2a 0x2542038c1bd1e3e))) (q (q (w 0x2cec038894f0032 0x1c05680010b12 0x6601781d31282 0x8dc18186b3035d) (w 0x2b5c2a78d2b077e 0x1d6c617896503ba 0x215c3f487850b12 0x286c3978a1f0202)) (q (w 0x1ba038c0070592 0x146c13b87130e2a 0x1c0a037cf1f037a 0x218474d82b50782) (w 0x2b14434890f1c46 0x7a4447889317ce 0xe6c781829512aa 0x1c40378a130c9a)))) (q (q (q (w 0x287c50e872f0bee 0xa6408082c91436 0x42c4875b0032 0x1e143ce81d3015a) (w 0x1c42b802f0fd2 0x1d6c00e89488033 0x5ba00ec0011282 0x28540528483023a)) (q (w 0x1d6c14c81010592 0x1fa43ce80010b12 0x6400e80070f3e 0x44c5124019805e) (w 0xb1c00c401d9446 0x164c1b083f6805f 0x3c0c5f38c37160e 0x78c46388631166))) (q (q (w 0x17dc2c488dd071e 0x1be1cd84eb0c9e 0x6600c802f1965 0x6b2017c23112ad) (w 0x162408383230052 0x117c55640298002 0xa44098802880e3 0xbac03881f70272)) (q (w 0xa640dd84bf0336 0xba014c001005e 0x640148091859a 0x3a1419f40298002) (w 0x265c07d82370a72 0x9d404d81910656 0xafc09c89790006 0x12fc03881f70226)))))) (q (q (q (q (q (w 0x244003802f0376 0xbc14c80290a4a 0xa60008019097e 0x34ac11e80750d95) (w 0x4c417882f50482 0x24d42a780c102ee 0x13b44a983470336 0x23a2048c0070e4e)) (q (w 0xe40da8b050ba6 0x1c9c0488947036e 0x1d6c4ab894f09da 0x7540dd83470b12) (w 0x1f4a048c00710ae 0x2c6434f82e50606 0x71c0678ad7064a 0x16243ad81910a9e))) (q (q (w 0x36fa04cc72f0f0a 0x744292809b8e42 0x8cc075819b001e 0x2a8c54a809912f2) (w 0x24414c810105a2 0x40dd84bf10ae 0x1c00c802903aa 0x3c0e8809a8053)) (q (w 0x1c0ea823301d6 0xb3466e80288123 0xb4453540298052 0xa40008069005e) (w 0x6740e6817480d3 0xfca040c2690102 0x11ec0d980b50056 0x5f404086cb00ea)))) (q (q (q (w 0x4c417d8021126e 0x19640bb81b705d6 0x13b424181170c92 0x255c4a789490196) (w 0x86003879d0376 0x40416880bb14d5 0xa640dd85890eb6 0xa429080690042)) (q (w 0x8600c8001097e 0x24dc78f81e30211 0x244c29c802705de 0x1fc44508c6b0bae) (w 0x24d40be83530656 0x66415f83230472 0x13ac2c484bf03ee 0x2e44a4894f028a))) (q (q (w 0x85c0854027800e 0x1bc1758f1f183a 0x1cbc34886b10d66 0x215c056802712b2) (w 0x253c0a2864d12a6 0xa92013c0a9000e 0x3c7c0fb82ef095a 0x2a5c014c0590836)) (q (w 0x2fec5d0402b800e 0xe6c2fb864d1892 0x1a62758a9f0316 0x1be17784ad044d) (w 0x6441948f251891 0x2a7c4bd80690736 0x3c7c38a800f00de 0x2b402c841b05d6))))) (q (q (q (q (w 0x162401584eb078a 0xb3401381010152 0x5a45d0402b804e 0x3c0c1758f1f00d3) (w 0xb341cd85f70c9a 0x12fc0cc8a97153e 0x1c08084eb015a 0x1d628f813c80df)) (q (w 0x162425f806f0056 0x2a40008027078a 0x19a015c0190042 0x13ac54789730736) (w 0x1a47814067800e 0x1c1cd85f70c9a 0x2a6c04c897480d3 0x1c54007806700d2))) (q (q (w 0x162402c82eb1e3e 0x1fa43ce84eb015a 0x9c08080a9059a 0x12fc015807510ae) (w 0x8401380a9078a 0x2a5a00cc0010032 0x860038a950af2 0xa2013c0190be1)) (q (w 0x25340138a19059a 0x404e8a891516 0x17c450c40278032 0x2c9a015c0190053) (w 0x5a461440678032 0x19341cd88bf0b0a 0xaa425d406f800e 0x114c1b682610dce)))) (q (q (q (w 0x48c1eb83d5018e 0x194037882110c6 0x263c194892b031a 0x1a4007859d12e2) (w 0xbac78f87130e2a 0x253408082cd00b2 0x9c3ce81d505c2 0x2a0c32680010736)) (q (w 0x2a400c8a81015a 0x9e003802b00ce 0xa2015c019162d 0x2b454180470152) (w 0x2534080802b1512 0x640138a631502 0x22000c0070002 0x1dc00380010016))) (q (q (w 0x2a5c003800114e6 0x2f743864009800e 0x2a5c00484bf0042 0x253a004c0070002) (w 0x2a5200cc2d1000e 0x29cc00080190642 0x94c60e4021800e 0x1f5c4b986b1034e)) (q (w 0x243c2ce8333045e 0x223c5f38991164a 0x286c715833705d6 0x299416481010906) (w 0x29544a784e10a32 0x7f462e8f1f0836 0x6454a80ad151e 0x1e743c280210eb6)))))))) (q (q (q (q (q (q (q (w 0x2600380010012 0x8623c80d702d9 0x9e0ac8d9306a5 0x1c24682811b9d) (w 0x9a41a783048053 0x29ea015c2eb034e 0x7e44174037806e 0xe541d8857f153a)) (q (w 0x1abc3498c6f081a 0x198c358892f0552 0x35c010807d004e 0x1d743ce87c705d6) (w 0x11e42888aa310ae 0x29ac18489790aaa 0x5444cb83330186 0x1f5a033c0070002))) (q (q (w 0x1be358857f15ca 0xac184865b14b5 0x7f4015823480eb 0xac0ad83e70002) (w 0x250203bc00103fa 0x1f600089590016 0x1e2c71381610dc5 0x7543e3843b0f92)) (q (w 0x1c00080c30a16 0x3f440d280388103 0x24345628b811186 0x1ac40df87cf1216) (w 0x177c2f386e3009a 0x15c31180810552 0x12340fe82eb0e52 0xc000812f0a16)))) (q (q (q (w 0x10400f4099800e 0x7e3b783f903e2 0xbc41a9809912a2 0x142c0fe8fdd05d6) (w 0x10600080c3128e 0x8a46d982b3147d 0x242c20686b11072 0x2aec77a825d1222)) (q (w 0x15fc2d285a1007e 0x7d40f6804d0412 0x215c0fe8dbf002a 0x754199895300ae) (w 0x30c2858281091a 0x1c2fb82410002 0x3b41ac83cc807f 0xfc001800503a2))) (q (q (w 0x142c49b81fd0c46 0x46a002c0010186 0xd2c002895107f2 0x6a448980410482) (w 0xccc3c2879d025e 0x7f41758027126e 0x1c3e38fdd0002 0x1f3c5738aa4800b)) (q (w 0x35c37386b10d2e 0x6c44a384790042 0xccc00289490382 0x3f7449b893505d6) (w 0x7f402b807d0f0a 0x2dc4ab87510002 0x3f42002c00900ee 0x2b144618031034a))))) (q (q (q (q (w 0x2444485890d1052 0x2014093814c8043 0x182414183770f4e 0x20b4562845d1fa2) (w 0x2d3a01fc5f70e5e 0x6043d3830300fe 0x3f4445e88bb1062 0xc439783c90796)) (q (w 0x23044468afb03ce 0x1f5c2cb803f1046 0xd1417180211a3e 0x1b8c0df86b104b2) (w 0xaa42f3842f009a 0x20429c86331466 0x5fc5218aa30c46 0x3e43ae807712f2))) (q (q (w 0x1f1c01389970666 0x2c556872f0f0a 0xd4c0ed892f025e 0xcc1648a2305d6) (w 0x4e40018dbf018e 0x123428581d503fa 0xe00380010186 0x4e4001801f0045)) (q (w 0x7f41648a2305d6 0x28fa001c0010a16 0x20e42a8801f8d36 0x15fc3e789111216) (w 0x389c37185eb0d62 0x10ec13c836d0f16 0x7543c285390aae 0x1c00080c30a16)))) (q (q (q (w 0x31c15783588043 0x15fc0c08c1d1b9e 0x347c55c859f0d62 0x241447c883115ca) (w 0x1cbc3c280210f5a 0x142c140848d03aa 0x8600380010186 0x17ac1b4806f1165)) (q (w 0xdb43c58e271b0a 0x14e43d2843b04f2 0x142c0ea872f0f0a 0x1c31180010186) (w 0x12dc2f383688067 0x6043d880c70d2e 0x1c0ea882d159e 0xaf412a80e6807f))) (q (q (w 0x9740f081ed0402 0x213c41981670126 0x1f2c3598c1d007e 0xccc00081fd0d62) (w 0x188c12181d50f0a 0x7d4026403f800e 0x1c5409b8dbf002a 0xa0424681d51b9e)) (q (w 0x7c6c24015800e 0x24444858839158a 0xccc019803f0fae 0x142c246872f0f0a) (w 0x7e000812f0186 0x7c37383f90045 0x9e4206836d1c4e 0x28cc0a385e30876)))))) (q (q (q (q (q (w 0x90c01080150afe 0xbd412081550696 0x4bc5a9892f0006 0x75428580c303b6) (w 0x25e40bf8a431546 0xccc07c875d00ee 0x9c0058aad132e 0x288c00081fd05d6)) (q (w 0xe00387c70592 0xd6c05982570481 0x48c0d48c7900a6 0x4a444588290062) (w 0x15540338a5b0356 0x2ab4001801718a2 0x3e4511800b05d6 0x5fc00081fd0592))) (q (q (w 0xb444cb807712f2 0x3f62001c009000a 0xcdc8048001066e 0xe18a80010006) (w 0x388c03287a70035 0x313c68f82230de6 0x2b9443488b90246 0x221c4148831117e)) (q (w 0x1274358888b1102 0x3542aa8333183a 0x2634336802702fe 0xac19b82eb12de) (w 0x29841648373142e 0x1d642fb84e10a32 0x28c453b826514a2 0x29d44a580370836)))) (q (q (q (w 0x6f45a88c5d1e3e 0x1f1c00180ad0ee2 0x1c00081fd0012 0xbac1d883c68007) (w 0x5dc061851108f2 0x19240fe89471fba 0xb4432b8001000e 0x4042002c0030012)) (q (w 0x31200ac00100ea 0x96409f835303ea 0x1e6c26881970442 0x1a4c63783fd0762) (w 0x5ec24a82a90d5e 0x11e402a821f0cc6 0x9c60e80c30a22 0x40fe82eb0f8e))) (q (q (w 0x389c3734017800e 0x18cc09b85e30876 0x1c0fe81d50052 0x15541b98d06803f) (w 0x25e45358f4718a2 0x84285801e8043 0x8940d481d91a9a 0x1dbc35e86bf008a)) (q (w 0x5c52d864d0046 0xbac5568027183a 0xb2407c8a230016 0x192400081fd0f8e) (w 0x544bc899702fe 0xcdc8084015800e 0x240028957002a 0x419080030002))))) (q (q (q (q (w 0x29d43268a50800b 0x1418a80ad18ba 0xe00080090006 0x1af402e81ff0dc1) (w 0x3a4130848f0552 0x8540bd80e50616 0x1e740ea84790a2e 0x8c44a481b702ee)) (q (w 0x160038649012e 0x12fc2e3801300e1 0x1abc31b8bfc8027 0x11e406b86e70552) (w 0x5600380010f8e 0x5e25f80cd0c29 0x180c50a82eb00d1 0x262c0238992803f))) (q (q (w 0x2c9415d87ea8047 0x101c46085550386 0xa646e804717da 0xacc15683a11851) (w 0xce24185f7008e 0x252201bc3470469 0xfe4a389510066 0x1e1439785190592)) (q (w 0x2b462e80170836 0xc3ad8009006e 0x52020c00103fa 0x1f1c19b82eb004e) (w 0x1e740ad80158002 0x40fe84bf005e 0xcdc7748936805f 0x7f47ec800518fe)))) (q (q (q (w 0x255c009802f0002 0x255c04b89490002 0x2c00840058002 0x2e2e38013003a) (w 0x218471183ff10e9 0x22cc15581e902be 0x3c0c14a888f10c6 0x19341cd836b088a)) (q (w 0x1e143ad84bf0bee 0x40455180090e5e 0xc2ce8a5b190e 0x20a403d81408023) (w 0x904112891103b2 0x6a435886bf0fae 0x2a741fc8045183a 0x321c2ce83330022))) (q (q (w 0x544bc8997004e 0x404015833705d6 0x1e743c282d11446 0x12fc3e381d50016) (w 0x215c00081fd0eb6 0x1c0018041000a 0x31442aa837c8017 0xb44535899709d2)) (q (w 0xcdc39783af0202 0xec24d89310056 0x242e380050016 0x7f4001875b097e) (w 0x2852002c0410002 0x2e25f80bd0066 0xccc3588c85003d 0x9c0118c1d0b3a))))))) (q (q (q (q (q (q (w 0x2c19b82eb0202 0x1cbc2708519007e 0x106c146879d0f0a 0x1dc462e8f1f002e) (w 0x7f40208005015a 0x1d6c00480010f8e 0x92000c0070006 0x44ad400386fe)) (q (w 0xdc0de83eb000b 0xfac54c40098592 0x2e0008007037a 0x2a345a8842314fd) (w 0x40de80ad1542 0x2e00581bd07d6 0xb4a008c1bd07d5 0x374c557401380e6))) (q (q (w 0x3f42fc40158002 0x80c178835300da 0x5e175894701ae 0x760cd85250121) (w 0x547ec82d1002d 0x92a00bc0010086 0x4e41a9806d01fa 0x296c17580d70406)) (q (w 0x5400480171446 0x250200fc0010086 0x24da011c2d10012 0x64c21589130342) (w 0x15c49a828f0a9e 0x404181350a06 0xe447888a905a2 0x149404880190cae)))) (q (q (q (w 0x4d4089802308be 0x15c04185031dca 0x41e285c7002a 0x1c6c0e683568033) (w 0x3e00782690466 0xcf40f5815906a5 0x22c472402385d6 0x12451d8553015e)) (q (w 0x8940cf804f0096 0xbac09c82d500d6 0x288c06f85fd06aa 0x543b681d50012) (w 0x142012c007091a 0x1334267806b03da 0xaa46c7830d04aa 0x4dc23b83691c4e))) (q (q (w 0xb7c18f871b11ca 0x9412081590d86 0xd540078023035a 0x46406f876d0bfa) (w 0x5414781d5091a 0x3e00380091446 0x3992012c29b04e9 0x218c22e88bf01b2)) (q (w 0x353423083d710ca 0x193428283c5125e 0x1c000839b152a 0x175422a8246804f) (w 0x57c46288a11c46 0x223c4498ac9158a 0x6844cb858b0f82 0x17dc326839b004e))))) (q (q (q (q (w 0x153c0be8505152a 0x4e2013c0070002 0x86c0ac81cd05b2 0x9c54e83f911c6) (w 0x744bc8025155a 0xa3c175800f14f6 0x2400c89571446 0xf142e38857002a)) (q (w 0x4021801f000e 0x91c2cd88ee801f 0x540fd801c8033 0x57c22e8018803b) (w 0x24dc48989510686 0x15c42b894f126a 0x22fc16880070002 0x93c3b988eb11d2))) (q (q (w 0x2c5c1248337011a 0x13c41e28ee500ae 0x400a8083026a 0x3f6422f801d000e) (w 0x4d40898a2f002e 0x3c02180150106 0xa00bc001000e 0x35c23c856d0b56)) (q (w 0x9428b80c303be 0xe00a80091446 0x1614732843d048d 0x41cd864d117e) (w 0x7a404a803c8033 0x91c1fb88c7100a 0x21841eb80c908ae 0x6441088630062)))) (q (q (q (w 0x24bc551815f08ba 0x2a543268d4d01f2 0x1c0008a5b0736 0x38a40f3820e8033) (w 0x2c7c40f8c2916aa 0x219444788c107ae 0x29ec149839b0032 0x296c6a682070c9a)) (q (w 0x2a742fb87610006 0xac0468b0b12f2 0x2a241478249039e 0x5c54a89571446) (w 0x215c02180150012 0xe0038001001e 0x34c007c1cd0495 0x35c10182d506a6))) (q (q (w 0x3451182eb01be 0x2400a80030932 0x24bc4328d96802f 0x2a24134857504de) (w 0x1c54a83730292 0x20fc3d381f28033 0x361471183130036 0x21a445c88a3189e)) (q (w 0x221c5928831117e 0x29c030888b1102 0x6b401081850276 0x3e400c8c5112f2) (w 0x15242fb87610c9a 0x2ab40be8a9d132e 0x9414780df0046 0x288c39a8a431546)))))) (q (q (q (q (q (w 0x244ab81491512 0x12640068a9506e6 0x296c0038003002a 0x5424c800d002e) (w 0x3840d640178006 0x73400981b302ea 0x80c1a9824b067a 0x288c175828f01ae)) (q (w 0x240018499001a 0x2140104013802a 0x2b2402981591e96 0x22041fc805f11c6) (w 0x296c0238a07153a 0xa3c175817d0026 0x255c0a48a23152a 0x2a242a484830012))) (q (q (w 0xc00a8499001a 0xb42208101000e 0x255c00b8ee514f6 0x540018499001a) (w 0x65c00783528027 0xbac06b84790406 0x345118013011a 0x5400480030932)) (q (w 0x296c6a68020801f 0xa3c58580f9001e 0x6340e785c7152a 0x25e44ab8249125e) (w 0x24511801303f6 0x540018499001a 0xfac5134003800e 0x40048003037a)))) (q (q (q (w 0x2443780028013 0x82c0f68254801b 0x164175835901a6 0x2400180ad1e3e) (w 0x3e0008a6f011e 0x340018f1f01e5 0x6f41f5800f0932 0x44001400d8006)) (q (w 0xc05480088023 0xd0c02389488027 0x252c0a2808706c6 0x345a8895b129e) (w 0x4c00181bd0012 0x3a004c001000e 0x6fc18d400f8022 0x342e3800a8023))) (q (q (w 0x3c00480130006 0xc9a004ccdd0007 0x1400487711602 0xa004c003059a) (w 0xb1c001400b859a 0xc000884c801b 0x4e1678002801f 0x42449b833d0111)) (q (w 0xa3c5c784e11862 0x2534174894103c6 0x253c0098957028a 0x3400781d50012) (w 0xb3400380010006 0x2c4a440098006 0x2600181fd0012 0x34659400b8932))))) (q (q (q (w 0x215c014400d8006 0xc004864f03c6 0x2a41668078801f 0x4005800d078a) (w 0x1b5410c40138006 0x230200ac47708da 0x1b0c320824104de 0xc00680090d62)) (q (w 0x2adc22d8418802f 0x6143d880db0296 0x24041b8805b140e 0x22ec45c88651112) (w 0x1cd411182f717c6 0xc004865b06e6 0x147406380108033 0x244c0d68397025a))) (q (q (w 0x1b8c229801500c6 0x24d400b80190d2e 0xa3c2d48035063a 0x6e41b9865b001e) (w 0x32c3b282c3028a 0xb5c03c894d128e 0x253c4a9800505ce 0xc004800d0026)) (q (w 0xb3400080070016 0x181fd0006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h76 h91 h120 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2755181 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3322,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1019,Z4042,Z1019,Z1019⟩,(R u101 Z1894 101),Z2547⟩,⟨⟨Z264,Z3707,Z264,Z264⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4133,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2064,(R u120 Z2692 120)⟩,⟨⟨(R u27 Z522 27),Z3877,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1519,Z2239,(R u57 Z2928 57)⟩,⟨⟨Z779,Z3963,Z779,Z779⟩,Z1750,Z2383,(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1066 85),Z4074,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1935 101),Z2593⟩,⟨⟨Z334,Z3758,Z334,Z334⟩,⟨(R Z1336 u92 92),Z4153,(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2141,(R u120 Z2790 120)⟩,⟨⟨(R u28 Z582 28),Z3904,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1544,(R Z2272 u76 76),(R u121 Z2944 121)⟩,⟨⟨Z811,Z3983,Z811,Z811⟩,Z1782,Z2409,Z3162⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z4092,Z1128,Z1128⟩,(R u101 Z1985 101),Z2643⟩,⟨⟨(R u65 Z440 65),Z3786,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u28 (R u27 Z1396 27) 28),Z2191,(R u120 Z2840 120)⟩,⟨⟨Z671,(R Z3925 u76 76),Z671,Z671⟩,Z1599,Z2335,(R u121 Z2976 121)⟩,⟨⟨Z898,Z4003,Z898,Z898⟩,Z1815,Z2431,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z156,Z3651,Z156,Z156⟩,⟨Z1214,Z4114,Z1214,Z1214⟩,Z2029,(R u120 Z2674 120)⟩,⟨⟨Z491,Z3835,Z491,Z491⟩,(R u28 Z1414 28),Z2223,(R u120 Z2908 120)⟩,⟨⟨Z724,Z3943,Z724,Z724⟩,(R u37 (R u1 Z1677 1) 37),Z2362,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z936,Z4024,Z936,Z936⟩,Z1853,Z2468,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3330,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1036 u92 92),Z4047,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1901 101),Z2563⟩,⟨⟨Z288,Z3713,Z288,Z288⟩,⟨(R u121 Z1268 121),Z4138,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2076 57),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u27 Z531 27),Z3881,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1529,Z2243,(R u121 Z2932 121)⟩,⟨⟨Z786,Z3969,Z786,Z786⟩,Z1755,Z2388,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1081 21),Z4079,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1939 101),Z2601⟩,⟨⟨Z360,Z3762,Z360,Z360⟩,⟨(R Z1340 u92 92),Z4160,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2147,(R u120 Z2794 120)⟩,⟨⟨Z621,Z3908,Z621,Z621⟩,Z1550,Z2276,(R u57 Z2948 57)⟩,⟨⟨Z823,Z3991,Z823,Z823⟩,Z1791,Z2415,Z3179⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1144 21),Z4100,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u101 Z1996 101),Z2647⟩,⟨⟨Z460,Z3792,Z460,Z460⟩,(R u28 (R u27 Z1400 27) 28),Z2195,Z2850⟩,⟨⟨Z683,(R Z3929 u76 76),Z683,Z683⟩,(R u28 Z1618 28),Z2341,(R u121 Z2980 121)⟩,⟨⟨Z903,Z4011,Z903,Z903⟩,Z1820,Z2438,Z3213⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,⟨(R u120 Z1218 120),Z4119,(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u120 Z2045 120),(R u120 Z2679 120)⟩,⟨⟨Z503,Z3858,Z503,Z503⟩,(R u85 Z1478 85),Z2227,(R u57 Z2914 57)⟩,⟨⟨Z751,Z3948,Z751,Z751⟩,(R u101 (R u65 Z1703 65) 101),Z2368,(R u121 Z3028 121)⟩,⟨⟨(R u27 Z956 27),Z4028,(R u27 Z956 27),(R u27 Z956 27)⟩,Z1865,Z2479,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u92 92),Z4066,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 Z1907 37),Z2579⟩,⟨⟨(R Z298 u69 69),Z3719,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1288,Z4142,Z1288,Z1288⟩,(R u121 Z2100 121),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3886,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1536,Z2254,(R u121 Z2936 121)⟩,⟨⟨Z790,Z3973,Z790,Z790⟩,Z1762,Z2392,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1103 85),Z4083,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1959 37),Z2615⟩,⟨⟨Z403,Z3774,Z403,Z403⟩,⟨(R u28 (R u27 Z1347 27) 28),Z4167,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,Z2161,Z2806⟩,⟨⟨Z645,Z3916,Z645,Z645⟩,(R u27 Z1571 27),(R u101 Z2304 101),(R u57 Z2952 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3995,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1799,Z2420,Z3183⟩⟩,⟨⟨⟨Z139,Z3577,Z139,Z139⟩,⟨(R u85 Z1166 85),Z4104,(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z2009,Z2655⟩,⟨⟨Z470,Z3816,Z470,Z470⟩,(R u28 (R u27 Z1404 27) 28),Z2214,(R u120 Z2888 120)⟩,⟨⟨Z698,(R Z3933 u76 76),Z698,Z698⟩,(R Z1653 u92 92),Z2346,(R u57 Z3000 57)⟩,⟨⟨Z923,Z4015,Z923,Z923⟩,Z1839,Z2451,Z3234⟩⟩,⟨⟨⟨Z180,Z3665,Z180,Z180⟩,⟨Z1222,Z4124,Z1222,Z1222⟩,(R u120 Z2049 120),(R u120 Z2684 120)⟩,⟨⟨(R Z507 u76 76),Z3863,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u85 Z1488 85),Z2231,(R u57 Z2919 57)⟩,⟨⟨Z756,Z3952,Z756,Z756⟩,Z1724,Z2372,Z3052⟩,⟨⟨Z972,Z4033,Z972,Z972⟩,Z1869,(R Z2485 u128 128),Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3408,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1061 85),Z4070,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1931,Z2589⟩,⟨⟨Z309,Z3735,Z309,Z309⟩,⟨Z1305,Z4147,Z1305,Z1305⟩,Z2117,Z2770⟩,⟨⟨(R u28 Z568 28),Z3899,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1540,Z2261,(R u121 Z2940 121)⟩,⟨⟨Z796,Z3979,Z796,Z796⟩,Z1771,Z2399,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1108 85),Z4087,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1969 37),Z2630⟩,⟨⟨(R u1 Z411 1),Z3780,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1355 27),Z2167,(R Z2830 u56 56)⟩,⟨⟨Z657,(R Z3920 u76 76),Z657,Z657⟩,Z1587,Z2329,(R u57 Z2956 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3999,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1809,Z2426,Z3204⟩⟩,⟨⟨⟨Z150,Z3613,Z150,Z150⟩,⟨(R u85 Z1170 85),Z4108,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2020,Z2662⟩,⟨⟨Z475,Z3824,Z475,Z475⟩,(R u28 Z1409 28),Z2219,(R u120 Z2897 120)⟩,⟨⟨Z718,(R Z3938 u76 76),Z718,Z718⟩,(R (R Z1657 u92 92) u128 128),Z2356,(R u57 Z3010 57)⟩,⟨⟨Z929,Z4020,Z929,Z929⟩,Z1844,Z2459,Z3252⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3672,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u120 Z1226 120),Z4128,(R u120 Z1226 120),(R u120 Z1226 120)⟩,(R u120 Z2054 120),Z2688⟩,⟨⟨(R u27 Z518 27),Z3873,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1510,Z2235,(R u57 Z2924 57)⟩,⟨⟨Z775,Z3958,Z775,Z775⟩,Z1729,Z2377,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u28 Z991 28),Z4038,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u101 Z1889 101),Z2511,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,Z4043,Z1021,Z1021⟩,(R u101 Z1895 101),Z2548⟩,⟨⟨(R Z270 u5 5),Z3708,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u57 Z1245 57),Z4134,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2067 57),Z2693⟩,⟨⟨Z525,Z3878,Z525,Z525⟩,Z1520,Z2240,(R u57 Z2929 57)⟩,⟨⟨Z781,Z3964,Z781,Z781⟩,Z1752,Z2385,Z3105⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1069 85),Z4076,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1936 101),Z2594⟩,⟨⟨Z343,Z3759,Z343,Z343⟩,⟨(R Z1337 u92 92),Z4156,(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2142,(R u120 Z2791 120)⟩,⟨⟨Z587,Z3905,Z587,Z587⟩,Z1545,(R Z2273 u76 76),(R u121 Z2945 121)⟩,⟨⟨Z813,Z3984,Z813,Z813⟩,Z1785,Z2411,Z3166⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,Z4097,Z1129,Z1129⟩,(R u101 Z1986 101),Z2644⟩,⟨⟨(R u65 Z443 65),Z3787,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u28 (R u27 Z1397 27) 28),Z2192,(R u120 Z2841 120)⟩,⟨⟨Z674,(R Z3926 u76 76),Z674,Z674⟩,(R Z1600 u91 91),Z2336,(R u121 Z2977 121)⟩,⟨⟨Z899,Z4004,Z899,Z899⟩,Z1817,Z2433,Z3209⟩⟩,⟨⟨⟨Z158,Z3652,Z158,Z158⟩,⟨(R u120 Z1215 120),Z4115,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R Z2034 u56 56),Z2675⟩,⟨⟨Z492,Z3837,Z492,Z492⟩,Z1447,Z2224,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z727,Z3944,Z727,Z727⟩,(R u37 (R u1 Z1678 1) 37),Z2365,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 Z945 27),Z4025,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1855,Z2470,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u92 92),Z4048,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),Z2565⟩,⟨⟨Z289,Z3715,Z289,Z289⟩,⟨(R u121 Z1271 121),Z4139,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2080 57),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u27 Z532 27),Z3882,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1530,Z2250,(R u121 Z2933 121)⟩,⟨⟨Z787,Z3970,Z787,Z787⟩,Z1758,Z2389,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1083 21),Z4080,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1940 101),Z2604⟩,⟨⟨Z366,Z3763,Z366,Z366⟩,⟨(R u28 (R u27 Z1343 27) 28),Z4161,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,Z2154,(R u120 Z2795 120)⟩,⟨⟨Z622,Z3909,Z622,Z622⟩,Z1553,(R u37 Z2285 37),(R u57 Z2949 57)⟩,⟨⟨(R Z824 u76 76),Z3992,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1796,Z2416,Z3180⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1156 85),Z4101,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1997 101),Z2649⟩,⟨⟨Z463,Z3795,Z463,Z463⟩,(R u28 (R u27 Z1401 27) 28),Z2196,Z2852⟩,⟨⟨Z688,(R Z3930 u76 76),Z688,Z688⟩,Z1635,Z2342,(R u121 Z2981 121)⟩,⟨⟨Z904,Z4012,Z904,Z904⟩,Z1823,Z2441,Z3219⟩⟩,⟨⟨⟨Z173,Z3658,Z173,Z173⟩,⟨Z1219,Z4121,Z1219,Z1219⟩,Z2046,(R u120 Z2680 120)⟩,⟨⟨Z504,Z3859,Z504,Z504⟩,(R u85 Z1481 85),Z2228,(R u57 Z2915 57)⟩,⟨⟨Z752,Z3949,Z752,Z752⟩,(R u101 (R u65 Z1704 65) 101),Z2369,(R u121 Z3036 121)⟩,⟨⟨Z959,Z4029,Z959,Z959⟩,Z1866,(R Z2482 u128 128),Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1050 21),Z4067,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1908 37),Z2580⟩,⟨⟨Z300,Z3721,Z300,Z300⟩,⟨Z1294,Z4143,Z1294,Z1294⟩,(R u121 Z2102 121),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z3895 u76 76),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,Z1537,Z2255,(R u121 Z2937 121)⟩,⟨⟨Z792,Z3974,Z792,Z792⟩,Z1763,Z2394,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z88,Z3462,Z88,Z88⟩,⟨(R u85 Z1104 85),Z4084,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1960 37),Z2616⟩,⟨⟨Z404,Z3775,Z404,Z404⟩,(R u28 (R u27 Z1349 27) 28),Z2164,Z2823⟩,⟨⟨Z647,Z3917,Z647,Z647⟩,(R u27 Z1572 27),(R u101 Z2310 101),(R u57 Z2953 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z3996,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1800,Z2421,Z3184⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨(R u85 Z1167 85),Z4105,(R u85 Z1167 85),(R u85 Z1167 85)⟩,Z2011,Z2656⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,(R u28 Z1405 28),Z2215,(R u120 Z2889 120)⟩,⟨⟨Z700,(R Z3934 u76 76),Z700,Z700⟩,(R (R Z1654 u92 92) u128 128),Z2347,(R u57 Z3001 57)⟩,⟨⟨Z924,Z4016,Z924,Z924⟩,Z1840,Z2456,Z3235⟩⟩,⟨⟨⟨Z183,Z3666,Z183,Z183⟩,⟨(R u120 Z1223 120),Z4125,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u120 Z2051 120),(R u120 Z2685 120)⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,Z1496,Z2232,(R u57 Z2921 57)⟩,⟨⟨Z758,Z3953,Z758,Z758⟩,Z1726,Z2373,Z3073⟩,⟨⟨(R Z983 u91 91),Z4035,(R Z983 u91 91),(R Z983 u91 91)⟩,Z1870,(R Z2486 u128 128),Z3276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3410,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1062 85),Z4071,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1932 101),Z2590⟩,⟨⟨Z331,Z3737,Z331,Z331⟩,⟨Z1313,Z4148,Z1313,Z1313⟩,Z2138,Z2771⟩,⟨⟨(R u28 Z571 28),Z3900,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1541,Z2263,(R u121 Z2941 121)⟩,⟨⟨Z797,Z3980,Z797,Z797⟩,Z1773,Z2400,Z3155⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1109 85),Z4088,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1970 37),Z2639⟩,⟨⟨Z429,Z3782,Z429,Z429⟩,(R u27 Z1358 27),Z2168,(R u120 Z2837 120)⟩,⟨⟨Z660,(R Z3921 u76 76),Z660,Z660⟩,Z1588,Z2330,(R u121 Z2973 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4000,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1811,Z2427,(R Z3205 u128 128)⟩⟩,⟨⟨⟨Z151,Z3620,Z151,Z151⟩,⟨(R u85 Z1171 85),Z4111,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2022,Z2663⟩,⟨⟨Z477,Z3825,Z477,Z477⟩,(R u28 Z1410 28),Z2220,(R u120 Z2901 120)⟩,⟨⟨Z720,(R Z3939 u76 76),Z720,Z720⟩,(R (R Z1658 u92 92) u128 128),Z2358,(R u57 Z3011 57)⟩,⟨⟨Z930,Z4021,Z930,Z930⟩,Z1846,Z2460,Z3257⟩⟩,⟨⟨⟨Z258,Z3677,Z258,Z258⟩,⟨(R u120 Z1227 120),Z4130,(R u120 Z1227 120),(R u120 Z1227 120)⟩,(R u120 Z2056 120),Z2689⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,Z1513,Z2236,(R u57 Z2925 57)⟩,⟨⟨Z776,Z3959,Z776,Z776⟩,Z1732,Z2379,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z992,Z4039,Z992,Z992⟩,(R u101 Z1890 101),(R u121 Z2516 121),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z4044,Z1027,Z1027⟩,(R u101 Z1896 101),Z2553⟩,⟨⟨Z284,Z3710,Z284,Z284⟩,⟨(R u57 (R u27 Z1248 27) 57),Z4135,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u57 Z2070 57),Z2697⟩,⟨⟨(R u27 Z528 27),Z3879,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1521,Z2241,(R u121 Z2930 121)⟩,⟨⟨Z782,Z3966,Z782,Z782⟩,Z1753,Z2386,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4077,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1937 101),Z2598⟩,⟨⟨(R Z352 u69 69),Z3760,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1338 u92 92),Z4157,(R Z1338 u92 92),(R Z1338 u92 92)⟩,Z2143,(R u120 Z2792 120)⟩,⟨⟨Z618,Z3906,Z618,Z618⟩,Z1546,(R Z2274 u76 76),Z2946⟩,⟨⟨Z817,Z3987,Z817,Z817⟩,Z1787,Z2413,Z3172⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1140 21),Z4098,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1987 101),Z2645⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,(R u28 (R u27 Z1398 27) 28),Z2193,(R u120 Z2842 120)⟩,⟨⟨Z677,(R Z3927 u76 76),Z677,Z677⟩,(R Z1605 u91 91),Z2339,(R u121 Z2978 121)⟩,⟨⟨Z901,Z4007,Z901,Z901⟩,Z1818,Z2434,(R Z3210 u128 128)⟩⟩,⟨⟨⟨Z159,Z3653,Z159,Z159⟩,⟨Z1216,Z4116,Z1216,Z1216⟩,Z2042,Z2676⟩,⟨⟨Z495,Z3840,Z495,Z495⟩,(R u21 Z1449 21),Z2225,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z747,Z3946,Z747,Z747⟩,(R u101 (R u65 Z1692 65) 101),Z2366,(R u121 Z3026 121)⟩,⟨⟨(R u27 Z953 27),Z4026,(R u27 Z953 27),(R u27 Z953 27)⟩,Z1859,Z2474,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1039 u92 92),Z4049,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1905,Z2566⟩,⟨⟨(R Z295 u69 69),Z3716,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1280 121),Z4140,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2093 121),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z551,Z3883,Z551,Z551⟩,Z1532,Z2251,(R u121 Z2934 121)⟩,⟨⟨Z788,Z3971,Z788,Z788⟩,Z1760,Z2390,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1085 21),Z4081,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1941 101),Z2606⟩,⟨⟨Z397,Z3764,Z397,Z397⟩,⟨(R u28 (R u27 Z1344 27) 28),Z4165,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,Z2156,Z2797⟩,⟨⟨Z634,Z3910,Z634,Z634⟩,(R u27 Z1560 27),(R u37 Z2291 37),(R u57 Z2950 57)⟩,⟨⟨(R Z825 u76 76),Z3993,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1797,Z2417,Z3181⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1157 85),Z4102,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1998 101),Z2650⟩,⟨⟨Z466,Z3810,Z466,Z466⟩,(R u28 (R u27 Z1402 27) 28),Z2201,Z2858⟩,⟨⟨Z694,(R Z3931 u76 76),Z694,Z694⟩,Z1640,Z2343,(R u121 Z2982 121)⟩,⟨⟨Z920,Z4013,Z920,Z920⟩,Z1828,Z2443,Z3232⟩⟩,⟨⟨⟨Z177,Z3661,Z177,Z177⟩,⟨Z1220,Z4122,Z1220,Z1220⟩,(R u120 Z2047 120),Z2682⟩,⟨⟨Z505,Z3860,Z505,Z505⟩,(R u85 Z1482 85),Z2229,(R u57 Z2916 57)⟩,⟨⟨Z753,Z3950,Z753,Z753⟩,Z1712,Z2370,(R u121 Z3037 121)⟩,⟨⟨Z968,Z4031,Z968,Z968⟩,Z1867,Z2483,Z3270⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3347,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4068,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1913 37),Z2583⟩,⟨⟨Z305,Z3722,Z305,Z305⟩,⟨Z1296,Z4145,Z1296,Z1296⟩,(R u121 Z2106 121),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z3896,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,Z1538,Z2257,(R u121 Z2938 121)⟩,⟨⟨Z793,Z3975,Z793,Z793⟩,Z1765,Z2395,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1106 85),Z4085,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1961 37),Z2618⟩,⟨⟨Z405,Z3776,Z405,Z405⟩,(R u27 Z1352 27),Z2165,Z2824⟩,⟨⟨Z651,(R Z3918 u76 76),Z651,Z651⟩,Z1582,(R u101 Z2317 101),(R u57 Z2954 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z3997,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1801,Z2424,Z3194⟩⟩,⟨⟨⟨Z146,Z3579,Z146,Z146⟩,⟨(R u85 Z1168 85),Z4106,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z2016,Z2657⟩,⟨⟨Z472,Z3821,Z472,Z472⟩,(R u28 Z1406 28),Z2217,(R u120 Z2891 120)⟩,⟨⟨Z701,(R Z3935 u76 76),Z701,Z701⟩,(R (R Z1655 u92 92) u128 128),Z2348,(R u57 Z3002 57)⟩,⟨⟨Z925,Z4017,Z925,Z925⟩,Z1842,Z2457,Z3236⟩⟩,⟨⟨⟨Z186,Z3668,Z186,Z186⟩,⟨(R u120 Z1224 120),Z4126,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2052,(R u120 Z2686 120)⟩,⟨⟨(R u27 Z515 27),Z3866,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1500,Z2233,(R u57 Z2922 57)⟩,⟨⟨Z773,Z3954,Z773,Z773⟩,Z1727,Z2374,Z3086⟩,⟨⟨(R Z988 u91 91),Z4036,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u37 Z1873 37),(R Z2487 u128 128),Z3277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1064 85),Z4072,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1933 101),Z2591⟩,⟨⟨Z332,Z3739,Z332,Z332⟩,⟨Z1331,Z4151,Z1331,Z1331⟩,Z2139,(R Z2776 u56 56)⟩,⟨⟨(R u28 Z577 28),Z3901,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1542,Z2266,(R u121 Z2942 121)⟩,⟨⟨Z806,Z3981,Z806,Z806⟩,Z1774,Z2401,Z3158⟩⟩,⟨⟨⟨Z113,Z3491,Z113,Z113⟩,⟨(R u85 Z1111 85),Z4089,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1972 37),Z2641⟩,⟨⟨(R u65 Z434 65),Z3783,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1367 27),Z2169,(R u120 Z2838 120)⟩,⟨⟨(R Z665 u69 69),(R Z3922 u76 76),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1589,Z2332,(R u121 Z2974 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4001,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1813,Z2428,(R Z3206 u128 128)⟩⟩,⟨⟨⟨Z152,Z3635,Z152,Z152⟩,⟨Z1180,Z4112,Z1180,Z1180⟩,Z2024,Z2667⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,(R u28 Z1411 28),Z2221,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z722,Z3940,Z722,Z722⟩,(R u37 (R u1 Z1666 1) 37),Z2359,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z932,Z4022,Z932,Z932⟩,Z1848,Z2461,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z261,Z3689,Z261,Z261⟩,⟨(R u120 Z1228 120),Z4131,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u120 Z2057 120),(R u120 Z2690 120)⟩,⟨⟨(R u27 Z520 27),Z3875,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1515,Z2237,(R u57 Z2926 57)⟩,⟨⟨Z777,Z3960,Z777,Z777⟩,Z1735,Z2380,(R Z3102 u92 92)⟩,⟨⟨(R u28 Z997 28),Z4040,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u101 Z1891 101),Z2537,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,Z4045,Z1031,Z1031⟩,(R u101 Z1898 101),Z2562⟩,⟨⟨Z285,Z3712,Z285,Z285⟩,⟨(R u57 (R u27 Z1251 27) 57),Z4136,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,(R u57 Z2074 57),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u27 Z529 27),Z3880,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1527,Z2242,(R u121 Z2931 121)⟩,⟨⟨Z784,Z3968,Z784,Z784⟩,Z1754,Z2387,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z4078,Z1076,Z1076⟩,(R u101 Z1938 101),Z2600⟩,⟨⟨Z353,Z3761,Z353,Z353⟩,⟨Z1339,Z4158,Z1339,Z1339⟩,Z2144,(R u120 Z2793 120)⟩,⟨⟨Z619,Z3907,Z619,Z619⟩,Z1547,(R Z2275 u76 76),(R u57 Z2947 57)⟩,⟨⟨Z819,Z3988,Z819,Z819⟩,Z1788,Z2414,Z3173⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1142 21),Z4099,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 Z1995 101),Z2646⟩,⟨⟨Z459,Z3791,Z459,Z459⟩,(R u28 (R u27 Z1399 27) 28),Z2194,Z2849⟩,⟨⟨Z678,(R Z3928 u76 76),Z678,Z678⟩,Z1606,Z2340,(R u121 Z2979 121)⟩,⟨⟨Z902,Z4008,Z902,Z902⟩,Z1819,Z2435,Z3211⟩⟩,⟨⟨⟨Z160,Z3654,Z160,Z160⟩,⟨(R u120 Z1217 120),Z4117,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u120 Z2043 120),(R u120 Z2678 120)⟩,⟨⟨Z502,Z3854,Z502,Z502⟩,(R u85 Z1475 85),Z2226,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z749,Z3947,Z749,Z749⟩,(R u101 (R u65 Z1698 65) 101),Z2367,(R u121 Z3027 121)⟩,⟨⟨(R u27 Z954 27),Z4027,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1862,Z2476,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u92 92),Z4065,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u37 Z1906 37),Z2567⟩,⟨⟨(R Z296 u69 69),Z3718,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1282 u91 91),Z4141,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u121 Z2096 121),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z556,Z3885,Z556,Z556⟩,Z1533,Z2252,(R u121 Z2935 121)⟩,⟨⟨Z789,Z3972,Z789,Z789⟩,Z1761,Z2391,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1086 21),Z4082,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1958,Z2607⟩,⟨⟨Z402,Z3769,Z402,Z402⟩,⟨(R u28 (R u27 Z1346 27) 28),Z4166,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,Z2158,Z2804⟩,⟨⟨(R Z644 u5 5),Z3915,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u27 Z1566 27),Z2299,(R u57 Z2951 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3994,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1798,Z2418,Z3182⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1159 85),Z4103,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z2000 101),Z2651⟩,⟨⟨Z469,Z3813,Z469,Z469⟩,(R u28 (R u27 Z1403 27) 28),Z2203,(R u120 Z2886 120)⟩,⟨⟨Z697,(R Z3932 u76 76),Z697,Z697⟩,Z1646,Z2345,Z2999⟩,⟨⟨Z922,Z4014,Z922,Z922⟩,Z1831,Z2445,Z3233⟩⟩,⟨⟨⟨Z179,Z3663,Z179,Z179⟩,⟨(R u120 Z1221 120),Z4123,(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2048,Z2683⟩,⟨⟨(R Z506 u76 76),Z3861,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1484 85),Z2230,(R u57 Z2917 57)⟩,⟨⟨Z754,Z3951,Z754,Z754⟩,Z1723,Z2371,(R u121 Z3039 121)⟩,⟨⟨Z969,Z4032,Z969,Z969⟩,Z1868,(R Z2484 u128 128),Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3372,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1060 85),Z4069,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1915 37),Z2588⟩,⟨⟨Z308,Z3724,Z308,Z308⟩,⟨(R u28 Z1302 28),Z4146,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u121 Z2109 121),Z2753⟩,⟨⟨Z566,Z3897,Z566,Z566⟩,Z1539,Z2260,(R u121 Z2939 121)⟩,⟨⟨Z795,Z3978,Z795,Z795⟩,Z1770,Z2398,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1107 85),Z4086,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1962 37),Z2619⟩,⟨⟨(R u1 Z408 1),Z3778,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1353 27),Z2166,(R Z2829 u56 56)⟩,⟨⟨Z656,(R Z3919 u76 76),Z656,Z656⟩,Z1583,Z2325,(R u57 Z2955 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3998,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1808,Z2425,Z3201⟩⟩,⟨⟨⟨Z148,Z3598,Z148,Z148⟩,⟨(R u85 Z1169 85),Z4107,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z2018,Z2661⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,(R u28 Z1408 28),Z2218,(R u120 Z2892 120)⟩,⟨⟨Z710,(R Z3937 u76 76),Z710,Z710⟩,(R Z1656 u128 128),Z2349,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z927,Z4019,Z927,Z927⟩,Z1843,Z2458,Z3237⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3670,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1225,Z4127,Z1225,Z1225⟩,(R u120 Z2053 120),Z2687⟩,⟨⟨Z516,Z3868,Z516,Z516⟩,Z1504,Z2234,(R u57 Z2923 57)⟩,⟨⟨Z774,Z3955,Z774,Z774⟩,Z1728,Z2375,(R Z3099 u128 128)⟩,⟨⟨Z989,Z4037,Z989,Z989⟩,(R u37 (R Z1888 u5 5) 37),(R u57 Z2490 57),Z3280⟩⟩⟩,⟨⟨⟨⟨Z61,Z3415,Z61,Z61⟩,⟨(R u85 Z1065 85),Z4073,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1934 101),Z2592⟩,⟨⟨Z333,Z3756,Z333,Z333⟩,⟨(R Z1335 u92 92),Z4152,(R Z1335 u92 92),(R Z1335 u92 92)⟩,Z2140,(R Z2777 u56 56)⟩,⟨⟨(R u28 Z579 28),Z3903,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1543,(R Z2271 u76 76),(R u121 Z2943 121)⟩,⟨⟨Z807,Z3982,Z807,Z807⟩,Z1775,Z2402,Z3160⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1112 85),Z4090,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1974 37),Z2642⟩,⟨⟨(R u65 Z437 65),Z3784,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 (R u27 Z1395 27) 28),Z2170,(R u120 Z2839 120)⟩,⟨⟨(R Z668 u69 69),(R Z3923 u76 76),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1595,Z2333,(R u121 Z2975 121)⟩,⟨⟨Z883,Z4002,Z883,Z883⟩,Z1814,Z2430,(R Z3207 u128 128)⟩⟩,⟨⟨⟨Z154,Z3645,Z154,Z154⟩,⟨Z1213,Z4113,Z1213,Z1213⟩,Z2026,(R Z2672 u56 56)⟩,⟨⟨Z480,Z3833,Z480,Z480⟩,(R u28 Z1413 28),Z2222,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z723,Z3942,Z723,Z723⟩,(R u37 (R u1 Z1672 1) 37),Z2361,(R u57 Z3013 57)⟩,⟨⟨Z934,Z4023,Z934,Z934⟩,Z1851,Z2465,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z262,Z3690,Z262,Z262⟩,⟨Z1235,Z4132,Z1235,Z1235⟩,Z2059,(R u120 Z2691 120)⟩,⟨⟨Z521,Z3876,Z521,Z521⟩,Z1516,Z2238,(R u57 Z2927 57)⟩,⟨⟨Z778,Z3962,Z778,Z778⟩,Z1749,Z2382,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z1016,Z4041,Z1016,Z1016⟩,(R u101 Z1892 101),Z2541,Z3321⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
