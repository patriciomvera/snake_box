import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 17114325179) (lf 66528037642281) (lf 1335312)) (node (lf 117110136283283) (lf 99135754527527676485861384) (lf 140203773452495) (lf 15435874339)) (node (lf 127005875314855) (lf 131955422773452) (lf 17114833147) (lf 15302418532)) (node (lf 11879686313) (lf 69825498701915) (lf 3326251) (lf 16913358972))) (node (node (lf 11074117765) (lf 565315) (lf 136904835899593) (lf 245788)) (node (lf 118209782145171) (lf 1794253) (lf 132507192107185) (lf 109962437656616)) (node (lf 89464347826477860678582280) (lf 1761367) (lf 1153060609606910140) (lf 125357748158536)) (node (lf 846776247694688404) (lf 12986944728738600517712) (lf 3244363) (lf 846776247694688404))) (node (node (lf 7305658333200028598407) (lf 125908377247941) (lf 1958123) (lf 548894)) (node (lf 10551960982613777399830) (lf 15906611405) (lf 1859795) (lf 117659824472116)) (node (lf 1532077) (lf 66526426882133) (lf 9445881521099197104318) (lf 139652204838996)) (node (lf 66524279136297) (lf 1062975421309026468) (lf 3539297) (lf 66524279136297))) (node (node (lf 43432789811215) (lf 113812943986823) (lf 8855504637150434525356) (lf 12080930868)) (node (lf 99517413499013) (lf 8781650092566125265038) (lf 16712130775) (lf 125356540198966)) (node (lf 15906218125) (lf 16846119067) (lf 3350935) (lf 126459138850916)) (node (lf 68723570745373) (lf 62129454243941) (lf 3375481) (lf 68723570745373)))) (node (node (node (lf 1597573) (lf 140200551866551) (lf 136904835916005) (lf 548880)) (node (lf 117110136283269) (lf 128106595147913) (lf 9372026984762366017742) (lf 16107044899)) (node (lf 127005338427527) (lf 14698602707) (lf 17114816699) (lf 1925315)) (node (lf 1080961229026328744) (lf 69825498701903) (lf 3506487) (lf 138554572243056))) (node (node (lf 7231862348606289805445) (lf 1728707) (lf 136905372803241) (lf 14227767324)) (node (lf 1237129) (lf 1925327) (lf 9445818464107210014896) (lf 125355600674856)) (node (lf 128104447402149) (lf 1540279456911376406) (lf 2089087) (lf 136352864600136)) (node (lf 1396149973103861798) (lf 1585320401323098192) (lf 3359063) (lf 1396149973103861798))) (node (node (lf 11342520455) (lf 8412634141899923931268) (lf 68727060930661) (lf 14362001438)) (node (lf 319523) (lf 5436465223) (lf 1024121) (lf 12080472116)) (node (lf 1925295) (lf 53332287332425) (lf 141304359002353) (lf 15772336214)) (node (lf 4228358203) (lf 1612349146718330918) (lf 3457383) (lf 4228358203))) (node (node (lf 12013707411) (lf 127008023109831) (lf 69826572574823) (lf 1335363)) (node (lf 6641602578041397330052) (lf 62128917192783) (lf 17114783927) (lf 136351656640566)) (node (lf 11879702695) (lf 68725987057749) (lf 3383707) (lf 138553766936676)) (node (lf 139100906021045) (lf 62129454243913) (lf 3506553) (lf 139100906021045)))) (node (node (node (lf 1335443) (lf 1564849) (lf 132506789404873) (lf 14362001424)) (node (lf 47832446984211) (lf 936859236700815496) (lf 9372022478413690945710) (lf 16912449571)) (node (lf 8486285992611741450374) (lf 121510330785941) (lf 1711436585126035516) (lf 16644595832)) (node (lf 12550856883) (lf 69825364418591) (lf 3277117) (lf 139654889193596))) (node (node (lf 10134560903) (lf 42336097181701) (lf 9150666052579048063144) (lf 16107044892)) (node (lf 50029859676187) (lf 6241787981) (lf 9445818463007429755056) (lf 136350717116456)) (node (lf 792726454291169416) (lf 122609976533143) (lf 1720444884026638398) (lf 14227865684)) (node (lf 855784546461073558) (lf 13134568226422339960868) (lf 3539287) (lf 855784546461073558))) (node (node (lf 13490004101) (lf 47834058006599) (lf 132507057823949) (lf 1925150)) (node (lf 1859747) (lf 100949364644900102929432590) (lf 1024101) (lf 138550545711156)) (node (lf 4094042157) (lf 14967087323) (lf 141304224751857) (lf 139652339056726)) (node (lf 12819325083) (lf 131407143297191) (lf 3285391) (lf 12819325083))) (node (node (lf 14161207443) (lf 7896134315035445444742) (lf 110621361578709332567638062) (lf 14227767331)) (node (lf 1368103) (lf 53331750395921) (lf 2039929) (lf 13423370312)) (node (lf 16040583343) (lf 139103053766869) (lf 3211559) (lf 131956831289446)) (node (lf 139100905971885) (lf 57731273269289) (lf 3416479) (lf 139100905971885)))) (node (node (node (lf 4630618117) (lf 2105533) (lf 128108608430249) (lf 16107044880)) (node (lf 14429642899) (lf 1044949476249731208) (lf 13577312605488242360368) (lf 98967321215016)) (node (lf 31339370061863) (lf 120960574963860) (lf 141304224653501) (lf 17047249022)) (node (lf 103915996995749) (lf 139652943790294) (lf 3424585) (lf 103915996995749))) (node (node (lf 13355835527) (lf 125907840344261) (lf 9150666052578913616040) (lf 1335326)) (node (lf 119859250946194) (lf 14832771277) (lf 2023603) (lf 12080144436)) (node (lf 1044931881915941000) (lf 1108003719927611542) (lf 140204578824383) (lf 15772319828)) (node (lf 1107989974220062870) (lf 130307497435301) (lf 3440993) (lf 1107989974220062870))) (node (node (lf 24740957921293) (lf 98531217785703672605851654) (lf 132507057627309) (lf 17046683678)) (node (lf 125905692598437) (lf 14966972615) (lf 827445) (lf 109963377180726)) (node (lf 12684992677) (lf 14967070931) (lf 3227907) (lf 16107044960)) (node (lf 1548349) (lf 9076843046387410583718) (lf 3457393) (lf 1548349))) (node (node (lf 1220629) (lf 99135754527527676485877828) (lf 132507192058031) (lf 786467)) (node (lf 100617059377319) (lf 62128917192721) (lf 140754200477928) (lf 14362894422)) (node (lf 62125695639569) (lf 138553297944780) (lf 3195179) (lf 16107044971)) (node (lf 69823216705567) (lf 66527500738633) (lf 3473791) (lf 69823216705567))))) (node (node (node (node (lf 1106053) (lf 12819292335) (lf 62129453998121) (lf 11274616848)) (node (lf 12147925125) (lf 128106595147973) (lf 140203773452463) (lf 15436374118)) (node (lf 127004935774343) (lf 14430150867) (lf 16980599003) (lf 15435874371)) (node (lf 132503030833321) (lf 53332690001999) (lf 3359031) (lf 17046683755))) (node (node (lf 11074183301) (lf 581699) (lf 136904835899561) (lf 11274616860)) (node (lf 118209782145159) (lf 1925325) (lf 141303419347121) (lf 116559507521576)) (node (lf 89464347826477860678565896) (lf 52232641372183) (lf 1153060609606779068) (lf 126457259802696)) (node (lf 103366241058964) (lf 1585320401457348696) (lf 3293515) (lf 103366241058964))) (node (node (lf 1122313) (lf 125907840311429) (lf 1925347) (lf 1597470)) (node (lf 10551960982613777367054) (lf 15906480269) (lf 1859763) (lf 12080382004)) (node (lf 1925293) (lf 53332287348809) (lf 9445881518900173848766) (lf 14362083414)) (node (lf 66524279119913) (lf 1062977070777794724) (lf 3391845) (lf 66524279119913))) (node (node (lf 13825597574) (lf 127008023060679) (lf 9298240007368015970476) (lf 12214255651)) (node (lf 125906229502117) (lf 1712209) (lf 16712130743) (lf 126456051843126)) (node (lf 1433647) (lf 9224371956933029675162) (lf 3449251) (lf 15772450916)) (node (lf 11658900734477227884572) (lf 66527500755045) (lf 3424633) (lf 11658900734477227884572)))) (node (node (node (lf 1204359) (lf 140200551833775) (lf 128108608659657) (lf 1597456)) (node (lf 954862087049461892) (lf 128107132035269) (lf 9372026984762366017710) (lf 16107462768)) (node (lf 127005875298439) (lf 14430134419) (lf 16846119099) (lf 16107044931)) (node (lf 12282405043) (lf 69825498701855) (lf 3522871) (lf 139654083887216))) (node (node (lf 1105927) (lf 1859779) (lf 132506789159081) (lf 14362001436)) (node (lf 10067542152) (lf 1794243) (lf 8892402629997261095088) (lf 126455112319016)) (node (lf 128104984289447) (lf 12617996333166656798742) (lf 210015244632158) (lf 138551887888456)) (node (lf 1396149973103861782) (lf 15504023779) (lf 3424599) (lf 1396149973103861782))) (node (node (lf 13490004103) (lf 8412670170696942895236) (lf 68727060930637) (lf 786462)) (node (lf 1351843) (lf 6376005711) (lf 991333) (lf 15772057652)) (node (lf 1532067) (lf 66526963769429) (lf 17249067261) (lf 131955757547606)) (node (lf 12819341499) (lf 1612345848116068390) (lf 3506535) (lf 12819341499))) (node (node (lf 14161191059) (lf 118211393151111) (lf 62129856897071) (lf 1597603)) (node (lf 8412490009117514285188) (lf 53331750412305) (lf 16577781975) (lf 138550679928886)) (node (lf 16040468655) (lf 53332555767837) (lf 3391773) (lf 139653278580836)) (node (lf 12685058221) (lf 62129454243881) (lf 3539321) (lf 12685058221)))) (node (node (node (lf 1597587) (lf 2105535) (lf 132506789404841) (lf 786448)) (node (lf 47830836371463) (lf 8560226109437932765320) (lf 1974385) (lf 16912769148)) (node (lf 8486322021408760414342) (lf 117112149942421) (lf 141304224768189) (lf 16912449603)) (node (lf 12282388627) (lf 140202699612375) (lf 3547567) (lf 12282388627))) (node (node (lf 11208302727) (lf 55531042054213) (lf 8855486620552901755048) (lf 16643981340)) (node (lf 12483518610) (lf 7315529805) (lf 2056439) (lf 138549740404776)) (node (lf 1044931881915957412) (lf 1108007568553951430) (lf 1720444884026638398) (lf 125358553464916)) (node (lf 1107989974220161190) (lf 130307766132933) (lf 3318163) (lf 1107989974220161190))) (node (node (lf 110512261111941) (lf 56630151028807) (lf 132507057823917) (lf 16107044894)) (node (lf 1351717) (lf 14027448519) (lf 1024085) (lf 139650057355316)) (node (lf 7315365933) (lf 14832853203) (lf 17249050873) (lf 15301640288)) (node (lf 16845889723) (lf 9076870068535266394310) (lf 3342703) (lf 16845889723))) (node (node (lf 12013756563) (lf 8486430125394151096454) (lf 110621361574202983892762670) (lf 14228414548)) (node (lf 30239321546759) (lf 62128917192777) (lf 1693419987324829752) (lf 14227767363)) (node (lf 8781505959783715618958) (lf 139103053717709) (lf 3375401) (lf 136354877866086)) (node (lf 1564735) (lf 66528037642341) (lf 3359103) (lf 1564735)))) (node (node (node (lf 10000343173) (lf 2105521) (lf 136905372803301) (lf 16643981328)) (node (lf 12282159239) (lf 12175328519692063703106) (lf 13577312604388730732592) (lf 100066832859176)) (node (lf 31338833174537) (lf 117112082825364) (lf 141304224522429) (lf 116561655005256)) (node (lf 103366241173668) (lf 139652943790286) (lf 3457353) (lf 103366241173668))) (node (node (lf 11208417415) (lf 125908377215173) (lf 1925227) (lf 11274616862)) (node (lf 10478164980977407000588) (lf 15906513101) (lf 2056419) (lf 13087703092)) (node (lf 10994736881380318609442) (lf 1108007568553853078) (lf 9445881521099734106334) (lf 131955623329876)) (node (lf 9076653868811560468630) (lf 1062977070778040516) (lf 3473761) (lf 9076653868811560468630))) (node (node (lf 42333143965709) (lf 98531217821735768159698950) (lf 139104127590605) (lf 11274616867)) (node (lf 99517145063557) (lf 16040714439) (lf 696373) (lf 116560447045686)) (node (lf 11611185293) (lf 16846151899) (lf 3252619) (lf 16643981408)) (node (lf 33539064504349) (lf 9076870068535266164902) (lf 3482023) (lf 33539064504349))) (node (node (lf 29139004465157) (lf 99135164195684672269221896) (lf 140203907735759) (lf 1335392)) (node (lf 96218610196615) (lf 132505178595529) (lf 17181909238) (lf 786499)) (node (lf 11879702697) (lf 138553297895628) (lf 3244331) (lf 16108052592)) (node (lf 69823216672815) (lf 66527500738601) (lf 3506559) (lf 69823216672815))))) (node (node (node (node (lf 1204357) (lf 17114325175) (lf 66527500509225) (lf 12080021520)) (node (lf 14295408773) (lf 110514274869385) (lf 131407143362735) (lf 1925155)) (node (lf 100617059360903) (lf 14698586323) (lf 16980598971) (lf 15436636262)) (node (lf 16174686381) (lf 69825498701911) (lf 3424567) (lf 17047576702))) (node (node (lf 13221666949) (lf 1614019) (lf 128108474212521) (lf 12080021532)) (node (lf 963870385950048390) (lf 1695939) (lf 141303419314353) (lf 117659019165736)) (node (lf 97318121824421) (lf 1540282755513507910) (lf 1139548160517701820) (lf 15772221512)) (node (lf 1499191) (lf 1585320401457348688) (lf 3342667) (lf 1499191))) (node (node (lf 40134925950981) (lf 125908377182341) (lf 2056427) (lf 13422362654)) (node (lf 1335331) (lf 8707854109071898083468) (lf 1728691) (lf 125356405981236)) (node (lf 1433763) (lf 66526963769431) (lf 9408965512754617893054) (lf 125358687682646)) (node (lf 1405154423445291048) (lf 1892455) (lf 3359079) (lf 1405154423445291048))) (node (node (lf 10134659219) (lf 118210990497927) (lf 9298226494919463764140) (lf 12215148598)) (node (lf 125905692565637) (lf 53331750412361) (lf 17114783975) (lf 15772074038)) (node (lf 3154436111) (lf 1810525) (lf 3482023) (lf 131956697071716)) (node (lf 12685107381) (lf 57731273498697) (lf 3449251) (lf 12685107381)))) (node (node (node (lf 1335431) (lf 1144019321196298414) (lf 128108608659625) (lf 13422362640)) (node (lf 1237015) (lf 128106595131529) (lf 8855513644349823500462) (lf 16643981347)) (node (lf 6715398561535624495238) (lf 8043744303020015894674) (lf 9372081034554964132026) (lf 16107724912)) (node (lf 12550840499) (lf 69825364451415) (lf 3227961) (lf 138555109113976))) (node (node (lf 4764917767) (lf 1613893) (lf 136904835670185) (lf 15301640220)) (node (lf 17044376608787) (lf 1925339) (lf 9445818464107209818288) (lf 15771959336)) (node (lf 128104984289445) (lf 1540282755446259734) (lf 210015244632126) (lf 139651399532616)) (node (lf 1396146674501730326) (lf 8634112179769926238370) (lf 3473751) (lf 1396146674501730326))) (node (node (lf 110512261111943) (lf 8412670172895966150788) (lf 68727060930605) (lf 15301640222)) (node (lf 1368227) (lf 7449747535) (lf 991317) (lf 131953475846196)) (node (lf 1053944579064430754) (lf 66526963769417) (lf 17249067257) (lf 136353804124246)) (node (lf 12685107355) (lf 13208364209916567142438) (lf 3539303) (lf 12685107355))) (node (node (lf 10403111059) (lf 127007486173319) (lf 69826572574799) (lf 13422362659)) (node (lf 8412526037914533249156) (lf 53331750395977) (lf 16577781943) (lf 139650191573046)) (node (lf 12819226791) (lf 53332555702301) (lf 3522845) (lf 15435915366)) (node (lf 16980091061) (lf 66527500755017) (lf 3219847) (lf 16980091061)))) (node (node (node (lf 873787397950718084) (lf 1548465) (lf 136904835915977) (lf 15301640208)) (node (lf 47832447049751) (lf 1044945627757707400) (lf 13577312605488510992464) (lf 17046683683)) (node (lf 8486322024707295297670) (lf 121510330671253) (lf 139105067180221) (lf 16913031292)) (node (lf 6863008549520194945170) (lf 140202699579599) (lf 3227975) (lf 6863008549520194945170))) (node (node (lf 13355786375) (lf 55530236715013) (lf 9150634525732254580904) (lf 16912449564)) (node (lf 14631002258) (lf 6241755205) (lf 2023651) (lf 139649252048936)) (node (lf 1044928033423917192) (lf 999917328870719638) (lf 141304358756543) (lf 126458065109076)) (node (lf 1107989974220161174) (lf 130307766132901) (lf 3375457) (lf 1107989974220161174))) (node (node (lf 13490266249) (lf 56630687899719) (lf 139104396091597) (lf 16643981342)) (node (lf 99517413531813) (lf 14966989007) (lf 1024053) (lf 12214362166)) (node (lf 11879686309) (lf 16846135515) (lf 17249050865) (lf 15435874400)) (node (lf 16845856923) (lf 9076870068535266394278) (lf 3375473) (lf 16845856923))) (node (node (lf 14161240211) (lf 8486466157489704943750) (lf 140203907735783) (lf 14362001443)) (node (lf 56628540153895) (lf 53331750363153) (lf 141303956300009) (lf 14228676692)) (node (lf 1450033) (lf 121510666338508) (lf 3457321) (lf 138553901154406)) (node (lf 34638576148511) (lf 62129454227529) (lf 3383707) (lf 34638576148511)))) (node (node (node (lf 11074084997) (lf 140750240579760) (lf 132506789388489) (lf 16912449552)) (node (lf 14429642887) (lf 1695949) (lf 141303419363565) (lf 11274838056)) (node (lf 89464347826477860678582308) (lf 990909030104334484) (lf 139104127525053) (lf 117661166649416)) (node (lf 103366241173652) (lf 139652943757518) (lf 3490121) (lf 103366241173652))) (node (node (lf 13355901063) (lf 117111478853765) (lf 909419) (lf 12080021534)) (node (lf 10478164998020038606868) (lf 14832738501) (lf 2056403) (lf 109963242962996)) (node (lf 1433773) (lf 53332287348821) (lf 9445881521099734106302) (lf 136353669906516)) (node (lf 31339772813353) (lf 1062977070778040484) (lf 3490145) (lf 31339772813353))) (node (node (lf 13691617421) (lf 118211393167559) (lf 139104127590573) (lf 11275624488)) (node (lf 125906229469349) (lf 16040845519) (lf 17114800375) (lf 117659958689846)) (node (lf 15906218149) (lf 14967070875) (lf 3293443) (lf 16912449632)) (node (lf 33538661785629) (lf 9076870067985174806694) (lf 3506545) (lf 33538661785629))) (node (node (lf 12147925139) (lf 99135754527523827993837576) (lf 140203907735727) (lf 15301640227)) (node (lf 127005338443943) (lf 132505178579145) (lf 16712122600) (lf 1597536)) (node (lf 132503030849705) (lf 1826911) (lf 3260715) (lf 16643981419)) (node (lf 69823216672799) (lf 57731139051561) (lf 3539327) (lf 69823216672799))))) (node (node (node (node (lf 1335429) (lf 17114325167) (lf 132506789404901) (lf 12214255632)) (node (lf 14295670933) (lf 128107132035271) (lf 140203773255855) (lf 1925283)) (node (lf 127005875364007) (lf 14295916691) (lf 17114816731) (lf 1925187)) (node (lf 16174686377) (lf 53332690001951) (lf 3473719) (lf 136355548954736))) (node (node (lf 13221798021) (lf 1630403) (lf 136905372803273) (lf 13422362652)) (node (lf 1237141) (lf 1794255) (lf 9445818464107210014928) (lf 11275075624)) (node (lf 92919941079177) (lf 1540282755513507862) (lf 1153060608667254972) (lf 131954818023496)) (node (lf 34638441930775) (lf 1585320401457315920) (lf 3359055) (lf 34638441930775))) (node (node (lf 40134926016521) (lf 7822338331541218279556) (lf 1941613) (lf 14227767326)) (node (lf 303139) (lf 1695823) (lf 1126035161941164210) (lf 126455917625396)) (node (lf 1532079) (lf 66526426882121) (lf 141304359002361) (lf 126458199326806)) (node (lf 1405189058262892584) (lf 1612349146718330950) (lf 3424615) (lf 1405189058262892584))) (node (node (lf 10403094675) (lf 127007083520135) (lf 1957999) (lf 1597475)) (node (lf 125906229436549) (lf 62127843434569) (lf 17114783959) (lf 131953610063926)) (node (lf 7449468967) (lf 53332555816989) (lf 3547567) (lf 136354743648356)) (node (lf 16980091067) (lf 66528037642343) (lf 3473785) (lf 16980091067)))) (node (node (node (lf 1597575) (lf 1564861) (lf 136905372803303) (lf 14227767312)) (node (lf 47830836371475) (lf 1044949476249747652) (lf 9372026984762365821102) (lf 16644333688)) (node (lf 8486322024707362447522) (lf 1744981) (lf 2072701) (lf 16643981379)) (node (lf 12148170899) (lf 69825364418639) (lf 3309881) (lf 139654620758136))) (node (node (lf 9597689991) (lf 55530505183301) (lf 9150666052579048063176) (lf 15435874332)) (node (lf 32437673631771) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 131952670539816)) (node (lf 128104447385737) (lf 122609976631447) (lf 210015244501054) (lf 117661971955796)) (node (lf 1396149973036613654) (lf 1876069) (lf 3490135) (lf 1396149973036613654))) (node (node (lf 11342520453) (lf 1630279) (lf 139104396091621) (lf 15435874334)) (node (lf 1466531) (lf 5302181903) (lf 991285) (lf 136351522422836)) (node (lf 1417261) (lf 1794139) (lf 17249067249) (lf 138552827412566)) (node (lf 16845873339) (lf 128108608413863) (lf 3211631) (lf 16845873339))) (node (node (lf 12013723795) (lf 127008023044231) (lf 69826572574767) (lf 13423108168)) (node (lf 8412526040113556504708) (lf 62128917192781) (lf 16577650871) (lf 13422362691)) (node (lf 16040452263) (lf 68725987057693) (lf 3522847) (lf 15772467302)) (node (lf 16980091053) (lf 66527500754985) (lf 3391869) (lf 16980091053)))) (node (node (node (lf 1089541) (lf 17248526513) (lf 136904835915945) (lf 1925136)) (node (lf 12282159251) (lf 1044949476249747592) (lf 13577312605488510992432) (lf 17046986878)) (node (lf 1384489) (lf 120960574963908) (lf 141304224653533) (lf 17046683715)) (node (lf 1482805) (lf 122610177982670) (lf 3375433) (lf 1482805))) (node (node (lf 10134610055) (lf 117111747322053) (lf 9150666052579047833768) (lf 286750)) (node (lf 14631256219) (lf 14027432133) (lf 2023635) (lf 100067638165556)) (node (lf 1044931881915957384) (lf 1108007568553951382) (lf 140204578824415) (lf 14227955796)) (node (lf 1107986125593821334) (lf 128108474179749) (lf 3408225) (lf 1107986125593821334))) (node (node (lf 900812293645844612) (lf 47833655336967) (lf 139104396091565) (lf 16912449566)) (node (lf 95119098552453) (lf 16040730831) (lf 827477) (lf 13087719478)) (node (lf 15906250925) (lf 14832853147) (lf 17249018097) (lf 1925216)) (node (lf 9224227824150620029082) (lf 8781695141208057757862) (lf 3441009) (lf 9224227824150620029082))) (node (node (lf 7748434236364146507923) (lf 1646665) (lf 132507192058063) (lf 14362632278)) (node (lf 88859811084653856798556166) (lf 62127843385361) (lf 140754200477928) (lf 14362001475)) (node (lf 62125695688745) (lf 138553297944788) (lf 3522857) (lf 139653412798566)) (node (lf 69823216705591) (lf 62129454227497) (lf 3441023) (lf 69823216705591)))) (node (node (node (lf 13221568645) (lf 1597507) (lf 132506789388457) (lf 17046683664)) (node (lf 14429905047) (lf 1679555) (lf 132507192107217) (lf 13087604776)) (node (lf 89464347826474012186542088) (lf 120960574849172) (lf 1153060609606910172) (lf 13422559304)) (node (lf 99517749035156) (lf 12986944728738600517712) (lf 3195211) (lf 99517749035156))) (node (node (lf 13356032135) (lf 125907571875973) (lf 1941739) (lf 12214255646)) (node (lf 10478164998020038557708) (lf 15906480325) (lf 2056371) (lf 116560312827956)) (node (lf 1417379) (lf 48934106603593) (lf 9445881521099733975230) (lf 138552693194836)) (node (lf 66524279136309) (lf 1044961022799544484) (lf 3514795) (lf 66524279136309))) (node (node (lf 25840603766799) (lf 127007486189767) (lf 9298240007368016167084) (lf 12080021539)) (node (lf 125905424130181) (lf 14966972559) (lf 16712130791) (lf 12214599734)) (node (lf 15906349229) (lf 14698569883) (lf 3326211) (lf 17046683744)) (node (lf 68723570810909) (lf 1908841) (lf 3252619) (lf 68723570810909))) (node (node (lf 14295408787) (lf 99135754527527676485877768) (lf 132507191861423) (lf 15302156388)) (node (lf 100616656707719) (lf 114912791199944) (lf 17181909224) (lf 15301640259)) (node (lf 16174686383) (lf 53332690034775) (lf 3309867) (lf 16644923512)) (node (lf 12819325111) (lf 66528037642313) (lf 286736) (lf 12819325111))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e4e1a6834b0e35 0x1e5612a83430649 0x1e5e36e83450dbd 0x1e6639783450e61) (w 0x1e641a583410e85 0x6c425c81b88f33 0x6e60c581b48363 0x5323cdc1fd0a5d)) (q (w 0x170a100c201040e 0xe5419945c38be2 0x17d42d4479d89ce 0xf2a3d0c5970f3f) (w 0xcac2d685650b92 0x159612a83f101ea 0x1e6a2c1c5f50b05 0x17c42f747a38716))) (q (q (w 0x1e96234852c8bdf 0x1e9e25b84bd0a75 0xc6422780250491 0xc14281851f062e) (w 0x158c2fb852e8f53 0x12f418c45638b56 0x2540d547ab8a3e 0x1ebe280851e8f5b)) (q (w 0x17ca3d8c4e7066d 0x25419447b38bea 0x158e2b183268f6b 0x1ede19f80950722) (w 0xcd619a84b70675 0xcee044823d0635 0x1b34368844f0d89 0x1cfc22787328f73)))) (q (q (q (w 0x154c3ae47bb8e76 0x12cc28f47bd89fe 0x8ec06e83c28f7f 0x16dc2f8856a8f83) (w 0x14042a585228ad7 0x1f0e04383188be3 0x1e2a3e2c42d09fd 0x13fc26e872d084e)) (q (w 0x154c3c847c789f6 0x7b42f847c98a9a 0x1f362fa85b48f97 0x1f461d387cf8be6) (w 0x1e3a3e9c3e70931 0x1f263e4878d0a96 0x1f562e485db0b59 0x1f5e11d844f0775))) (q (q (w 0x16a23ecc4250775 0x1f6e19287cd8f9a 0xe942dec5bf0b79 0x98c19c47dd8bf6) (w 0x8de11b83168fbf 0xcd23f0c5010a41 0x109c27f47e384ca 0x189404386288fcb)) (q (w 0x1fa60c0814c8fcf 0x19cc39c82010e81 0x2ec2b583a88fd7 0x15ae22385248177) (w 0x1fb626e84e10ea1 0x1fbe35180870d31 0x1fc638d80870d79 0x1b6a3f9c5f50ba9))))) (q (q (q (q (w 0x13f23fac6b7010e 0x21c39e47f789c6 0x113c29347f98d9e 0x1ff604380aa8ff7) (w 0x1ffe36980870e81 0x200636680870e75 0xa6c2bf85b30b45 0x138427d48038276)) (q (w 0x201e07f81b6900b 0xc92404c4e309f5 0x10b427e42cf859e 0x20360c3821c9017) (w 0x148a407c2650029 0x15842c0481183da 0x138427e45818276 0x205618183189027))) (q (q (w 0x6c240bc4e90369 0x80410e481981fe 0x1e6a40dc1ed01aa 0x67240ec3a50f9e) (w 0xadc14b481f8316 0x1c4400a4821852a 0x8240a647118d1e 0x203e113880e8413)) (q (w 0x374411c1870271 0x32c0668134904b 0x178e2f285e2904f 0x6da414c5f50b89) (w 0x6d2415c4b7098a 0x113c254482d8426 0x15fe2bf813a905f 0x17ca418c4dd09f5)))) (q (q (q (w 0x14c43e985f38fe6 0x40c09b47d388d2 0xb6c24847f38832 0x60406a81389067) (w 0x15a42d48326906b 0xe9c2d4c5b50ad3 0x4da41cc345106f 0x2940a6803b02f6)) (q (w 0x20d4413806f031a 0x18e432180149077 0x199427781b68c87 0x20e241ec0cd019e) (w 0x61c09b4839870a 0x91418d483f8856 0x1cac1a4873e9083 0x211615f84629087))) (q (q (w 0x131a423c23b077d 0x17942d5450b8a16 0xc94424c5f70b57 0x16662f285989097) (w 0x213e13f884d8b72 0x140429d4851874e 0x17dc2f2858490a7 0x215629781a90b0b)) (q (w 0xeec1df815d08c5 0x7a40f8814c90af 0x216e1c2832490b3 0xef242ec45b0775) (w 0x1f3c297485f88b6 0x157e2b0855e90c3 0xefc0ab84a31089 0x128e06e83bd0272)))))) (q (q (q (q (q (w 0x17ec2b0c5bd073d 0x16ba422c7a30716 0x218e2c485af8b7e 0x532432c1f30a5d) (w 0x7f442a48678322 0x1f6c1d148698716 0x21b63e683a290d7 0x532437c8630655)) (q (w 0x218c0d645098a12 0x21c62df859c90c7 0x2439c2f9074d 0x8722acc55b0ab2) (w 0x11922adc16d02d2 0x21d625484af0576 0x6d2285c3090a15 0x219e066810710ce))) (q (q (w 0x15da43bc18b0335 0x159c2c545778ace 0x5322c5c1a90acf 0x155c366487981fa) (w 0x9fa43dc6c50892 0x21da43ec2f30806 0x21341d4487f81c6 0x220e17982789103)) (q (w 0xa6a2bdc57b0275 0x7940a645a18b42 0x17662ed85d8910b 0xea424d88878b76) (w 0x8cc1fa82789113 0x222e011819c87eb 0x166a446c1590339 0xbe4306459b8bb6)))) (q (q (q (w 0x11741de488f85e6 0x15d62ed85749123 0x1422449c8630651 0x21b442d4509888a) (w 0x140429e486d870a 0x225e12283be912b 0x1f3619587cd074d 0x1ad244cc245063d)) (q (w 0x131a44dc6a5070a 0x13f244ec3070326 0x22861e7889f89be 0x1eda451c36b10d9) (w 0xc0c19b47b783fa 0x22160f58884914b 0xef2453c4df09f1 0xc6a454c3bf057e))) (q (q (w 0xaec25448ab8606 0x135c36248ad895e 0x14841da819a915f 0x13fc27d84b30972) (w 0x62c44588769163 0x22ce234852a9117 0x2be05780b11005 0x14ac45ac5f30931)) (q (w 0x22e62f285f6916f 0x137c20483ab07b1 0x28418583389177 0x1e0444240a189de) (w 0x16fc2e548bd83da 0x22fe21084fc8b7f 0x66a2cec5bf0b39 0x16fe0a0818d01d6))))) (q (q (q (q (w 0x230601e803f036d 0x21dc03280230e21 0x123a461c18b033a 0xeac1ea48c585b6) (w 0x232620a84fc918f 0x171c24b85e50bad 0x232e0b681108baf 0x2336262882b036a)) (q (w 0x7dc0fd838d1005 0x14ac16582b3089a 0x17dc24c84970a5a 0x171c2fa85e50baa) (w 0x11a407a83cd0b8a 0xace2eb83c883ef 0x6dc0da88c11195 0xaca165c09f0672))) (q (q (w 0x1e6a159c4690892 0x161c0d7438d8722 0x17942fb8532892f 0x25424b45338b8e) (w 0x14cc1e4449783fa 0x1c822e2c1fd0722 0xedc0cf45d789a2 0x171a465c0870636)) (q (w 0x16b419248b99172 0x17262ed85c8919f 0x191a2edc4d10ed5 0x134436248d189a6) (w 0x20f246ac41b11a7 0xb2e165883d813e 0xf7202fc05f015d 0xc7a46bc467049e)))) (q (q (q (w 0x102427e48d986ca 0x103c27f48db89be 0x148c25f819c91bb 0x2386424832691bf) (w 0x238e27482050365 0x239600d801d0345 0x1fe2473c4c90e21 0x1dfa474c78d09a6)) (q (w 0xfbc39148eb8992 0x134c39e48ed880a 0x23c6227852091df 0x23ce39d84690e69) (w 0x1b9247ac4c90e9d 0xe3247bc77f0382 0x23e604a839111c2 0x1d9a47dc0870635))) (q (q (w 0x130c0cd48fd89a2 0xa02480c3bd11ff 0x130c0cf490385ee 0x241e27583dc920b) (w 0x14f2484c30311f5 0x157c000490b82d6 0x2fc02c80ae8abf 0x13941ea4059817a)) (q (w 0x101c27583d8817b 0x11c140490d8756 0x10041fd8764921f 0x244e08581b69223) (w 0x1ce248ac4c90f01 0x11a42e24917899a 0x1b9c04a86528b8b 0x1ede3db86549233))))))) (q (q (q (q (q (q (w 0x67a104c20b0411 0x5bc0d9420b81ce 0x6e40b681b69237 0x13b40dc416d8316) (w 0x2236446819e923b 0x247e00280030149 0x6e2490c1cf098d 0x9541e549238412)) (q (w 0x248e2748922924b 0x6e2493c15d0a4d 0x3aa494c20509d2 0x24ae0cf831b0476) (w 0x24b630e81790f11 0x24be30781790e75 0x171a498c03b0365 0x69441e49338bca))) (q (q (w 0x24d62668672907b 0x32c067819f010e 0x24e626486d0926f 0x24ee0f781e70299) (w 0xf4a49ec4db0d9d 0x13543c6493f8756 0x250e26d873c9283 0xc924a2c01f0635)) (q (w 0x164c2b7494784aa 0x1b3c0e086b68adf 0x70c0de86e89293 0x1b424a4c9491297) (w 0x17dc296494d89a6 0x1c9a2e3c5c70bca 0x1baa2f2c4050802 0x150a4a7c657012a)))) (q (q (q (w 0x1da22a0c5410966 0x2922a1c72b0466 0x3aa4a8c18b031e 0x254e065802102b6) (w 0x43a089c0cd0225 0x33c0ca410f819a 0x1436222850c832b 0x1222248c4410921)) (q (w 0x89c13a44898882 0x1236220848c84eb 0x9ca245c4410915 0x8ac1d64273844e) (w 0x9c61138270875b 0x932186c2290619 0x894123424d844a 0x9261128248848f))) (q (q (w 0x432125c2250495 0x33408a410d819a 0x4460668110822b 0x1182247c441091d) (w 0x10fc2314461887e 0x117e21f845e88c7 0x3aa232c43f08c9 0x32c07440eb8196)) (q (w 0x3b606580ec81d3 0x20ca077c0cb01dd 0x138c0dc48338882 0x255e27184f892ab) (w 0x672462c4411189 0x32407b49598972 0x96e111825a81ef 0x11c212cc22304b1))))) (q (q (q (q (w 0x10f42394471887a 0x1fce02687f288e7 0x2492464c4df1191 0x13b4433495b87ca) (w 0x16fe0a585be90cf 0x2332159c3e10565 0xaac3d448cd896e 0xb3e1c782ce8f53)) (q (w 0xb2a40dc0cb1035 0xfac0fb42cb834a 0x62ae800083ef 0x4ea2aec5790275) (w 0x167c14d413b8afa 0x15f62d1829a8af3 0xb4214dc5a50535 0x15b2168c5f50b4e))) (q (q (w 0x17b42ae456d8b26 0x15e62f685788abb 0x16522c6c5df0b19 0x174409d45938bbe) (w 0x62d980008277 0x522bec5b30af9 0xa9400a45958e12 0x8a61148014854b)) (q (w 0x52112c2250029 0x87c00a459f8cce 0x89e1138014843f 0x52115c22b0029) (w 0xaac00a429f853e 0x168e34f80148557 0x522d2c7010029 0x1bd400a45a78de2)))) (q (q (q (w 0x174638a80148b67 0x522efc7190029 0x1be400a45ed8e1a 0x199e36b80148beb) (w 0x5234fc7050029 0x1aec00a46d78dfa 0x5630580148d77 0xaba009c013055d)) (q (w 0x24157460b8cd6 0x3e00782ae8013 0x1652157c6870c15 0x3441d645958d0e) (w 0x167e062859e875b 0x8aa10fc669043d 0x19742d1422b81a2 0x169633f85a48b47))) (q (q (w 0x16ca2d3c66f0b4d 0x1a4c2e845b38ce6 0x177e34b85de8ba3 0x17d22f6c68b0bd9) (w 0x199433345f58cee 0x1996341869e8c17 0x1aea333c67b0dad 0x180400a466b8cc2)) (q (w 0x180643381b0802b 0x128a343c2a10f51 0x13bc16544a38846 0x1a7e0c5883a8597) (w 0x1aee20283fb0e41 0x67c446801d01d5 0x3c00987108daf 0x892378c77f0012)))))) (q (q (q (q (q (w 0x1c4237ac09b012e 0xf6237cc09b012e 0x1c0608086fd89da 0x2aa382c5670355) (w 0x1c3600f8709923e 0x118438ac15f0a45 0x1ea610488168e33 0x20ee03f80850b45)) (q (w 0x1334433c4cb0e65 0x1af412a86c692bb 0x1b3423486c692bf 0x258e06d819e92c3) (w 0x259636683f30d89 0x259e37083f30dcd 0x25a61f983ff0e41 0x25ae37083f90db1))) (q (q (w 0x25b639983f90e35 0x25be39983f30e75 0x25c61f183f30ee1 0x25ce41580ff0451) (w 0x1da238cc7190a3d 0x1b124bac4c90996 0x1c624bbc4cb099e 0x1b124bcc317057e)) (q (w 0x30a4bdc6bd07f2 0x30c03080c100be 0x26c04b85a280bf 0x26c04b866a92fb) (w 0x26061b283a492ff 0x6344c1c0230335 0xbcc14045bf8b7e 0x261e4408280930b)))) (q (q (q (w 0xb044c4c15d08c1 0x1484291819b1317 0x14fa4c6c4b30972 0x574075498f8a02) (w 0x12fc0cd819d0046 0x6724c8c5270a46 0x191a2dfc18d0b7e 0x3d41e4499383fa)) (q (w 0x12fc292499588d2 0x266625e8338932f 0x266e233837d0a75 0x31e06480c70239) (w 0x1d9a08ec7cf0745 0xe8a4cec40107ee 0x139c4c7499f8702 0x268e1c986f09343))) (q (q (w 0x139c44a89a105ba 0x269e2828522934b 0x9224cfc367133d 0x3d41e549a9804e) (w 0x7f41c585309357 0x26941608522935b 0x1bc24d2c5010fc2 0x1f8429182c106e2)) (q (w 0xdcc11b49af8a02 0x2400785de846f 0x152c4c749b18f0a 0x26d623483c69367) (w 0x14ba0fcc1f90a5d 0x152c3f049b78f66 0x13ac13183329373 0x26f62a488529377))))) (q (q (q (q (w 0x16824dfc1ed103d 0x7b443b49c185ca 0x1c4c2aa870a9387 0x96e12d827e938b) (w 0x1e2a4e3c43d0a55 0x1e424e4c54b0aaa 0x27264e487890a9e 0x8924e5c26307a5)) (q (w 0x115c07549cd804e 0x4c00785a4939f 0xc0c3ef49d18012 0x275627781b893a7) (w 0x22f24ebc8710bd1 0x273245ec1ed0d26 0xaf41bc49cd8196 0x17242f349d98636))) (q (q (w 0x7c422b87e093b7 0x277e009822693bb 0x278623c810707a9 0x4c004800f0be9) (w 0x80c10e49e38e92 0x279e426828093cb 0x63c040888d1255 0x28c19c49e98676)) (q (w 0xea24f5c4ef04ca 0xc0c4dd484f909e 0x104413182969377 0xbec17e86f093db) (w 0xc6c15e824893df 0x1404089f18632 0x27ce28285208103 0x1d0208ec11d0a5d)))) (q (q (q (w 0x1e424fac6470716 0x14824fbc6570716 0x27e60a6885908ae 0x16824fdc00f1399) (w 0x26c21c0c3890702 0xe824d8c7850026 0x5fc0a649fd8b76 0x14ec3c24185830a)) (q (w 0x32c0cd49ff888a 0x11044ff4a01819e 0x27764ee820093ff 0x872501c4bf033d) (w 0x9bc19c4a05830a 0x279e4f3839e940f 0x277e12e826513bd 0x1dec009800f0bd9))) (q (q (w 0x282e44383a49413 0xc0c19d4a0d8936 0x20841268294941f 0xf4c0b7810c9423) (w 0x20841804a1387b2 0xb5414b4821852e 0xeb622183ac942b 0x285e14b801f051d)) (q (w 0x12324c1c9830339 0xd542864a1982e2 0x99405183349437 0x287e1858228943b) (w 0x1f3e1d187cf0a55 0x8a4019824d0521 0x288e23e853c9443 0x115622a83730f5d)))))))) (q (q (q (q (q (q (q (w 0x2812512c16d10b1 0x273c0cd4a058b7e 0x12cc25c85211306 0x28a615f8248944f) (w 0xf1a515c24f04f5 0x11c2164c2cd0592 0x9e437742cd8b9e 0x6ca238c2230442)) (q (w 0x22841ea45cf81f2 0x28be26e8a2d87a6 0xe7a518c2db04e5 0xa841bb4a3385e6) (w 0x16f42f4437786f6 0x28d6043819c86f7 0xc9a51bc23b01d5 0x7b40ce4a39812a))) (q (q (w 0x28f62ab84fe9477 0xbd41d34a3f884e 0x108426c86a89483 0x132c3544a4389fe) (w 0x291e26486b2948b 0x1ac2524c4cd0d45 0x113c28f4a4b8992 0x293e26786b0949b)) (q (w 0x3aa528c5d90929 0x13b44894a53804e 0x29562ec84989227 0xf1a52bc4d10d51) (w 0x1ac252cc5f71266 0x13543f74a5b899a 0x297e01a827294bb 0xc92530c54d1061)))) (q (q (q (w 0x13543594a638f3e 0x299e27d8a658aa6 0x299427f4a69896e 0x29b62d483a094d7) (w 0x180a537ca610d69 0x2ac021827b05ea 0x166412a832b011a 0x16d42dc86ab0f3e)) (q (w 0xd0c12483a311b6 0xaf41b2822d04ee 0xde2538c31b0632 0x12e403b83570aa6) (w 0xa342d184ff09fa 0xc6415e80a90096 0x1f742984a738636 0x1abc53ac46905f2))) (q (q (w 0x29ac20a84270d56 0x1ad4301863b03fa 0x2ac4be869b14c2 0xd9453886a114e6) (w 0x2aa4bec6a70632 0x29a44be4a6b8066 0x1a9c530889a92fb 0x29944024a738642)) (q (w 0x25f64be8a778d4a 0x27453cc0990b45 0x1a9418184e1066e 0x25f64be837d14e6) (w 0x1a9c31d838b14dd 0x1c342718a6694e7 0x1c36190897d0636 0x1c322d4c5a90745))))) (q (q (q (q (w 0x26b2386ca7714d2 0x1f7623482f90fba 0xd0c12a82f50f99 0x1f7435784270d42) (w 0x1ad4301863b012a 0x137c26e869b0d56 0x13ec27f86a509c6 0x25f653286a7100a)) (q (w 0x922532c55309f5 0xecc15f8461084e 0x148c28f831703de 0x13ec27f84b3096e) (w 0xd941b786b30aa6 0x188c04286a712fa 0xe9a1d9ca730e1a 0xfcc357470d86f6))) (q (q (w 0x12844dc497d8d52 0x225423e893b043a 0xece1d98a4e8943 0x1e52527c54b1129) (w 0x154427d4a678f3e 0x27c415833894d3 0xc9c0d3852e94e7 0x8a253bc79f0f66)) (q (w 0x136c3514a7b8096 0xb6413943b38766 0x29fe234853094fb 0x2a0624c88870751) (w 0x1aaa528ca510b75 0x1a8a541c6a107da 0x289c4c64a8589a6 0x29940f688b1144f)))) (q (q (q (w 0x2a143598553150f 0xecc34c8a490d62 0x21c25c8a3a9493 0x28ee1d986991492) (w 0x2a161d981ed0d31 0x23ec0ae83b914a5 0x68c25f84c50a42 0x29240438a85033a)) (q (w 0x20e2529c3b30d32 0x1ad4357860305f2 0x29942a585550d62 0x2ac046809d0d4a) (w 0x9c35382490096 0x1a9444d8a76950b 0x16d402180ab013a 0xbcc1ff83a9130e))) (q (q (w 0x152c2aa86b50d5e 0x1a8427e86b1069a 0xdcc542823b076e 0x1a6c11689cd06ca) (w 0x63c0c588fb0f86 0x1a9c0ce81a3098a 0xecc34c8a49010e 0x1a640f68a531476)) (q (w 0xedc0754a3b8766 0x220413c4a53804e 0x8b4353834304aa 0x29243e1836511f6) (w 0x2aa440c3b30d32 0x29de04e8339006a 0xbcc2d188810d4a 0x67c35586af031e)))))) (q (q (q (q (q (w 0xedc46d841b0d42 0x21c353823b048a 0x1a6447d84fd07be 0x2aa440ca490766) (w 0x8640ce4a85813a 0x2a2e04384c51513 0x68a546ca3b148d 0x295a547c0270432)) (q (w 0x2a2c54686b11102 0x1acc1d986991492 0x226c53848819476 0x1a8427084dd0d4a) (w 0x67c013888d1256 0x12e4043865d11f6 0x1a9c4408a4b096e 0x1acc1d986991492))) (q (q (w 0x13fc52548819476 0x23ec0cf888d14a6 0x292404384b70972 0x28ec35983b30d32) (w 0x266c1e343b39102 0x1ac2495c2550f2a 0x22041d984fb151a 0x220611e8a368767)) (q (w 0x67c4cdc88d01d5 0x28ee2678698946f 0x29c622980e30779 0xef2545c3ff0d5d) (w 0x106c27c4a8d8756 0x246e0b8891a9523 0x2552549c3030671 0x24c60c584e31262)))) (q (q (q (w 0x128254ac5511521 0x95419544a193ba 0x2a6601d8110952f 0x28b254dc3650239) (w 0x2a7626f84090756 0x2a7e26f840909f1 0xb420abc1570439 0x1e7c2368251059e)) (q (w 0x113c3df8a94859f 0x22cc2f9849485a3 0xc5a550c4690be7 0x13744c74aa38606) (w 0x2a9e4468a52954b 0x1502554c23b062d 0x28c549416b82d6 0x2ab606481a89557))) (q (q (w 0xc62557c3ab098d 0x302558c317004a 0xe2c2fe856f03fa 0x134c3894ab38f46) (w 0x6740c789cc956b 0x19c10f4ab78346 0x1c0c4d5869c9573 0xbcc385840f0852)) (q (w 0x88411183df04f2 0x1bca55dc5c90b36 0x153438b4abd89a6 0xc645588ab8957f) (w 0x2a72560c35706be 0x154c3894ac388ce 0x2b1e2a98810958b 0x1c4c56384db0d71))))) (q (q (q (q (w 0xd8456086f309a6 0x11f42a04ac186ae 0x2ae60428ab8958f 0x57410f80e708c1) (w 0x2b260ce81a3031e 0x2b2403e8083043d 0x7b429185250aaa 0xd8415084cf0d72)) (q (w 0xd86264871306ae 0x254564c3870b51 0x2b3626487129597 0x1c2a567c4cf0e1d) (w 0x10c34e86ff104a 0xf7c20283f907fe 0x884111827904f6 0x2b4626686f2904b))) (q (q (w 0xd8656083610e1d 0x88411183ff1105 0x1ed611187b49583 0x1394240825f07a5) (w 0x2b4e06e81a284bf 0x87a56ac12507a9 0x182256bc0130012 0x2096412860985ea)) (q (w 0x1bfa05cc1cd0171 0x68c0738ad98996 0x2e655c821f0172 0x1cc0ce81ed1599) (w 0xce2039cab90172 0x57407440b989d6 0x2ac03680b495b7 0x2b7e02a80aa95bb)))) (q (q (q (w 0x1f7a56ec05515b9 0x88c4d547df89d6 0x2b8e0c3870a95c3 0x133c37980730d71) (w 0x13ca039c361099a 0xee418e49d793ae 0x2b9e11d831a95cb 0x1404574c1ef0a41)) (q (w 0x1c142d84aeb88ba 0x61c21184608e0b 0x2d2576c21d09fe 0xa3402b4aef86c2) (w 0x13fc0558aed0636 0xcdc16c833895db 0xb042a98aec95e3 0x140a081d106ea))) (q (q (w 0xb04036807500ce 0x1b6111832880cf 0x2da194c4e1066d 0x154c291852100ce) (w 0x2bb62598a6480cf 0x19a579c5531009 0x73405b406795da 0x2a962a38aa495db)) (q (w 0xd845778aed00cd 0xc6a033c0730e1e 0xc62039c319057a 0x1d405a49d993b2) (w 0x19c1b08ab913b2 0x2ae61f88ae086c3 0x2af227bc54d09ed 0x19e033871306c2))))))) (q (q (q (q (q (q (w 0x7560ea81d10a7d 0x22ca1b0c4d10dfd 0x2966111846914b2 0x2bb6199803d066d) (w 0x2d255ecabd0e25 0x2af41818aed06ba 0xd7627080670016 0x220a55ec2bf08c1)) (q (w 0x220e11082230692 0xd72135c26b0669 0xc0c576435d95e6 0x14cc1e34aef89c2) (w 0x42416e848e8a67 0xef257ac3d907a6 0x91c1df4af7889e 0xce242fc85f15f3))) (q (q (w 0x7540594afb8076 0x137c033800b0a9a 0xd0c55d88ce83ab 0x233e11184150dde) (w 0x1bec0ea837d09ee 0x137c1ae86f70daa 0xe1446784fc83ab 0x2bf638b86fb09be)) (q (w 0x2bf257fc4df09f5 0xd7437b86d503aa 0x2bf620d84fe83ab 0x2c0612482bf0a3d) (w 0x286629d8a190a7d 0xf7c27f4b0389ba 0x1c4c2108360960b 0x2c2611d83ba960f)))) (q (q (q (w 0x16b42e48b0515c1 0x2541118387065a 0x2c2c3e2869c9617 0x1b541ae86f70c82) (w 0x2c2e37d81d50e06 0x16bc586c7b50c81 0x2c3e1a18ab90b96 0x88c42d88310e2d)) (q (w 0x182413c48318686 0x2b8a588c2210446 0x74410e4ae387d2 0x3ec06c814d039a) (w 0x1c1c33481370272 0x10c57183e50dfe 0x2aec588860904f6 0x1a7441885ad0b36))) (q (q (w 0x2c2c3778343161e 0x1bdc03382210446 0x75438186d506ba 0xe1445941cd8df6) (w 0x1c5c42d884903a3 0x88c2ab870b0a9a 0xcb404a864084f7 0x88c0e885f70b56)) (q (w 0x155c3854609870a 0x13f426e87170c12 0x9ec1a186ef085a 0x74445c8ae084f7) (w 0x2afc2ab870b07d6 0x1bec0e6827b0d3a 0xd7437b81d50e06 0x12409b41cd8daa))))) (q (q (q (q (w 0xe143cd864083ab 0x88c42d85af0bf6 0x146c0ce427b868a 0xd7647d831f098a) (w 0x1bcc418c23b1155 0x212626584cd0dfe 0x275e56083ff13ad 0x2d255dc303046d)) (q (w 0x2c18187c306ae 0x2b0626786b8957f 0x1c3c0338ad1157e 0x13343874067839a) (w 0xd7c1ab8318957f 0x2c2e1b283a295c7 0x7f40f687170be2 0x133c0d587130d72))) (q (q (w 0x2b8c56e4b0f8992 0x2b7441286ee95bb 0x6fc1d986b9010e 0x166c2da8b0f0382) (w 0x16c42d6879f0ace 0x190404a83870f6a 0x1bdc1a28abf0de6 0x1b540e6870f00ce)) (q (w 0x1bfc0f68ad280cf 0x73626484cb0e26 0x1bea2d8c2670529 0x12f4576406780ce) (w 0x61c25847b58966 0x2b7611d831e904b 0xc2c03b4ae3810e 0x1de04c807d031e)))) (q (q (q (w 0x2b5a587c5050309 0x113c4f94ad7801e 0x2b5e3838ad693e7 0x2b9a135c09d04d5) (w 0xeac1df4b11860e 0xb5416b85409627 0xc5c25e851e962b 0x1c0a58bc2b70576)) (q (w 0x103c3778b199572 0xc245764427884e 0x2c7603f821e9637 0x13f258fc42909fd) (w 0x136435c4b21882e 0x2c961b087129647 0x11c41a188050ded 0x1bec13b82f3164f))) (q (q (w 0x1c0a594c59b07be 0x10b420a869d15c2 0x1b542e48b290dde 0x7b45134b2987be) (w 0x2c1c26c86b909f6 0x2cae21684210dfe 0x10ca596c4d70de5 0x45c595849315fe)) (q (w 0x172c4388b26965f 0x2cbc20487031572 0x1bbc17983df0daa 0x24aa55cc6fb1656) (w 0x13744148b250a02 0x216c23887170b2e 0x1c0c40286f70686 0x2ae434e84170846)))))) (q (q (q (q (q (w 0x16b459586ef05e6 0x1bec11183df1652 0x2964381492b89fe 0xe1436a83df119e) (w 0x1bec495854d0e2e 0x137c3048702919f 0x153438b88cf09fa 0x182636a892b0df6)) (q (w 0xfa43d0c7a108e1 0x1bbc17983430f2a 0x102458c869c919f 0x165c4148b250846) (w 0x13f437783df08e2 0x182437b84e10daa 0x204c37b4ab98a1e 0x2ae458ccb070c12))) (q (q (w 0x2c643774ab98a1e 0x1bec2878ab905e6 0xc2e18587de9573 0xfa4238859d078d) (w 0x11c6377822308d2 0x2b122cec7d10a61 0x2c7255cc92b1572 0x154c4954ac5810a)) (q (w 0x2c9e26a87129633 0x154c5834b199632 0x13844958b0789fa 0x2c92594c6090dee) (w 0x9240018ab70a36 0x1f0c47d8087057a 0x1bbc1a486f30606 0x1bdc49586fb1652)))) (q (q (q (w 0x2c6435c8ab90c12 0x91453b821e964b 0xc0c47d808700ee 0x1bec03383490de6) (w 0x2ae430486f709c2 0x29de5928b190d72 0x138453b8b070ddd 0x182649586090dee)) (q (w 0x24ae3048a3f0e15 0x1bdc38b83850f29 0x172c2d7880514c2 0x103c34e8703084e) (w 0x1b542ab84ff0852 0x1bbc304870b0df6 0x155c27c44279256 0x24ae17d84ae8c13))) (q (q (w 0x29de25882d70951 0x109c55cc4cb0e1d 0x2c664848ac0960f 0x1bbc58386ff0476) (w 0x109c38786fb13ae 0x107411d828e964b 0x1c3a594c25d05f6 0x12a258cc4271632)) (q (w 0x3d434e4b2b88fe 0x1c0c0fe80dd10aa 0x12d42758641077a 0x27419a833906fa) (w 0x133c35c8077054a 0x1c3c03386d50cd2 0x1c5c385844f084e 0x20a457040678f3a))))) (q (q (q (q (w 0x13cc34e87030bc2 0x1b541ef841f080e 0x129a42ac4270e1e 0x19c16d82d3138a) (w 0x113c58c824510aa 0x2c9438583030a1e 0x2b641b9837115ae 0x2b62033c4270e1e)) (q (w 0x2156213870f10aa 0xb8c2a4847b094d 0x21c442d82790e2e 0x13cc2f085e90f3e) (w 0x1c3c37d82210446 0x2c1c37f844f084e 0xef406e8ac08443 0xfb434e87030756))) (q (q (w 0x1bfc2278221080a 0x2154213870f160e 0x2c7457342218e16 0x1304130801d094f) (w 0xeec1e1828f0532 0xbec22789c58476 0x215411086ef15b2 0x886213870f0e16)) (q (w 0x21562f0879f1619 0x2b9c00e804b1639 0xf0c16984c1052a 0x271611d89c50776) (w 0x12c02887a7094d 0xa3c14a82d505ae 0x3a442344a78476 0x23ec25a805500a2)))) (q (q (q (w 0xb4c3d3853b0532 0x140425382d905b6 0x129e4e2845d0476 0x145c253886d0e2d) (w 0x88c58386ff138a 0x8844eb86ef06ca 0xdc456b80670dee 0x109c38786fb06e6)) (q (w 0xf7c42a84f28443 0x1c3c03386f70442 0x732033c6d5084e 0x6fc34e86b9010e) (w 0x109c38780670382 0x212438740678daa 0xa420e6c6f7084e 0x27419a804b05aa))) (q (q (w 0x1fc18a82a50443 0x1bdc0e6825d010a 0x19c1a683450dde 0x19a41b8837315ae) (w 0x19e213870f0df6 0x2b320e6c0851081 0x19e213870f00ce 0xd44253c2730665)) (q (w 0x14ee0398379054e 0x2b4234ecb150959 0x19e213870f00ce 0x1e9e2138acd0e1d) (w 0x1f2a420c427159d 0x210435c87a700ce 0x1e9c13d87168f4f 0x109c38786fb0daa))))))))) (q (q (q (q (q (q (q (q (w 0x1b56043881484f7 0x1ae23d3c23b1545 0x133426786f30daa 0x1bdc03384270e1e) (w 0xc2419b406784f6 0x109e26083ba84f7 0x21061df8adb0775 0x1fc58848498982)) (q (w 0xc7c28e842690ab 0x62c043819d11f6 0x133c38986f30d72 0x109e03384c9099a) (w 0x19c21387f70e1d 0x1c5c1c288ce884f 0x233a436c5470df6 0x1bdc32086fb070e))) (q (q (w 0x1906381831b0606 0xfc467c2130361 0x26c2718aab138b 0x1bdc4368b2693af) (w 0x21c10f86b913ae 0x13ec320807f010a 0x1906381806709c6 0x138c27d886d1569)) (q (w 0x2714139486d80ce 0x27c19c833705b2 0x11a429949d780ce 0x7cc29a837d0e2e) (w 0x131446081b5066a 0x1bdc04f89d7119a 0x1c0c32086f310da 0x236c27d84210e16)))) (q (q (q (w 0x88c271841b0846 0x109c1ef80670cd2 0x2ac02588cc8a67 0x133c35c808711f6) (w 0x2b02320c0670cd2 0x21457384c50416 0x2154320809b043e 0x109c205842500ce)) (q (w 0x1c3c56885330e1e 0x13c4b946418a66 0x19a418d80ab060e 0x21c5604ab580ce) (w 0x2ad626686f3156a 0x62c0438a250339 0x132426787130d72 0x1bcc55a843709da))) (q (q (w 0x1c1c3348493099a 0x233221bc70f00ce 0x23ec055882b0066 0x2b040338669010e) (w 0x107c20384cd0de6 0x190421384370e16 0x82a213c5330e1e 0x1bcc35c80850316)) (q (w 0x87c03384cd099e 0x19c213809b012e 0x147a213c5330e1e 0x10de280844f0a92) (w 0x2312299c54709f5 0xf7c27e46418a9a 0x138c2a684fa944b 0x2962566c067156b))))) (q (q (q (q (w 0x2b3438b838507be 0x296603384e309fa 0xd0c17987a10649 0x296438184150dde) (w 0xf7c5668717070a 0x19c11184e309fa 0x1e8621386ff1572 0x19a52cc055107d)) (q (w 0x13443894ab99012 0x1c3c55ccab90aa2 0x1bfc3d0870b0996 0x22ac37b47a1884e) (w 0x8141cd4acd8f42 0xfc0d8831706a2 0xce416c8acd158a 0x27c2778303066e))) (q (q (w 0x1e863d086f700ce 0x1bfa566c2050361 0x109e2138acf965a 0x109a238c2f308e1) (w 0x67a213c6fb0f42 0x9405547a1810e 0xd45394ad1803e 0x2aa539c4ef0066)) (q (w 0xce44f58285158a 0x1bbc277809f0606 0xd2c1a686f70de6 0x109c03386fb068a) (w 0x2b66150839a850b 0x138c050828309f9 0x14d629a839a95b7 0x288427d81b5053a)))) (q (q (q (w 0x131418183091056 0x99450e84210516 0x2b6c10f881313d6 0x109c334809f15a2) (w 0x19c142870f09c6 0x2ac0438b22843f 0x8f414686ff0dea 0xcf437984fd0476)) (q (w 0x109c334821f0dee 0x19c142870f09c6 0x2714562421f8df6 0x1bcc1818339100a) (w 0x1c3c271809f0692 0xd0c37b8067050a 0x271637d821f0dde 0x2054039835115ad))) (q (q (w 0xcdc19c82d9138a 0x1bdc379809f0606 0x87c37783430692 0xa1438784e30df6) (w 0x11c437d421f80ce 0x236c53087030e2e 0x109c11d86ef043e 0x11c6264870e850b)) (q (w 0x2292142c361050a 0x155c27d436189de 0x13f2452c4e30e2f 0x11c427189c58836) (w 0xa1438584d10dfe 0x21c4df428580ce 0xa143898ac108e3 0x55c3f04a1d80ce)))))) (q (q (q (q (q (w 0x28862718a6482af 0x1c4c0338a1d0e1e 0x87c0364285850a 0x106c436870a80db) (w 0x92c46d84fd0e06 0xa14379842715a2 0x1bfa10fc06709c6 0x1c4c3858a951572)) (q (w 0x87a37fc4d31106 0x1bca036c06d011a 0x19c27182850dfe 0x1b42d6859b0df6) (w 0x14d419a406d8dde 0x131446681b51182 0x13f427d842313ae 0x92c14e82a111b6))) (q (q (w 0x1bdc04f8ad1048e 0xa14213866900da 0x2b3a036c06709c6 0x138c45f421f850a) (w 0x1b4033821f0497 0x19e03384e3144a 0x1b606e807d033d 0xa143798067157d)) (q (w 0x56e0ad80e880cf 0x1cac3a7833f0e7d 0x2400985b2843f 0x16ca142c739001e) (w 0x287a213c07d0106 0x13ac19a833704de 0x3740c6819a8a6b 0x1bbe0bd87e88cd3)))) (q (q (q (w 0x1bce07e817d026d 0x93237bc4ed0365 0x274a18ac025062a 0x9c07446fb89d6) (w 0x1c061d587008dff 0x1c0e1f683ff0ee1 0x147c0af81cb0299 0x24504470b8a46)) (q (w 0x1fc18d47138ef6 0x103438047e9896e 0x256c3ea832a8e03 0x19b4340886d84aa) (w 0x220e064842d082e 0x213a466c0830415 0x80c2e749d385e6 0x275e1c583a28b9f))) (q (q (w 0x2492504c4d10cf9 0x102450449258192 0x22cc1c58636943b 0x11a41e485c90bf2) (w 0x106c5044a1f8192 0xf7c50f8689144b 0x1a0433c8a210d22 0x138c27e8ab50d2a)) (q (w 0x287c50e87f6943f 0xce23fbca210d22 0x11a41e44a1d813e 0x2ad6264868c943f) (w 0x2244b14ab98fee 0x201e051880692c7 0x2afe3fb84cd0d19 0x19f2560c4710ce1))))) (q (q (q (q (w 0x2afc5604ac58996 0x31a55ccab90d22 0x20c2cf4abf82f2 0x41c4634ac180fa) (w 0x41c10181b2918f 0x1f5c3384acf89da 0x1f5e26484cd0d22 0x19f256bc4cd0ce1)) (q (w 0x13242658691089e 0x3742278a8c95b7 0xfe41f6867d0d02 0x17241e44ae187be) (w 0x13140cf4b078b0e 0xffc5708688961b 0x2c4606e884695c3 0x2b8657084050cb5))) (q (q (w 0x53437780fd0265 0x196c34080dd0cd2 0x1174344840107ce 0x7b434280c5089e) (w 0xe144364b1987be 0x137426f86950d02 0x7cc0d74b1d8192 0x1a542e68aa50ace)) (q (w 0x1a041be838512b6 0x2c7427c84171106 0x10c3fe48838192 0x21c41fa827f0ce2) (w 0x954179808d0b96 0x1a241a1888312b6 0x10a4336867d0d02 0xf7c2168423082e)))) (q (q (q (w 0x201433a86790192 0xfd627f8ab90cc6 0x1a523fec0e31121 0x198c31b81fd14c2) (w 0x289c27d48839572 0x2bfc3404aa58842 0x1724552866d124a 0x25444181af0b0e)) (q (w 0x198c06481ed0c6e 0x13fc1ef83f51572 0xfd4402867487eb 0x19f41d587d687eb) (w 0xfec33686810b0f 0x13cc1ef8ae107de 0x1f5c20086888faf 0x139444a47d789e6))) (q (q (w 0x61c502488388ea 0x3140f6821d11e2 0x1f043384a058d0a 0x2b6c32d866d0cfa) (w 0xf7c57083e3099a 0x28123e0c4f30fae 0x140434280c513ba 0x132c2c3866c8faf)) (q (w 0x161e27983df15c2 0x167a3ebc7d70d29 0x1bec507809d0132 0xd3433a86710cda) (w 0x672552c3450696 0x20d4560814d031a 0x31402a87f30de6 0x20d620981870d0a))))))) (q (q (q (q (q (q (w 0x20d433688611481 0x18dc2ff81f30716 0x196c0f68187043a 0x2ae433185870382) (w 0xfd43468aa50fae 0x1e8c31b45878cf2 0x19e43eb8ab90cc6 0x8723ebc5e10f66)) (q (w 0x1a140628a05161e 0x1f5c2c3483583da 0x19f40438ad28b0f 0x196c26684cb0ce2) (w 0x1f5e55c86630382 0x28160f683f50d1a 0x21c1818ae71589 0xd3433a86710cda))) (q (q (w 0x1f04552c3450696 0x281455685830bc2 0x2ae4331883503e6 0x1a041fa868d0cf2) (w 0x2a9427945838b0e 0xeac4238ad68b0f 0x196c340867d01ba 0x10041f383f30cda)) (q (w 0x161c3e0c3df15c2 0x1a3433c85830d12 0x1f04346458787ea 0x160e2c1868907ea) (w 0x31c0ba81ed0439 0x159c55681f30aee 0x2ae433185870bd6 0x132c34640c78b06)))) (q (q (q (w 0x19a4377458387ea 0x160c33e81ed043a 0x2ab40f980c70cb6 0x3142c385eb0ace) (w 0x31655c86630d0a 0x1a3406281ed0fad 0x109448040c587ea 0xeac4e540c781ba)) (q (w 0x2ab40fe863687eb 0x1f5c27985eb0ace 0x154c2a5868d0d2a 0x31455c866303da) (w 0x161e49983c88b07 0x19b433e8b19018d 0x10041ff83f30cb6 0x15542a986890d1a))) (q (q (w 0x31e2c180c503da 0x19c43368b110cf9 0x154c552868c8b07 0x31606380c50cf2) (w 0x2012063c2bf048d 0x134c34846378a9a 0xdf44594685818a 0x17242cf85f915de)) (q (w 0x232c1e48a8f031e 0x1a04234808711f6 0x19c41818a090812 0x18dc34a80c90d0a) (w 0x13f41ef80c50d22 0x138427d85570d12 0x1a442108a088b3f 0x28943484671818a))))) (q (q (q (q (w 0x21c443e4685818a 0xd0c49282550b96 0x31426886908f83 0x1f0402385fe8faf) (w 0x1f5c33e84090d02 0x167c33a86850d12 0x19c433683df0cf2 0x196c2118a088ce3)) (q (w 0x19c606286910ce2 0x137c34a81d10d01 0x32450f41d189ba 0x32444f86808193) (w 0x24cc27f854d0d2a 0x14aa064c6710bee 0x13dc34a4685870a 0x74433886850d2b))) (q (q (w 0x167c33a86790192 0x19c423486948f83 0x19d433c80c903a2 0x2822064c7c10b3e) (w 0x119c0648681153a 0x32606286910f82 0x196a0e8c67109f9 0xfa41f084d30b06)) (q (w 0x12d426f868107d6 0x19c4062869103a2 0x137427b40c98192 0x1a243388a3c83a3) (w 0xc1c4f440c98192 0x160e0f2866889ef 0x2ad22cfc0550271 0x31606286910192)))) (q (q (q (w 0x32606284d50cbd 0x19c61ea82db04e1 0x13fa33cc47b1255 0x32434886958aa6) (w 0x108c26c867c8193 0x197c0de865b0f83 0x1f0432f47d7818a 0x197a3e0c0c9018a)) (q (w 0x17fa41ac0c509b2 0x24942e68577157e 0x108434486810cda 0x20d433e841b0812) (w 0x198c3eb87c10cb6 0x32606483df0fee 0x231a2e6c47d1275 0x81452745ff89da))) (q (q (w 0x234193465b89d2 0x198e1c283450362 0x324336c4cf0d19 0x19d2064c0c50cbe) (w 0x1a42064c0c915e6 0x31432f80c909aa 0x316062865f0cda 0x1242064c0990615)) (q (w 0xc2e25484b105ae 0x205a32fc027048d 0xaf418a466d840a 0xca61818328862b) (w 0x220a33ac54b15d5 0x21c213467d8a92 0x14ce26e8532884f 0x2c5a340c4df1459)))))) (q (q (q (q (q (w 0x13bc55546898572 0xb462a882d08d1b 0x1bca348c4ef100d 0xdc434346f38826) (w 0x1f061f589948d0f 0x13da3ebc3e11369 0x152c40d44f78022 0x201e0128a8e8fef)) (q (w 0xb3a40bc54f13b9 0x153c25042cf871e 0xe64153839c871f 0xf5c25a83da8733) (w 0x1b60c7806c873b 0xb3a040c3070101 0x9450842cf85ce 0xfec3b042e7852a))) (q (q (w 0x3544e143d787de 0x128600989fa87b7 0x6b240dc8ed1505 0x2a9c3d0483581ea) (w 0x13ec25b84b911f6 0xaf432f487d810e 0x113c16883bb077a 0x9c1db82489107)) (q (w 0x21c47d8073118f 0x1b5c02482289197 0x23b606584c5003a 0x1b82480c255078d) (w 0x1d8c4e8492588e2 0x140427484c69257 0x27404c85de9267 0x26d6265876a932b)))) (q (q (q (w 0x266e043899b0f41 0x4c444280fd0a75 0x276410a82ad123e 0xc0038ab10156) (w 0x7b40c584b9009e 0xcec04380db0346 0x1d8229dc963098a 0x13443b1496389a2)) (q (w 0x2746264861a9397 0xaac11283790639 0x13443c049dd853e 0xe2c1c3875093d3) (w 0x19241c2865893f7 0x23f43c649fb93f6 0x1d941fc8726940b 0x7b44ba496992d2))) (q (q (w 0x287e47588bc9413 0x32c04388ed13b9 0x193404a85a891db 0x289626586e10e8a) (w 0x1d4a516c4cb0efd 0xe441934a838996 0x3ec0984a8f812a 0x7b4264875c954b)) (q (w 0x2aae0368080954f 0x1d74556c4c90eb5 0x2040f682190f8a 0x21c0c7806d033a) (w 0x2a9c5698a82956b 0x12dc4654aa7810e 0x4dc09884fb0f8a 0x232a55cc2150432))))) (q (q (q (q (w 0x12e4262869f1016 0x1d6c55c819d0346 0x2ac04e803b154e 0x1d5c55a86670092) (w 0x1f22465c53b010e 0x1ecc1d889ad0892 0x16dc2da84670b86 0xec610983a502e6)) (q (w 0xec429084d10f19 0xe1c230878705f2 0x19543a6883f07be 0x1a7c377814d0c36) (w 0x1ba404e80370076 0x202c055877f0ece 0x8b4112836500aa 0x1cc18d87c30492))) (q (q (w 0x63c0c680d301aa 0x68c25c84bf098a 0x2b4c0ce8a01103e 0x2ae450243b1810e) (w 0xec40f68129025e 0x4be06e853b1196 0x14ec09b81d511d9 0x2022e1c0dd03da)) (q (w 0x37409b85c300aa 0x9d441045c3842a 0x276443a82a70d3f 0x20404c816f01fa) (w 0x1dfc388814d060e 0x2ac10c803b09fe 0x4bc10a85c3024e 0x7ac04380cb01ba)))) (q (q (q (w 0x232c1d881e503da 0x2a940a6412f8a76 0x277415680490dde 0x33c262818f13b2) (w 0x794097819f0b87 0x21c1d881eb03da 0x170a097c8cb0a76 0x67c0f581ed03ca)) (q (w 0xec629d80870346 0x1a7a2e1c22913b9 0x5340b780fd10ea 0x2644ec82ad054e) (w 0x8642e183070102 0x32c29d81ed03ca 0x4a409280d501ba 0xec409380ab0076))) (q (q (w 0x24244a840fd810e 0xec07e819d156e 0xec404381270156 0xec406e897481fb) (w 0x1f743084125825e 0x1d2c32487470ea2 0x1fcc51283450f2e 0x26e429089fb0436)) (q (w 0x2ac230809d024a 0x9241b28049107e 0x1cc18d87c3044a 0x207c25f84c5031e) (w 0x232c29d8087033a 0x35406e80cb025e 0x4ba07ec0fd0762 0xec407e80dd1412)))))))) (q (q (q (q (q (q (q (w 0xd141a6871c81fb 0xbe417a8726824b 0x2400980148253 0x22ca00ac617001e) (w 0xfc19a412f8fa2 0xd419a43078076 0x22d429840318062 0x14ee1ff84f28763)) (q (w 0xac61d382b10745 0x162057c0c5015d 0x3140fb4059818a 0x157e062855e83ef) (w 0x22acc0c50ab1 0x3142bf4001818a 0x17e062805e8aff 0x15ea2c0c0c50b01))) (q (q (w 0x3142ae457b818a 0x4ee062813a8abb 0xe5a062c0c51005 0xf8c37145c386a2) (w 0xd441cd469f8dc2 0xfd620583f48f2f 0xf523e8c0010afd 0x1f761d58101081a)) (q (w 0x18722cfc42d0b3d 0x12aa3f9c72b05ea 0x1262255c15d02aa 0x137c3bb480385e6) (w 0x3c33348b589ba 0x232e3ab80130012 0xdd214dc55f0535 0x157e29085270a06)))) (q (q (q (w 0xa422e6c5cd149d 0x12fc28f48ed8572 0x21e6066887892a3 0x27c1b0439d873a) (w 0x40c13783d886c3 0x8242a249dd89d6 0x28260b0805c940b 0x244d884e713fd)) (q (w 0x8f4042831e93ff 0x2a9e268892a954b 0x1ab255ac4cf0efd 0x148255cc77b030e) (w 0xef255fc43f088a 0x1dfa32fc3bb0cbe 0xa8c32f4ac1899a 0x2ae232fc443087e))) (q (q (w 0x1f7255cc40507fe 0x102c5844ac589da 0x9c256bc443087e 0x101c1ea4adb806a) (w 0x23dc043881e95c3 0x2c3e26288fa95d7 0x110c220812d15a9 0xf5401f83d2825b)) (q (w 0xc6c4e6812d14a6 0x67425c84c5031e 0x110c22081430346 0x16842c98258825b) (w 0x162e2c585ea84b3 0x165256ac4cf0d95 0x1b92588c0970136 0x3d40d44b179012))))) (q (q (q (q (w 0x110c21f8b088353 0x2bf62ab8afc9613 0x13243c088bd0a41 0x52422284cf0d96) (w 0x2c763bf8b19887e 0x155448a4b2395fa 0x2c8e57e877f1646 0x129a592c4e1117d)) (q (w 0x129e2708aef0606 0x2c2258ec21b1639 0x20144f14b278842 0x2cbe21084fe965b) (w 0x1c9412a81f7162d 0x5d44028749165e 0x86c35687070876 0x1d8c591877b163a))) (q (q (w 0xd0c2b085dc83ef 0x1c9221dc80305e6 0xdd41c2843b164e 0xab415482a31196) (w 0x11a41f5843b86ca 0x2cb4222843f0a3e 0xa8c0ba81f70f02 0x1dec35682ad0552)) (q (w 0x1d8c58e821b1646 0x177626e853c83ef 0x86c58e81f70f0a 0x7de1088441088a) (w 0x28b42eec54d0bb9 0x7dc22284410422 0x44608881b28e0f 0x4860e080f50241)))) (q (q (q (w 0x6d2516c4cb03ed 0x1e0258bc1b31532 0x155c2a9877b0566 0x2c7626c86ca8567) (w 0x138c498818b0221 0x2c8e26987808223 0xa8c22283750a3e 0x21f439c843f055a)) (q (w 0x1b9407a82b309fe 0x52410883c50222 0x7dc38387850d5a 0x22f455f411182ea) (w 0x22f2159c1490f02 0x28b43bf47078992 0x2a640d941118222 0x266a516c18b0372))) (q (q (w 0x44458e4a998676 0x152c55f411183ee 0x7de0a48781117a 0x111422085dd11d5) (w 0x152c58c4b278422 0x17743bf8b270f02 0x17761088441088a 0x2c62593c0fd122d)) (q (w 0x10ec3b14b2d8436 0x1e14234817509b2 0x147c0c3877b0bba 0xacc3658445087e) (w 0x1dfc2a988050e92 0x2c140888781165a 0x1e04596877f0aa6 0x1b2c07e87388567)))))) (q (q (q (q (q (w 0x44415984d509a6 0x1dbc2048aa68223 0xaa415182ad0222 0x10ee272853c8567) (w 0x177620c84110311 0x2a9e39282f50c2d 0x126a48bcad7122d 0x1e044658449154e)) (q (w 0xaa415181750aa6 0x1dbc26f84fb055a 0x2bac3564b058222 0x1b2c10b873901fa) (w 0x13cc2678b19099a 0x245c392421789e2 0x132c3b182171572 0x1e0210bc1110ede))) (q (q (w 0x1a0420489cb14ca 0x110410b877f09be 0x85e088876f0886 0x10244958a6513d1) (w 0x13ac22184410d02 0xa8c15482ad13c6 0xeea48bc1110ede 0x2ad237fc3bd0dfe)) (q (w 0x1dbc22084430d02 0x2c1449546818222 0xaa41518409082a 0x1764088876f055a) (w 0x272e1ef82170bce 0xdf41c885450f09 0x272c3bd4aeb8656 0x103e088876f081e)))) (q (q (q (w 0xc9a340c681156a 0x139452740918122 0xe4452088ca9397 0x129400a843b0f0a) (w 0x110422287250872 0x16f415682a90546 0x27c3a482170bd2 0x6e43288b11119a)) (q (w 0x1bdc080840f09da 0x84434086cb0316 0x50c2ee81110ede 0x56088876f0292) (w 0x541e9824f15d5 0x23404f87490ca2 0x110422284ed0372 0x4443b782110886))) (q (q (w 0x1b2c10b85e10f3e 0xe5c2a240158d02 0x1114547878509ca 0xc8415682a90882) (w 0x129612783248873 0x1d5c1a288c90efd 0x9c43a481110ede 0x1e7c21c4a4f8552)) (q (w 0x85c00a85e10dca 0x1dbc1088749149e 0x622527c6510222 0x1d8c32f8407081a) (w 0x1d5c55382790466 0x93c0a48143061e 0x2ae410b85e910e2 0x1c9419089170efe))))) (q (q (q (q (w 0x4443b78a4f04c6 0x109c383812c8467 0x1b2c3bf82330e72 0xc840a48681122e) (w 0x4b6088876f149e 0x1d5c27d834d0efd 0x98c39284eb0436 0x4b4088876f149e)) (q (w 0x1e7c21c8650825b 0x85c00a85e10dca 0x4b413787490422 0x1d5a108c1110ede) (w 0x1c9410882178686 0x4b413782670e92 0x1d5a096c1110ede 0x1dbc26f877f068a))) (q (q (w 0x17741e942118222 0x50c10b87250422 0x1dbc22181490882 0x4320a1c12d0222) (w 0x4ac04f82118076 0xc0c1ee83d30672 0x11040a1874909d6 0x4443b784430292)) (q (w 0xec5354143825a 0xf741e9812b021a 0x1dbc22181490882 0x21c00a812d0222) (w 0x560a186810d96 0x12e426f8a1f0339 0x1a043658087002a 0x4443b781490286)))) (q (q (q (w 0x43626f8ac0802b 0x11143c083750a49 0x4ae21f82ad0546 0x4341e9840f1581) (w 0x4443b7812d0882 0x43600a87390886 0x13ac3bf83410e91 0xacc3c0414389be)) (q (w 0x4340a183d314ca 0x4b422080150e72 0x44622181110ede 0x4443bf834b0ead) (w 0x5600a8739021a 0x43604c807f0155 0x1652088c82b066d 0x4b60868087150a))) (q (q (w 0xfb43b18b090e49 0xdbc506414387c6 0x85e25c819a8293 0x4b6181833b0259) (w 0x174a119c03f15f5 0xfc13942b38b02 0x10e626a86ca881f 0x13f404384b713b1)) (q (w 0x13fc2a98b228887 0x1ce422184388bbb 0x154c3c082ad0bba 0x12c2ca443989fe) (w 0x4be179812e8887 0x15414a45dd870a 0x2afc0f68b1c8cbf 0xd0c2b046818aa6))))))) (q (q (q (q (q (q (w 0x1d5c2e5838505e6 0x3d42348255079a 0x1084356877b0e4a 0x10e41ef84230836) (w 0x111421f851f06ca 0x11143408762888b 0x13843c286e50e92 0x1dbc53284dd09c6)) (q (w 0xc5a222c55315fe 0x11144f445618492 0x3d42e286508b97 0x13843c286e50e92) (w 0xf7c27d84dd09c6 0x106c3bd84230d5a 0x172c3b184090ede 0x16ac3ca46818872))) (q (q (w 0x16ae1c286850bee 0xab4154839b094d 0x1dec23485ab0e92 0x15343c287570836) (w 0x1dbc21087250d02 0x10e42e587630812 0xd2442286508d0b 0x1ce42a6878506d2)) (q (w 0x1a043ab82f30d0a 0x11143c084210e4a 0x172c3b1841b0ef6 0x103c08844458872) (w 0xaa404f839b066a 0x16ac3a484f5055a 0x1d5c20d877b08d2 0x1c94340854d0f0a)))) (q (q (q (w 0x1d8c204876f0842 0x111437284390b96 0xd0c1c2839e8223 0xd0c2ee440f85e6) (w 0x95442588b28873 0x13d611688d8888b 0x23aa2e5c02301d1 0xad41d446818222)) (q (w 0x1d8a15ac2ed0502 0x15742b8468595ae 0x1a1439240f781ee 0x15c60888ab48abb) (w 0x4aa0fbc4c903ed 0x4ae28781ed08e2 0x4ae09586810f01 0xd143cf8a8f0ca1))) (q (q (w 0x1784088877f0eae 0xd14279812b0dca 0x4443bf87570f0a 0x1a06088877f15aa) (w 0x1ab2342c5550f01 0x1b2a372c8f7164e 0x1b2c37285710256 0x1a04088877f0ae2)) (q (w 0x1dfc0fb86ca8ae3 0x1dfc26785710222 0x21405541f78222 0x12b41b486848ae3) (w 0xbe436a877b0e72 0xe8c1d3836505c6 0x1d5c00a843f0882 0x13cc2f485bd0c2e))))) (q (q (q (q (w 0x13dc22140158efe 0x1c9439c8a0f025a 0x1d22096c34d0696 0x4ac47b81f7002a) (w 0x1dfc356812d0222 0x7dc3a487570222 0x2b54088877f164e 0x126a00ac1110efe)) (q (w 0x444560412b82a6 0x1e141c58650825b 0x4b439c83030f62 0xdf40fb87490eae) (w 0x152c48a4153802a 0x2642ca837d13fe 0xab415182a9013a 0x54328838b0f0a))) (q (q (w 0x7dc3a481530eae 0x157200ac1110efe 0x50c3b783fb080a 0x4443bf812d0e72) (w 0x2aa00ac01507be 0x3f456a40a5814a 0x4b439c80150d5a 0x1da200ac1110efe)) (q (w 0x1642088c6e1137e 0x1742096c1e30276 0x42c1ec413b8096 0x12cc43281b48287) (w 0x80c066814c82a7 0x540da81b703fe 0x7260e4852e836b 0x78e27482051129)))) (q (q (q (w 0x7de36989bf0dd9 0x1e42151c8bd0345 0x840ad42a983ee 0x8144d940218782) (w 0x152c3af415b89d2 0x33c06681b2855b 0x110623a843a887f 0x13941d5847515c1)) (q (w 0x13a4102853e8887 0xf3607a83cc8abb 0xeea2c8c4bb0775 0x11740744595880e) (w 0x16561d585948c2f 0x532100c0150401 0x543fb414d802a 0x180600a86008ca3))) (q (q (w 0x21d2251c0150945 0x5442b4681802a 0x1ab600a88848d0b 0x24ea104c0150411) (w 0x5442c46cb802a 0x1c1e00a89228dcb 0x22392c0150f51 0x540074009802a)) (q (w 0x4e00a8012801f 0xe3a39cc01513f1 0x540c2438f802a 0x1d2600a8816830b) (w 0x1c2a3abc01513bd 0x54377470b802a 0x128600a84a08ddf 0xe723b1c0151409)))))) (q (q (q (q (q (w 0x5443c439d802a 0x5600a85cc8edf 0x1b7a2e6c0090cd5 0x238c305477b903e) (w 0x24009860a8eff 0x4c00785cc8f03 0x33c065819e8b9b 0x34066877e8f0b)) (q (w 0x1dfe00880cf000e 0x674328818d0ddd 0x19460f68a010346 0x168a3cac7491019) (w 0x1e523d4c0090026 0x1e560f68a010a96 0x14823fbc40d1625 0x119c2a0481788ba))) (q (q (w 0x1fde06e87f69057 0x2116127870112bd 0x53240cc09b1031 0xe5a0bec17d0306) (w 0x60e4c7889505ba 0xa54148842b0601 0x1ea600787a89097 0x5323c0c00f0f01)) (q (w 0xbc414d485783fe 0x11ae235849890b3 0x237a43ac0650cd5 0x75c0a6487983da) (w 0x10943778138910b 0x215a44ac0dd0b06 0x12409848578406 0x237e37788d981f6)))) (q (q (q (w 0x4c409b841f01dd 0x1c0446287dc91d7 0x113c2c847dd89da 0xe9a2c8ca4d083e) (w 0x19c41ec48f785c6 0x245644384988ce3 0x1c1a3eac7d50fad 0x1be40da47078df2)) (q (w 0x62c2e786ac8faf 0x16bc2fd88b28b9f 0x248e56d8136922f 0x1e343b380dd1385) (w 0x229e20b88a69277 0x1da24d9c42309f9 0x138c4d984e314ca 0x133426984d71276))) (q (q (w 0x14ac56186c69277 0x36444849df9166 0x1b1427189b293d3 0x133426b893b0d9e) (w 0x27e623c83d49277 0x195245cc8b90791 0x11fc25649ff9596 0x281602487109403)) (q (w 0x287e227841f0779 0x91a448c8910299 0x23fc4484a4f857a 0x4e40b486e50cd2) (w 0x1542128669826a 0x2342d4489181ba 0xdac4ff4a6b8156 0x2a1637486330eb6))))) (q (q (q (q (w 0x22443944aa7899a 0x1e343b38aa7067e 0x133434784d309ae 0x1242e848919276) (w 0x31c1de4aa7809e 0x13fc25a84a2956b 0x1b4553842309fa 0x224426984d70ed2)) (q (w 0x2afe12682989573 0xb9c08ac03f0229 0x167c09a819f02d2 0x137c25c8055085a) (w 0xb4c55f42e79016 0x4da2cfca11053a 0x167c13a803f0436 0x128c17380db1422))) (q (q (w 0x15425a84df09fe 0x1d4a251c42d1016 0x9542cfc62d1146 0x137426f876b0ec2) (w 0x224426b872114ca 0x209c334462d9572 0x8ac42f466981ba 0x1b4334804f0092)) (q (w 0xc3c316842301ba 0x1daa316cab91122 0x284412784d70b3e 0x137433482e701b6) (w 0x18b4216880b00aa 0x224449d830f1572 0xc3c269821e85cf 0xc8418784a30642)))) (q (q (q (w 0x128e0f6898c843f 0x15433484d70ea5 0xcfc10f871f085a 0x224449d82e7067a) (w 0x1b9c21c86e2843f 0x154427f42e78dbe 0x137c590459f8852 0xef401280c68c5b)) (q (w 0x87c4a640c7877e 0x22462a988a690bf 0x1a52451c21f115d 0x133436788a30846) (w 0x8aa10fc21f10be 0x19a450f804f0092 0x1a5606e806d083e 0xdd242fc91f15a1))) (q (q (w 0x23fc06348a386a2 0x135c3b348a795a6 0x24ee06e821691ff 0xa5414c82d304e9) (w 0xa6e12b829a929b 0xf22508c4b5077d 0x230411345c78b8e 0x2afe26d821e9573)) (q (w 0x6da560c2fd0961 0x3340994ac3812e 0x108c27f4ad18196 0x1c16382832695ab) (w 0x143c3e483850eb5 0x2b6e171827895af 0x2a720adc15b0f1d 0x221c1d34ae1918a)))))))))) (q (q (q (w 0x23844d64887892a 0xc9a470c385012a 0x137c532486390c6 0x2bee3d988b295d7) (w 0x1b82481c0471205 0x802582c6d90842 0x2c4629f8b098cea 0x140429e82dd131d)) (q (w 0x2c6651388ae9627 0x2c6459788b10d79 0x2cbc4574b1d94ca 0x2afc58e81ed0d7a) (w 0x17743664b1d89b6 0x2c8e3638b218d86 0x2c9e36685dd0d8d 0x1b0c2ee87b90dfd))) (q (w 0x106c5904b2d875e 0x1b4c36388af165a 0x1b4a457c1ef03da 0x2c6445888f11646) (w 0x22bc53284df0966 0x2c7453284b509be 0x14cc26d8abf0a1e 0x8af8aa6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,77078356160951919157158050),(16,71335072983970160288530573),(24,122060220211335),(44,3166850113202627131669033295454382120826470417),(47,389300641935232441916208542080267184160785),(51,67),(54,125906229469331),(57,117112082899092),(59,118209647952019),(64,1026937826452086931),(72,12617996333166656675859),(80,118210789040275),(82,7896026200053528985734),(87,2150128559605231334346751075393563),(92,1040449725517054102),(93,240188176162202170689182662668),(94,9408911461862038323366),(98,262470492037476332793191841836),(99,70126147164364328548991125),(100,127008023060627),(116,810742502202318980),(117,1026915284316102788),(118,1026919682362613892),(119,1026919682631049348),(123,262474118076930293647676858374),(126,14295670953),(134,118211795378312),(135,1035927981531660455),(136,8412530530516292370486),(137,1035927981128999046),(138,1035937327917416615),(142,4685909895569302290494),(144,732897077100375133605813624840),(146,963880279541031001),(148,1080973868241920017),(149,111225344837124888237309997),(150,37480611392548597035008028),(151,38387564200849228897648713),(157,9298064316948259307644),(161,74357498236005667501957255),(164,2535581007550171788198699187175453),(166,102266259734690),(169,115461676862978686790393950),(171,9445881522745243041965),(173,9335169516062693638264),(181,9445881505702812721327),(182,1107986125795221654),(190,1085469776657326242),(193,77380661434359819338956990),(194,132503634845858),(202,837769598330101906),(212,11437445230550160171049),(216,104465886920854),(218,1107986125593870486),(220,1107989974220185750),(228,1720444882952626235),(230,125908377288837),(232,17114800360),(234,1044931881915957383),(241,1153061709319880887),(251,9372085481522493571124),(252,1720444882952609823),(256,140200551743650),(260,1148522920622260386),(261,1031423832416747653),(264,819750800968704151),(267,135802303979684),(271,92914571714612),(272,7933032307332180639879),(274,887298196832829572),(275,896305396087570564),(276,950348591616016516),(277,124804368744580),(281,1108003719927357575),(283,1139527817807634633),(291,954875284611965060),(292,1026932878649892996),(293,136904567234743),(294,1026937276964839556),(300,2150187984958800258232302042628102),(301,446504633550722664533097488588155801108486),(303,9408884439714182586569),(309,122060220784775),(312,963883583378350214),(313,1035941177416278150),(314,1035945575865442438),(317,1108007568822427798),(322,981901280825409620),(333,17614096576439607659686152916426702852),(335,923326993851793540),(337,815247201072742524),(338,932334193106534532),(340,9371612591466857545780),(341,986377388634980484),(342,141304223744096),(343,119860593524899),(344,1585320401457315917),(345,1652879341253935148),(346,871608923411475778000430637064),(356,1612345848116158543),(357,8486470663287281696936),(358,14462814868921438027822),(359,124826276857160326758129737),(360,1139547611097506012),(371,72544035498876613884977206),(387,122060220457095),(389,633902075796053850299794063534),(390,981902380739747986),(394,125359158239381),(404,1121518367436087446),(410,122060220711062),(413,959382182841196677),(430,9482765981703577444500),(432,122060220833975),(443,16913244372),(445,3088737),(448,119688342092277903713206338),(454,1720444882482815007),(455,9408979023553700995234),(460,17047478486),(462,71939646596761015184359593),(470,15436906723),(472,314470926191642825358326612016),(473,11274756136),(486,108202919607636518030991401),(491,1035953266741813289),(493,1139511323186798761),(506,9076870067985376272585),(519,106390158108042179981795401),(531,99515802632276),(539,1148557009375502556),(540,4685981958111478079561),(541,9445881521099197178046),(543,135252682399907),(544,9445881521099398504638),(545,1148550411634647206),(546,38387564200847579227545673),(554,9445881522748665798861),(559,1135039063399366828),(560,1080994217999302828),(561,1135039063399170220),(562,1135037413527748780),(565,111225344837137533896097839),(568,139102516601013),(569,13503584176538181550126),(580,1144046262788341966),(581,1144046262788341934),(582,1080995317645164718),(583,1144046262788145326),(584,1144045712428351662),(587,15643410979490822930463),(592,981897982156251301),(593,9445872512250809188533),(594,1540340480276627543),(595,75264118773201901591314632),(597,8892402627796626940069),(634,117107921231941),(635,959377233696587923),(644,1148555905367113890),(645,9076816018191838306482),(646,1144052860663316666),(665,17114833145),(666,8523395679379461947524),(669,13872496541112807792696),(672,1153061708313116862),(673,9298185943824139460677),(684,1787965337157812228),(685,140750106255527),(686,1153061709118423223),(687,9445872506201615990972),(688,68916889244808478203641988),(689,4685896381471549538326),(690,255044061096568090691153240086),(691,3547447),(692,1860038329056813078),(693,1139548159443697773),(694,3547421),(695,3547423),(696,117108055801989),(698,3481897),(699,3547433),(700,14499618272979467206722),(701,1783483730447679532),(702,14942340130748496445506),(703,1819512527466643500),(704,1842030525603495980),(705,125906632220841),(706,3137847),(707,1896075923242672166),(709,1697891148137685030),(710,3252537),(712,77380587593330983257538729),(713,3252551),(714,1085497268072390852),(716,3449161),(717,3481929),(718,38387453493361539205955646),(719,139104932995241),(720,14610298737421724516418),(721,756685010740740136),(722,1026900988382969956),(723,900800198816596040),(724,3579091739248067010582),(725,4685968447312595968073),(727,3514711),(728,8560329692229227577479),(729,954843394345042004),(734,3514721),(735,1026924081684324520),(737,122610379309262),(738,314470925970277389024216006687),(739,4685968447862754230310),(740,3481959),(741,810742502202318997),(742,981897982156111924),(743,9076649365212134449314),(744,1134987379439861884),(747,125357748363336),(748,3481969),(749,139653278580861),(750,38387564200849228494987337),(751,1143994578694602878),(753,3449209),(754,1080973869852729385),(758,1080944183911415920),(759,3416445),(760,140204712886460),(761,314470926191660845255937998928),(762,963850593599782998),(767,8781695141208258961583),(768,1040435979809554582),(772,136905708413160),(773,819735405523927094),(779,76473302878739515617616004),(790,16711999657),(795,17114800343),(800,9482747982151360766126),(801,80273342496798),(808,1148557005348479124),(813,140204713033911),(815,1044945627757707433),(817,846808417599887801259748237399),(818,1035908187637710950),(819,80273342496864),(820,9335097462316812542088),(821,810728206269186100),(822,140200014921878),(824,609136625549358436973267959942),(826,140204712960173),(828,77380661380308926490812592),(830,1148557009375518910),(832,633901471333153050184327233708),(834,76171182117838041390874820),(835,9445872508950864896200),(836,1153060607123661005),(838,968391031162069127),(840,968374537145360519),(842,1139543212245295273),(846,633902378027517763353822347440),(847,8486529194685113376822),(854,103915996954786),(861,1026930674324283433),(869,139100905914530),(874,120960709206197),(875,8412530547011919970441),(882,1139514621721690274),(887,102266461036706),(888,1117012568181407864),(889,1085494515534733448),(890,887309742778802308),(891,1040435979809603750),(892,1116993323036344440),(893,1040449725718405270),(894,8560329705973257527462),(895,71335183677961894102401192),(896,1040457421293019305),(897,1080990362527146057),(898,28413003779748014686920726),(899,631424380188683624286507794552),(900,963870385748639877),(901,77380587633858430155210914),(902,1697910392141578320),(904,1116972980930379896),(905,1080983771162443888),(906,9445872513899875238061),(907,16712122609),(908,77380587633869427754893516),(914,9408663734191759048854),(924,633901773896662832675353378978),(932,9408979020801566482594),(939,65894390187793823386845316),(945,631424986976139917556459077794),(951,1040433780048076967),(957,846776245680865334),(959,17114095670),(960,981897982156128310),(962,12148039828),(969,954873080286290009),(970,1148557009375109289),(971,139652943814862),(972,117661972242521),(973,1720444882952577055),(974,1148536116574019782),(975,3383639),(976,117110136520868),(977,1720444883153903647),(978,1720444884228038718),(979,1031445275377049801),(980,981897982156013608),(981,9445872506202152935572),(982,11437373172956122243103),(983,1153061709319864540),(984,1148539965200285846),(985,3383679),(986,138003609215111),(987,74958086829581520803012663),(988,8744567407048492089396),(989,8744711522236567945300),(990,136904767930464),(991,1153060609405583580),(992,13208440776058034642985),(993,120960574963893),(994,140754200109225),(995,1153058402261139528),(996,141295700902008),(997,140204712886453),(998,29319919509905216216023062),(999,4685968444013859799128),(1000,262463237744553761983627837444),(1001,314473344153958015459305963568),(1002,12655038453846748471366),(1003,74962477438447873818656888),(1004,8707894651363880632489),(1005,1589822351414583366),(1006,76775645023141753464930473),(1007,1040449725517078678),(1008,1153061709319864508),(1009,999917328266346631),(1010,140754200436937),(1011,81919253839900),(1012,135803981824147),(1013,954868135906754644),(1014,136905774579798),(1015,756686656652083240),(1016,900801844728102964),(1017,1135017065582436433),(1018,819737051435286580),(1019,1040457421158785193),(1020,1116974629257904180),(1021,9445872508951536042172),(1022,9335097462319832539309),(1023,1143996227424780340),(1024,1080945831702069300),(1025,111225344864159682557190192),(1026,17181909207),(1027,141300466098309),(1028,17181909175),(1029,136905708085417),(1030,1153054008510218409),(1031,7933005284632488460420),(1032,1153060609606779061),(1033,16712007895),(1034,120960709206164),(1035,9445872513899338105005),(1036,104465886945415),(1037,1035937876733272169),(1038,38386973864503723826798623),(1039,103366375415956),(1040,8855482103757322895496),(1041,1085495064887853192),(1042,9445818463007429755049),(1043,127554691555464),(1044,3383655),(1045,1153061707239112815),(1046,1157560356446814358),(1047,77380587593335931865440432),(1048,1031442526463664276),(1049,1144045712428294318),(1050,11437445227251558064150),(1051,3579091737048976588822),(1052,4686017983609291014166),(1053,959359089606967336),(1054,14429905059),(1055,1085478022457639048),(1056,70126147164355531113824388),(1057,9298113886230101631065),(1058,567036991036003969187728384052),(1059,8560320698775009566884),(1060,70126147096801536703266948),(1061,62267206887067865901768840),(1062,2892105),(1063,257520848017082022251635195912),(1064,257520848090868998546473402376),(1065,9445881522749001547998),(1066,125908377215123),(1067,105015642783906),(1068,17614238560735380225211535125561524228),(1069,12618144956902229598278),(1070,9335097462319832735940),(1071,117660966109317),(1072,194072325898302),(1073,28413003779744716084789270),(1074,210019539738718),(1075,125358553636948),(1076,4685909874676097925151),(1077,3579091739248067010630),(1078,255046176938117856474140295190),(1079,11474298200596664598550),(1080,3514697),(1081,12987016787982040104977),(1082,6641507992001781465140),(1083,103366375415972),(1084,1153060607593193620),(1085,77682671415708311308050484),(1086,9445854490153905987752),(1087,1031427681043259565),(1088,7859218307238809895077),(1089,626472924403049034315885871304),(1090,619027450555899340452879679642),(1091,279807698323500492044639076432),(1092,279807093712985204193801928752),(1093,103366375415941),(1094,99517749108884),(1095,109958746873937),(1096,139104932913321),(1097,26599578080273431238328342),(1098,8449514108801221148808),(1099,8560320698775009263749),(1100,1031445275242299525),(1101,9371909852130196578344),(1102,9224480046622218576019),(1103,16712007911),(1104,136904701436071),(1105,122610379292876),(1106,16712081591),(1107,574473397053909695618010652836),(1108,1044961022799618212),(1109,118211795779732),(1110,9445818464106941358256),(1111,1139547600828686421),(1112,9445872513349582291125),(1113,1720444884228038750),(1114,136905774579814),(1115,38387564232378274579873840),(1116,1724939137402593318),(1117,1121523316177813670),(1118,103915996954748),(1119,136905708314825),(1120,1107994922022486151),(1121,74960337616136971368841336),(1122,1144046262788087982),(1123,1049450876786745509),(1124,16711999689),(1125,119860593524832),(1126,125906229543045),(1127,141299526451350),(1128,14228103198),(1129,125356406186036),(1130,9187564044322738249780),(1131,9076838540034976899143),(1132,792729753027379335),(1133,16711999717),(1134,140754200436967),(1135,6862977018274482765959),(1136,38387453493358240603758623),(1137,140200014921894),(1138,103366240837765),(1139,1116972980930379901),(1140,1135043455539413044),(1141,596741507091464576815783280772),(1142,8154384229017440518280),(1143,136353669947512),(1144,9445872513900143747260),(1145,8855473099851636269140),(1146,138552827387990),(1147,1585381974309847128),(1148,572005537026596895),(1149,117112082825397),(1150,136354743689336),(1151,136354743648341),(1152,13208364209916567281737),(1153,812122821762932697843544432657),(1154,124806717800596),(1155,8781690634858913120422),(1156,118211795779765),(1157,77380661420849018577494191),(1158,8892371100950437871782),(1159,812120101089506725772176728081),(1160,1080989263015518249),(1161,1040432131183132807),(1162,13023910283276955811888),(1163,1544804498760589406),(1164,1080963973643952151),(1165,1108016912255041711),(1166,1040435979809628310),(1167,117659959222405),(1168,9076816013242291151026),(1169,574468863360725217921069293734),(1170,9335079439122209472566),(1171,9445872497403912102053),(1172,140200014946454),(1173,1026940575633997924),(1174,1135039055814598697),(1175,1080980464439009321),(1176,1121500773102297223),(1177,9408979012556504359090),(1178,14228414585),(1179,12148039801),(1180,138550545686580),(1181,1112515014659842217),(1182,136351522422869),(1183,9076870068535266418886),(1184,138555109081141),(1185,136353669906485),(1186,959382179284066437),(1187,12618036868861905264713),(1188,1116992775226073129),(1189,1116992766971650089),(1190,70126184003803232857030790),(1191,1135007169977704471),(1192,1153060608667254963),(1193,125355601207437),(1194,1121500773102297238),(1195,140754200363191),(1196,135802303979668),(1197,13208332683068834390054),(1198,15302557817),(1199,8486403092793753395252),(1200,8855473082259450224692),(1201,126459139039334),(1202,8855464075059792781364),(1203,8855464076159304409142),(1204,1080989268317249641),(1205,8412616117600708796470),(1206,8412670170691841892436),(1207,8855464092651978825812),(1208,1080990362527146085),(1209,63777589254200074196631684),(1210,16913301625),(1211,15302295673),(1212,5192923331761425261497770068058322),(1213,8412616116501197168692),(1214,8855464068462723014696),(1215,824257697989820468),(1216,1585388571379613776),(1217,103366241173637),(1218,812122821762973238486863740936),(1219,257520848017082022251635179528),(1220,1080994217999302821),(1221,1080994217999442085),(1222,77380587620358628872519861),(1223,9445881522749001416894),(1224,77380587534779238151790760),(1225,954832945628569655),(1226,1144032512986611838),(1227,1139540462862303411),(1228,1130538760830238870),(1229,8412674663849934520452),(1230,1117018059497611305),(1231,12987079838376621965341),(1232,9445881522747390746814),(1233,77078171589914098054824056),(1234,633902378470284645573112332408),(1235,1153060607593251003),(1236,1026932878649893029),(1237,13208337187766832390185),(1238,14093884489946423025695),(1239,633902378470284644474674446456),(1240,1144034165945630846),(1241,136905708314793),(1242,139653278580857),(1243,227057674731582),(1244,140204713017532),(1245,1040453574143418569),(1246,9408979023553701462238),(1247,139100503318676),(1248,980480551227314684194674253890),(1249,139100503318692),(1250,136905708413157),(1251,210015244607582),(1252,141295700902000),(1253,1148557009174192318),(1254,108312969494662),(1255,76473450488747290592059524),(1256,16644022288),(1257,279805884528888652334526677000),(1258,968378385771700374),(1259,12987079838376689074207),(1260,1135026967160701076),(1261,3088743),(1262,8560329705974398263431),(1263,945861454095721044207530131508),(1264,74357830281905344559374511),(1265,981902380337037398),(1266,1153024870982221999),(1267,2109610787560546446077945300156424),(1268,9335097462319832473769),(1269,968389382095954055),(1270,8892371093253386739848),(1271,9150670547930928717944),(1272,8412674679794329354372),(1273,9445872508951535780027),(1274,1144030860094988372),(1275,1144052852139499615),(1276,74357830281905344559308966),(1277,139652338819167),(1278,15643275875352775950416),(1279,74957828471584446420279351),(1280,77380144848943670346776751),(1281,138000857333908),(1282,9150346249170507038840),(1283,9076838533990616055943),(1284,15906472077),(1285,1661881595122647120),(1286,279807093712985205293581991984),(1287,968391031363379333),(1288,1112516666678870180),(1289,609136625549358428175966994566),(1290,8560293666731079549064),(1291,1044949476249747589),(1292,633902378359595187678180262094),(1293,1144052860663341242),(1294,1108003719927611575),(1295,9335137994716478775460),(1296,16980582583),(1297,77380661420849022000152751),(1298,564565342160642619732658978904),(1299,77380587620352029118341288),(1300,1067478469435760772),(1301,99139259408901681300668424),(1302,74357424264358147300638888),(1303,9408961004756541432034),(1304,1076486768202145926),(1305,106389641527148872808988745),(1306,117110606307506),(1307,8412530547011919970436),(1308,12617996333166656675871),(1309,98967321780264),(1310,16712081640),(1311,16712081609),(1312,12986944728738331959313),(1313,9445854472558698995752),(1314,125355600846888),(1315,138549740380200),(1316,14228455464),(1317,136350717157416),(1318,9445872513900143747292),(1319,995412079304810628),(1320,13023910283277224443984),(1321,1049447026616762533),(1322,15680241429891131244592),(1323,125355600879656),(1324,132504641413286),(1325,136350716829736),(1326,756686659403808808),(1327,1035941177416278153),(1328,2089209),(1329,1860038329056813126),(1330,16980582646),(1331,15237474528978331689033),(1332,139104933036273),(1333,44735273277030175538348119),(1334,29319919527920164951162902),(1335,136900472979496),(1336,8892375604550803300525),(1337,118209782030471),(1338,314470925933356883129806602257),(1339,9445818463007429746864),(1340,7932856639454627004456),(1341,7785431311700773118084),(1342,1035950523265114246),(1343,14093884491596093440062),(1344,279807698175895011508389281840),(1345,15301812320),(1346,9150404781668722991189),(1347,1153060609539350696),(1348,141299392331924),(1349,8855193826645483528232),(1350,1062977070912282788),(1351,12618144951954359902239),(1352,1153058410315260133),(1353,1108003720128938134),(1354,1139547611433148645),(1355,103366958029716727928528918),(1356,68916630976875698041798824),(1357,8154032891064920768574),(1358,136905171460325),(1359,140754200355045),(1360,38387564223371075929227344),(1361,120960709206212),(1362,120960574890117),(1363,1135000024628928636),(1364,1031445275242807497),(1365,959376683940782227),(1366,16644022368),(1367,9224480049372071608498),(1368,120960574963845),(1369,4685909874124731400214),(1370,574473397570472579475550011524),(1371,887312492832915590),(1372,74356280534697629862477956),(1373,1139528917520589001),(1374,1080994217999245484),(1375,11342110805),(1376,77380144848956864352297136),(1377,1107986125593821331),(1378,1071983720276615337),(1379,9445881516150320775343),(1380,3579082729849721446422),(1381,3579082729849721643039),(1382,140200014823574),(1383,127005875388591),(1384,127555161366691),(1385,1031427680908943508),(1386,140754200338601),(1387,9482766000939929952343),(1388,139652943691981),(1389,99139628415845147576156228),(1390,1031445275242733716),(1391,110512261218452),(1392,76775977105068579482034350),(1393,1031445275242733749),(1394,71637304411861567680061588),(1395,1031441426750709908),(1396,1153060609606910125),(1397,16980582631),(1398,1108007568553951367),(1399,1121518367436087431),(1400,1108003719927685270),(1401,16980582615),(1402,5152341178370962201361577613508743),(1403,9335137996365948010660),(1404,574473397570472581674774593668),(1405,1860056472676524126),(1406,16712081637),(1407,17181909223),(1408,633901773896604304573170491524),(1409,633902378359608698477062373582),(1410,9187527987482803634230),(1411,1400679964231917606),(1412,1148557008569884834),(1413,1585388571379613784),(1414,116010624778388),(1415,117111143178419),(1416,633902378470293669817414828194),(1417,9445881522749001294014),(1418,1153061706366836926),(1419,74357424264358147099312296),(1421,1108007568822427783),(1423,140754200436905),(1426,136904567349449),(1427,4868347811700819969224377199304756),(1428,8892362086054467592393),(1429,77380144848956864486310063),(1431,140754200338633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c5e0d9855b162d 0x123258cc3510b99 0x115c100448d82de 0x2c860ac80e8963b) (w 0x19f633e8b1d0fc1 0x1bc258ec477095d 0x1f842f882c106a2 0x272c58984830d96)) (q (w 0x1a3c33a8201131e 0x8e42af4b2389ca 0x23343eb4b2d8776 0x27fc374818b09da) (w 0x18cc1b58b2d08ba 0x102c26d86cf03da 0x1d9c1d5830f0e52 0x1334457877309ae))) (q (q (w 0x25417a8a6c93ff 0xe1432a861b14db 0x1f5a596c63306d6 0x270c27688cd01c6) (w 0x1b3c59686e90316 0x2c8c3c789ff09b6 0x13343b984d70ece 0x22bc266875b115e)) (q (w 0x31623780c48faf 0x2b24374808d1239 0xdac31949ff9596 0x19541b589fe9647) (w 0x136c36782130c66 0x13343b987d70eb6 0x185c1df47d7915e 0x25432a46178776)))) (q (q (q (w 0x8fc07383be93ff 0x2cce01d83d89663 0x12c259ac4670951 0x61411c84a105f6) (w 0x2cde1de83bb0a06 0x19fa0e1c1c30765 0x34432e83fb15ee 0x25f257bc3df0196)) (q (w 0x179435049119222 0x209c377813692fb 0x27cc25d8b369673 0x1e2a59bc44f11e2) (w 0x272a59dc6b50802 0x25438249cb8906 0x263c1a881828e0b 0x2cf62728b090be2))) (q (q (w 0x209e3378055104d 0xfee36283fb0d31 0x2cfe36684010d31 0x4ca5a0c07d0339) (w 0x3744f486ef0ede 0x248a5a1c3ab0b06 0x11e4257839d05a6 0x1dbc0c38ad10d96)) (q (w 0x1dc21cec1e703de 0x23fa491c6ab0802 0x2d16394868f166e 0x23fa5a3ca27071d) (w 0x2d163948b45083a 0x264446083150529 0x62c4df8431131a 0x156c0c44b498096))))) (q (q (q (q (w 0x38c42b821d0362 0x1f437c87111692 0x1a3c4df89c30106 0x6241a8816a9693) (w 0x2a120b5c21d06ea 0x2d1426d86cf1692 0x1f5c39483c5157e 0xdac1d14189915e)) (q (w 0x1e1c57d86330b6a 0x1f2456b875b0aaa 0x1f5c457850f0312 0x191459b864c8313) (w 0x6262668188950b 0x6240f688af1279 0x16c02c4189899a 0x215c3744059817e))) (q (q (w 0x66c3ad80e3165a 0x23c40c284bf043a 0x1d6a02dc68f13e6 0x16c596c7870bba) (w 0x5aa02dc4d70ece 0x19d458488f10582 0x1e3c28087e10be2 0x45c26b876700b6)) (q (w 0x1ac202dc68f061e 0x136c367805b043e 0x16e45781890fae 0x22bc02d81ed1279) (w 0x155459687c880b7 0x1f5c457850f00b6 0x272a02dc4cd0312 0x5ae36581ef0402)))) (q (q (q (w 0x6b20c4c41d166d 0xf6c42b4675960e 0x45c57b868a87b7 0x3c2d347d78802) (w 0x1cb2457c0130012 0x1d8249ec76b0312 0x6124e5c76507ce 0x3744534af793e6)) (q (w 0x8e611c885c914f 0x53242ec2fb1639 0x5a42544b0788ae 0x5641de416982de) (w 0x12d44788b1d8dfe 0x106c2a8844f0966 0x14144f0814c965b 0x101c5464b378976))) (q (q (w 0x147c25d86fe951b 0x6a42c28a7e968b 0x1d41af830c8353 0xb0e1618a0880eb) (w 0x23321afc4eb07e9 0x13b44f043f58316 0x4861f781208b0b 0x9623b1c4e90ec5)) (q (w 0x106c44142598446 0x10362068b429107 0x24020a9c4bf02a5 0x6f40d443e587ca) (w 0x2a5425a88828353 0x23362a887e49107 0x148c2938505160d 0x278606e8a1e9203)))))) (q (q (q (q (q (w 0x282639684210ed5 0x1bb2583c4db0d85 0xcf45834b438a66 0x128c27d4b0780b6) (w 0x23343de85530842 0xcf419f850f0e3e 0x11ca19fc05b160e 0xcf43ad42b38566)) (q (w 0x1d4a19fc33f00b6 0x7a42df44a389b2 0xfd444687068f7b 0x28ba383c68f0316) (w 0x12061d584090902 0x1a82466c55111b9 0xf8c3554a2f8d76 0x1aba1ebc3d70d52))) (q (q (w 0x1aa2583c3e707de 0x1aee35d8a2f07f2 0x17962f28a8b12f9 0x16a3ebc7d70cb9) (w 0x1bfa02dc33f0682 0xcfe1d58a8d02b2 0x1b1a1a0c267044d 0x5324bec6c507c6)) (q (w 0x2f24d3c6e5134e 0x334068869708ea 0x25c64b889ca817b 0x1b1a3eec1710fb9) (w 0x1c8a4e5c6cd07ce 0x1c62517c72707ce 0xdcc3d447198a06 0x24541d34a8b86e2)))) (q (q (q (w 0x2d261028b12922b 0x17c25a5c3870c79 0xe140a94b4d82d6 0x140438a87ae969f) (w 0x2d46083814c8e2b 0x2d4e1d5840b108d 0x2d561b883730de1 0x1e025abc385106d)) (q (w 0x1bc23c0c37106e6 0x2d6625e8503046e 0x37e1d580df112d 0x15fa3eec7dd1589) (w 0xc9a5adc1db03ba 0x6ea5aec79f070a 0x4c1124b5f8322 0x91412082af001e))) (q (q (w 0x9fc117829a96c3 0xbcc386422f8502 0x16d447b42818a76 0xa7415083968537) (w 0xdc41b985cc8e1b 0x1564049832691ef 0xe9c4cf89c08ab3 0x235c192499f8562)) (q (w 0x14c24e0c52b11af 0x133c3ad453191ae 0x9144bb48d78d86 0x28160278a0496c7) (w 0x158e0fe80950ac5 0x18025b2c4cf0e21 0x13a45a44b6790ae 0xcec09e80ea9693))))) (q (q (q (q (w 0x1ef425f84c50e72 0x7b40c481a3033a 0x12e454c473981fa 0x21f427f47bd896e) (w 0xdc4182831690fb 0x19f60b5867c9533 0x19fa5b4c2d50959 0x20bc34f467f8996)) (q (w 0x1a741cb482f87be 0x15041b8851d0d3b 0x2db626c876696d7 0xbd413f8a670b2d) (w 0x9fe12a83f1008e 0xe140fe81bd0e09 0x113c203833e8b2f 0x25443787ac8e0b))) (q (q (w 0x10dc4bb47ad83fa 0x6140a6847d16d6 0x7bc0f386610402 0x132c3dc443783da) (w 0xc8421b89b90a1e 0x21bc3ca8a2690df 0x140447882010306 0x26e422b85f106e2)) (q (w 0x23c433f8321086e 0x10de2808321086e 0x19fe0e080f510c5 0x1a5c26585651279) (w 0x3f435a4863812a 0x532431c1ed10c6 0x27cc25487fd08f2 0x113c1d5840715ee)))) (q (q (q (w 0x218c3bb84cb0ed6 0x218e36981ed0d2e 0x8ba06ac0d50335 0x166406080910162) (w 0x16e400b856f0f3e 0xff407585c10b6a 0x11c3b384570742 0x23c429082c705ea)) (q (w 0x1ca40fe80950c36 0x1ba425f836516aa 0x67443c87390346 0x1df4387808708e2) (w 0x7b431983870d1e 0x832048c6550d62 0x520a0c13d0282 0xeca00ac1ef0402))) (q (q (w 0x9543d641bd837a 0x193c2cb86aa845f 0x8bc3904597916a 0x165c26c876b0c9a) (w 0x8be19089fb037a 0x233411784d90dc1 0x2cb43f28a651012 0x140c5b0422f94ca)) (q (w 0x14822c8ca4d0b22 0x165e0d184bf1312 0xc7239cc3470e3d 0x280218ec3c10b96) (w 0x172e0f386cb030a 0x28d23d6c0f512b5 0x21be0f688f1097e 0x232a45ac6cb1201))))))) (q (q (q (q (q (q (w 0x532466c37106e6 0x14144f4817d1656 0x5f620f844f0976 0x32c06781ed0335) (w 0xa8e04382a29203 0x24f6230813d02ba 0x24ea4c4c0fd0d85 0x89418b493b83da)) (q (w 0x42413683dc9403 0x1c0c5174a67890a 0x28be26c86bc8e07 0x8a2248c4910959) (w 0x7b45a34b2b855e 0x1ce61a28738968f 0xc844fd88630cb1 0x2dae1b683a890c7))) (q (q (w 0x124c35a84cf086d 0x10de249843696df 0x10da3c0c7811169 0x2dce3b58b71899e) (w 0xe145bac5630c99 0x2dcc26786c5124a 0x2a0a492ca830996 0x28ea492c925068a)) (q (w 0x2dce3fd8a3b83da 0x7b43e78af71669 0x133c279869907be 0x113c1d185b90bc6) (w 0xe145b983650cba 0x2cd61a2892516de 0x1b4a5b7c4cf0da5 0x10da5b9c4cf086e)))) (q (q (q (w 0x38c0a64437832e 0x27cc57b89c313ca 0x1a5c43181ed0dda 0x10de1a28197086e) (w 0x257c56d486396e6 0x107411684ad0d7a 0x19845a2831d030a 0x113c0f681ef0e0a)) (q (w 0x141425e84bb0ff6 0x14ac23384cf149a 0x17843d98863070a 0xd1427985e910e2) (w 0x19842e585cc8a0b 0x2c2c2824adb83da 0xd1427985e90b7a 0x1bfa282c863070a))) (q (q (w 0x1fec25d81ef03da 0x1b1a431c44f149a 0xcfe22781ed067e 0x206c45784770951) (w 0x133c19f818915ee 0x1f5c431837106e6 0x14141ef83ef080a 0xcfe492844f166a)) (q (w 0x198412286f50369 0x7bc0f6831d1292 0x12cc25d84bd0766 0x113c52687fb12a2) (w 0x257c023884e863b 0xbec30283ef0d7a 0xb8c38285cd0d8e 0xd142278adb03da))))) (q (q (q (q (w 0x1b4a282c3b30386 0x7cc4304437886e 0x19840c2821d0746 0x12fc21b8385146a) (w 0x141447889f30fc2 0xdc41b28345089e 0x13c40e1831d06e6 0x10de1a2886a863b)) (q (w 0xc76492831d067d 0x2494278886f11ad 0x7b44bb431d863a 0x8042438540867f) (w 0x26d2243c1ef0d96 0x21c08845058be2 0x13cc0e081118996 0xdcc49e87e08e0b))) (q (q (w 0x27ec28289770a1e 0x17a42de8b0b0642 0x14144bb850f0e0a 0x14161a28911148a) (w 0x1f5e3738a8f0ca5 0x148c25f8a3512ed 0x16f41d1484f867e 0xd944bb87050bd2)) (q (w 0x24441a2850f109e 0xcfc2828385148a 0x1294148433f863a 0x141626786cc894b) (w 0xc92382c31d03da 0x133c30242238446 0x17a42de83a705f2 0x7b41a2840109e6)))) (q (q (q (w 0xf341918674909f 0xc8e07a854108ce 0x213c0f684cf1695 0x2a64122897e909f) (w 0x2d240b785cd0362 0x5344a48b0903c6 0x1c540f381ed0efe 0xaa2430c7af08b6)) (q (w 0x70443082a98ffe 0x16c287884f0386 0xcfc51d870509e2 0x198424385cc909f) (w 0xdf4267848783da 0x13cc2f485bd0746 0xe8c4fd83450802 0xc8427985e90b7a))) (q (q (w 0x78a430c401068a 0x121c4a485cd05ba 0x70c0e082a903da 0xd941b8837310c2) (w 0x143c51d8705109e 0x18ea0f1c4f100b6 0x17a42de83a3070e 0x13943558b0709e6)) (q (w 0x17c41b28a8b1626 0xecc32e86b51612 0x19fc3b84487868a 0x246459e86e7070e) (w 0x1a2c3898b490ca6 0xc7424383450642 0xdc419f87e108b6 0x19fe0f185010a46)))))) (q (q (q (q (q (w 0x2cf458483230c9d 0x20a4190863f0c72 0x15741be84f30bc2 0x16f41d1837d070e) (w 0xd941a284f30bd2 0x19fc20085010a46 0xc7419f81e3090e 0x13a417c86068647)) (q (w 0x8740ba81831112 0xc8c0e0877f1612 0x1f8422383450642 0x1404291837106ca) (w 0x78c243867f0802 0xc5a0c1c31d067e 0xd9411d8523097a 0xe1c14083a30e5a))) (q (q (w 0x17a42de8659068a 0xc8e3c5834509e6 0x133c19181c10551 0x2cec243805b0a1e) (w 0xcfc18e81e30306 0x78e43986048307 0x2cfc27985e90b7a 0xe141a284cf0d9a)) (q (w 0x41c331432383da 0x16d448a879f12c2 0x181443982f902f2 0x198459f88570d96) (w 0xc8c0e189490d9a 0x28ec1c2834509e2 0xc740c181ed03de 0x121e5878a348647)))) (q (q (q (w 0x1a8411d84cf0d32 0xe141a286af0502 0x186455481288abb 0xe9c1b28523097a) (w 0x18fe2f485bd0746 0x1b342f2823b090d 0xd1431f84cf09e6 0xcfc0c18323070a)) (q (w 0x2aa4306463f863a 0x21cc1b28523097a 0x13cc2f485bd0746 0x157431f84010502) (w 0xe1419f8345063a 0x1b9a2aec3230306 0x1802306c6cd08e2 0x2340f98b4f102e))) (q (q (w 0x1e7c3d983270a5e 0x10e41d386c70b6a 0x18fe1c2834505e6 0xeac20584470775) (w 0x24542ec89610936 0x21cc17c81790b76 0x18fc35e823b0c0a 0xe141a284f11292)) (q (w 0x18fe0e0860d0802 0x111c17c81791419 0x12fc1b285210c0e 0x21c2388a3510f2) (w 0x183420083850c7e 0x42c37b46078382 0x70c30383b28c7f 0x60c19f831d0aba))))) (q (q (q (q (w 0x13b41e941838646 0xc8e26786c2863b 0x178219fc18303da 0x60c541455d95f6) (w 0x21c2cb8a348c0f 0x14841dc88fa8b2f 0x28d40d184bf098a 0x181c26786c3010e)) (q (w 0x1dea0c1c183067e 0xbbc5b5433f810e 0xc9c047855885df 0x181e2aa81828ab3) (w 0x136436684710fad 0x1e7c28787651392 0x198e1a284f30bc2 0x181451a84c50f85))) (q (q (w 0x18541b284d90432 0xe8c0c1866305f2 0x13cc2f485bd074e 0x18561a286071222) (w 0x27ea331c4cb0ec9 0x1daa33fc3210a96 0x18541c284cb0a96 0x8d44c246158306)) (q (w 0x271c3c14235808a 0x16f443986028e0b 0x152c44d84f30bd2 0x155435783450642) (w 0x2a9430b46038306 0xeec28b823b15c6 0x2c1c49187138756 0x1a8411d860307be)))) (q (q (q (w 0xc842a5889b0502 0x60c2aa86af068a 0xbd430c46038c2a 0x17b402584a48ef7) (w 0x1c9c11d8aa510aa 0xd942f0879f0ef6 0x16f41d382e30746 0x12961a284f30bd2)) (q (w 0x15761a2855d09e5 0xc94193802d04b1 0x152c382861f0aba 0x129414082f905d2) (w 0x1e7c1d183a706ce 0x17a42de85e10f66 0xb633f834509e6 0x272417c854b0c3d))) (q (q (w 0xbcc31842598a1e 0xb42f485bd074e 0x13cc0c186150c0e 0x133c35e42e9868a) (w 0xa3c205862e894b 0x18c445986270476 0x964192824f05d2 0x1ecc3cf83a705c6)) (q (w 0x13cc2f485bd0bc2 0x1854303802d068a 0xb60c1867f0306 0x272417783870c41) (w 0x16f401682b1070a 0xd1428784f30bd2 0x8ec389402d8306 0x15541ef85e51246)))))))) (q (q (q (q (q (q (q (w 0x60c301802d07de 0x1554357402d8c2a 0x1b1c23886e284b3 0x143c08889768563) (w 0x44601683b30382 0x143c1c2854b0551 0x3941e042e980b6 0x1174085866b048a)) (q (w 0x2d3c30081b1113a 0xc9c297808d03e6 0xe9c2da879f0f66 0x60c0e082e9068a) (w 0x181c0e186cd05e6 0xecc4a484ed0756 0x1114158802d09e2 0x181c36682e9068a))) (q (q (w 0x70c0c1854b0552 0x16c01683b30382 0x102c18e42ef8a1e 0xac4233824f0756) (w 0x1ecc459852b064a 0x1af40f185b50f3e 0x1b342a582a905de 0x13c402d850f1292)) (q (w 0xba40888607068a 0xb40e183b30382 0x1ecc4e041e38306 0xd141d385b50f3e) (w 0xac4305810905e6 0x111407180e7029a 0x2564261818d031e 0x28d423881f70346)))) (q (q (q (w 0xd142a5860d03da 0xecc0e082e90c0e 0x21c3c281830386 0x2b9c36c41c3805a) (w 0x28d423881c3098a 0x4440f1808703da 0xb601683b30382 0xd9425784791169)) (q (w 0x15541d383a305c6 0xd1414085048223 0x25da0e1c02d01fa 0x7de01681e381fa) (w 0xaa618f86f50155 0x113c158c5551049 0xd141d382e3083e 0xb40e185e90b7a))) (q (q (w 0x70e1a284f303ee 0x1292174c4250531 0xb40e182ef81fa 0x8ec02a82e88387) (w 0xe9c17181c305d3 0xd1427985e90b7a 0x26da0e1c02d03ee 0xd1451c431d83e6)) (q (w 0x129607e863c864b 0xc943cf829b0561 0xb41a2841f089e 0xd1417988368537) (w 0xc9407e86cc864b 0x7dc01680950536 0xb214dc1c3037e 0x70c14d81bf094a))))) (q (q (q (q (w 0xdcc26785cc8537 0x12a416b859106e2 0x107c2aa81870562 0x7dc0168695089e) (w 0x16d44228a62864b 0xbcc26783a70d6e 0xb41a280fd0a0a 0xc9414d81f704ee)) (q (w 0x15763cf89468537 0xe9a2c8c0fd0d79 0xa54171824f0fb6 0x8ec02a842505d2) (w 0xd140df81e30b22 0x6fe14d81c3005a 0x23411b8aa512e5 0x10dc3e685cd06ca))) (q (q (w 0x209c12782d30d6e 0xb8c54c82950cd2 0xba411d8855084a 0xd142c8805503ee) (w 0x133c0df829b005a 0x10f41f2876c837f 0x15e40b382cc8387 0x59e0e183e512b6)) (q (w 0x12920e1c37b09e5 0xe1c016829b899e 0x130411c41bf837e 0x109411d8292859b) (w 0xdee21286688527 0x7b41ed85551019 0xf96212884687b7 0xf9c2a58b710a09)))) (q (q (q (w 0xd142b14437837e 0xa540b78114894b 0x20bc11d8055107e 0xf141ef869f0db2) (w 0x4560c3855507da 0x1b2c02a8169107d 0x19345428645089e 0xf7c0168115094a)) (q (w 0x15540df83ed07c6 0x6fc1f683df104e 0x45621b8b6f005a 0x6fc08a83e70a09) (w 0xe1421b8b6e822b 0x152c5b84115822a 0x1a2458a830082d3 0x25c438182e91612))) (q (q (w 0x2cf40f143e38a96 0xb419083e302d6 0x5ae0b4854b037e 0x14140b583ff104d) (w 0x5a40df83df005a 0x193c2b1877682d3 0x2a3c14d416b8dc6 0x12820f1c02d068a)) (q (w 0xeec343817d06e6 0x113c47887fb143e 0x9dc4b5839d0756 0x1e020bec55507be) (w 0x1b6402a885d0de6 0x1e7c5b781e302fa 0x27ec0b581110b6a 0xc840c3855515a2)))))) (q (q (q (q (q (w 0xb40df83df068a 0x4540b485050223 0x8ec1a0829482fb 0x78e06f805510aa) (w 0xf7c1a28b7505de 0x6fc1ff83f3005a 0x259c0f186d88537 0x209c5b7816b0536)) (q (w 0xb41a2817d07fe 0x5a408881bf07be 0xffc3964111822a 0x5a44fd8110822b) (w 0xadc1dd41118642 0x32c0f141698576 0x3f4016416b96a6 0xb3411b41118222))) (q (q (w 0xa541698275001e 0x8ec02a82e91532 0xc844b8870302fb 0x78e0df83df005a) (w 0xeea08ac1150f15 0x2d84004800f0456 0x1a1c34482d70026 0x61c2aa82b10952)) (q (w 0xfb4396429b889e 0xfb435e42b18eee 0xc940f142b78d8e 0x206410487dc83c7) (w 0x27a40b58271001a 0x2b1438083ab05b6 0x44419281e303ee 0xc8401681bf07be)))) (q (q (q (w 0x1b143d686bc805b 0x44634c86b70d8e 0x13ca0dfc02d0645 0xcfc0e083cd13b6) (w 0xab423481bf03da 0x95439c86a70306 0x1d543ac802d0e3e 0x78e30385e5005a)) (q (w 0x2a0a0fbc0851091 0x2b8c19142ad805a 0x121c19142cd805a 0x8ec166851b005a) (w 0x60e0c181e3055a 0x26220f1c9010cc1 0x60e0168183099e 0xb363728927134d))) (q (q (w 0x2c72177c4670761 0x2b9429243238a32 0x28d40d184bf098a 0x299c333432583da) (w 0x63407180e7029a 0x28d44ac81a3031e 0xc94466867b0756 0x6fc0f682ad0306)) (q (w 0xb60df8087005a 0x1d9c0c1c4d90d9d 0xab627f81bf805a 0x1dcc3c38ad70889) (w 0x155428787c90e52 0xd0c39443258aa6 0xc942a9833f8eb6 0xab601682ad064b))))) (q (q (q (q (w 0x8ba1a0ca2f0e41 0x10d42a885330686 0xd0425182ad0866 0x172424b863c8683) (w 0x1a6408886d301ea 0x202429983410d8e 0xab421a84330aa2 0xd0c294822e8223)) (q (w 0x1b7c35b86d91686 0x10cc08885511012 0x1e3a088c2ad086a 0xb43478b470122) (w 0x4443ad833f0123 0x8be088887d005a 0x7b42cb83731321 0x446088822f055b))) (q (q (w 0x12dc4ac851b0631 0x442117c08709fa 0x6fa088c02d064a 0xab40c140918122) (w 0x1d6c19f80910ece 0x143c3e44091805a 0x158c32a4183805a 0xe1401684710dd2)) (q (w 0x6fc016875b0306 0x246048802d067e 0x131447d80731351 0x60e04381a3033a) (w 0xc7c2628a530f41 0x60c0f8851b0f86 0x2420dfc22f010e 0x15c2048c11115d6)))) (q (q (q (w 0x224105411180a2 0xab618183328113 0xc5a192c477127d 0x200a0fbc31f03ee) (w 0x1edc37443418806 0xf8e25a8684873b 0x131a1f3c4cf0d7d 0x149a1f9c0cf01a2)) (q (w 0x1b0221ac45703de 0x16ca21bc6bf00b6 0x19ca222c02d00b6 0x3c42c3449780b6) (w 0xb6c25644a18bee 0xf740668b50894b 0x13bc50e45058756 0x278c02d82848a33))) (q (q (w 0x146e26d866a850b 0x158e169800f04e5 0x19aa2bcc4cd0d9d 0x133435f4591899e) (w 0xf9e26683e68b2f 0xe6a300c4b31331 0x180e19a833906b2 0xc7c18d835306f1)) (q (w 0x181e262807286a7 0x183625c84c50665 0xcce11382290665 0x185636e805b0db5) (w 0x1886404818b1511 0x188421382131261 0xbbc1ee46219012 0x18be26c873285df))))))) (q (q (q (q (q (q (w 0x612334c4d50e7d 0x10a451e467f8322 0x138c53286688d13 0x1cc2310c6210d7e) (w 0x215a334c05b005a 0x27540c585cf01aa 0x33406883d881ab 0xe541c985cc8d3f)) (q (w 0x1b0401684368de7 0xd941888a6a8deb 0x1c1620d88408e03 0x1c4e06880cd120d) (w 0x132426782a30cc1 0x22ea151c1450196 0x1db60a280cd15c2 0x95417983430f99))) (q (q (w 0x1e062278a8c8ef7 0x344066800d0ce1 0x1c4e13187128ce3 0x1e0e06580cf0f41) (w 0x27c1b08a7d0671 0x9e23c2c30309de 0x922129c2c904a6 0x1074423427980e6)) (q (w 0x209a164c0d10196 0x19ea3dbc277085a 0x3d4530869710d2 0x1c00885a3037a) (w 0x135434947d7801a 0x1f5419547db8aa6 0xe4412a85a50d16 0x19dc2118429012a)))) (q (q (q (w 0x169c3ed880509fe 0x298434b87d70f6e 0x18e400680070022 0x34008800716ca) (w 0x18e626c85a48b4f 0x1434153835b094d 0xc0c27083f314ca 0xd241a185b30bea)) (q (w 0x34003801104ee 0x2cbc31c47b78296 0x19bc26a86930aa6 0x1c008867b0f6e) (w 0x1a3c53083c5001a 0x19ea2d3c5a7099e 0x219421f467b8686 0x19ec19585af0bf6))) (q (q (w 0x4fc27181b5011a 0x20f433b8255019e 0xcae26b8672836b 0x29942d284d10d25) (w 0xe440da866f0496 0x1dfc34b84e30c86 0x1c305883d0cee 0x1a4a0dac011001a)) (q (w 0x6d45b2443f8992 0x3400380110b4e 0x169e49b8660836b 0x19cc0f184d30d25) (w 0x33c0da86610f42 0x133438841b58196 0x169e26785a68c87 0x22a233dc4d10b49))))) (q (q (q (q (w 0x125a34bc0d10196 0x6d433244978122 0x22ec24082708eff 0x1206066800d0eda) (w 0x11143478891092e 0xc8400680070022 0x1db626a866a892f 0x1c06580cf0f42)) (q (w 0x16941958011001a 0x3400380110902 0x1a0c24b86930642 0x239c2498277036a) (w 0x6d434184970d26 0x3400380110926 0x236c34140cf84ee 0xcae2d3868f036a))) (q (q (w 0x143415083550ac1 0x16cc18183f314c2 0xcac2d28a6509ae 0x17d42d3868f09c2) (w 0x340038011019e 0x1dfa067c2770296 0xcae00680070022 0xf641ea864109fd)) (q (w 0x6d4341841509be 0x3460a280d1019a 0x1dfc38982dd1375 0x11142fa80cf0cde) (w 0xfce0068011000e 0x118429288bd0b21 0xabc1b885030f4e 0x4fc2498abb07e6)))) (q (q (q (w 0x143c067866f028a 0x1c38884450bea 0x1c4449a800d0022 0x10fc0068011000e) (w 0x3400380110e22 0x124c067866f01a2 0x3460fe81a8819f 0x16d209fc4cd0b65)) (q (w 0x5bc247414595f6 0x22ca157c3d907a6 0xe6a1f9c5670bfa 0x33c15582a50a52) (w 0xcce06784e10666 0x174220ac9090b65 0x1206388843f8992 0x1c4420ac4cd0829))) (q (q (w 0x164406782250666 0x19aa199c3330e22 0x33c11284cf082a 0x105431b86f0882b) (w 0x33c14f82ab054a 0x1a12199c3330bbe 0x136c2d944158842 0xaac2878378892f)) (q (w 0x8941148317053e 0x185a24bc497019e 0x174426c892b0842 0x65c112822b092e) (w 0xaac14f82a5022e 0x111421f4117819e 0x278c08b843f8e22 0xaac14f82a50666)))))) (q (q (q (q (q (w 0xa9415588af019e 0x280208bc0cf053e 0xa3a24bc0cf0452 0x11141bc450d8602) (w 0x124c286842d0e22 0xccc4f18227044a 0xa7c15282ab115e 0x125c08b85a3019e)) (q (w 0x10b432f413f827e 0x45c2d1813f0de2 0xaac4578227044a 0x45e067829f054a) (w 0x4fe114822511f5 0x13342d981170cd6 0x105433d4445819e 0x8ac24984450de2))) (q (q (w 0xa9415588af044a 0x105628780cf053e 0x10542e888fb0509 0xaac1998229044a) (w 0x19ac067829f054a 0x33c09f4117822e 0xa1426985d0827f 0xa94199813f0b66)) (q (w 0x4fe06782ab053e 0x4fc3b642858a36 0x105453285d0882b 0x177c2ee88ca888b) (w 0x18b4332844509ba 0xa7c152833313c6 0x111608b80cf0556 0x278c22283431195)))) (q (q (q (w 0xaac14f82a50666 0x18e2222c117019e 0x199426f82af0812 0x8ac24985df0bba) (w 0xd0c09f866b044e 0xa94465833313c6 0x45c06782ab053e 0x10241cb8b02892f)) (q (w 0x24428085470c2e 0x111424b84150ba2 0x124c09f82850b66 0xccc4f182250456) (w 0x33c155829f054a 0x278c21f811704ee 0xaac152829f0666 0x100c3c34117819e))) (q (q (w 0xa16042831a827f 0x2bb404c81cd0455 0x105626084b5066e 0x62c494803b11c5) (w 0x25c04d85f4887f 0x1cc463831a812f 0xf2a24bc1a3088b 0x1e42286c5731052)) (q (w 0x67228dc05b06d2 0x8ba289c4bf0a26 0x60a2a3c7c5085a 0x60e06e854703da) (w 0x265401b839905c1 0xdc4007848b0156 0x23241458283051a 0x6fc2928ab70c0e))))) (q (q (q (q (w 0x4f40f8815d111a 0xd745298027076e 0x21f42898551045e 0xedc2ed40378306) (w 0x256426284fd11f6 0xde01b8791146a 0xde01b821910f9 0xda0c1c27911f5)) (q (w 0x1b4c3a087ff01fa 0x6fe1348324806f 0x4f40aa815d0615 0xde01b878e82ab) (w 0x57601383b701d9 0x14820f8c4510775 0x3b407483b502b2 0x13fc0ae831b010a))) (q (q (w 0x29942a984b3096e 0x3b426a879081db 0x95444940ed832e 0x3b43c7415981ea) (w 0x5761c3877a81db 0x1e3c27f84d50f91 0x9e626c876a845f 0x1e3c076822f0846)) (q (w 0xe0c17287cc81db 0x1d040768036845f 0x3b62648790806f 0xa0e01b84cf0ffd) (w 0xa6a145c7411062 0x28ac48642e1883e 0x16e415881150b32 0xd3409383a9130e)))) (q (q (q (w 0x27f2021c0430e5a 0x243c018859b06fa 0x10c35a8057080a 0x1cb430f82f5069a) (w 0xc641b2822d0156 0xc0c18d8027132a 0xdc3a0828b0506 0xb645b040438ebe)) (q (w 0xc0c29a833906a2 0xb7419a411589d6 0x2ccc509412785b6 0xdc02189b48507) (w 0x35627780d48087 0xa2e09e88330955 0x7860f0844d0a21 0x10c3a8802d01d9))) (q (q (w 0x4ca01bc0370e82 0x28fc3c74043830e 0x3b61a4834b0e5a 0x4ce24985570f8d) (w 0xd0c3a885571009 0x8f414241338266 0x10ac02a88228563 0xbec17e89b085cb)) (q (w 0xc2e18b829106a2 0xcd4185823b04f1 0x2ac2ef87ff04ca 0x1d041818995021a) (w 0x13dc42a89768617 0xac4185804b0bbe 0x1cb43a8830305ca 0x4cc3c7834d068a))))))))) (q (q (q (q (q (q (q (q (w 0x3b60768741006e 0x24e2099c4591581 0xc2e19082e58dea 0x6c03f804b0cd5) (w 0xa7415383788037 0xd7616a8300864b 0xe0e3ab825d0011 0xd4416a82b90b99)) (q (w 0xdbc3f383188733 0x234a226c30f06ca 0x19aa245c6bd0842 0x1b42289c09d0132) (w 0x1b1426f84d114ca 0x23b2204c89f0812 0xdcc18b454784ea 0x158629986d08aa3))) (q (q (w 0x1b422b9cb091625 0x17e4459459195e6 0x1b341c287c10b92 0x16443f286b70d82) (w 0x158436985531012 0x1b1c36886c30d32 0x1f122d3c6bd1192 0x1af42d386d10aa6)) (q (w 0x177446d86c68b4f 0x15843698a950d9a 0x176e36885a70686 0x1b1c2ee859f0d99) (w 0x1b4c2d383430c5a 0x2c9a2efc6d10ac2 0x2442ed8a9f165a 0x158436985530bbe)))) (q (q (q (w 0x10dc2d3834304ee 0x18f221bc6d10642 0x164436045618716 0x234a21bc6c3086e) (w 0xe1436088130846 0x164636786c3086e 0x169e2ee88130d81 0x1b122edc4d3086d)) (q (w 0x16d43d984d113be 0x169c44f86c68bbf 0x1b142248aa08b4f 0xf7c20b84230d8e) (w 0xbcc21b85910b4e 0x1b3c36186890d9a 0x2a84211887a882f 0x1b1c409856107d2))) (q (q (w 0xd0c31686c1100a 0x1a2436682f3082e 0x105e36786c3086e 0x105c2c8ca610da5) (w 0x213448744178d9e 0x134421b45a78742 0x176e2ed86be8beb 0x17240d385f90a5d)) (q (w 0x106c36287ad10da 0x138c35b80f509fe 0x1a6446e86c709f6 0x1b043618343070a) (w 0x69e53086d3100a 0x1b342ee8aff0d8d 0x20143608343034e 0x69e3618a610da6))))) (q (q (q (q (w 0x161a2eec8db11a5 0x22cc45b85f70232 0x100c20486c712c2 0x1b4c34c86cd05e6) (w 0x1b0c0d3855714c2 0x105c53086d30ac2 0x234a08cc6cf0d86 0x69e35e8437164a)) (q (w 0xdbc17c85df0749 0x105e21b86250c0a 0x105a2c3c5df086d 0x1b340d386c1070a) (w 0x1b0c0d3c6bd147e 0x1b3c2c886cf0232 0x105e53086ce8233 0x1afa2c8c67f0439))) (q (q (w 0x19d4269808d0652 0x14aa2efc37d086e 0x14ae07a85df1172 0x14ac36085ab034d) (w 0x105c36986cf0232 0x155c46a84fe8233 0x10dc1e2811912c2 0x46620b86d30d9e)) (q (w 0x10dc08c85dd0d8d 0x69c36741198d9e 0xe920d3c4170da6 0x1b4c181844d0b0e) (w 0x69c17985db086e 0x105c36986cf0ac2 0x25842d5848a834f 0x122e24984370d8e)))) (q (q (q (w 0x122a295c5f50d89 0x69c36084fd0812 0x1adc27184170da6 0x1b320d3c6cf0232) (w 0x46435b81a7114a 0x236c36241198d9e 0x1b341f583f70d8e 0x4641ef84ff0aae)) (q (w 0x14ac36741198d9e 0xf8c1608316834f 0x1af435f823b0fb2 0x138436085ab043e) (w 0x1b1c4b084b5096e 0x69c21188db09fa 0x1b3c21b850f0926 0x46434c84170da6))) (q (q (w 0x69c34486cc834f 0x1b0c36781190d32 0x2d7a0d3c4c90233 0x2bda1f1c4ef03fe) (w 0x2c621fbc17f0d96 0xf0c5768af108a2 0x144c074866b1422 0xc6c0fb808500fe)) (q (w 0xd6c26340e98606 0x1a60328069066e 0xd5408a806f098d 0xc0c03483190636) (w 0x6fa034c3ab09d6 0x11442ca406f89d6 0x1bc2e6811596c2 0x277406f866b00d2)))))) (q (q (q (q (q (w 0xffc1d586990d9a 0x198435e82b7080a 0xe6414741bf87be 0xcd21aac9bb04c6) (w 0xe64029804d10ea 0xaaa029c28f052a 0xbf42e68855010a 0x14c1328b290cc2)) (q (w 0xba411d88310f4e 0x1b1c4e583ef0d32 0x6fc11d87a706aa 0x1544f6405387be) (w 0xd565528512837f 0x26ec3ef81bf0732 0x25ec4b2897d07f6 0x1a2029c30300a6))) (q (q (w 0x51c0ca41bf800a 0xf7434684c7091e 0x2bb4137835b0de6 0xa8427583030466) (w 0x51c0e6866a828f 0xeac1818661037e 0x9bc2898338828f 0x1fc0cac4eb0cd6)) (q (w 0xc5c16083c10046 0x51c2e68b6100e6 0x144a011c3ab0606 0xc0c0118af1039a) (w 0x2d8418d402389d6 0x1a6181807f00d2 0x19844ee80df0cd6 0x8c203806f0756)))) (q (q (q (w 0x1a450382aa80e7 0x19841228b610a26 0x3a2034c4eb0606 0x1a4203859508a6) (w 0x8c203806f00e6 0xebc26487b88047 0x1bcc3d840698926 0x47c023860480e7)) (q (w 0xef407a80d30a1a 0x105412786b71292 0x14c278833506c2 0x1a434c80230d8e) (w 0x8ec35e82450a26 0x3a62aa868681bf 0x16f41d1844d0da2 0x1af41a684f30bd2))) (q (q (w 0x1bfc17f828a823f 0xb2c34684c3077a 0x1fc335811f1292 0xdf41a886c30632) (w 0x144c039806901be 0x8c029830309e2 0x1a6411d8241048a 0x158c19a40df96c2)) (q (w 0xef437f84ab05aa 0x1a45788127096a 0xc0c06f82a70a26 0x8ec12082450046) (w 0x8ec14d893880d3 0x70c1d4406980d2 0x914181828481bf 0x144c4bb83e7028f))))) (q (q (q (q (w 0xb4c37a8399066a 0x70c47b83e68387 0x7361c5881c8387 0xab20e1c1c31271) (w 0x70c08c428589c2 0xa2e17c83a48387 0xce427089770d9d 0xc0c0e187a706aa)) (q (w 0xaae2aa8a4c8537 0xab6292849d0a45 0x1b4a1aac55507ed 0x1e9c1f3439992c2) (w 0x10dc36786f50386 0x139c2b941c38a1e 0xf0e1c587ce8753 0xfbe2a584e71621))) (q (q (w 0xfde28784370af1 0x20c411d801b0521 0x1bd412e83f70d7e 0x70c28784370d9e) (w 0x70e2a583a88037 0x1b3c37a88f70f4d 0x6c1f3850f086e 0x6e28784370d9e)) (q (w 0x2b621d4c05114f5 0x139c4de43f7853a 0x25da1fdc47b072a 0x143c21b86cf0036) (w 0x1be203806e8037 0x102608c801b1271 0xa4e14d829312ed 0x1b4c1be814510e5)))) (q (q (q (w 0x15542a583070d9a 0xd3426486d10dea 0x1b1c30284090d7a 0x51636181190206) (w 0x8cc47884e70731 0xf9c1e483030c02 0x3c42da882912ee 0xadc363803b007e)) (q (w 0xdf4183403b8036 0x1b2c35e803b1482 0x24e408c86610036 0x46408180fb0c0a) (w 0x46417286c3028a 0x1af414986be8077 0xd141a6834b0d82 0xfc02481190076))) (q (q (w 0xb9408c403b8d86 0xa4e1858118828b 0x23dc18b8b611601 0x140418183950726) (w 0x1324368854b0f62 0x22c181833904ca 0x46404e84e70156 0x51402480030016)) (q (w 0x1f4c0fe86b6828b 0x2ce40ba829b87c6 0x1bba15bc119026e 0x46433081750536) (w 0x215c06c842e8537 0x25da172c81913d6 0x16741a686bd084a 0x4c417286b703fa))))))) (q (q (q (q (q (q (w 0xbe423482b70536 0x46427886610926 0x22c18181950d8e 0x274055800b0006) (w 0x18f41c582930d82 0x1b0c30281450da6 0x25da005c0490076 0x61c475813101b2)) (q (w 0xc08c800b0d9a 0x2e2005c03b0092 0x2144a2403b84de 0xe2c0fe811c8117) (w 0xdcc03986d30173 0xd9418184c90da2 0xc0c5b1831a828b 0x65608c8513010a))) (q (q (w 0x25dc3688b610aa1 0x1cc57883930992 0x65418184e70f62 0xf0c155896080e7) (w 0xa4e00d86bd069a 0x15f40fe858f0389 0x94c297827d0236 0x20a43d985990796)) (q (w 0x181208dc5b50b72 0x1b2435c811b1482 0xd341a7822d0d8e 0xa4c1b6801b0d7a) (w 0x8c281837d0c7a 0x1b0c02980730da6 0xc0c47b831716c2 0x1324368862512ee)))) (q (q (q (w 0xa0408f86cc8237 0x25dc47b831716c2 0x1b4400d86bd069a 0x2c34c411f8992) (w 0x46c127868d1292 0x13c41be86c3023e 0xc6403f866b00a6 0x132436888f71562)) (q (w 0x107c034400b8606 0xf1c07a89610d32 0x8c36380530796 0xaac4bb406992ee) (w 0x18f208dc4c90da2 0x258408fc52d03fa 0x1a42e485f90236 0xd8419a86b7049e))) (q (q (w 0xc5c5b085030016 0x1b4c0ca830311ee 0x8c26486d100e6 0xd34097400b92ee) (w 0x47a034c37d0d86 0x93c1e385c90bf2 0x1b344b08069066a 0x51408d40698d8e)) (q (w 0x1a4361863d069a 0x2bc425984ef0d6e 0x8c00d86bd0016 0xc0c26489770da2) (w 0x1cc3698053032a 0x194113400b8232 0x6e1428aef0652 0x267a011c3f70491))))) (q (q (q (q (w 0x141c50c40538702 0x1ce2a4845480d3 0x14fc385817110a5 0x6c40a41198a02) (w 0x46200dc3031562 0xa2452f411b8a92 0x13ca08fcaf10672 0x84162412f880a)) (q (w 0x5161e281668043 0x59e27682670285 0x38c1de815f10ed 0x17fc0b881ba832b) (w 0x207a0b8c4ed020e 0x1c448e41c58396 0x2472035c06b038a 0x73c0e9881f00ca))) (q (q (w 0xeac276806b098e 0x6540a6406b8316 0x1ac00883ab020e 0x62c03281b680e3) (w 0x6820cac4ed00e2 0x57e07183bd02be 0x6540af891b0299 0x44035807107aa)) (q (w 0x1ae0c583ab09da 0x39c59880c70415 0xabc08582a480e3 0x13b40388ab907b2) (w 0x656035818b0756 0x6840a6830d1241 0x9c40638453054e 0xc0738b31077a)))) (q (q (q (w 0xab452783ba838b 0x123c372844f166e 0xf5401e826d02e2 0x13b40b3810b0dfa) (w 0x72e1d587fd0316 0x32c06787810d15 0x113c11283ba839f 0x73c03881950396)) (q (w 0x1c6035818b0756 0x5320cac1cf0d25 0x57c0d0846303d2 0xefc1de80c70486) (w 0x89c0738b31038a 0xf4c2ff80cd0216 0x62c1d584ed07aa 0x1b9444241c580d6))) (q (q (w 0x1404241820900ea 0xeac3fe80711266 0x91a038c1c50316 0xef407389cd02ce) (w 0xc3415084630d0a 0xeac2768509098e 0x11d4038806b0316 0x59c1124071838a)) (q (w 0x57c1df8025018e 0x1ac0c583ab01c6 0x42c46086fc80eb 0x72e0c583ab09da) (w 0x91e24e89570c85 0x16cc11282af0776 0x13b40e58227054a 0x1c40e2806b0756)))))) (q (q (q (q (q (w 0x9c2038c3f500ea 0x1bf401e82271662 0x1c4083848502e2 0x714035818b0756) (w 0x255c264868e80e3 0x1a2c0ca83bd093a 0x71403880cb019e 0xb2433840718756)) (q (w 0x3a0cac0cf0d16 0x131c1828b6103e2 0x9c401e81bb03a6 0x29c40a6818b07a2) (w 0x1c40ca83ab0b0a 0x8920e2c47709da 0x12020e5c3bf112e 0x39c227849d12ae))) (q (q (w 0x7141ec810b0396 0x1c40ca83ab00d6 0x72c4e683bb09da 0xeac0e283d90216) (w 0x13b4038819500d6 0x89c07381ca838b 0xeac1ea83d30216 0x13b4038819500d6)) (q (w 0x7c608b85ec83a7 0xefa129c1cb01ce 0x131c071815f0626 0x6ec46285390412) (w 0x42c37e803d02e2 0x1ac0c583ab04a6 0x74c2768071032a 0xeec24f828e82bf)))) (q (q (q (w 0x59c598823b044e 0x6540e9815f038a 0x1ac1d584ed00e2 0x72c4e6890880e3) (w 0x57e1d5807100d6 0x73c2218a1b0da9 0x3340a580cf0d16 0x1c418184c702be)) (q (w 0x33627683ab0316 0x50e276826f0285 0x240f4847708c5 0x273412181a1077a) (w 0x961d58225004a 0xccc2d982470bd9 0x941df83bb01ce 0x41c03a814d0a16))) (q (q (w 0x13b41ec83d30d3e 0x50c066806b0316 0x118a012c3ab00e2 0x131c08389f90a2a) (w 0x242858309029a 0xef406382430342 0x1d411380e7077e 0x334035818b09da)) (q (w 0x9a413183ab0286 0x2be2035c071004a 0x1ac00380cb0d2e 0x50c066802504c6) (w 0x1a2a012c3ab00e2 0x90c1e0406b819e 0x2b0c55c407181ce 0x1ac1e7818b07ea))))) (q (q (q (q (w 0x1d62768025080e 0x1ab4063c91b0a09 0x13b440f888d03ca 0x94203806b0316) (w 0xdcc29240cd80ea 0x215c356887e819f 0x50e04d8912820f 0x62c31f891b020d)) (q (w 0xf74012840700d6 0x1d41d584ed0216 0x24740b681068217 0x94203806b09da) (w 0x1ab40f580c68297 0x1940f8898303ca 0x13b4066810b0296 0x94203806b0316))) (q (q (w 0x28c489402580ea 0x1a8c02d86a480cb 0x28e26a874e80eb 0x1794358813f0e51) (w 0x1cf402d874c818f 0x1fc04282a4819b 0x6740c781168217 0x1faa09fc1a301ce)) (q (w 0x133410085290546 0x57e13983388297 0x1aa05ec0bd00d5 0x152c5a441678592) (w 0x5c639c833e82db 0x103204bc09f012d 0x24041ed4195839e 0x5ae212816a8343)))) (q (q (q (w 0x41a0ddc0cb0599 0x152c33e41078406 0x6262aa8188838b 0x172a0e5c5551169) (w 0x5ac0be41cf8aaa 0x5f62aa886282d7 0x60a0e9c3fd0469 0x9441174183810e)) (q (w 0x88e111855883d3 0x3742c1876f0085 0x7c2021c3ab14e2 0x37455a422f8012) (w 0x1aca11ac3ab0fee 0x182a121c72b080a 0x8a611382290a32 0x1822123c4e11015))) (q (q (w 0x7f42ce42518852 0x215c0d942538716 0x26404e86668367 0x9be04181a284db) (w 0x1712138c4d70e35 0xb4351427381ea 0x135c3b4427d8d66 0x1d3c507872a850b)) (q (w 0xd2c1a2834d0e7e 0xa4e266878c8513 0xa4c3ba8a9f0509 0x1f2447086568537) (w 0x119c14d84f1067a 0x1dd41498285153a 0x14409d429b8eba 0xa8e0d2894e8277)))))))) (q (q (q (q (q (q (w 0xa8c35985650e55 0xa963ae833d0536 0x28fc3e488b30f11 0xa4c15284f1165e) (w 0xc9c2d785fb050a 0x1d7419e829b0546 0xa6c1c386568537 0x2024149429b8eba)) (q (w 0xa4c2a6829b0dd6 0x16d418e89548547 0x195c56483a3011a 0xcf421b863506d6) (w 0x1d743c883850526 0xa6c37582a309b6 0x3f439f429b957e 0x11e43c442a38536))) (q (q (w 0x7042b282810eea 0x1cac0b986eb129e 0xcc025802f0362 0xbe32b8387068a) (w 0xbc2e8885500ad 0x22445e8215041e 0xa6c39f86d7033a 0xbe055875d0d66)) (q (w 0x1cac12187f30b4d 0x174411683650096 0x63c04588fb0f86 0x195c1c3802f098a) (w 0xa6c39f80ab0c3a 0xbe3ae83450d66 0xba019c1c101bd 0xa34222402f8546)))) (q (q (q (w 0x68c26284fd11f6 0x2ac10c8a3512b2 0x1cfc017878d10fa 0x1dd2017c2a30536) (w 0x11141d888c908d2 0x1bac27e81fd07be 0x25640d182f9098a 0x1e244968a35103e)) (q (w 0x21f42ab87c90432 0x18743ae86b30f1a 0xd9451240898cae 0x121c262823b0f86) (w 0xd141908a35103e 0xa8c32b83870112 0x83e3ae829b0e7e 0xa6c39f8ae712e9))) (q (q (w 0x2204380831e845b 0x7ac11684c5033e 0x2241a280a9041e 0xa8c0178657070e) (w 0x83e3ae829b0e7e 0x16d448784f50741 0xc9c2d6879f0b36 0x83c39582430fe6)) (q (w 0x195c1c38089068a 0xa6c39f875d0c3a 0xbc04682a30d66 0x27404c85d08113) (w 0x60c262899a841f 0x4ea0c1c8c911b6 0x21c0558adf09ee 0x15c1a880308277))))) (q (q (q (q (w 0x2424181801f13b2 0x2ac017874f0daa 0x2aa00fc13b010e 0x7c0438aab154e) (w 0x2243a7401f8276 0x7c04386eb013e 0x70414480de805f 0x21f43b483fd0f1a)) (q (w 0x201c122872b0fe6 0x24241078365047a 0x1acc044874f0daa 0xbc00f875d010e) (w 0x74586401f81fa 0x2ae2017c0870116 0x15e0c5808300fa 0x1d3c40984230509))) (q (q (w 0xa4c00f873f0536 0x240a044c01f0e7e 0x236c39588430a86 0x126423487751192) (w 0x16e42dd85990bb2 0x18d417c836b0516 0x27dc30e892d0f12 0x1cfc53085570f92)) (q (w 0x20141ef878d0eba 0xa6c3a7878d1026 0x224359801f0e7e 0x7c39f84cd0113) (w 0x22e0f78156803f 0x1b4437a800b0b2d 0x2e0d384370d9e 0x1cba034c2a700d1)))) (q (q (q (w 0x132c3a240df899a 0x55e0c78b408277 0x7b41aa85bf0309 0x1fec4c841a7830e) (w 0x4940c48744841f 0x474543874d0996 0x1d0c4fd875103e6 0x19dc0d3821d0e92)) (q (w 0x7b42aa820f06ca 0x1cbc26b8744845b 0x8b611680fd0d2a 0x1d32121c4c9003d) (w 0x7c58f82858992 0x155c1424289845a 0xa16144822d003e 0x25e1fa80970371))) (q (q (w 0x2a0e7c1cf0a41 0x8b400542898d5a 0xa4e0f6800a845b 0x21c42de82b500a5) (w 0x1cfa029c4f30bd2 0xe544d142a386d6 0xaae04e803a854b 0x1cb2156c18b0f41)) (q (w 0x191215ac78b147e 0xa6a15bc653147e 0x9c2164c05b09a6 0x10a426c800b10fa) (w 0x155c27f841b0e42 0x13643b242718e4e 0x1e22166ca3f165e 0x28fc166855309aa)))))) (q (q (q (q (q (w 0x22c44c642cd84e2 0xb9653281ed0aa6 0x6ac0d780f5038d 0x2acc05885a10b1a) (w 0xbac17881fd00ce 0x17f42b3836f039a 0x13443b241c78f46 0x24643a58b2505d7)) (q (w 0x186415b8631038e 0x1dc417287890eb2 0x1b9c166800b1192 0x9c451f877909e2) (w 0x6e20e3ca61056a 0x84c10c819d014e 0x6e627188090316 0x28843c4824b05d5))) (q (q (w 0x71e1388a3f038e 0x92e51b807d03e1 0x9c63a7829b0e7d 0x16a2034c39300d1) (w 0x16c39d42b5870a 0x133c3c342b7805a 0x13243c442cd838e 0x71c3c3874b056e)) (q (w 0xc2655b88aa85d7 0x1cea185c4cd1001 0x1e1a186c831099a 0xc2e3c3830d0616) (w 0x26e43e5898b0345 0xc2c331430d83da 0x71c3c382cd05d6 0x15444a42cd8e4e)))) (q (q (q (w 0x27ac0c981f085d7 0xc0c37d81110596 0x133c0054193813e 0xc2e2c88b168597) (w 0x1242189c4cd0e81 0x215c101818508b2 0x1caa0ffc29d03fe 0x1354005431d8992)) (q (w 0x2c238831c864f 0xc76266871b099e 0x9ba194c1a10015 0xdbc31440e181c2) (w 0x90c005433386d2 0x4cc20881fe8487 0x157a099c20505fa 0x3ac22b813308e2))) (q (q (w 0x69c4c18189043a 0x15540d081ed1386 0x2c0c5824303c6 0x1d0a075c31d059a) (w 0x133c07541338cd2 0x5fe0bf821c8343 0x1b820ffcaf30dd5 0x7fa17ec8db09ae)) (q (w 0x7fe46d86e109a2 0x1b7404884d10dd5 0x18b446d86e103fe 0x7fe17e86db1192) (w 0x201217ecaf30d65 0x228419c84c5105a 0x84c402431d89be 0xc760ff831d0362))))) (q (q (q (q (w 0xc72045c2050115 0x1ab218ec1ff013e 0xce60c5888b159e 0xcfe02d80910c41) (w 0x1d1419f84d50ed1 0x7fc31688db09b2 0x92a18ec8c9063a 0x62c03581430672)) (q (w 0x18b446d831d0016 0x136400541ff83fe 0x134c26887328497 0x155c46e81fe863b) (w 0x201c00541ff83fe 0xcfe04e81f08673 0xc24005434f8a6a 0xd3c04c85348613))) (q (q (w 0x60c4038908869f 0x134c3998327100a 0xe0646d862d09a2 0x226044824b0ed1) (w 0x13c457988db0702 0x299446d80888497 0x175a044c4df09e2 0x2221c0c8c911b6)) (q (w 0xbc052439989a2 0x60c04380810006 0xc9c46d81ff034a 0x92c31683990e66) (w 0x134c1c0827711b6 0x2ac4011402f8112 0x2a00dcaa30036 0x6642924023833a)))) (q (w 0x140c1b88305155e 0x2260048b2a8103 0xa3c052c2b90601 0x4c007822e8307) (w 0x7fe236859c833b 0x8be1348283024d 0x222094c1290c31 0x89801e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(5,1474612),(7,119860593524871),(9,119860593524883),(10,9408979023553701060770),(13,5152348602383977660876828718989474),(15,16912916604),(16,4787215711312213236697871265726632),(17,103366039601204),(18,127008962437301),(22,139102516093015),(23,2040039),(24,122060220211335),(25,299612925157454736733382303785),(27,139649050722388),(29,1040449725516660871),(33,8892375605650516254889),(41,4415720432858182847949199136460479081637715976),(43,9076694401208408096917),(44,386578382959305066761281567924922548912145),(45,16979255381),(47,389300641935232441916208542080267184160785),(50,1040449723704950919),(51,67),(52,77380661402831324217827543),(53,1966243),(54,125906229469331),(55,1085494519158989007),(56,8707894651364148945029),(57,1148557009375371469),(58,1139528367697362984),(59,118209647952019),(64,5132058767558347808823805551747237),(68,981900731069595794),(69,1153061709319430317),(72,9335079439123485098071),(75,9076829513045654282326),(80,118210789040275),(81,138552827101237),(82,131956228104398),(87,2150128559605231334346751075393563),(92,4685909894469521956895),(93,240188176162202170689182662668),(94,127558852305022),(98,21103786620225480697445307646606786604),(99,1117024662406365289),(100,127008023060627),(102,1139547059529613432),(103,9335178530960543686844),(104,314470925933343350887830331423),(106,7932924209944061034646),(111,117661972242518),(112,103366241132677),(116,1139543211574468808),(117,824225259779063860),(118,1144046804959764569),(119,1026919682631049348),(123,262474118076930293647676858374),(126,14295670953),(131,1031429330310701218),(133,959380530956247174),(134,118211795378312),(135,1035927981531660455),(136,117111478468741),(137,1035927981128999046),(138,72846304058987637320040653),(139,80273342496881),(140,77380661434359819607441570),(141,77078356160951921304895650),(142,4685909895569302290494),(143,74357535124984168784773257),(144,89464975227449398050234376),(146,963880279541031001),(147,131406069620886),(148,1080973869248684113),(149,111225344837124888237309997),(150,37480611392548597035008028),(151,13872496527367905673257),(153,139102583201888),(157,125358687854678),(159,8449455562004655816817),(160,139650796011693),(161,127005875388551),(162,487305287043602413890328299680920874065986),(163,125908511531141),(164,2535581007550171788198699187175453),(165,140200551743609),(166,102266259734690),(169,14094442976435948740702),(170,77380624486820780614983845),(171,12617949331),(172,255042247670882120859340054550),(173,9335169516062693638264),(174,34155954870289455863029782),(175,609136020496080757307890385030),(179,125908377215139),(180,1044961022799651021),(181,76473118411317473239965865),(182,140204712779959),(184,136352864346199),(190,9335137996365947961512),(191,1153054008510218415),(193,72544109461536732551364804),(194,132503634845858),(196,9335137994714801209506),(201,8855405546411948171432),(202,1139537714687156393),(206,131956026753228),(208,100613435031624),(211,1139543209024037026),(212,314470925933343354736255344681),(216,104465886920854),(217,9076622340864987152546),(218,1335399),(220,16711606453),(221,9445872497403442348197),(222,92362802389045),(223,69823915677937124003561619),(225,9408979014206107541666),(226,1148557009375518882),(227,16711024712),(228,1720444882952626235),(229,1139543211641258146),(230,4685909894468985085983),(231,633901773896662860164956283042),(232,17114800360),(233,812122821652292774044606210053),(234,1044931881915957383),(240,14020088508101261893661),(241,16979877940),(244,3579064714900919623702),(248,131951194325124),(251,70126147137343280272277672),(252,1720444882952609823),(255,314470925711982440147069820990),(256,140200551743650),(260,1148522920622260386),(261,1031423832416747653),(263,77380587593326033307607208),(264,819750800968704151),(267,135802303979684),(271,92914571714612),(272,7933032307332180639879),(273,119998505593085112246067204),(274,887298196832829572),(275,896305396087570564),(276,7932829615108083712054),(277,124804368744580),(278,1139543211237883956),(279,4990064567963310287404698722287784),(281,1108003719927357575),(282,574474002144062851231320973444),(283,1139527817807634633),(284,9335097462319832735945),(289,16912425012),(291,136903627710633),(292,1026932878649892996),(294,1026937276964839556),(296,136905708413097),(297,38387453493358240133996575),(300,1157564203730337832),(301,446504633550722664533097488588155801108486),(303,9408884439714182586569),(309,122060220784775),(310,118207634505824),(311,103366241058949),(312,138552828133500),(313,314470925970277389024216031263),(314,1035945575865442438),(316,139653278580789),(317,1108007568822427798),(318,6198664521646495924264),(319,255044968012298241844965613585),(320,36574175444404037701148728),(322,1085485170088550486),(324,103915527094324),(325,12987016787982040137745),(329,16980090932),(333,138546787311701),(335,923326993851793540),(337,9298113844446847803421),(338,9408956492909435781240),(340,66498779216027807061704836),(341,127008023134343),(342,117110270763172),(343,628947897750361596845895565510),(344,117112082866309),(345,311994441502579288907440308268),(346,4685909894469522219030),(347,1139542655241158743),(353,1941645),(356,712789),(357,1474681),(358,16107044936),(359,124826276857160326758129737),(360,1139547611097506012),(368,9335137994715606614185),(370,139104932987061),(371,72544035498876613884977206),(372,1031441426616492201),(373,1031434827734524066),(375,2743306117881008802609010552901108872564424752),(382,1121514515990544424),(387,122060220457095),(388,7933059321779763331124),(389,5192905997880423025468356443832482),(390,9408979020254293696660),(393,139652204839033),(394,125359158239381),(398,15302557821),(401,636377653311096785366848798888),(402,16913244367),(404,1139543209158189108),(405,1884323),(409,116556621946973),(410,122060220711062),(412,141300465705012),(413,959382182841196677),(415,1080982118203539588),(416,111225344864155832655675433),(423,8855477608954727776388),(425,1135024217777537172),(426,1139543212245262498),(430,131956362322124),(431,1071983720276877513),(432,122060220833975),(443,16913244372),(445,9335083936124767641736),(449,8043748802220925706402),(454,1720444882482815007),(455,9408979023553700995234),(462,74960116002972968321458249),(468,950370033166598281),(470,15436906723),(472,314470926191642825358326612016),(473,11274756136),(486,108202919607636518030991401),(491,1035953269896061033),(498,8449626716386238996644),(499,14228553849),(503,77078356178959722744570018),(505,1400689310684733534),(506,125906363785349),(507,17047478477),(509,1148557009375387855),(519,106390158108042179981795401),(531,99515802632276),(538,1153060609002799277),(540,4685981958111478079561),(541,9445881521099197178046),(543,140200014946439),(544,9445881521099398504638),(550,7859258800048003850292),(559,1135039063399366828),(560,1080994217999302828),(561,1135039063399170220),(562,1135037413527748780),(565,111225344837137533896097839),(569,13503584176538181550126),(579,117111143235765),(580,1144046262788341966),(582,1080995317645164711),(587,70427788251393435224154260),(592,1724970473886646375),(593,15301607477),(594,77380144848943670346965168),(595,75264118773201901591314632),(635,959377233696587923),(653,9371513496330056687701),(664,520008286142058536432497507153451594473534),(665,17114833145),(669,13872496541112807792696),(672,1153061708313116862),(675,4665501443022380666878840074731654),(685,140750106255527),(686,15237474527328661594185),(690,255044061096568090691153240086),(691,3547447),(692,1860038329056813078),(693,1139548159443697773),(694,3547421),(695,3547423),(696,117108055801989),(698,3481897),(699,3547433),(701,1783483730447679532),(702,14942340130748496445506),(703,1819512527466643500),(704,1842030525603495980),(709,1697891148137685030),(713,3252551),(716,3449161),(718,38387453493361539205955646),(719,139104932995241),(721,756685010740740136),(722,1026900988382969956),(724,3579091739248067010582),(727,3514711),(728,8560329692229227577479),(734,3514721),(737,122610379309262),(739,4685968447862754230310),(740,3481959),(743,9076649365212134449314),(748,3481969),(753,3449209),(754,1080973873006977129),(759,3416445),(760,140204712886460),(761,314470926191660845255937998928),(768,138003139313814),(769,9372053993164111397014),(773,819735405523927094),(774,122060220711091),(778,1139528367697477686),(784,136903426236500),(791,125358553333813),(795,17114800343),(801,1116972980930379861),(808,1148557005348479124),(813,140204713033911),(818,1035908187637710950),(822,140200014921878),(828,77380661380308926490812592),(832,633901471333153050184327233708),(835,9445872508950864896200),(840,968374537145360519),(842,1139543212245295273),(846,42540468476325277838567920784264118448),(861,1026930677478531177),(869,139100905914530),(874,120960709206197),(875,8412530547011919970441),(888,1117012568181407864),(891,1040435979809603750),(892,1116993323036344440),(893,1040449725718405270),(895,71335183677961894102401192),(897,1080990367828877417),(898,616566985794377865346520776836),(899,77078171616918101954822264),(900,963870385748639877),(901,77380587633858430155210914),(902,14967029965),(904,1116972980930379896),(906,1153061709319733421),(907,16712122609),(908,77380587588826833874542796),(914,9408663734191759048854),(945,77078245444448234050519202),(957,34155954870293305093595158),(960,1139543212379906212),(961,14295670947),(962,8486470664937690030214),(969,954873080286290009),(970,1148557009375109289),(971,139652943814862),(972,117661972242521),(973,1720444882952577055),(974,1148536116574019782),(975,3383639),(977,1720444883153903647),(978,1720444884228038718),(979,1031445275377049801),(980,981897982156013608),(981,9445872506202152935572),(983,1153061709319864540),(984,1148539965200285846),(985,3383679),(986,138003609215111),(989,8744711522236567945300),(990,9113718510239037694120),(991,1153060609405583580),(993,120960574963893),(994,140754200109225),(996,141295700902008),(997,140204712886453),(998,29319919509905216216023062),(999,4685968444013859799128),(1000,262463237744553761983627837444),(1001,314473344153958015459305963568),(1004,8707894651363880632489),(1009,999917328266346631),(1012,135803981824147),(1014,136905774579798),(1015,756686656652083240),(1016,900801844728102964),(1018,819737051435286580),(1020,1116974629257904180),(1024,1080945831702069300),(1026,17181909207),(1028,17181909175),(1029,136905708085417),(1030,1153054008510218409),(1031,7933005284632488460420),(1032,1153060609606779061),(1033,16712007895),(1037,1035937876733272169),(1039,103366375415956),(1040,8855482103757322895496),(1041,1085495064887853192),(1044,3383655),(1045,1153061707239112815),(1046,1157560356446814358),(1048,1031442526463664276),(1050,11437445227251558064150),(1052,4686017983609291014166),(1053,959359089606967336),(1054,14429905059),(1060,70126147096801536703266948),(1061,62267206887067865901768840),(1064,257520848090868998546473402376),(1065,9445881522749001547998),(1066,125908377215123),(1067,105015642783906),(1068,17614238560735380225211535125561524228),(1069,12618144956902229598278),(1071,117660966109317),(1075,125358553636948),(1080,3514697),(1086,1153058408100176040),(1088,7859218307238809895077),(1089,9335174030110769184968),(1091,279807698323500492044639076432),(1092,279807093712985204193801928752),(1094,99517749108884),(1095,109958746873937),(1098,8449514108801221148808),(1100,1031445275242299525),(1105,122610379292876),(1107,70126147101307335890870441),(1110,9445818464106941358256),(1113,1720444884228038750),(1119,136905708314825),(1121,74960337616136971368841336),(1127,141299526451350),(1128,14228103198),(1132,792729753027379335),(1135,6862977018274482765959),(1138,103366240837765),(1140,1135043455539413044),(1143,136353669947512),(1144,9445872513900143747260),(1145,8855473099851636269140),(1146,138552827387990),(1148,572005537026596895),(1149,117112082825397),(1150,136354743689336),(1151,136354743648341),(1154,124806717800596),(1156,118211795779765),(1157,77380661420849018577494191),(1163,1544804498760589406),(1164,1080963973643952151),(1167,117659959222405),(1175,1080980464439009321),(1181,1139546510780178601),(1184,138555109081141),(1185,136353669906485),(1189,1116992766971650089),(1190,70126184003803232857030790),(1193,125355601207437),(1196,135802303979668),(1198,15302557817),(1201,126459139039334),(1204,1080989268317249641),(1206,8412670170691841892436),(1207,8855464092651978825812),(1210,16913301625),(1212,5192923331761425261497770068058322),(1216,1585388571379613776),(1217,103366241173637),(1222,77380587620358628872519861),(1223,9445881522749001416894),(1225,954832945628569655),(1227,1139540462862303411),(1230,1117018059497611305),(1232,9445881522747390746814),(1234,633902378470284645573112332408),(1237,13208337187766832390185),(1238,14093884489946423025695),(1239,633902378470284644474674446456),(1241,136905708314793),(1244,140204713017532),(1247,139100503318676),(1250,136905708413157),(1254,108312969494662),(1255,76473450488747290592059524),(1256,16644022288),(1257,279805884528888652334526677000),(1258,968378385771700374),(1259,12987079838376689074207),(1260,1135026967160701076),(1264,9335137994716478873769),(1266,1153024870982221999),(1267,2109610787560546446077945300156424),(1271,9150670547930928717944),(1272,8412674679794329354372),(1274,1144030860094988372),(1275,1144052852139499615),(1277,139652338819167),(1279,1116958684124471319),(1281,138000857333908),(1282,1116985626119446648),(1284,9372067513853228646472),(1285,1661881595122647120),(1286,279807093712985205293581991984),(1290,8560293666731079549064),(1291,1044949476249747589),(1292,633902378359595187678180262094),(1296,16980582583),(1297,77380661420849022000152751),(1299,77380587620352029118341288),(1300,1067478469435760772),(1302,74357424264358147300638888),(1304,1076486768202145926),(1305,106389641527148872808988745),(1306,117110606307506),(1311,16712081609),(1312,12986944728738331959313),(1313,9445854472558698995752),(1314,125355600846888),(1315,138549740380200),(1316,14228455464),(1317,136350717157416),(1318,9445872513900143747292),(1320,13023910283277224443984),(1322,15680241429891131244592),(1323,125355600879656),(1324,132504641413286),(1325,136350716829736),(1326,756686659403808808),(1328,2089209),(1330,16980582646),(1332,139104933036273),(1334,1967626492090138552561311756312593),(1335,136900472979496),(1337,118209782030471),(1338,314470925933356883129806602257),(1339,9445818463007429746864),(1340,7932856639454627004456),(1343,14093884491596093440062),(1344,279807698175895011508389281840),(1347,1153060609539350696),(1349,9335047913926496157736),(1351,12618144951954359902239),(1352,1153058410315260133),(1353,1108003720128938134),(1355,103366958029716727928528918),(1356,139102919499972),(1357,8154032891064920768574),(1362,120960574890117),(1364,1031445275242807497),(1366,16644022368),(1368,120960574963845),(1371,887312492832915590),(1374,1080994217999245484),(1379,9445881516150320775343),(1381,3579082729849721643039),(1382,140200014823574),(1383,127005875388591),(1385,1031427680908943508),(1386,140754200338601),(1390,1031445275242733716),(1391,110512261218452),(1393,1031445275242733749),(1395,1031441426750709908),(1396,1153060609606910125),(1398,1108007568553951367),(1400,1108003719927685270),(1401,16980582615),(1402,5152341178370962201361577613508743),(1405,1860056472676524126),(1406,16712081637),(1410,9187527987482803634230),(1412,1148557008569884834),(1414,116010624778388),(1417,9445881522749001294014),(1418,1153061706366836926),(1421,1108007568822427783),(1424,851279296895164548),(1425,1116958684795871317),(1426,136904567349449),(1428,8892362086054467592393),(1431,140754200338633),(1446,1148557008704340130),(1450,9335169515514951745656),(1451,4685909892270431797270),(1452,76473819473160116897390712),(1453,14905446626656480772125),(1454,15237582615368985927702),(1456,1031444175731146949),(1458,1116972980930379829),(1459,1040432130780577942),(1460,77380144857966263838302384),(1462,136354743648309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92e1bf83670b51 0x9a61b883730339 0x108418d84b709f9 0x8f44a642838476) (w 0xc9e5458522847b 0x12d437f81550779 0xdfe0178a910836 0x1aa21c0c8050d49)) (q (w 0xe021ccc4d115fa 0x1acc13b85570122 0xe0624981c7075e 0x155c1c0880500e9) (w 0x2a2c44140758d66 0xd5425884a905ae 0x1aa420d82d1089e 0x155c32e86b300ea))) (q (q (w 0xe6424981c704ee 0xb46150871880eb 0x66e07181eb0335 0x18ea1c0c87d0015) (w 0xdbc3e783998716 0x1aac23486a70c46 0x1abc53086b5005e 0x297414143a180ea)) (q (w 0xd0c19e86a10d46 0xd4425343af8d4a 0x1fbc36a89d9064a 0x1a8c181802f0016) (w 0x2c94350834909aa 0xe84353850f075e 0xdc416843a194ae 0xebe234825285a3)))) (q (q (q (w 0x1a8217ec3a105f9 0x1d435784391486 0x154c543800b0d4e 0xbf4352802f0d56) (w 0x1d653783a10d66 0xe543ce82db10a5 0x2d8455e42fd89ce 0x1c5418b80150726)) (q (w 0x2a2c19387af0232 0x1a94273830305fa 0x19742a58501005a 0x291c08cc0750d62) (w 0xc9e03a86b10d6a 0x27621d0c0751495 0x296a1ddc4bd0a0e 0xc9c52443bd80ea))) (q (q (w 0xef4264827c864f 0x1a9403a86b1077f 0xf1e266827c8787 0x1a921e4c9830015) (w 0x285c53c43cf877e 0xf0c12e826b066a 0x1aca1e1c3df05f6 0x4741b2836902fa)) (q (w 0x2ca40fe86a30696 0x32405083d70d36 0x285c14b804b0b46 0xc9c03a86b10d4e) (w 0xb641be83df05f6 0x1ac41e783c30c76 0x14bc19340a180ea 0x1a6a0bec5e10f66))))) (q (q (q (q (w 0x1ac40be81fd0342 0xe2c249827700ea 0xecc27983270d4e 0x29120bec0750d62) (w 0x5f41a286a51652 0x28403a86b10d4e 0x28631d83bd0d46 0x168a0bec7a71489)) (q (w 0x32637d80c9013a 0x1d4358817d0d45 0x6845458a468343 0x1a8c05080750d62) (w 0x133403a86b1079e 0x1a92050c0750d62 0xc3c1d0827d02fa 0x28520bec0750d62))) (q (q (w 0x324025826b0862 0x9f435280a104ba 0xc3c03a86b10742 0x20ec4188a448143) (w 0x1d4358827d0d4a 0x882064c3a1061e 0x28411d81a184ba 0x5f454580c90006)) (q (w 0xe8413e86a50d66 0x28618780750d62 0xb2a064c399064d 0x3241cf83650daa) (w 0x13cc2f485bd05e6 0x2842f286a1069a 0x1d435883b30926 0x206c03786ba8193)))) (q (q (q (w 0x5f611d81f680df 0x2a03ac0750d61 0x70436d418f831e 0x25740ca8025078e) (w 0x13341a384f307ce 0x191a012c02d0a1e 0x133401681f7951e 0x942f0879f068e)) (q (w 0x263c22d88a28443 0x1f2c2a589b909ca 0x7b411087411612 0xb433983e712ba) (w 0x155421a41ed899a 0x9760c4895c8443 0x1a544ae427d8e36 0x7dc3a042978016))) (q (q (w 0x25720fbc05b0f2a 0xb2c02d867305d6 0x67c00542cb805a 0x7960f2800a833f) (w 0x2a0f5c1eb0015 0x68c0054087810e 0x1f603e800a8347 0x2a041c0830015)) (q (w 0x62c00540db81b6 0x6660cc800a8317 0x2a0c6c18d0015 0x38c00540dd81ba) (w 0x39e073800a81c7 0x2a077c19701dd 0x239400543478f86 0xe6647d800a8697)))))) (q (q (q (q (q (w 0x2a1cfc9090015 0x230c00543a1911a 0x82e105800a877b 0x2a1e1c9050015) (w 0x1b5c00543c7931a 0xf464ea800a879f 0x2a1e9c9bf0015 0x13dc00543d5903e)) (q (w 0xcee19d800a87af 0x2a1ecc7cb0015 0x289c005438f871e 0xf8e571800a87b7) (w 0x2a1f3cad30015 0x204400543fd956e 0x1de03b800a880f 0x2122204c4270015))) (q (q (w 0x1b54005440d832e 0x1b6036800a8823 0x2a07ec0fd0015 0x85c0054415945a) (w 0xfd61fa800a842f 0x2a20bc5cf0015 0x25640054427912a 0x10be328800a8853)) (q (w 0x2a218c7950015 0x229c0054195832a 0x10de383800a886b 0x2a221c9e10015) (w 0x24ec0054445946a 0x114e3de800a88a3 0x2a1bdc37b0015 0x121c00541bb8376)))) (q (q (q (w 0xc8e0cb832288ab 0x1c1206ac0d50015 0x1e0c0054459832e 0x11c624b800a88db) (w 0x2a23ac1971641 0x41c005443f887e 0x10e021800a820f 0x2a038c0710015)) (q (w 0x65c0104235846a 0x4fe09f800a8043 0x2a00fc01f0015 0x2c3400544779406) (w 0x9be137800a88f3 0x2a02bc0570015 0xab40054097812e 0x6e60dc800a855b))) (q (q (w 0x2a142c2850015 0x69c00540e181c2 0x83e107800a834f 0x2a0abc1570015) (w 0xc3400542eb85d6 0xb96172800a861b 0xdfa040c0810015 0x66c005437f832e)) (q (w 0x5f60cb817c8337 0x1cd2005c1f70015 0x1ca20cbc73d005e 0x7de3a6878f073a) (w 0xe76016805b0c8d 0x5ca1abc357016d 0x1be2103c207042a 0x13440d8876707ea))))) (q (q (q (q (w 0xf4c1d0878d10ae 0xf2c37480f10316 0x3f435883f11356 0x16b42e482550d1e) (w 0xf2e1c28afa8743 0xfd61a882b90de1 0x130404284750781 0x226223ac317063e)) (q (w 0x2540ae447b810a 0x1c6c2cf86470e76 0x154c39a86db0f8a 0x576398802f0c42) (w 0x2c012819512dd 0x9543cf85e30e6a 0x29043e685b50b72 0x2e1c3809505ea))) (q (q (w 0x2c38d82eb12b9 0x1cc433986470c1e 0xf1a005c15d0e7a 0x154c21684f908a2) (w 0xb2c39e40258526 0x2a012c72f004a 0x71c36d873d0f32 0x9dc01284930652)) (q (w 0x23c44ae40258e5e 0x1a8c0e0812e82bb 0x12ec26587330886 0xa4c339827d02ba) (w 0xd940dd415d8aaa 0x4e41c583a30ab6 0x1cc452c86470e82 0x69c218842b00aa)))) (q (q (q (w 0xa4c33981c10766 0x3c42c541bb8aaa 0xa4c40681f314b2 0x17a42de81bb0aaa) (w 0xd944fa83a281e3 0xf6c1078731071e 0x62407885e90b7a 0xa4c339855502ba)) (q (w 0x576264819681e3 0xb9439e41bb9166 0xc843cc88f884fb 0xaba165c27d0c8e) (w 0x102c1d5835f045e 0x98c275886705d6 0x9f429481a50ce6 0x219a117c2cb0e5e))) (q (q (w 0x1f4c0bc86a305d6 0x183c17c822f0e6a 0x191c39881fd0716 0x8be39d867304fa) (w 0x172131c4c90e79 0xf0c0f582c300e2 0x14411f81a30052 0x16c14d405d81ce)) (q (w 0x1c625c819e80b7 0xf320cfc0f50b15 0x67c41481f31056 0x41c04b419f8bc2) (w 0x1d34277868f012f 0x35211fc6e90592 0x105c0c58691077a 0x23fa06ac4ef0d1e))))))) (q (q (q (q (q (q (w 0x152c045423f847e 0x5fe2a7817e8117 0x179c29d81250e85 0x70420081230aea) (w 0x13f2091c71d008e 0x10a43a6812588e2 0x5e4091429b810e 0x1d2c11688f48247)) (q (w 0x21c0d180d30246 0x1b74573829b0c22 0x21c01183d5098a 0xe02069c0fd0d4a) (w 0x3f4264874d0432 0x34e06982930e9e 0x1d2a051ca650145 0x2b5420d86a50352))) (q (q (w 0x1d3c0fe855309fe 0x27ec27184d50dba 0x298405187470ea2 0x1924267874d005e) (w 0x1d12051c0d30e86 0x48e3a689b309a2 0x1d340918a650e9d 0x111c4c0851e8247)) (q (w 0x17ec2ec85bd092a 0x11a41798a7f0bf2 0x12cc017874707d2 0x13744fd87c50e3a) (w 0x154c32481fd0e86 0x48c3f684e30dba 0x167c3a5429b8e9a 0xbe43a5429b8536)))) (q (q (q (w 0xdbc26a81cd050a 0xa1414d874e850b 0x1b7431586110c92 0x1d3409184e30fda) (w 0x113c1bf41238e86 0x48c11684d90e8a 0xec2116c74d0aa6 0xfac23482f902f2)) (q (w 0xa14116874a850b 0x48c35285290e86 0x18443a6802f0e8e 0x48e3a1838b03fa) (w 0x1d340918a210db9 0x1d343f68a648247 0x1d32091c74f0246 0xbd40e3422d94c2))) (q (q (w 0xabe26a81228537 0x138c26880970e89 0xabc3a681230cee 0xa2c14d83a4812f) (w 0x1d34315861106de 0x1e8c2fd85bd13f6 0x1d4409180970dba 0x10ca04bc743045a)) (q (w 0x48e01784fd14d2 0x171a04bc0970c91 0x34c06f422d81ea 0x203418540df812e) (w 0xf040b080288537 0x1d8c384402981ca 0xe4448b832c81cb 0xb43b9878f0caa))))) (q (q (q (q (w 0x28c088808d064a 0x12f413b80e5059a 0x102c20e84210606 0xb6416d824f0532) (w 0x42c113802915ba 0x59c1d4829104c2 0x28e11d84c110aa 0x9d401e80870155)) (q (w 0xa6420583030146 0x59c1d4823b0522 0xc44055416190aa 0x102c1818275007a) (w 0xea411d82910532 0xf642a80a302ce 0x8422d84cf1281 0x28c0448161007a))) (q (q (w 0x8ec17482990842 0x59c1d483050982 0xae41bc402190aa 0x5f42108940807b) (w 0x28e1828021007a 0x3644f782bb08c5 0x8ec1f2880b0fb2 0x8418284c1096e)) (q (w 0xb4c00440a38146 0x5860bb846a81b3 0x222051c4cf0145 0x1f6414a82bb05a6) (w 0xc14260823b084a 0x8442a81670752 0x103411c80d882fb 0x33a06cc4c1052a)))) (q (q (q (w 0x22413482bb08ea 0x1492067c305097a 0x7f4116423988ea 0x1be423486550dd2) (w 0x1e1c28780ab0f92 0xe14505849884eb 0x3943c742af88d2 0x5e413a8029055e)) (q (w 0x1d6c3c387730c36 0xc0c26780970d62 0x8e418883650982 0x5e41574029897a) (w 0x1d6c3c387730c36 0x133c072c0970d62 0xd940148853006e 0x12dc18783c10472))) (q (q (w 0xa618184c1097a 0x8e63c787c910a5 0x5e424d85d50796 0x1d6c3c387730c36) (w 0x111c26780970d62 0x33c16b82d50052 0xf7c210841d0816 0x8ec051850f01b2)) (q (w 0xb8c1d48303096e 0x215418281670042 0x39411c402982fa 0xb8c01e83650a1e) (w 0x34c016803c8147 0xa541ef840b0146 0xbec16b82d305aa 0x21c15c82830112)))))) (q (q (q (q (q (w 0x840be802907c6 0x12dc18283030752 0x8642a823b02ce 0xf2014c40b0b61) (w 0xcd4148826906a2 0x12c04e82650342 0xba419280a4807b 0xe62044c42502d6)) (q (w 0x28e11d8021099e 0x21540f8803d0111 0x8ec0108aa90562 0xae416983008113) (w 0x2502052c0211552 0x7644dc40cf84d2 0x15b42ec816100b2 0x28342e085bb088e))) (q (q (w 0x5e43be8387074a 0x186c072878f0caa 0x1ac406782c7064a 0x1d6c3c387730c66) (w 0x29414a83df0842 0x1e41cc806705c6 0x12c014836515ce 0x7c401e80a3012e)) (q (w 0x8455482b110aa 0x33a014c0890476 0xa64148842104c2 0x7c402580a30052) (w 0xac411d839910aa 0x89a014c0211552 0xf614c828f0096 0x8ac14a805508b1)))) (q (q (q (w 0x21540b382270e22 0x84158823b0732 0xa202cc029083a 0x3c1b88941147e) (w 0x2aa415c839900b2 0xac420e803d05f6 0x59c11d88550042 0x841cc84cf0052)) (q (w 0x153c51140218476 0x105408281b28053 0x41c0d8403d8316 0xe1423487ce80b3) (w 0x1bc08a87a880f3 0x1a942f2881b0d76 0xc8c040406f877e 0xdc428186870a4a))) (q (q (w 0x113c27587810756 0x1aec2f2881b00de 0x1a9426486b307be 0x2bc41cd406f877e) (w 0x28a2040c09d15da 0x20425987bf149a 0xc6418b8ab11076 0x96434381190606)) (q (w 0x1a9435380c90d5e 0x20626486b3077e 0x2041b289d70c75 0x13cc2f485bd064e) (w 0xecc350834d00de 0x292403a80a10d4e 0x1d6073826e80df 0x20614382c50705))))) (q (q (q (q (w 0x1d32044c1410439 0x25b2050c729152e 0x101403783df086a 0x273c29040a38e36) (w 0x36c0d140a591e2 0x33e22d819c8193 0xa2a069c27702e1 0x1ca206cc2f914a2)) (q (w 0x18d2082c09d0fc6 0x1d0208ac3330546 0x46636d86470f36 0x50614e82a706e9) (w 0x37e04b80df0275 0x89413682651525 0x8422983d70676 0xc0c1cf846d01fa))) (q (q (w 0xa4c4ba875a8277 0xce41fe807109f6 0x21c4f88003004e 0x37c09d839f0606) (w 0x7941ab8076804f 0x104423683fd044a 0xde209dc087073e 0x2a4c1a884290526)) (q (w 0x27405580350062 0x10441cf82bd010e 0x4ec12280268063 0x9e06f839f0062) (w 0x1ba01ac38f0619 0x134c00f41618272 0x13343ad41678526 0x1bc02185a482d7)))) (q (q (q (w 0xfb420283f90cca 0x8a021c1f107be 0x5e424c417d8526 0x108c38f806f05ee) (w 0x17642688753164a 0x1b7c0fe87a50bf2 0x11a432581b90c26 0x155c1ef875f0eb2)) (q (w 0x204c3ae86370eaa 0x6ce0178af3100a 0x18041fb88a3080d 0x9340d04225866a) (w 0x9340d0884a844f 0x12c132800306f6 0xf6416089b88343 0x6cc0b5422b8526))) (q (q (w 0x9e013873101be 0x90a0b5c4770a79 0x130c01141b38526 0x3860f580e08473) (w 0x8ee04f820507a1 0x892094c88f0251 0x15c04f83d10426 0x13bc0f1829307aa)) (q (w 0x194c05c878a80af 0x63c0be42258dce 0x41c1e8418f80fa 0x21c4090825a820f) (w 0x17a42c983890aee 0x4bc02982810bd6 0xa12029c2f30382 0x191c0f987350716)))))))) (q (q (q (q (q (q (q (w 0x1b6c0c583d100ca 0x183c497804700a6 0x18a439d87370056 0xc43c9871b0e82) (w 0x13340378067013a 0x2572015c0df004e 0xff40d180e7073e 0x37c015840903e2)) (q (w 0x132400f818f0526 0xbd4019402b899a 0x1c6c02b860f0db6 0xc418440338f26) (w 0xd940194053810e 0x28c0158555041e 0xa4c029806f004e 0xae06f84c9003e))) (q (q (w 0x15c36d825d045d 0xa4c029874103c6 0x132400f80df0056 0x3841a7402b899a) (w 0x228c03489a10296 0xf641158141033a 0xac273838f0a96 0x7c14981e300a6)) (q (w 0x9ea015c0df0992 0x29c0a0819d1146 0x3f421783d90456 0x90a019c24309ce) (w 0xac06f80330862 0x7c07e82968067 0x23ca032c02b0992 0xbcc129895d032a)))) (q (q (q (w 0x1a63a0873b0c8e 0x28e064833f15bd 0x203c0d083f70669 0x28c04180a703e2) (w 0x63c149806b01fa 0x1fc403487f48147 0x1a607e8793099a 0x15c03483e712b9)) (q (w 0x90c07e80a30526 0x37c015803300ca 0x134400f402b804e 0x109c05187670067) (w 0x196035824700aa 0x1cf2034c0fd0639 0x13844d9406b91fe 0x1ba405c86548147))) (q (q (w 0x1e3c39480d50692 0x3f403480a30e7a 0x37c013802b00ca 0x1dcc1d7865480d3) (w 0x3f439e8349032a 0x23fc3c3872905e6 0x1cf43c780d50dd2 0x3f4034801f15e6)) (q (w 0x37c013802b00ca 0x2bcc591873c80cb 0x37c032811501fa 0x19601380fd0056) (w 0x8fa034c4e104a1 0x29e1b583490172 0x37420f8a050271 0x1a439e88ff00da))))) (q (q (q (q (w 0xac06f8065030e 0x29c32a406581fa 0x1a3c0c487290c66 0xeac2058af480d3) (w 0xa14407877309d6 0x29c0fe8729020a 0x15c319861b0dd2 0x1c4434786550716)) (q (w 0x1a43c38075031e 0x9c3c780530e7a 0x37c3b3806500de 0x14c47740578056) (w 0x1b604f810680d3 0x37c02b8069003d 0x8447740578056 0x73417a8729014f))) (q (q (w 0x4ea064c6550c36 0x7c47780318062 0xdbc06440d58526 0x15c149801f0c66) (w 0x37c3b3806d0dd2 0xac3c7868f004e 0x2c4030885880af 0x30c1d280f3015a)) (q (w 0x15bc2de81af0182 0x14bc2fe85fb0ace 0x18cc046861b06d6 0x1cf43be80670156) (w 0x7f41c5829300a6 0xd2c1e986e90caa 0x20c268801f0526 0x1bc01380df002e)))) (q (q (q (w 0x27438840178056 0x135c39e40618132 0x37c3c780170062 0x5e015806500ae) (w 0x16d43d984d30231 0x15e0948115074a 0x47a036c18d03ad 0xbc01180ab098a)) (q (w 0x53204cc81309c2 0x1b401c81730336 0xcd424480b5098a 0x2c6c57683070f6a) (w 0x2c9402b837d04d6 0x7c017832b09c2 0x86c0dc803115e6 0x55c0f8809d0426))) (q (q (w 0xe640282190aae 0xcd430183f7044d 0x27401c8433101e 0xc410c815703e2) (w 0xbc195881309c2 0xa42018c8050aae 0xe619883f706ba 0xe430683630101)) (q (w 0x10cc22f89530166 0x26425f84c5031a 0xf2403a826f0696 0x14017832b1026) (w 0xe7c1bb808301c2 0x20142ab8af30672 0x5c40280310432 0x1601380df00ca)))))) (q (q (q (q (q (w 0x12fc3068a310a89 0xc273805d0416 0xa4c00f88fd0106 0x18dc0f5868f0402) (w 0x12f410c853e802f 0x139c00b80610f62 0x18dc34781eb0402 0xc631b80d4802f)) (q (w 0x74028847902bd 0x7604180030156 0x16ec1f5817914a9 0x4c417c828b00de) (w 0x119c23e816f0f0e 0xe61b784770a7a 0xeb42638537040d 0x36c07381990226))) (q (q (w 0x85430d80630072 0x7419780a90432 0xe5401880030106 0x139c3b9801706fa) (w 0xa4c00f82890476 0x1a3c0f582010c66 0x82c03540178c6e 0x86421d84bf0776)) (q (w 0x120c14981eb0402 0x18dc3478289002e 0x12f421d401d8106 0x18414f803b0432) (w 0xa9405b8077003a 0x7ac10081e50726 0x1a3c14480170906 0x8642a0401d8c6e)))) (q (q (q (w 0xa2400b8483003a 0x18dc34781eb0402 0xac06f8005004e 0x37c31b8068802f) (w 0x7600b802b000a 0x7c3e48b091349 0x1a3c29488ff003a 0x5c31b80530e7a)) (q (w 0x1606f802b000a 0xeac00bc10907b9 0x954233877309ca 0xdbc4e98a81049e) (w 0x5e420180470c66 0x5ec46c401d85f2 0x1c4400e806f01ba 0x23f4002807502ae))) (q (q (w 0x23f200ec7870c36 0x5fc00e8729014e 0x76347814d0402 0x8a013c0e311f9) (w 0xb24002402b897e 0xe619e8aca8063 0x1d6c374865506d2 0x242c10e405180b6)) (q (w 0x522029c201029a 0xbe40bc801f0892 0x186c01a8767133a 0x63402980e30c66) (w 0x1d6c0028655070e 0x298439e80fd00de 0x32c01884290056 0x5c400e40578346))))) (q (q (q (q (w 0x1f2447e80e3014e 0x634530875b00ae 0x8c0d18529000a 0x7c0138052803b) (w 0x10a43c3838f0a9e 0x740d180cb0056 0x765308023031a 0x191a013c1c10355)) (q (w 0x90a02bc731070e 0xac21480530a96 0x8c0c681a30196 0xd41214053803a) (w 0x32c214805301c6 0x20e200ec01d0346 0x8bc04a871b05e6 0xe7401682b70db6))) (q (q (w 0xd600283210266 0x119c12780170299 0x94c3e680e3027e 0x10e417980910ee6) (w 0x8e4214827701a6 0x5e04a83850196 0x5e410882ef01c9 0x186c13080ab05f2)) (q (w 0xd945aa804b027a 0xc644e68881133a 0x5c39484550042 0x1954374838503fa) (w 0x3f4532806f0eb6 0x8e4214832104fa 0x5f40c684c5031e 0x68c00e8037006a)))) (q (q (q (w 0x7c002805b07a6 0x5c5328786802f 0x16c1e98037006a 0x10a40d18005003e) (w 0xdbc1124017803a 0x1d6416686310686 0x13142148124806b 0x1e6c3744053888a)) (q (w 0xe34327405d8caa 0x17602e802f0dc6 0xdbc19980530c65 0x1742fd85bd081e) (w 0x141c282770872 0x1c8c45f896280bb 0x9cc3264063805e 0x22fc26883eb160a))) (q (q (w 0x196405806f09fa 0xdbc38d833d00f1 0x18c032862700a6 0x23f2029c0050852) (w 0x1cf439480638042 0x1402e805300a2 0x1d4c4d9806e80a3 0x159c0d784d101ea)) (q (w 0x1e6c0fe87550bfa 0x192c01780950722 0x14028875b0dbe 0x146c01c40518852) (w 0x1bb401b875f0cb2 0x68c002803500a2 0x13241ea8017003a 0x23e436f4017802e))))))) (q (q (q (q (q (q (w 0xdbc05c40358c96 0x14637486550c66 0xdc01a80538992 0x62c0028171003a) (w 0x13340fb405d8346 0x74002832100ba 0xb44ae405d8316 0x195404a82b4805b)) (q (w 0xd9401686e90eb6 0x155401b852311e2 0x62c02e801f00b6 0x7400b81a30056) (w 0x8e011800502e2 0xb64fd81150239 0x5c21487170045 0x1401a875e8047))) (q (q (w 0x5c0118a3f00a6 0x13243c74035803a 0x5c0118a3f006a 0x1cf201ac3d5003a) (w 0x3ac222875b067a 0x17a029c0050316 0x734319861b05e2 0x22042b7844d029e)) (q (w 0x111422a85fd098a 0xe340fe809501fa 0x1df432a86e90e7a 0xd144fd80ed067a) (w 0x14c002832100ce 0x1762498277147e 0x17f40378567004d 0x2543cc852f01fa)))) (q (q (q (w 0x1b7c3ad839103fa 0x14c02e875f0c96 0x124c0d18321006a 0x8c51f800504ee) (w 0x3c2013c01d002e 0xcec06686150f32 0x8342ad8a59014a 0x5f410e84c5031a)) (q (w 0x16c2aa81a707a6 0x8c51f8027003e 0x32c01580050642 0x5e00b801d0346) (w 0x1c3428384650d39 0x2714563847d0052 0x59c00b401d89ba 0xbfc01082628047))) (q (q (w 0x1a0445684af162a 0x7ac144820108fa 0x8c00b8293003e 0x2f4341402783a2) (w 0x6140134029836a 0x14a400b81e50052 0xd641a38262804f 0xa658a85c3072e)) (q (w 0x11941da807102d5 0x743868029095a 0xa24100847d158e 0x7c0f580050642) (w 0x9c01180170526 0x9e2368672803b 0x5c0f281850039 0x1cf200ec023004e))))) (q (q (q (q (w 0xa4c00f84c914c2 0xc6444084788053 0x6cc00b402b863e 0x2840f48472806b) (w 0x5c439485d31502 0x7d40108581018e 0x112c224805f0ece 0x17bc3cf851103c2)) (q (w 0x17042db85b50ade 0x25417c81790516 0x186c3c3836f070e 0x1df437486330caa) (w 0xe0403780350eb6 0xc84033802901fa 0xa4c00f81d9000a 0xa240b1801d0a52))) (q (q (w 0x7600b8023004e 0xa2c2da87b30375 0x1d043078333070a 0xa60e68654804f) (w 0xbe426486e90f1e 0x2744149801f06de 0x18ca029c293003e 0x3f41c080530992)) (q (w 0xa4c00f8005004e 0x3f41c08aac804f 0xa4c00f80270e62 0x74149801f09a6) (w 0xfac1394027802e 0x16e010876680a7 0x134c0b880630e79 0xd43ad878f00a2)))) (q (q (q (w 0x5c149801f000a 0x3f41c0405d803a 0xb44c986da80bf 0x1962016c32109a6) (w 0xb4376861f14da 0xc844fd83430666 0xb41648730805b 0x9c02e81c700be)) (q (w 0xa4c00f8005003a 0x7600b8219002e 0x7401186210e79 0x86402f4023806a) (w 0x151a013c0170046 0xd4c1e7803d064a 0x84229802b1102 0xa4c00283210e52))) (q (q (w 0x7ac42b82ad01fa 0x8c2368289159e 0xd400e818b002e 0xe8442d402b804e) (w 0x13443b38437006e 0xab41878293003e 0x2b3c013877304aa 0x5c011846d0512)) (q (w 0xd0c01a801d0316 0x9c3ad80050056 0x3344744017806a 0x14c26987f4803b) (w 0xe2011c08711a2 0x1d0437686590666 0x7c0dc80230ebe 0x21c0028a6105ca)))))) (q (q (q (q (q (w 0x1fe2011c0170926 0xc4c3c740278992 0x8c26980268057 0x93c0c14027802e) (w 0x85c0cf83b9076a 0x70450c84f307b6 0x18540a088a30f32 0x14044dc822b019a)) (q (w 0x7c149854b07b2 0x14190843f004e 0x45c24983c5010e 0xfac00b808300fa) (w 0x90a013c06f0046 0x21c3fc86db045e 0x162016c493002e 0x26c4ae88b30942))) (q (q (w 0x1fe4398802d070a 0x9c01584690592 0x20c08b83eb0046 0x6d400b807d010e) (w 0x72011c06f000a 0x21c002832101d6 0x90a00ec1c7002e 0x1b6c013c79901e2)) (q (w 0xb3400e80310ff2 0x141908023038e 0x7613b8017010e 0x8e00e821f0009) (w 0x8c01280330e65 0x21c190801d05d6 0x7600281b5002e 0x8e00b84cb0ff1)))) (q (q (q (w 0x5d417980571419 0x8741b284470f76 0x152c1ec89b91612 0x1cc40da801f0526) (w 0x743f883ed000a 0x132400b80870e66 0x8e00b87f90046 0x183c520855d0b69)) (q (w 0xd0c0118741070a 0x21c398801d0fe2 0x48a011c005002e 0xa4c441800b07b6) (w 0x1cc400e87f10686 0x21c31086db000a 0x2e0118557002e 0x2c08a80b90c8d))) (q (q (w 0x1fc41a184391002 0x1b6c0028731003a 0x5c04380230c42 0x2c53087408017) (w 0xb2400b80870046 0x40c3b0400b800a 0x61c411813701ba 0x25a200ec0490016)) (q (w 0x1bc00e8703046a 0x9dc1fc84050086 0x5c03e80870106 0x124037401d87be) (w 0x960c581428047 0xc4043800b02b9 0x97c410402b802e 0x8bc1d5840b0e82))))) (q (q (q (q (w 0x99c015801f12ba 0x9436d81970096 0xc4204800b0e6a 0x7e2498017010e) (w 0xffc015c1ed0485 0x1fc439a80250db6 0x10240058197003e 0x1400b80870062)) (q (w 0x1fc400e802a803f 0x9436d8005032e 0x21c204800b0e6a 0x20040138031002e) (w 0x1cd401286db003e 0xc840188409032e 0x2c00b8087000a 0x1bc0de8158800b))) (q (q (w 0x5e26d80048017 0x27c3c28233119d 0xd9400d401d8606 0x1bc2de80a3074a) (w 0x1bac4d680d10bf6 0x1439582f3003a 0x155c3c484690656 0x27dc3ba8791100a)) (q (w 0x1d7418186570c6e 0x138457980170e7e 0x344375401b805e 0x6c405806f0326) (w 0x155c3c4865713ee 0x1d7431b88050f22 0x1384579873f0eea 0x6e00b802f000a)))) (q (q (q (w 0x1da400ec4d90009 0x10e4395801f8042 0x13c404b85570f12 0x1e443ae802f0eea) (w 0x9600d827114c2 0x7e00d801f04e1 0x1e2420d84d90ed1 0x13fc00f872b0872)) (q (w 0x1d745308791004a 0x25c01780050eea 0x56200fc4f10036 0x1dc43ac83431232) (w 0x13c404b802f038e 0x7f421c8644804b 0x7f43258469045a 0x106c0128469045a))) (q (q (w 0x6f427880970122 0x13fc1ef806f000a 0x6c00f85531012 0x2c04a8658804b) (w 0x94396875f0686 0x25c53284dd000a 0x2e00f84f10036 0x1c8c1a188f90c9d)) (q (w 0xbc00587770eaa 0x1374278801b012e 0x147a005c01f14ca 0x217c124402592f2) (w 0x11840c08088804f 0x3bc46f402b8a3a 0x14840f781e70d96 0xc6c042810b0056))))))))) (q (q (q (q (q (q (q (w 0x941348373004e 0xcac002859f15aa 0x154c404801b005e 0x299426e84b70966) (w 0xb9c3764027803e 0x244005841b0db2 0x6c04b802f004e 0x154c27f880909e2)) (q (w 0x2e00f8a6509ba 0x84404801d0dc1 0x7600f85530016 0x16d457d84d91411) (w 0x27ec14882e3074a 0x1fa40f8804b04c2 0xac427f84dd000a 0x8dc0ce8277038e))) (q (q (w 0x84012836505a2 0x299425984b7147e 0x7c2a9800b0036 0x27ec1f98278804f) (w 0xa34055808d035a 0x13fc26e8027062a 0x840128277038e 0x299425984b7147e)) (q (w 0x3d400281bd0036 0x2c3e2806f003a 0x14251801f0aa6 0x1d8200ec00b0042) (w 0x2c010801d09b2 0x18ba005c02f000a 0x1421c871b165e 0x65c2a9801b012e)))) (q (q (q (w 0x2c00f873109e2 0x14cc3a0401b802e 0x2c00b801f0036 0x9dc441862e8037) (w 0x2c00d81c70e76 0x2e00b8005003e 0x2c00bc4d50009 0xe141b080968017)) (q (w 0x133c374401b86fa 0x139c1198acd003b 0x8a404e800b000a 0x133c002401f8656) (w 0x80c385878c804f 0x1ba446781b109aa 0xe6c3cb835b004e 0x14576823315e2))) (q (q (w 0x8a404e801f0016 0x7200fc10d0656 0x2c002801f09de 0x182c41e8228803b) (w 0x7c155801c803f 0xedc0ea401d821a 0x1bc1d881750262 0x1e1c0d4846907d2)) (q (w 0x9243c781fd01d2 0x195400282a10726 0x186c3ad872905ea 0x1eba00fc37d0016) (w 0xe6c007854b057e 0x1e345aa8317003e 0x7416c803f002e 0x5e00582ab0ee6))))) (q (q (q (q (w 0xb7c1cd801f1531 0x139c26a878d0082 0x2c04e80051526 0x1254365856a803f) (w 0x2bec03785d501f6 0x1e1c0d4846907d2 0x141cd879701d2 0x7f41be8729001a)) (q (w 0xae00586550f1e 0xb628f82190a49 0x1e1c23483e90be5 0x9240168447089e) (w 0xbe3c78729062e 0x1e1c23483e901b1 0xb845b640318f1e 0x14742ad810f0062))) (q (q (w 0x1dcc0d284470a2e 0x1439484d50f1a 0x73a018c3650016 0x29d43c340338aaa) (w 0xbc1b280310066 0x1e3400f802b05aa 0xfdc3c781fd09aa 0x5c549860109ce)) (q (w 0x3400e800506fa 0xbd432a82ab0ee6 0x2c30d875b0e52 0x4d40374017813a) (w 0xb415f802e803b 0x13543c68b55062e 0x1ed4135878f0716 0x1ca417a80170f62)))) (q (q (q (w 0x1dcc32a861b0eb6 0x274155800b000a 0x3a00bc005099e 0x2db200fc37306e2) (w 0x1400b8021004e 0x115c57440178016 0xfa41ff8772804f 0xbe0058b648057)) (q (w 0x190a018c67308da 0x12018c0310016 0x10ac037402f805e 0x4600880308067) (w 0x7a2018c2d507e9 0x14041f740358686 0xe621e82b2806f 0x1ba01ec18100dd))) (q (q (w 0x5ec037403f81ae 0x10e0c3806e8083 0x1ba024c41f00dd 0x1064037404b8826) (w 0x15602a806e80a7 0x1ba027c04f00dd 0x3e4037404d809a 0x166080806e80af)) (q (w 0x1ba02ec0ff00dd 0x18e021805f826e 0x215a032c2050535 0xfe00e86f7007e) (w 0x14c2033c0030479 0x6c40db81f30986 0x13b402c8569011a 0x5a034c7b30f3e)))))) (q (q (q (q (q (w 0x1fc01740238046 0x13e027857080d7 0x5a036c019017d 0x5e181800314e6) (w 0x2bb4135801f0f7d 0xb745b4401f8606 0x113c1aa801f0736 0xc1818022803f)) (q (w 0x5340c8803e8007 0x7401e804101de 0x76029805900be 0x6440d880570299) (w 0x18a011c7250412 0x12c02f403d80ba 0xb4c252403f80b2 0x1c00680108097))) (q (q (w 0x134019803c800f 0x460f78088801b 0x9a41c980cf0f5d 0xba01bc1c3006e) (w 0x26004800f0026 0x2b32007c1510255 0xd02009c65b091a 0x7fa01ec46f02ee)) (q (w 0x1362ce80c50712 0x12ec23f81690011 0xa92004c4b10952 0x1c273811b00e6) (w 0xf8402d872880a7 0xba015c7730056 0x15e181807f0556 0x26526844f0011)))) (q (q (q (w 0x22020c04113c9 0x10c52680490a06 0x2600385550396 0x1aa02cc16501ed) (w 0xc0c18c8ab10006 0xe1b284db0e7a 0xda02dc38b01a1 0x195402d878f0f92)) (q (w 0x5c37484d90ece 0x1fc02b802f0ee6 0x1cf418183191562 0x1c3c3878d06ca) (w 0xe3ad800309b6 0xc5c5b0806115e1 0x18cc1b5873d1562 0x29343df84bd0a06))) (q (q (w 0x2db42aa8365089e 0xe3ad878d0006 0x1d6c001836f0c65 0x29dc5aa40038016) (w 0x10c0048049089e 0x1740db40098aaa 0xfec5aa80528093 0x15e00381c480a7)) (q (w 0x2d3202dc0071611 0x1c00a405f800e 0x18e00381ca802b 0xaa2035c00716cd) (w 0x1c0df406f800e 0x1ce003835480e3 0x19203ac0070215 0x1c01b4065800e))))) (q (q (q (q (w 0x76003801c806f 0x8a00fc007003d 0x1c40174007800e 0xcdc134839b08f6) (w 0x13ac181803b15e2 0xbcc00180288047 0xe3c3875b0e52 0x27c00b80230f09)) (q (w 0x1cf429480030dd2 0x9a2001c4db16da 0xc0c01b802505fa 0x1e3c3e489430a02) (w 0xe4a0850f0006 0x1cf400bc02116d9 0xe001802389b6 0x136418b82410ecd))) (q (q (w 0xc4256402586e6 0x12c3d58127066a 0x1cc227807500c2 0x13643b3801f028e) (w 0x155407480250de2 0x1cf418185290006 0x250200fc4db1282 0x7c3c7800300a6)) (q (w 0x2d5411040039286 0x250c00b8002803f 0x2d5c3c740038016 0xbcc001874d02e2) (w 0xe1c32a40258e52 0xbe001874d0053 0x2c4c26c805b0ecd 0x1dcc02f84e516aa)))) (q (q (q (w 0x942a5802f0ef6 0xc3a6878d019a 0x6c0ad40258e52 0x943c3401b86fa) (w 0xc3c680cd002e 0x2d640248074804b 0x1be403784b3097e 0xd942238aa5005a)) (q (w 0x186c17c828b092a 0xb62ea85b500aa 0x5e00180170199 0x290430d40318f1a) (w 0xee2b480378b6a 0x1260b887290052 0x44077891f009d 0x19c0aa80ee8023))) (q (q (w 0xcc0b08011007e 0x1d34294804900aa 0x33400480430aaa 0xbb40a240118006) (w 0x92c2d687cd0b92 0x5c4050803504aa 0xd63a6870f0e52 0x584033801f01dd)) (q (w 0xd402a80330cf2 0x443c780570ee6 0x2401487670c66 0xc066874d0086) (w 0xea004c5550926 0x1d341c2872902e2 0x192008c0170006 0x28200ac4e9002a))))))) (q (q (q (q (q (q (w 0x1d9c0108171005e 0x20d42c484d90b5e 0x1dcc00a86e91296 0x24008878f00ae) (w 0x1e3406680250aaa 0xda008c0030e9a 0x5c439480a10f3e 0x56001874d070e)) (q (w 0x1a008c4d50021 0x195404a86e90116 0x1d32003c78d011a 0x7e001801793fe) (w 0x9603485b5074d 0x16d4034855d0ee5 0x25430d86e91482 0xa4003878f0caa))) (q (q (w 0x1d340b887290022 0xb2017c4d50006 0x7cc2348a7f0f66 0x6c43c387730056) (w 0x1ba402e800d003a 0x195403f80950e22 0x1e3c01081110156 0x1e3400380cd0052)) (q (w 0x15404680030e9a 0x36008802f09aa 0x5e00180170021 0x117429389971059) (w 0x5c41d3401d83de 0x1ca43c382f30e9a 0xf43e840218006 0x16642ec81f903a6)))) (q (q (q (w 0x16d42dc85bb0f66 0x195404780930042 0x1df4387801d0ece 0x13b4066801b02e2) (w 0x10e43b9806b029e 0x1e1c001874d0f1e 0x279a00ec08d0e52 0x4022807b00da)) (q (w 0x23c04981f90afe 0x1ecc2ec803d0caa 0x17042da85bb0ada 0x741b28a330c66) (w 0x10e43b9806b029e 0x2343be870f0f1e 0x100c179874d02e2 0x33400d87290f0e))) (q (q (w 0x1ac00940018006 0x1ba4000808b02da 0x44046878d002e 0x2142000c4d5001a) (w 0x1aa009c25507e2 0x54c0098773004e 0xbd452085b50f66 0x1e342aa861b008e)) (q (w 0x1354009c78f070a 0x1d340b88729011a 0x400f86e90006 0x1dca00bc011001a) (w 0x110430d837d04fe 0x13a410284bf0a7e 0x1ba400b854f0cda 0x1ca40b88001003e))))) (q (q (q (q (w 0x4404680030e9a 0x16d2000c023001a 0xb3c2da400d96ba 0xdb41b383a70afa) (w 0x46179838516b6 0xdb41b381fb0099 0xe140ed81dd0022 0x1df4387863305e6)) (q (w 0x1d343c381710002 0x46394878f0006 0x16d43cf8a8f0ca9 0x1e1c0b88011081e) (w 0x1ca43c780030e9a 0x1d344ff80088023 0x1443c640098006 0x5c40d280110012))) (q (q (w 0x26001874d0f1e 0xbcc21c80250ee5 0xe140b887290f0e 0x18a008c74d0f1e) (w 0x87402081f31536 0x10c1c2878d0aaa 0x6e0ef8632802f 0x243748011002e)) (q (w 0x1e3c0b8800103b2 0x1952004c0030e9a 0x1d343c7817111f2 0x341d340118006) (w 0xc3a6838502e2 0xd9400e872905e6 0x1e1c00886e90012 0x2ea006c78d0f1e)))) (q (q (q (w 0x279c1188019015e 0x1954111804500f6 0xf4007857b025a 0x1ecc16785d90392) (w 0x103c2da85bb0f3e 0x43be870f001a 0x100c179838502e2 0xc3a687870012)) (q (w 0x400d87290f1e 0x4c046803a801b 0x1e3c1c281710e52 0x44374800d09aa) (w 0x26001874d0012 0x222444381770071 0x19541c380950aca 0x164061400d8806))) (q (q (w 0x15bc58981f3035e 0x1dcc2e084e50ace 0x1f343bd83a504ae 0x1df400380290caa) (w 0xbcc3c6816d0dd2 0x1ca43c382f3001a 0x111c2f8836502e2 0x76c163874d1372)) (q (w 0x5b4374863303ba 0x76429487c9135e 0x1e3400180cd0002 0x25400a40078012) (w 0x1c02b86550ee6 0x3344d7816d0dd2 0xc3a6878d0f92 0x24294800103b2)))))) (q (w 0x1d6c26a803109aa 0x284cf0016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h76 h80 h92 h96 h108
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1583 96),Z2665,(R Z3899 u72 72)⟩,⟨Z495,Z1844,Z2849,Z4003⟩,⟨Z971,(R (R Z2061 u72 72) u112 112),(R u121 Z3132 121),Z4088⟩,⟨(R u96 Z1219 96),Z2385,Z3525,Z4159⟩⟩,⟨⟨(R u65 Z67 65),(R u37 (R u1 Z1666 1) 37),Z2687,(R (R Z3940 u78 78) u79 79)⟩,⟨Z554,(R u101 Z1891 101),Z2889,Z4022⟩,⟨Z1014,Z2170,(R Z3206 u122 122),Z4106⟩,⟨(R Z1339 u122 122),(R Z2457 u16 16),Z3665,(R Z1339 u122 122)⟩⟩,⟨⟨Z139,Z1755,(R u101 (R u85 Z2742 85) 101),(R Z3967 u79 79)⟩,⟨(R Z747 u16 16),(R u101 Z1939 101),(R u121 Z2942 121),Z4040⟩,⟨(R u85 Z1062 85),Z2226,Z3261,Z4123⟩,⟨Z1403,(R Z2592 u122 122),Z3764,Z1403⟩⟩,⟨⟨Z309,Z1798,Z2802,Z3984⟩,⟨Z926,Z2009,(R u121 Z3028 121),Z4057⟩,⟨(R u85 Z1112 85),(R u101 Z2322 101),Z3328,Z4141⟩,⟨Z1520,Z2648,Z3858,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1592,Z2675,(R Z3904 u72 72)⟩,⟨Z505,Z1854,Z2853,Z4009⟩,⟨Z981,(R u121 Z2102 121),(R u121 Z3144 121),Z4094⟩,⟨(R Z1231 u72 72),Z2390,Z3578,Z4163⟩⟩,⟨⟨Z87,(R u101 (R u65 Z1703 65) 101),Z2691,(R Z3950 u78 78)⟩,⟨(R u80 (R u76 Z596 76) 80),(R u101 Z1896 101),Z2907,Z4026⟩,⟨Z1019,(R (R Z2194 u41 41) u59 59),Z3211,Z4111⟩,⟨(R (R Z1363 u25 25) u59 59),(R (R Z2461 u16 16) u64 64),Z3716,(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨(R u76 Z175 76),Z1761,Z2764,(R Z3971 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1959 37),(R u58 (R u57 Z2947 57) 58),Z4044⟩,⟨(R u85 Z1068 85),Z2234,Z3292,Z4128⟩,⟨(R u21 Z1449 21),(R (R Z2616 u49 49) u59 59),Z3789,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z440 65),Z1808,Z2811,Z3991⟩,⟨Z930,Z2019,(R u121 Z3038 121),Z4062⟩,⟨(R u85 Z1156 85),Z2341,Z3341,Z4146⟩,⟨Z1533,Z2653,Z3863,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u80 Z1640 80) 96),Z2679,(R Z3908 u72 72)⟩,⟨Z528,(R Z1866 u108 108),Z2858,Z4013⟩,⟨Z985,Z2150,(R (R Z3182 u61 61) u64 64),Z4098⟩,⟨(R u121 Z1274 121),Z2401,Z3602,Z4167⟩⟩,⟨⟨(R u65 Z116 65),Z1725,Z2695,(R Z3957 u78 78)⟩,⟨Z622,(R u37 Z1907 37),Z2911,Z4031⟩,⟨(R Z1036 u92 92),Z2214,(R (R Z3236 u59 59) u64 64),(R Z4115 u112 112)⟩,⟨(R Z1388 u92 92),(R Z2564 u49 49),Z3724,(R Z1388 u92 92)⟩⟩,⟨⟨(R u76 Z182 76),Z1770,Z2791,(R Z3976 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1983,(R u58 (R u57 Z2951 57) 58),Z4048⟩,⟨(R u21 Z1078 21),(R u101 Z2304 101),Z3301,Z4132⟩,⟨(R u85 Z1487 85),Z2639,Z3823,(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z447 65),Z1813,Z2830,Z3995⟩,⟨Z936,Z2026,Z3052,Z4080⟩,⟨(R u85 Z1170 85),Z2361,Z3500,Z4150⟩,⟨Z1544,Z2657,Z3875,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 (R u80 Z1648 80) 96),Z2683,(R Z3914 u72 72)⟩,⟨(R u76 Z542 76),(R Z1870 u108 108),(R Z2884 u64 64),Z4017⟩,⟨Z994,(R (R Z2166 u108 108) u122 122),Z3199,Z4102⟩,⟨Z1319,(R (R Z2431 u79 79) u112 112),Z3654,Z1319⟩⟩,⟨⟨(R u65 Z127 65),Z1750,Z2699,(R Z3962 u79 79)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1933 101),(R u121 Z2938 121),Z4036⟩,⟨(R Z1041 u92 92),(R Z2220 u108 108),Z3252,Z4119⟩,⟨(R Z1392 u92 92),Z2586,Z3760,(R Z1392 u92 92)⟩⟩,⟨⟨Z261,Z1788,Z2795,(R Z3980 u79 79)⟩,⟨Z922,(R u101 Z1995 101),(R u58 (R u57 Z2955 57) 58),Z4053⟩,⟨(R u85 Z1107 85),(R u101 Z2313 101),Z3321,(R Z4137 u112 112)⟩,⟨Z1500,Z2644,Z3829,Z1500⟩⟩,⟨⟨Z459,Z1839,Z2839,(R Z3999 u112 112)⟩,⟨Z967,Z2031,(R (R Z3100 u92 92) u122 122),Z4084⟩,⟨Z1201,(R (R Z2379 u78 78) u112 112),Z3519,Z4154⟩,⟨Z1569,Z2661,Z3884,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1584 96),Z2666,(R Z3900 u72 72)⟩,⟨(R u76 Z499 76),Z1847,Z2850,Z4004⟩,⟨Z972,(R u121 Z2093 121),(R u121 Z3137 121),Z4089⟩,⟨Z1221,Z2387,Z3572,Z4160⟩⟩,⟨⟨(R u65 Z69 65),(R u37 (R u1 Z1672 1) 37),Z2688,(R Z3943 u78 78)⟩,⟨Z558,(R u101 Z1892 101),Z2900,Z4023⟩,⟨Z1015,Z2188,(R Z3207 u122 122),Z4107⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z2458 u16 16) u64 64),Z3668,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z141,Z1757,(R u101 (R u85 Z2745 85) 101),(R Z3968 u79 79)⟩,⟨(R Z749 u16 16),(R u101 Z1941 101),(R u121 Z2943 121),(R Z4041 u112 112)⟩,⟨(R u85 Z1064 85),Z2228,Z3262,(R Z4124 u112 112)⟩,⟨Z1409,(R Z2593 u122 122),Z3776,Z1409⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z1799,Z2803,Z3985⟩,⟨Z927,Z2011,(R u121 Z3029 121),Z4058⟩,⟨Z1129,Z2325,Z3333,Z4143⟩,⟨(R Z1524 u32 32),Z2649,Z3860,(R Z1524 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1597,Z2676,(R Z3905 u72 72)⟩,⟨(R Z510 u78 78),Z1856,Z2854,Z4010⟩,⟨Z982,(R u121 Z2106 121),(R u121 Z3150 121),Z4095⟩,⟨(R u121 Z1265 121),Z2392,Z3579,Z4164⟩⟩,⟨⟨Z88,(R u101 (R u65 Z1704 65) 101),Z2692,(R Z3951 u78 78)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u101 Z1898 101),Z2908,Z4027⟩,⟨Z1022,(R Z2195 u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4112⟩,⟨(R (R Z1364 u25 25) u59 59),(R u121 Z2516 121),Z3719,(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R u76 Z176 76),Z1762,Z2767,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1960 37),(R u58 (R u57 Z2948 57) 58),Z4045⟩,⟨(R u85 Z1069 85),Z2235,(R u96 Z3294 96),Z4129⟩,⟨(R u85 Z1475 85),(R (R Z2618 u49 49) u59 59),Z3791,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1809,Z2813,Z3992⟩,⟨Z932,Z2020,(R u121 Z3039 121),Z4063⟩,⟨(R u85 Z1159 85),Z2342,Z3452,Z4147⟩,⟨(R u96 Z1537 96),Z2654,Z3864,(R u96 Z1537 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u80 Z1642 80) 96),Z2680,(R (R Z3909 u72 72) u112 112)⟩,⟨Z530,Z1867,Z2859,Z4014⟩,⟨Z986,Z2152,Z3188,Z4099⟩,⟨(R u121 Z1277 121),Z2420,Z3620,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z117 65),Z1726,Z2696,(R Z3958 u78 78)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u37 Z1908 37),(R u121 Z2935 121),Z4032⟩,⟨(R Z1037 u92 92),(R Z2217 u108 108),(R (R Z3237 u59 59) u61 61),Z4116⟩,⟨(R Z1389 u92 92),Z2579,Z3756,(R Z1389 u92 92)⟩⟩,⟨⟨Z183,Z1771,Z2792,(R Z3977 u79 79)⟩,⟨Z883,(R u101 Z1985 101),(R u58 (R u57 Z2952 57) 58),Z4049⟩,⟨(R u21 Z1085 21),(R u101 Z2307 101),(R u96 Z3303 96),(R Z4133 u112 112)⟩,⟨(R u85 Z1488 85),Z2641,Z3825,(R u85 Z1488 85)⟩⟩,⟨⟨(R u65 Z449 65),Z1814,Z2832,Z3996⟩,⟨Z944,Z2028,(R (R Z3077 u59 59) u64 64),Z4081⟩,⟨Z1180,Z2372,Z3508,Z4151⟩,⟨Z1553,Z2658,Z3880,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 (R u80 Z1652 80) 96),Z2684,(R Z3915 u72 72)⟩,⟨(R u76 Z546 76),(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64),Z4018⟩,⟨Z997,(R (R Z2167 u108 108) u122 122),Z3200,Z4103⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z2432 u79 79) u112 112),Z3656,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z128 65),Z1752,Z2700,(R Z3963 u79 79)⟩,⟨(R Z693 u16 16),(R u101 Z1934 101),(R u121 Z2939 121),Z4037⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2221 u108 108),Z3258,Z4120⟩,⟨Z1393,(R Z2588 u122 122),Z3761,Z1393⟩⟩,⟨⟨Z262,Z1791,Z2796,Z3981⟩,⟨Z923,(R u101 Z1996 101),(R u58 (R u57 Z2956 57) 58),Z4054⟩,⟨(R u85 Z1108 85),(R u101 Z2316 101),Z3322,(R Z4138 u112 112)⟩,⟨Z1506,Z2645,Z3830,Z1506⟩⟩,⟨⟨Z476,Z1840,Z2840,(R Z4000 u112 112)⟩,⟨Z968,Z2043,(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z4085 u112 112)⟩,⟨(R u96 Z1213 96),(R (R Z2381 u78 78) u112 112),Z3521,Z4155⟩,⟨Z1571,Z2662,Z3885,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1586 96),Z2667,(R Z3901 u72 72)⟩,⟨(R u76 Z500 76),Z1848,Z2851,Z4006⟩,⟨Z979,(R u121 Z2096 121),(R u121 Z3138 121),Z4090⟩,⟨(R u96 Z1223 96),Z2388,Z3575,Z4161⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R u65 Z1692 65) 101),Z2689,(R Z3944 u78 78)⟩,⟨(R Z564 u79 79),(R u101 Z1894 101),Z2903,Z4024⟩,⟨Z1016,(R (R Z2191 u41 41) u59 59),(R Z3209 u122 122),Z4109⟩,⟨Z1341,(R (R Z2459 u16 16) u64 64),Z3670,Z1341⟩⟩,⟨⟨Z157,Z1758,(R u101 (R u85 Z2746 85) 101),(R Z3969 u79 79)⟩,⟨Z830,Z1957,(R u121 Z2944 121),Z4042⟩,⟨(R u85 Z1065 85),Z2229,Z3263,Z4125⟩,⟨(R (R Z1415 u12 12) u32 32),Z2594,Z3784,(R (R Z1415 u12 12) u32 32)⟩⟩,⟨⟨(R u65 Z434 65),Z1800,Z2804,Z3986⟩,⟨Z928,Z2016,(R u121 Z3036 121),Z4060⟩,⟨(R u21 Z1141 21),Z2329,Z3335,Z4144⟩,⟨(R u96 Z1527 96),Z2650,Z3861,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1605 u79 79),Z2677,(R Z3906 u72 72)⟩,⟨Z512,Z1860,Z2855,Z4011⟩,⟨Z983,Z2112,Z3155,Z4096⟩,⟨(R u121 Z1268 121),Z2394,Z3583,Z4165⟩⟩,⟨⟨(R u1 Z103 1),Z1712,Z2693,(R Z3953 u78 78)⟩,⟨Z619,(R u101 Z1901 101),Z2909,Z4029⟩,⟨Z1028,(R (R Z2196 u41 41) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4113⟩,⟨(R (R Z1365 u25 25) u59 59),Z2537,Z3721,(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨Z177,Z1763,Z2768,(R Z3973 u79 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),(R u58 (R u57 Z2949 57) 58),Z4046⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2240,(R u96 Z3297 96),Z4130⟩,⟨(R u85 Z1481 85),(R Z2619 u59 59),Z3792,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z443 65),Z1810,Z2814,Z3993⟩,⟨Z933,Z2022,(R u121 Z3040 121),Z4064⟩,⟨(R u85 Z1166 85),Z2344,Z3458,Z4148⟩,⟨(R u96 Z1539 96),Z2655,Z3868,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 (R u80 Z1646 80) 96),Z2681,(R Z3910 u72 72)⟩,⟨Z531,(R Z1868 u108 108),(R Z2880 u64 64),Z4015⟩,⟨Z988,Z2161,Z3193,Z4100⟩,⟨Z1282,Z2425,Z3645,Z1282⟩⟩,⟨⟨(R u65 Z118 65),Z1728,Z2697,(R Z3959 u78 78)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u37 Z1910 37),(R u121 Z2936 121),Z4033⟩,⟨(R Z1039 u92 92),(R Z2218 u108 108),Z3247,Z4117⟩,⟨(R Z1390 u92 92),Z2580,Z3758,(R Z1390 u92 92)⟩⟩,⟨⟨(R u76 Z187 76),Z1773,Z2793,(R Z3978 u79 79)⟩,⟨Z920,(R u101 Z1986 101),(R u58 (R u57 Z2953 57) 58),Z4051⟩,⟨(R u85 Z1103 85),(R u101 Z2310 101),(R u96 Z3305 96),(R Z4134 u112 112)⟩,⟨(R u85 Z1493 85),Z2642,Z3826,(R u85 Z1493 85)⟩⟩,⟨⟨(R u65 Z450 65),Z1817,Z2837,Z3997⟩,⟨Z945,Z2029,Z3083,Z4082⟩,⟨Z1182,(R (R Z2377 u78 78) u112 112),Z3512,Z4152⟩,⟨Z1565,Z2659,Z3881,Z1565⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 (R Z1654 u92 92) 96),Z2685,(R Z3916 u72 72)⟩,⟨(R u76 Z547 76),(R u101 Z1889 101),Z2887,Z4020⟩,⟨Z1011,(R Z2168 u122 122),Z3204,Z4104⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2433 u79 79) u112 112),Z3658,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z129 65),Z1753,(R u37 (R u21 Z2716 21) 37),(R Z3964 u79 79)⟩,⟨(R Z694 u16 16),(R u101 Z1936 101),(R u121 Z2940 121),Z4038⟩,⟨(R u85 Z1060 85),Z2224,Z3259,Z4121⟩,⟨Z1396,(R Z2589 u122 122),Z3762,Z1396⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z1796,Z2797,Z3982⟩,⟨Z924,(R u101 Z1998 101),(R u121 Z3026 121),Z4055⟩,⟨(R u85 Z1109 85),(R u101 Z2317 101),Z3325,(R Z4139 u112 112)⟩,⟨Z1517,Z2646,Z3831,Z1517⟩⟩,⟨⟨(R u76 Z488 76),Z1842,Z2841,Z4001⟩,⟨Z969,Z2049,(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z4086 u112 112)⟩,⟨Z1215,Z2382,Z3522,Z4156⟩,⟨Z1572,Z2663,Z3886,Z1572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1588 96),Z2674,(R Z3902 u72 72)⟩,⟨(R u76 Z501 76),Z1850,Z2852,Z4008⟩,⟨Z980,(R u121 Z2100 121),(R u121 Z3143 121),Z4092⟩,⟨(R u96 Z1226 96),Z2389,Z3577,Z4162⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1698 65) 101),Z2690,(R Z3949 u78 78)⟩,⟨(R u80 (R u76 Z592 76) 80),(R u101 Z1895 101),Z2906,(R Z4025 u112 112)⟩,⟨Z1018,(R (R Z2193 u41 41) u59 59),(R Z3210 u122 122),Z4110⟩,⟨Z1347,(R (R Z2460 u16 16) u64 64),Z3680,Z1347⟩⟩,⟨⟨Z160,Z1760,Z2753,(R Z3970 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,(R (R u121 Z2945 121) u122 122),Z4043⟩,⟨(R u85 Z1066 85),Z2231,Z3291,Z4126⟩,⟨(R (R Z1420 u12 12) u32 32),(R (R Z2615 u49 49) u59 59),Z3787,(R (R Z1420 u12 12) u32 32)⟩⟩,⟨⟨(R u65 Z437 65),Z1801,Z2806,Z3990⟩,⟨Z929,Z2017,(R u121 Z3037 121),Z4061⟩,⟨(R u21 Z1142 21),Z2333,Z3339,Z4145⟩,⟨(R u96 Z1530 96),Z2652,Z3862,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u80 Z1635 80) 96),Z2678,(R Z3907 u72 72)⟩,⟨Z525,(R Z1865 u108 108),Z2856,Z4012⟩,⟨Z984,Z2117,Z3158,Z4097⟩,⟨(R u121 Z1271 121),Z2399,Z3586,Z4166⟩⟩,⟨⟨(R u65 Z115 65),Z1724,Z2694,(R Z3954 u78 78)⟩,⟨Z621,(R u101 (R Z1904 u69 69) 101),Z2910,Z4030⟩,⟨Z1031,Z2209,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4114⟩,⟨(R (R Z1367 u25 25) u59 59),Z2541,Z3722,(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨(R u76 Z181 76),Z1765,Z2790,(R Z3974 u79 79)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),(R u58 (R u57 Z2950 57) 58),Z4047⟩,⟨Z1076,Z2276,(R u96 Z3299 96),Z4131⟩,⟨(R u85 Z1482 85),Z2630,Z3820,(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z446 65),Z1811,Z2815,Z3994⟩,⟨Z934,Z2025,(R u121 Z3041 121),Z4079⟩,⟨(R u85 Z1168 85),Z2345,Z3467,Z4149⟩,⟨(R u96 Z1541 96),Z2656,Z3874,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1647 96),Z2682,(R Z3913 u72 72)⟩,⟨(R u76 Z541 76),(R Z1869 u108 108),(R Z2881 u64 64),Z4016⟩,⟨Z989,(R (R Z2164 u108 108) u122 122),Z3198,Z4101⟩,⟨Z1288,(R (R Z2430 u79 79) u112 112),Z3652,Z1288⟩⟩,⟨⟨(R u65 Z125 65),Z1749,Z2698,(R Z3961 u79 79)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u101 Z1932 101),(R u121 Z2937 121),Z4034⟩,⟨(R Z1040 u92 92),(R Z2219 u108 108),Z3251,Z4118⟩,⟨(R Z1391 u92 92),Z2583,Z3759,(R Z1391 u92 92)⟩⟩,⟨⟨(R Z190 u72 72),Z1774,Z2794,(R Z3979 u79 79)⟩,⟨Z921,(R u101 Z1987 101),(R u58 (R u57 Z2954 57) 58),Z4052⟩,⟨(R u85 Z1106 85),(R u101 Z2311 101),(R u96 Z3308 96),(R Z4136 u112 112)⟩,⟨Z1496,Z2643,Z3828,Z1496⟩⟩,⟨⟨Z455,Z1818,Z2838,Z3998⟩,⟨Z959,Z2030,(R (R Z3099 u108 108) u122 122),Z4083⟩,⟨Z1189,(R (R Z2378 u78 78) u112 112),Z3515,Z4153⟩,⟨Z1566,Z2660,Z3883,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1659,Z2686,(R Z3917 u72 72)⟩,⟨(R u76 Z548 76),(R u101 Z1890 101),Z2888,Z4021⟩,⟨Z1013,(R (R Z2169 u108 108) u122 122),(R Z3205 u122 122),(R Z4105 u112 112)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2456 u64 64),Z3663,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1754,(R u101 (R u85 Z2736 85) 101),(R Z3965 u79 79)⟩,⟨(R Z697 u16 16),(R u101 Z1937 101),(R u121 Z2941 121),Z4039⟩,⟨(R u85 Z1061 85),Z2225,Z3260,Z4122⟩,⟨Z1398,(R Z2591 u122 122),Z3763,Z1398⟩⟩,⟨⟨Z308,Z1797,Z2801,Z3983⟩,⟨Z925,(R u101 Z1999 101),(R u121 Z3027 121),(R Z4056 u112 112)⟩,⟨(R u85 Z1111 85),(R u101 Z2320 101),Z3327,(R Z4140 u112 112)⟩,⟨Z1519,Z2647,Z3854,Z1519⟩⟩,⟨⟨(R u76 Z489 76),Z1843,Z2842,Z4002⟩,⟨Z970,(R (R Z2059 u72 72) u112 112),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4087⟩,⟨(R u96 Z1217 96),Z2383,Z3524,Z4157⟩,⟨(R u96 Z1580 96),Z2664,(R Z3898 u72 72),(R u96 Z1580 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
