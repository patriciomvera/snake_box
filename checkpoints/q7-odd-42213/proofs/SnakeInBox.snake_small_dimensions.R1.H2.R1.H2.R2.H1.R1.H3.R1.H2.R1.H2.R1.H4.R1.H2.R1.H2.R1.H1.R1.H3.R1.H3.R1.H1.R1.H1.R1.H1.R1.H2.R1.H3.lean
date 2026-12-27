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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 92368640737296) (lf 155653) (lf 155653)) (lf 89464347826474012186542088) (lf 7315529805) (lf 69826572574799)) (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 16174686383) (lf 188022797295686) (lf 17114783959)) (node (node (lf 47832446984199) (lf 14227767363) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810909) (lf 69825498701855) (lf 9482770506747171700960)) (node (node (lf 1297054836638056464) (lf 15772467302) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1859779) (lf 66528037642341) (lf 3244363))) (node (node (node (lf 78582687194285503361908741) (lf 86871887822876) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532077) (lf 5436465223) (lf 9372022478413690945710)) (node (node (lf 96217938911367) (lf 17046683683) (lf 96217938911367) (lf 96217938911367)) (lf 12550856883) (lf 2040023) (lf 16846119099)) (node (node (lf 1319063) (lf 16913031292) (lf 1319063) (lf 1319063)) (lf 139100905971885) (lf 1585320401457348640) (lf 3522833)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 7822338331541218279556) (lf 132506789404841) (lf 3375457))) (node (node (node (lf 10134560903) (lf 10603487262) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 53331750412361) (lf 141303419314385)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 1396149973103861782) (lf 14698569883) (lf 1153060608667254972)) (node (node (lf 837756402579759250) (lf 125358553464916) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819226783) (lf 1062977070778040516) (lf 3457321)) (node (lf 125905424130181) (lf 7896134315035445444742) (lf 9150666052579047833768) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 138549069316126) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 8855446076609906966728) (lf 1126035161941164210)) (node (node (lf 117110136283283) (lf 139650057355316) (lf 117110136283283) (lf 117110136283283)) (lf 4228358203) (lf 139103322218701) (lf 9408965512754617893054)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (lf 12685025441) (lf 9076870068535266394278) (lf 3277117)) (node (lf 96218610196615) (lf 630851) (lf 110016824868412175078228012) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 14027432133) (lf 140203907735783)) (node (node (lf 918828892453732493) (lf 15302156388) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833321) (lf 14967038163) (lf 16577650871)) (node (node (lf 14429642899) (lf 15033172035) (lf 14429642899) (lf 14429642899)) (lf 12685107357) (lf 140202699612375) (lf 3227907)) (node (node (lf 10805829777) (lf 139653412798566) (lf 10805829777) (lf 10805829777)) (lf 42336097181701) (lf 66527500738601) (lf 3359055))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 100949364644900102929432590) (lf 13577312605488510992432)) (node (node (lf 927837191354310790) (lf 11274838056) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363464596172608667668) (lf 1745097) (lf 68726792364093)) (node (node (lf 1319049) (lf 117661166649416) (lf 1319049) (lf 1319049)) (lf 34638576148511) (lf 17248821471) (lf 3277079)) (node (lf 1859747) (lf 47834058006599) (lf 136905372803301) (lf 3490145))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 62127843418185) (lf 9445818464107209818288)) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (lf 135802505322663) (lf 53332555816989) (lf 210015244501054)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (lf 140200551866551) (lf 1062977070777794724) (lf 3244331)) (node (lf 125906229436549) (lf 12101532526851584983048) (lf 909419) (lf 3457393))) (node (node (node (lf 9731907717) (lf 12080021539) (lf 9731907717) (lf 9731907717)) (lf 12819226767) (lf 14698602707) (lf 991285)) (node (node (lf 12147925125) (lf 116560447045686) (lf 12147925125) (lf 12147925125)) (lf 12685107355) (lf 139103053652125) (lf 141304358969585)) (node (node (lf 105014032031895) (lf 131956428636256) (lf 105014032031895) (lf 105014032031895)) (lf 104466222547104) (lf 9076870067985174806694) (lf 3178821)) (node (lf 127004935774343) (lf 1695949) (lf 139104396091597) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 14832738501) (lf 140203907735727)) (node (node (lf 43432789811215) (lf 1335403) (lf 43432789811215) (lf 43432789811215)) (lf 11879653521) (lf 9076798001593970114710) (lf 16712130793)) (node (node (lf 12282159239) (lf 15435874371) (lf 12282159239) (lf 12282159239)) (lf 139100906021021) (lf 140202699514015) (lf 3350935)) (node (node (lf 10805813393) (lf 16644923512) (lf 10805813393) (lf 10805813393)) (lf 97926681079912863791333380) (lf 62129453998121) (lf 3408215))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 14027448463) (lf 141303419363565)) (node (node (lf 97316511015049) (lf 117659019165736) (lf 97316511015049) (lf 97316511015049)) (lf 103366241173652) (lf 2040009) (lf 141304224653533)) (node (node (lf 50029859676187) (lf 13422649416) (lf 50029859676187) (lf 50029859676187)) (lf 69823216672799) (lf 8634112179769926238370) (lf 3522847)) (node (lf 55528894308389) (lf 98531217785703672605851654) (lf 136904835899561) (lf 3408231))) (node (node (node (lf 13356032135) (lf 116558836432926) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 62127843385361) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107986125593821334) (lf 53332555702301) (lf 141304358887615)) (node (node (lf 85837127537679366701088780) (lf 123159664394326) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 140200551833759) (lf 1612345848116068390) (lf 3375413)) (node (lf 8412526040113556504708) (lf 13490512009) (lf 2056427) (lf 3252619))) (node (node (node (lf 13490069641) (lf 1597475) (lf 13490069641) (lf 13490069641)) (lf 1450033) (lf 14295916741) (lf 827477)) (node (node (lf 117108525670533) (lf 126456051843126) (lf 117108525670533) (lf 117108525670533)) (lf 12550824091) (lf 9298167940976408625308) (lf 141304224751857)) (node (node (lf 8191210140627843104910) (lf 126459138850916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140750240481440) (lf 57731273498697) (lf 3342663)) (node (lf 6715398561535624495238) (lf 1695939) (lf 139104127590573) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 131951059927056) (lf 1089541) (lf 1089541)) (lf 1044931881915941000) (lf 14832738445) (lf 131407143362735)) (node (node (lf 113809185431687) (lf 16643981347) (lf 113809185431687) (lf 113809185431687)) (lf 8855234388183685070992) (lf 16711950551) (lf 16980599003)) (node (node (lf 118209782145159) (lf 16107724912) (lf 118209782145159) (lf 118209782145159)) (lf 12684992669) (lf 1843297) (lf 3514795)) (node (node (lf 1843361) (lf 17047576702) (lf 1843361) (lf 1843361)) (lf 125907571875973) (lf 128108608659657) (lf 3539287))) (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 16040845519) (lf 132507192074417)) (node (node (lf 7674638247921714299016) (lf 11275165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499191) (lf 1558297154291458074) (lf 1153060609606910172)) (node (node (lf 120407194837147) (lf 138551887888456) (lf 120407194837147) (lf 120407194837147)) (lf 17114325179) (lf 130307497681061) (lf 3211559)) (node (lf 95119098552453) (lf 127008023109831) (lf 132506789159081) (lf 3309933))) (node (node (node (lf 40133315338245) (lf 126454441230366) (lf 40133315338245) (lf 40133315338245)) (lf 7449600047) (lf 123709085573265) (lf 2056403)) (node (node (lf 12147925139) (lf 15772057652) (lf 12147925139) (lf 12147925139)) (lf 66524279136309) (lf 139103053766869) (lf 9445881521099734106302)) (node (node (lf 6936696433977169445004) (lf 131955757547606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819341473) (lf 127008828350631) (lf 3473719)) (node (lf 56628540153895) (lf 15638077641) (lf 62129722662957) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 13423108168) (lf 24740957921293) (lf 24740957921293)) (lf 11879702697) (lf 121510330671253) (lf 16712130791)) (node (node (lf 47830836371475) (lf 138550679928886) (lf 47830836371475) (lf 47830836371475)) (lf 33539064504349) (lf 53332690001999) (lf 17249050849)) (node (node (lf 18144022470673) (lf 136354743648356) (lf 18144022470673) (lf 18144022470673)) (lf 581699) (lf 62129454243881) (lf 3457353)) (node (lf 26940786663433) (lf 1925339) (lf 9298226494919463764140) (lf 85771570872336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98965710602256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678582280) (lf 6241755205) (lf 69826572574767)) (node (node (lf 95118293049477) (lf 15033172003) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849681) (lf 188022797295638) (lf 17114783927)) (node (node (lf 10256632915856606773254) (lf 14228676692) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 68723570745373) (lf 69825364451415) (lf 3162371)) (node (node (lf 10805829789) (lf 131956831289446) (lf 10805829789) (lf 10805829789)) (lf 1613893) (lf 62129454227529) (lf 3260747))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 6376005711) (lf 1974385)) (node (node (lf 113810124955783) (lf 17046986878) (lf 113810124955783) (lf 113810124955783)) (lf 12282388627) (lf 16711950549) (lf 9372081034554964132026)) (node (node (lf 1237129) (lf 17046683715) (lf 1237129) (lf 1237129)) (lf 139100905971869) (lf 12986944728738600452128) (lf 3391763)) (node (node (lf 1351843) (lf 139654620758136) (lf 1351843) (lf 1351843)) (lf 8412634141899923931268) (lf 136904835915977) (lf 3408225))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 62127843434569) (lf 141303419314353)) (node (node (lf 1234000593027235859) (lf 139649252048936) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1396146674501730326) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 981886983952629915) (lf 126458065109076) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114325167) (lf 1062977070778040484) (lf 3506473)) (node (lf 99517413499013) (lf 1646665) (lf 9150666052578913616040) (lf 3375473))) (node (node (node (lf 11342520455) (lf 139648580960286) (lf 11342520455) (lf 11342520455)) (lf 12819226791) (lf 8265082710607389065360) (lf 1024121)) (node (node (lf 10537312389) (lf 12214362166) (lf 10537312389) (lf 10537312389)) (lf 1414164371881811994) (lf 139103053717709) (lf 141304359002361)) (node (node (lf 34636831121431) (lf 126458870415456) (lf 34636831121431) (lf 34636831121431)) (lf 17248526513) (lf 8781695141208057757862) (lf 3326271)) (node (lf 127005338443943) (lf 745549) (lf 139104396091621) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 14832771277) (lf 132507192058063)) (node (node (lf 918828892453707908) (lf 15435874339) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 14967038151) (lf 2039929)) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (lf 16980091067) (lf 122610245099679) (lf 3252619)) (node (node (lf 1319071) (lf 16107044971) (lf 1319071) (lf 1319071)) (lf 55531042054213) (lf 57731139051561) (lf 3375445))) (node (node (node (lf 10000375941) (lf 13087506460) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 14027448519) (lf 13577312605488242360368)) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 103915996995749) (lf 2040021) (lf 1711436585126035516)) (node (node (lf 87970997764232) (lf 123158724870216) (lf 87970997764232) (lf 87970997764232)) (lf 69823216705591) (lf 15101305041) (lf 3277083)) (node (lf 1351717) (lf 56630687899719) (lf 132506789388489) (lf 3514795))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 62128917192781) (lf 9445818464106941382832)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 68725987057749) (lf 1720444884026638398)) (node (node (lf 51129505521691) (lf 136353669906516) (lf 51129505521691) (lf 51129505521691)) (lf 140200551866527) (lf 1892455) (lf 3260715)) (node (lf 6641602578041397330052) (lf 12101532530700077023240) (lf 1941739) (lf 3482023))) (node (node (node (lf 11342520453) (lf 12080930868) (lf 11342520453) (lf 11342520453)) (lf 16040583343) (lf 8043744303020015894674) (lf 1024101)) (node (node (lf 14295408773) (lf 117659958689846) (lf 14295408773) (lf 14295408773)) (lf 16845873339) (lf 8265136760400524181660) (lf 17249067257)) (node (node (lf 7010483411371519295630) (lf 136354475212896) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140750240579760) (lf 1908841) (lf 3195205)) (node (lf 127005875364007) (lf 1679555) (lf 139104396091565) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 125353990062096) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 15906480325) (lf 132507191861423)) (node (node (lf 9961593105864873598982) (lf 1925283) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16174686377) (lf 14430150857) (lf 17249018089)) (node (node (lf 14429642887) (lf 1925187) (lf 14429642887) (lf 14429642887)) (lf 12685058221) (lf 9371954918371161194702) (lf 3391749)) (node (node (lf 1319069) (lf 16912449643) (lf 1319069) (lf 1319069)) (lf 97926681115943859833552900) (lf 66527500509225) (lf 3424599))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 14966972615) (lf 132507192107185)) (node (node (lf 97316510998665) (lf 123156577386536) (lf 97316510998665) (lf 97316510998665)) (lf 99517749035156) (lf 1117015867253227720) (lf 141304224653501)) (node (node (lf 10404369013426501156891) (lf 15772221512) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11732696719070832476190) (lf 1876069) (lf 3178785)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 128108474212521) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 117658348077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 62128917192721) (lf 2023635)) (node (node (lf 1220629) (lf 125356405981236) (lf 1220629) (lf 1220629)) (lf 1107989974220062870) (lf 68725987057693) (lf 140204578824383)) (node (node (lf 85837127663781805736230924) (lf 125358687682646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551768223) (lf 13208364209916567142438) (lf 3473717)) (node (lf 1368103) (lf 14027399365) (lf 1941613) (lf 3375481))) (node (node (node (lf 13490266249) (lf 1335363) (lf 13490266249) (lf 13490266249)) (lf 62125695688745) (lf 117112149942421) (lf 827445)) (node (node (lf 117110136348821) (lf 15772074038) (lf 117110136348821) (lf 117110136348821)) (lf 16845856923) (lf 1826911) (lf 141304224751841)) (node (node (lf 8191210140627843072142) (lf 15301697636) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140750106263712) (lf 57731273498665) (lf 3375433)) (node (lf 8486285992611741450374) (lf 1794255) (lf 130307497500845) (lf 3473791)))) (node (node (node (node (lf 4630585349) (lf 136349106503696) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 15906480269) (lf 140203773255855)) (node (node (lf 96217938927759) (lf 16644333688) (lf 96217938927759) (lf 96217938927759)) (lf 12282405043) (lf 1843415) (lf 16980598971)) (node (node (lf 7896026205551422750854) (lf 16643981379) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16980091053) (lf 53332689952801) (lf 3547567)) (node (node (lf 15100813457) (lf 136355548954736) (lf 15100813457) (lf 15100813457)) (lf 125908377247941) (lf 128108608659625) (lf 3440987))) (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 14966972559) (lf 141303419347177)) (node (node (lf 7674638256168252850316) (lf 15771959336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638441930775) (lf 14967087323) (lf 1153060609606910140)) (node (node (lf 102815008776339) (lf 139651399532616) (lf 102815008776339) (lf 102815008776339)) (lf 12819292335) (lf 130307766132901) (lf 3309863)) (node (lf 125905692598437) (lf 127007486173319) (lf 136904835670185) (lf 3342701))) (node (node (node (lf 40134925950981) (lf 15771877406) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 132505178595473) (lf 2056371)) (node (node (lf 14295408787) (lf 131953475846196) (lf 14295408787) (lf 14295408787)) (lf 66524279136297) (lf 121510733455517) (lf 9445881521099733975230)) (node (node (lf 8117288054694580748428) (lf 136353804124246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 17248542909) (lf 131407143297191) (lf 3506487)) (node (lf 56628540203047) (lf 14027399305) (lf 68727060930637) (lf 3506553))) (node (node (node (lf 86321394720901) (lf 14227767331) (lf 86321394720901) (lf 86321394720901)) (lf 97318524493969) (lf 990909030104334484) (lf 16712130775)) (node (node (lf 47832446984211) (lf 139650191573046) (lf 47832446984211) (lf 47832446984211)) (lf 68723570860085) (lf 69825498701911) (lf 17249018097)) (node (node (lf 53328528793629) (lf 138553766936676) (lf 53328528793629) (lf 53328528793629)) (lf 1614019) (lf 66527500755017) (lf 3490121)) (node (lf 26940786647049) (lf 1053962173398220994) (lf 1957999) (lf 86871082516496))))) (node (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (lf 89464347826477860678565896) (lf 7315497029) (lf 110621361578709332567638062)) (node (node (lf 774704907479523460) (lf 15033720928) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879686313) (lf 188022327394326) (lf 16577781975)) (node (node (lf 10671546515) (lf 14362001475) (lf 10671546515) (lf 10671546515)) (lf 11658900734477227884572) (lf 69825364418639) (lf 3187075)) (node (node (lf 88521357631633) (lf 136354877866086) (lf 88521357631633) (lf 88521357631633)) (lf 46734412161093) (lf 62129454227497) (lf 3293515))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 7449747535) (lf 62129856913489)) (node (node (lf 113811198828687) (lf 98967321215016) (lf 113811198828687) (lf 113811198828687)) (lf 12550824083) (lf 1843413) (lf 2072701)) (node (node (lf 1319061) (lf 17047249022) (lf 1319061) (lf 1319061)) (lf 139100905906333) (lf 1585320401457250336) (lf 3162391)) (node (node (lf 1368227) (lf 139654889193596) (lf 1368227) (lf 1368227)) (lf 8412670170696942895236) (lf 136904835915945) (lf 3440993))) (node (node (node (lf 13355786375) (lf 92369580261406) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 62128917192783) (lf 9445818464107210014928)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 1810525) (lf 210015244632158)) (node (node (lf 981886983818403986) (lf 14227955796) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325151) (lf 1044961022799544484) (lf 3522857)) (node (lf 125906229502117) (lf 40136939708425) (lf 1925227) (lf 3408241))) (node (node (node (lf 13490004103) (lf 11274616867) (lf 13490004103) (lf 13490004103)) (lf 11745419407) (lf 14698586323) (lf 991333)) (node (node (lf 12147990677) (lf 13087719478) (lf 12147990677) (lf 12147990677)) (lf 12819341499) (lf 121510330736797) (lf 141304359002353)) (node (node (lf 86441664369572614550798358) (lf 15033262176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17248526497) (lf 9076843046387410583718) (lf 3350935)) (node (lf 100616656707719) (lf 876621) (lf 132507057823949) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 15906513101) (lf 132507192058031)) (node (node (lf 1171471) (lf 15436374118) (lf 1171471) (lf 1171471)) (lf 16174686381) (lf 16577716439) (lf 8121032761)) (node (node (lf 12282224791) (lf 15301640259) (lf 12282224791) (lf 12282224791)) (lf 103916399665309) (lf 140202699612319) (lf 3293443)) (node (node (lf 10805829777) (lf 16108052592) (lf 10805829777) (lf 10805829777)) (lf 46734143692805) (lf 66528037642313) (lf 3391829))) (node (node (node (lf 11074117765) (lf 109961632350236) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 14966989007) (lf 13577312604388730732592)) (node (node (lf 82209907429036952849072136) (lf 109962437656616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 103915996995733) (lf 1843401) (lf 141304224768189)) (node (node (lf 1269787) (lf 125357748158536) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 17248821457) (lf 3391773)) (node (lf 29140078370853) (lf 47833655336967) (lf 132506789388457) (lf 3539297))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 62128917192777) (lf 9445818463007429755056)) (node (node (lf 14161207443) (lf 116560312827956) (lf 14161207443) (lf 14161207443)) (lf 1107989974220161190) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 51129505521685) (lf 138552693194836) (lf 51129505521685) (lf 51129505521685)) (lf 105015642808479) (lf 1612349146718330950) (lf 3309867)) (node (lf 8412490009117514285188) (lf 12101532530700077006856) (lf 1958123) (lf 3506545))) (node (node (node (lf 110512261111941) (lf 12214255651) (lf 110512261111941) (lf 110512261111941)) (lf 16040452239) (lf 1744981) (lf 1024085)) (node (node (lf 14295670933) (lf 123157516910646) (lf 14295670933) (lf 14295670933)) (lf 12819325083) (lf 9298167940976811344028) (lf 17249067249)) (node (node (lf 8191075032088930599054) (lf 138553498501216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140750240579744) (lf 62129454243941) (lf 3227973)) (node (lf 127005338427527) (lf 1794253) (lf 132507057627309) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 1044928033423917192) (lf 13758931085) (lf 140203773452495)) (node (node (lf 87420906365063) (lf 16107044899) (lf 87420906365063) (lf 87420906365063)) (lf 132503030800529) (lf 16711868629) (lf 140754200477928)) (node (node (lf 14429905047) (lf 1925315) (lf 14429905047) (lf 14429905047)) (lf 12685058205) (lf 8265145767599913156766) (lf 3449251)) (node (node (lf 10805813393) (lf 16913358972) (lf 10805813393) (lf 10805813393)) (lf 125907840344261) (lf 132506789404901) (lf 3473751))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 16040714439) (lf 141303419363561)) (node (node (lf 6493974569610265067656) (lf 125355600674856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846776247694688404) (lf 1794139) (lf 141304224522429)) (node (node (lf 87421711769747) (lf 131954818023496) (lf 87421711769747) (lf 87421711769747)) (lf 12819325111) (lf 130307766132963) (lf 3211553)) (node (lf 88255274378863047984037892) (lf 127008023060679) (lf 136905372803273) (lf 3457383))) (node (node (node (lf 1122313) (lf 123155906297886) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 132505178595529) (lf 2023603)) (node (node (lf 29139004465157) (lf 126455917625396) (lf 29139004465157) (lf 29139004465157)) (lf 9076653868811560468630) (lf 105181121517887267174711324) (lf 140203773386943)) (node (node (lf 121506840682645) (lf 126458199326806) (lf 121506840682645) (lf 121506840682645)) (lf 9371806279240076607646) (lf 131407277777063) (lf 3522869)) (node (lf 30239724216359) (lf 15638012101) (lf 68727060930661) (lf 3424633))) (node (node (node (lf 7379454313395251101828) (lf 1597603) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695672361) (lf 14832804037) (lf 696373)) (node (node (lf 117110136283269) (lf 131953610063926) (lf 117110136283269) (lf 117110136283269)) (lf 9224227824150620029082) (lf 53332690034775) (lf 17249050873)) (node (node (lf 8191210140077751713934) (lf 15772450916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1597507) (lf 66528037642343) (lf 3408201)) (node (lf 8486322024707295297670) (lf 1925327) (lf 8855504637150434525356) (lf 3506559)))) (node (node (node (node (lf 4630618117) (lf 138548129792016) (lf 4630618117) (lf 4630618117)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 8855513644349823500462)) (node (node (lf 113810124972175) (lf 16912449571) (lf 113810124972175) (lf 113810124972175)) (lf 12550840499) (lf 16711868617) (lf 17114816731)) (node (node (lf 10805764245) (lf 16644595832) (lf 10805764245) (lf 10805764245)) (lf 16980091037) (lf 1585320401457348688) (lf 3383707)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 125907840311429) (lf 136905372803303) (lf 3277149))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 16040714383) (lf 132507057856689)) (node (node (lf 7674638256168252850312) (lf 131952670539816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307581975) (lf 14832853147) (lf 1153060609606779068)) (node (node (lf 120407194820755) (lf 117661971955796) (lf 120407194820755) (lf 120407194820755)) (lf 12819292319) (lf 128108474179749) (lf 3375401)) (node (lf 99517145063557) (lf 127008023044231) (lf 9150666052579048063176) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 131951999451166) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 132505178579145) (lf 1859763)) (node (node (lf 99516339626131) (lf 136351522422836) (lf 99516339626131) (lf 99516339626131)) (lf 66524279119913) (lf 139103053766813) (lf 9445881521099197104318)) (node (node (lf 8117414157133615939732) (lf 138552827412566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17248542897) (lf 135805189808295) (lf 3522871)) (node (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 68727060930605) (lf 3539321))) (node (node (node (lf 95117487743109) (lf 14228414548) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849705) (lf 1761367) (lf 16712130743)) (node (node (lf 47830836371463) (lf 13422362691) (lf 47830836371463) (lf 47830836371463)) (lf 33538661785629) (lf 53332690001951) (lf 17249018081)) (node (node (lf 53328528793617) (lf 139653278580836) (lf 53328528793617) (lf 53328528793617)) (lf 1630403) (lf 66527500754985) (lf 3162443)) (node (lf 89462576903014139050622984) (lf 1679437) (lf 69826572574823) (lf 9663963152))))) (node (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 7315628109) (lf 110621361574202983892762670)) (node (node (lf 918828891648401540) (lf 15301640227) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 1540282755446259734) (lf 16577781943)) (node (node (lf 12282159251) (lf 14362894422) (lf 12282159251) (lf 12282159251)) (lf 12685107381) (lf 69825364418591) (lf 3195139)) (node (node (lf 10805829789) (lf 138553901154406) (lf 10805829789) (lf 10805829789)) (lf 55530505183301) (lf 66527500738633) (lf 3342667))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 5302181903) (lf 13577312605488510992464)) (node (node (lf 927837190414786694) (lf 100066832859176) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 16711852233) (lf 8389501021)) (node (node (lf 1220745) (lf 116561655005256) (lf 1220745) (lf 1220745)) (lf 1564735) (lf 1585320401323032608) (lf 3211543)) (node (lf 1466531) (lf 1630279) (lf 128108608430249) (lf 3473761))) (node (node (node (lf 10134610055) (lf 98966650126366) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 53331750395977) (lf 9445818464107210014896)) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 68725987057755) (lf 210015244632126)) (node (node (lf 981886983952621714) (lf 15772319828) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911309471) (lf 1062975421309026468) (lf 3195179)) (node (lf 125905692565637) (lf 12101532530700077023300) (lf 893035) (lf 3441009))) (node (node (node (lf 110512261111943) (lf 11275624488) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 14295916691) (lf 991317)) (node (node (lf 14295474325) (lf 109963377180726) (lf 14295474325) (lf 14295474325)) (lf 12685107379) (lf 139103053717661) (lf 17249067261)) (node (node (lf 86441664369572614550765582) (lf 15772418144) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 17248428193) (lf 9076870068535266164902) (lf 3547567)) (node (lf 127005875314855) (lf 12175328519692063703106) (lf 132507057823917) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 117657408552976) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 14027432077) (lf 140203907735759)) (node (node (lf 25840603766799) (lf 1925155) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833297) (lf 14430036119) (lf 206716307046456)) (node (node (lf 14429708439) (lf 15302418532) (lf 14429708439) (lf 14429708439)) (lf 139100906021045) (lf 122609976598687) (lf 3326211)) (node (node (lf 15100813471) (lf 16643981419) (lf 15100813471) (lf 15100813471)) (lf 55530236715013) (lf 66528037642281) (lf 3359063))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 16040730831) (lf 132507192107241)) (node (node (lf 82209907429036952849055752) (lf 116559507521576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103366241173668) (lf 2040033) (lf 139105067180221)) (node (node (lf 32437673631771) (lf 126457259802696) (lf 32437673631771) (lf 32437673631771)) (lf 69823216672815) (lf 15504023779) (lf 3522845)) (node (lf 29139809902597) (lf 56630687883271) (lf 136904835899593) (lf 3359079))) (node (node (node (lf 13355901063) (lf 109961766567966) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 53331750363153) (lf 2056439)) (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (lf 1107989974220161174) (lf 68725987057741) (lf 141304358985951)) (node (node (lf 51131384602653) (lf 139652204838996) (lf 51131384602653) (lf 51131384602653)) (lf 140200551833775) (lf 1612349146718330918) (lf 3326251)) (node (lf 8412526037914533249156) (lf 15638012103) (lf 1925347) (lf 3539313))) (node (node (node (lf 11342585993) (lf 12215148598) (lf 11342585993) (lf 11342585993)) (lf 8781505959783715618958) (lf 1531274456545656852) (lf 1024053)) (node (node (lf 99516339626117) (lf 125356540198966) (lf 99516339626117) (lf 99516339626117)) (lf 16845889723) (lf 9298167940976811278492) (lf 17249067233)) (node (node (lf 8191210140627843104918) (lf 139653010145376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153025970829394080) (lf 66527500755045) (lf 3227975)) (node (lf 127005875298439) (lf 1925325) (lf 139104127590605) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 15771762704) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957384) (lf 15906611405) (lf 140203773452463)) (node (node (lf 96216999387271) (lf 16107462768) (lf 96216999387271) (lf 96216999387271)) (lf 16174686353) (lf 1761493) (lf 17114833147)) (node (node (lf 118209782210711) (lf 16107044931) (lf 118209782210711) (lf 118209782210711)) (lf 16980091061) (lf 9371954918371161129118) (lf 3482023)) (node (node (lf 1319057) (lf 17046683755) (lf 1319057) (lf 1319057)) (lf 125908377215173) (lf 136904835916005) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 126454307012636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 13893165199) (lf 132507192074449)) (node (node (lf 7674566190327676371080) (lf 126455112319016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241058964) (lf 6241869851) (lf 139104127525053)) (node (node (lf 102815008792731) (lf 136352864600136) (lf 102815008792731) (lf 102815008792731)) (lf 12819325087) (lf 128108474425509) (lf 3227941)) (node (lf 99517413531813) (lf 127007083520135) (lf 136905372803241) (lf 3506535))) (node (node (node (lf 40134925950983) (lf 125354929586206) (lf 40134925950983) (lf 40134925950983)) (lf 7449468967) (lf 114912858284177) (lf 2056419)) (node (node (lf 46732801187861) (lf 12080472116) (lf 46732801187861) (lf 46732801187861)) (lf 31339772813353) (lf 139103322218715) (lf 9445881521099734106334)) (node (node (lf 121506572181645) (lf 15772336214) (lf 121506572181645) (lf 121506572181645)) (lf 12819341489) (lf 128108608413863) (lf 3359031)) (node (lf 30239321546759) (lf 13490495625) (lf 62129722662989) (lf 3449251))) (node (node (node (lf 15944059559941) (lf 13422362659) (lf 15944059559941) (lf 15944059559941)) (lf 62125695639569) (lf 14295802005) (lf 17114800375)) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 69825498701915) (lf 17249050865)) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (lf 565315) (lf 62129454243913) (lf 3424585)) (node (lf 1384489) (lf 1794243) (lf 9298240007368015970476) (lf 3539327)))) (node (node (node (node (lf 4630814725) (lf 139647641436176) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 1695823) (lf 9372026984762365821102)) (node (node (lf 113811198713999) (lf 16912769148) (lf 113811198713999) (lf 113811198713999)) (lf 12148170899) (lf 1761481) (lf 17114816699)) (node (node (lf 1237141) (lf 16912449603) (lf 1237141) (lf 1237141)) (lf 103915996946589) (lf 12986944728738600452128) (lf 3326223)) (node (node (lf 303139) (lf 139654083887216) (lf 303139) (lf 303139)) (lf 125908377182341) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 9597689991) (lf 139648446742556) (lf 9597689991) (lf 9597689991)) (lf 11879686285) (lf 1712209) (lf 141303419347121)) (node (node (lf 7674638256168252833928) (lf 136350717116456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973103861798) (lf 14967070875) (lf 1139548160517701820)) (node (node (lf 120409073901723) (lf 123159530176596) (lf 120409073901723) (lf 120409073901723)) (lf 17114325175) (lf 130307497435301) (lf 3424553)) (node (lf 125906229469349) (lf 8486466157489772093634) (lf 8855486620552901755048) (lf 3285391))) (node (node (node (lf 9731907719) (lf 136350046027806) (lf 9731907719) (lf 9731907719)) (lf 11879702671) (lf 132505178579089) (lf 1728691)) (node (node (lf 117108525670547) (lf 138550545711156) (lf 117108525670547) (lf 117108525670547)) (lf 1531963) (lf 139103322218709) (lf 9445881518900173848766)) (node (node (lf 8117414157133615890572) (lf 139652339056726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 17248542881) (lf 9076870068535266394310) (lf 3391803)) (node (lf 100617059377319) (lf 647245) (lf 62129722466349) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 11879702673) (lf 52232641372183) (lf 17114783975)) (node (node (lf 47832447049751) (lf 13423370312) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810925) (lf 69825498701903) (lf 17248952545)) (node (node (lf 53328528777233) (lf 15435915366) (lf 53328528777233) (lf 53328528777233)) (lf 1728707) (lf 57731273269289) (lf 3195211)) (node (lf 89464347826477860678582308) (lf 6241787981) (lf 62129856897071) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a4d3c3ab0901 0x1e92165c2cb0caa 0xc7c15b42d38fae 0xb3a4d4c0ef0386) (w 0x6f415b49ab8536 0xcc436440ef81de 0xce41a1822e935b 0x26be20a80868673)) (q (w 0x1e3a4d8c3150561 0x26d63b989b38fda 0x1e5438b87b50aa1 0x15fc0ec84870e2f) (w 0x1fb43ab49b78756 0x26ee28089ac9373 0xafa3f2c7e70fc9 0x15824dec32f03aa))) (q (q (w 0x1b1a4dfc6550cba 0x1fc436449c18bfa 0xb0238ac7930e2a 0x1a5c35c49c381fe) (w 0x3640748016938b 0x27263f687ea938f 0x272e082810b002d 0x120a4e6c0ff0909)) (q (w 0x3fc28389cf8e2a 0xa8c150814493a3 0x237c2f188d293a7 0x178c4a049d591b6) (w 0x1ae24ebc949129a 0xd0411749d98c9e 0x12c449349db866e 0x252a4efc4ab13bb)))) (q (q (q (w 0x278e49b89e18952 0x6fc2a449e593be 0x12bc49549e7872e 0x12b449b49e98962) (w 0x1cb24f4c9e912d6 0x2332396c7a30fce 0x1af24f5c8cb0952 0x26924f6c6970dce)) (q (w 0x21524f7c6eb0dea 0x5aa4f8c1990316 0x129445949f3868a 0xc5c4f649f5915e) (w 0x27e63f687a093ef 0x27f629289fb8fd6 0x27fe49584a9127d 0x27fc25684a5124d))) (q (q (w 0x28062ba862a93ff 0x27bc4d086e71345 0x1ed43e587949407 0x281e1a882ca940b) (w 0x28263418351059d 0x1e8c3c6c7e70f19 0x1502505c51f08de 0x1e3a506c3970bc6)) (q (w 0x283e28f89f993f2 0x1ea2508c9f90901 0x62c4f947a98f56 0x1c6638c87f493e7) (w 0x8ba509c6970d75 0x68c0db81bf12ea 0x239c25488e8942b 0x1c9e3938102942f))))) (q (q (q (q (w 0x286641380ed105d 0x237250dc285045d 0x253a50ec8cb0962 0x287e43e89470672) (w 0x1afa510c29306e5 0x1cb42934a238836 0x174c35f415182a2 0x19ec4af472d898a)) (q (w 0x3b44524a258cee 0x3b44654a27915e 0x1fb43e14a29924e 0x231407688e89457) (w 0x2374076894a945b 0x28c62f186c0945f 0x253a519c65b0d75 0x252251ac8e101da))) (q (q (w 0x1e1251bc8db01da 0x8741f3874d0f3e 0x1734308822e9473 0xb4251dc30b0636) (w 0xa7c1584a3d83ca 0x1202520c0e1147f 0xa4c1b54427884e 0x291618b86bc9487)) (q (w 0x291e0c5834506e1 0x1d3e10e87110e9d 0xb2a524c683059d 0xce41b54a4b83ca) (w 0x1af2526c317036e 0x1a6c1174a4f8646 0x148c4fd89ac94a3 0x39407388cc94a7)))) (q (q (q (w 0xa6c1584a199432 0x295e11d822e94ab 0x296644d891d002d 0x296e24f84b112b5) (w 0x296c49b84a11251 0x297e19182b094bb 0x8ba530c1df0595 0x1b8c34a43498692)) (q (w 0x66449f4a638cee 0x299e0cc895094cb 0x852534c2930431 0x1f52535c1a3034a) (w 0x1fb43d747d58fae 0x1d363a6821c94db 0x28043f5ca2b0fd5 0x1b1a515c5fd0d96))) (q (q (w 0x7a410b4a6f8fd6 0x6dc10c4a718b4e 0x1e3c2414a73850a 0x29de3d08a758e3a) (w 0x213400b4a798a4a 0x43c08981091086 0x241c4e58852909b 0x2142426c84d1102)) (q (w 0x29ee481887d1396 0x69c437868905a1 0xa6c52f4a7d834a 0x444083801694bf) (w 0x2a0627d8a7894ff 0x2a0e2dc8293042d 0x2a160c9831d06e5 0xda2543c17f0a45)))))) (q (q (q (q (q (w 0x253a544c26304b6 0x2a363618a8b8dd6 0x144a547c4130bed 0x5cc0b58433097e) (w 0x2a4e1cb85449523 0x5a54ac6a10cc1 0x1f5c3c94a97818a 0x120454cc7f10f27)) (q (w 0x2a763eb87769537 0x2a861e58a9f8f4a 0x1a5c36b4aa38a4a 0x151412385f6954b) (w 0x91c10c4aa78a82 0x1982554c5f70482 0xc8411746a38d46 0xa6c1594aab861e))) (q (q (w 0x2abe27d8480955b 0x8ba558c5ef0a85 0x1b22188c311064a 0x1c44387432593f6) (w 0x34614f80d08e1f 0x1514120863f151d 0x18fe0df85430432 0x1472388c2a10cc1)) (q (w 0x14043fa8a8f8f52 0x1eac3cb4ab39376 0x28fa55bc75b156b 0xc9c36440dd81ba) (w 0x2ae6150822e947f 0x1482508ca110a41 0x1a7c1174abb93f2 0x2afe55b82c2957b)))) (q (q (q (w 0x1d0c3bdc7ab0ef5 0xdc418c89da8e87 0x1492560c18706e6 0x1c240014ac388a6) (w 0x96c1b547098e16 0x118c322470b84c6 0x192c20685f8958b 0x11a454a4ac78c8e)) (q (w 0x7ac55c82ce952b 0xd41d24ab9834a 0x2b2e14d82ae9593 0x1d12169c2d30e7d) (w 0x1c6c3ae473f8e36 0x5a3aec2bf0e8b 0x78c1174acd853e 0x11342c883ca959f))) (q (q (w 0x1c6e38d875495a3 0xe823aac1c51595 0x150c2a280290826 0x149a569c1bf0c7e) (w 0x11341e34ad5953e 0x1d263a4821c95af 0x8ba3c0c78107cd 0xc341174ad9860e)) (q (w 0x6f4566430d863e 0x1f2218fc2b70562 0x2b363d387c98f96 0xf1a56dc5270c5a) (w 0x25f256ec38b0b06 0xac256fc97b0dc6 0x90c1584ae18062 0x1de63e5877895c7))))) (q (q (q (q (w 0x150a572c07b02bd 0x1c0c0014ae78be2 0x1f2c3a047038e0a 0x1e5c38c86c48e0b) (w 0x1d0655f84848e33 0xda255ec5d11579 0x2aec5574ae9831a 0x1a5c36c4abb89f6)) (q (w 0x2bb61cf854495d7 0xb0a577c3510dc1 0x57238ec71d0eae 0x27e42924757826a) (w 0x2bce27d8af1890e 0x230a57ac0f702e5 0x198257bc8b109f6 0x118257cc4670546))) (q (q (w 0x64405a80bd0102 0x2bf637a88de95f7 0x20f40f883151511 0x25ec266817715a6) (w 0x1e8456e851d0a4a 0x2abc3c787ed0ee6 0x25340d289ef09f6 0xdf41d38939089a)) (q (w 0x1e3e2ac855700a2 0x1e3e3c786fb1339 0x26ac330810708d5 0x90c11782e505d6) (w 0xa6c0f58aad0562 0x271c37a895d0f1e 0xf041fa83f315fa 0x19e40d284a10962)))) (q (q (q (w 0x12ac2ac805106fa 0x15662ab86790d2a 0x4aa3c7c6f50d29 0x103c23049ef81ee) (w 0x2f2569c0bd016a 0xcc44e84afd80de 0x2bfe33c878e93a3 0x4e40ae4b018aae)) (q (w 0x12ac33a894c8273 0x19822accb010ab2 0x1472178c2f305e2 0x1540954b0193f2) (w 0x2c1633785589607 0x1212583c265014d 0x2bc255bc2c5156e 0x4140a24b0981fe))) (q (q (w 0x2332585c17302e2 0x12ac58285590cda 0x2b661898ad8960b 0x19b42ac4b0d8562) (w 0x2bcc07f8850961f 0x7c454481770316 0xc7c158829b11d2 0x1440d289c7074e)) (q (w 0x2c2c428431f86fa 0x7ac26988e91566 0xd941ad822f105e 0xc7c1898315060e) (w 0x249c37d8949089a 0x694587893d1516 0xfcc1fa84ab0ab2 0x12c41e084370866))))))) (q (q (q (q (q (q (w 0x144250837d160a 0x156614a8afc863f 0x1a52579c0cd08d5 0xc7c2ab8afd8cf2) (w 0x1b143f58628863f 0x150a582c60304e6 0xb3a587c5450826 0x3fc55b4b11821a)) (q (w 0x10343234b138662 0x63c1aa4b158c96 0x87c110837306d6 0xac401881cd0476) (w 0x29be5378628962f 0x198258cc67111a5 0xfe42e7891515e6 0x9fc56c4af38ba2))) (q (q (w 0xaba58dc37106da 0xce258ec6bb0a76 0xc5c35d836d0be2 0xa2c19c4b1f8d2e) (w 0xaba590c36d06e6 0x90435d865b0476 0xa6c5708aca9647 0x2c962fe86c495c3)) (q (w 0x2c9e09781311471 0x1b14594c7eb0c55 0x2cb603f815e9657 0xa62597c617045d) (w 0xdc41b68261047a 0xdcc11d82b69663 0xc5c4ca8ad89667 0xc2418c822e966b)))) (q (q (q (w 0x1dae3f0876a8613 0x2cde2a98a050909 0x88414e81cd055d 0x2c5e58b82ae9673) (w 0x2cee027805105a1 0x2b2c062803114b1 0x187a59ec29b0562 0x17f45374b3f886a)) (q (w 0x1bfc4cd85850baa 0x2d06297856094df 0x18a45a1c7d70f8d 0x140c51c4b458f66) (w 0x10042ee832b065e 0x18a436386c50846 0x1f5c3e187f10c56 0x154c3d787b30fda))) (q (q (w 0x153a200c5fd03b2 0x108e2fe85d5168a 0x1b32363c5071359 0x1b363d987d70fe2) (w 0xc223d7c28106e1 0x2d161b883730676 0x141c5a3c6cd0a9d 0x19ac4ae4b498662)) (q (w 0x2c5e18b8b169697 0xdb41b9828d13b5 0x1ed63e587b4969b 0x21f23e5c66d1279) (w 0x45453e4b4f8cda 0x96c08881f294fb 0x2d4616682cf034a 0x15a2047c08f164d))))) (q (q (q (q (w 0x2d562fd8b53874e 0xcfc36c85550599 0x2694283886096af 0x39415b4b5992ba) (w 0x2d76027856896b7 0xf343168b430eed 0xdc23bbc05d08a2 0x2b644ed8b4384b6)) (q (w 0xa2c4ed4b5f8626 0x9ba5b0c36d06e6 0x2d7c4ed827f0136 0x2d7e5b0831315b2) (w 0x1af45b1c65b0561 0xcec146822e96cb 0x2d9e1b68373066a 0x8ba5b4c1eb0599))) (q (q (w 0x2db60e28b6b866a 0x120a5b7c13705e9 0xcfc1664a999532 0x2a5c1584b718d06) (w 0x2a5e14d82cb15c2 0x960128027056d 0x22c20a841b0a81 0x14b425680b70b82)) (q (w 0x2d4402480430ca2 0x2d4614c829b03e6 0x271c490866314b1 0x3640e68b5103de) (w 0xac411d80e501d2 0x2d460fb829b1596 0x2dce4d0866d145d 0xb6c5bac66311f1)))) (q (q (q (w 0x10c0958b7316ef 0x1bfc5a881f1009a 0x2a241b4836d0df2 0x2d460cc82a703ee) (w 0x2cd45bcc6631321 0xfdc3514b7b95b2 0x24ba351c37f0702 0x25325bec5930afa)) (q (w 0x12943318b7f8cce 0x19b44a54b81862e 0xc5c4d084a51707 0x7c25a8cb511702) (w 0xac4095829b0086 0x2e1637c8b729703 0x1aec5c3c66d1341 0x8bc5c283730482))) (q (q (w 0x264456c865b053a 0x2e260cc82a7145e 0x1e5c3d5875b0589 0x3fc28387978906) (w 0x276c19c885f1346 0x264419383730476 0x23dc5c482af170a 0x256c153899115b2)) (q (w 0x26823d5c1990936 0xdcc4bc86f914de 0x29be4c2823b038a 0xcd40f789a3045e) (w 0x271c3d58acb067e 0x74c0cc81f71702 0x264456c891d064e 0x1340f847ab84c6)))))) (q (q (q (q (q (w 0x2dd2163c263058e 0x178c35d4b858df2 0x2e043338a2c9717 0x66415388f315b2) (w 0x2e360fb82c704c6 0x172c5c7c6bb1329 0xdcc11d822f0ba2 0x11aa5c8cb351596)) (q (w 0x173c48a86610936 0x2e425c9c5d107f2 0x2e4a5cac1990cc6 0x250a5c9c0ed01b2) (w 0x28aa5cbc9490bfa 0x20745ac893908a2 0x28ae4d2899d130e 0x2d424d84ad0cc6))) (q (q (w 0x914024804303de 0x2e4c351822f138e 0xd6c1ae8b811596 0xb245ca86f90dfe) (w 0xa6c19e833f066a 0xb1c3d582db171a 0x7dc5a8832704c6 0x1be45a542c78332)) (q (w 0x8ec0e2837312a6 0xcec1178ad91596 0x2572164c957066a 0x2a5c18b86a38cc6) (w 0xb2616482cb0222 0x28ac1178245017d 0xd742968127132a 0x2b2c15886f90dfe)))) (q (q (q (w 0x126c0cc8b351722 0xcf4193829b095a 0x14b6331833b066a 0x8bc56c8a6f1595) (w 0xcec19a83271322 0x268a3d5c1990a5a 0x25ea296c7ab0a5a 0x198c49047ab8cc6)) (q (w 0x19943d581c914fe 0x2e1c4a547ab8596 0xacc18b87ab1457 0x14b4165811f0562) (w 0xb1c14d8b71094a 0x47c5798b0c8a5b 0x1a1c16682d10676 0x1294163829b0a5a))) (q (q (w 0x2ddc515452d8936 0x264416d88f28f57 0xfec04c80b69457 0x135c295808b0532) (w 0x295a295c5ef0bc6 0x199c4744a5784ba 0x2e22537c4a505b6 0x1142b24a7f8682)) (q (w 0x5c2e1812b152f 0xadc0e181c51396 0x195432e829f14fe 0x2474256819903ee) (w 0x1be45c349cb93b6 0x2bce252894b14ff 0xbbc35e852b0d75 0xabc12e8b2314ae))))) (q (q (q (q (w 0x268418b8b1706e6 0x12944a581990cda 0x271c09380e901ca 0xa344e54127923a) (w 0xdcc12e822f06aa 0x7dc093829d055a 0xaba093caf30332 0xc4c1b9823b1712)) (q (w 0x66409383390686 0xc4c599412795e6 0xadc14e8a56855b 0x1eaa295c3730562) (w 0x49c29587ab862e 0x12940cc8a6f15e6 0xc5c5c341279456 0x252c0cc891d86da))) (q (q (w 0x12944a58a7f094a 0x49e163852d024e 0x49a4e3c31716e9 0x268a093c52d14de) (w 0x1bbc4d0899b0802 0x246c4c786f90dfe 0x10044d049cb9132 0xdcc5a68b231336)) (q (w 0xd144ed89a30626 0xc9c55b80ff10be 0x15fc0ec89cb123a 0x252c4c288f70756) (w 0x263c48d889913d2 0x14b4515812714de 0x49e25281990a32 0x241c16d82c911d5)))) (q (q (q (w 0x66424d812712b6 0x1be45c84127858e 0xb1e19d83350d4a 0xaba164c66b12f1) (w 0x24762a1852d8cba 0xaca4e5c4510799 0x9841b84a6f8cba 0x2c3613086d895e7)) (q (w 0x1922387c70f0005 0x2c5e140837104d6 0x2b62599c05d0799 0x2d0c1664b4b8502) (w 0x16244bb4b518676 0xb1c1b64b598b1e 0x268437c82c7862e 0x2dde0f782d096eb))) (q (q (w 0x2b62093c4af024d 0x2e061b983710676 0x12944a5866d16e9 0x26525bac199095e) (w 0x2e0418b8b898cc6 0x9dc40f4b8d86e6 0x198c5ba4b91933e 0x2e5633389469727)) (q (w 0x2e3437c8b9316fd 0x9c40cc8b75094a 0x17f45a44b75824e 0x2e361d58ab69693) (w 0x2e4e47d895f1276 0x2e6647a80ff10b9 0xdca5cdc9d110bd 0x26c0b947ab8f56)))))))) (q (q (q (q (q (q (q (w 0x252c53f87aa973b 0x9c40cc84af094a 0xdca3d5cb75024e 0x9c45c28199138e) (w 0x49c5ba87ab05b6 0xd261a78348824f 0xb323d5c1c90565 0xd3c36c89c784ce)) (q (w 0xb4253fc6830d2e 0x2dd614d89ab04c6 0x2e16327869b045e 0xaca5cfc6871355) (w 0x1408d4ae395c6 0xbac3304007800e 0x2e8e12d82ca9743 0x15425d2c3491355))) (q (q (w 0x1a0c5d24ba78756 0x2ea612386c0974b 0x2eae19f86831355 0x2cde2fe83ab166d) (w 0x29fe14d8a7f1555 0x26725d6cabd0db1 0x25225d7c81d04ee 0x2d25d8c80d04ee)) (q (w 0x19825d9c0430092 0x1341664bb58192 0x17f43668552976f 0x1f5c3d946cd8756) (w 0x1f5e15c8a7c8f67 0xc5c0768b4f113d 0x68c0d382af0566 0x12944664127824e)))) (q (q (q (w 0x29f609382dd0cce 0x8ba5a7c2611579 0x2baa5dcc31b0616 0x1b625ddcbb904c2) (w 0x19d446e4bbd8cb6 0x49e53e8127177f 0x252a5e0c66f1341 0x49e53e8127094a)) (q (w 0x29f619d8ba306e1 0x49a398c7670e61 0xb6c4624127895e 0xb5c47b4ba391ba) (w 0x2e8e5d18bc385ba 0x2af25e2c66d11bd 0x2f1e36f86db0c22 0x2f262c9858f1269))) (q (q (w 0x282614d810d1411 0x2f2e43080ff11f1 0x2d2e5c08b4b16cd 0x2f36189828d06e5) (w 0x1ae45e7c6570a8d 0x8bc1a586da97a3 0x172c35d4bd3957a 0xdb4158852b0cb6)) (q (w 0x193c36f452b862e 0x3fc47846dd8dba 0x294435e46df90b2 0xa7c08d4bd59646) (w 0x9140e64bd78536 0xbc4d74bd9805a 0x2c1e0248b06935f 0x18825ecc1a317b1))))) (q (q (q (q (w 0x173430e46218b9a 0xefe1be83be8c3b 0xf02298c3810a61 0xdfc23543c186fa) (w 0xe861bd83a088d7 0xe921d1c37b0745 0x6940f843a586f6 0x7d60d281f483e3)) (q (w 0x187a0f9c1a503e5 0x172c2fa461f8b9a 0x17de2e585f68beb 0x7322fcc5cb0bf1) (w 0x68c0e541cd8346 0x73e0d181ce8397 0x26aa0e8c1a303a1 0xdec5644bdb8cfa))) (q (q (w 0x2f7633e86949593 0x2cfa52bc1a314ad 0x3944d84b3f8b9a 0x17862e385e09363) (w 0x7725efc6550561 0xddc1c941dd8342 0xe461bb83908727 0xec21d9c3790765)) (q (w 0x172430243b186f2 0x181e2e486068c0b 0x29c20dac19f0369 0x19f4588406780ce) (w 0x2c462b88ba694e3 0x2ae2591c3211645 0x172c5544ab98d0e 0x8ae1158b389553)))) (q (q (q (w 0x108a59cc18d16c1 0x141421344238ada 0x1dde13b8776884f 0x2d5a5b0c3631775) (w 0x15dc3664b578d06 0x2cde2bb8b368d9b 0x29325afc18d16bd 0x15e42004a4d8346)) (q (w 0x1c3638680028803 0x82001c7070005 0x1c8c06140218e26 0x1c1e3a3821c8187) (w 0xb8a10ec74b0439 0x1df41f342e38ebe 0x1c8e3bf83e68e27 0xf9a3a3c78307cd))) (q (q (w 0x1e1c1f3474b8f0a 0x10a63c4842887cf 0x10a225cc79b0971 0x1f9c01044298fda) (w 0x30e3f380c28043 0x1cba171c7e705c5 0x1d9c390472f8ece 0x1c963ef87248e43)) (q (w 0xa389c7df0e25 0x1f8438340038fc2 0x1c8e3f087228e0f 0x1db239bc7d10e6d) (w 0x1f443b7475f8fa2 0x8763df821c8ecf 0x1c323a3c7bf0e8d 0x1e7c3a5470d8f3e)))))) (q (q (q (q (q (w 0x1d8e3b287628e97 0x5a38fc7650e3d 0xfc400b4765922a 0xdfe1bf801687e3) (w 0x5a1bdc37b002d 0xdd400b476d90e2 0xdf61be801686eb 0x5a1c0c381002d)) (q (w 0xfdc00b43eb87d6 0x1dbe455801687ef 0x5a3bec90f002d 0x240c00b477f91fe) (w 0x1e1649080168f07 0x5a3c3c925002d 0x241c00b47899232 0x1e7e47280168f37))) (q (q (w 0x5a3dfc90b002d 0x202400b47d19192 0x5e41580168fbf 0xfea00ac01507f5) (w 0x2c1fd47e190ea 0x4600883fa8017 0x1d921fdc8930fc1 0x6a429847659126)) (q (w 0x1db60ce876c8a63 0xe021bac87306e9 0x219c3b743818352 0x1df6444877c8edf) (w 0x1e0a3bfc8790efd 0x227c3c2478390fa 0x1e1e45187868f0b 0x1e6a3c4c8970f11)))) (q (q (q (w 0x21bc3cf479b9102 0x1efe44287be8f3f 0x1f7a3e8c86b0fa1 0x208c00b47df8ffe) (w 0x1f8655c82ca802f 0x2d823bbc5910eed 0x16c431f47e786ae 0x1fb63738b1e8c7f)) (q (w 0xacc57180270399 0x4400a8a588fff 0xdea404c9910016 0x2962415c111020e) (w 0x1592438c111020e 0x22ae0f388758d0e 0x1fdc464c7450581 0x23fe12586bc91cb))) (q (q (w 0x2502481c3491491 0x242e33389078cca 0x243e46583ab11a9 0x245646d85fd11a9) (w 0x24662c0858d1259 0x2486477858711cd 0x24964a08587124d 0x2ae64a085811291)) (q (w 0x198c58fc66512f5 0x199433488d296c3 0x59404781669777 0x1dba047c1670122) (w 0x1f42048c111020e 0x2d3a5f0c111020e 0x1b6c36e8b4f847a 0xd0c1b84be386da))))) (q (q (q (q (w 0x2daa3f3cbb90fce 0xdcc1b6827f0516 0x2f9619d837096d7 0x2f9e5b58bb904fe) (w 0xdb25f4c4c50a45 0x2ecc16847e78fce 0x24a5d9c6890232 0x9a405a40938e3e)) (q (w 0xc4157471f84ba 0x8ae115829d17d7 0xdb4591825d045e 0x57a5f6c52b06e6) (w 0xf325f7c2b717b2 0x2b541e64bf1889a 0x2fce12385f495ab 0x1af41578bf5882e))) (q (q (w 0x2fde32786550d76 0x1b0435e824114a1 0x2fe634b86da94a3 0x7325f6c31717d9) (w 0xabc1588031048e 0x2fee36086bd0cb6 0x8ae14e822b0561 0x2ff6145827f045d)) (q (w 0x153a5ffc33110a1 0x1b22600c5fd03b2 0x112c1f34c0389ee 0x196c35f4c05888a) (w 0x149c396862c980f 0x2dbe14e8b6e8e5b 0x30262fd84f30dad 0x67e0d0819f03fd)))) (q (q (q (w 0x226c4c88bfd1035 0x23cc4378bfc9817 0x1ee42f04c0d900a 0x27ec29047b98e96) (w 0x45c19e82ce981f 0x217c608c6890536 0x16144bc4c1391ee 0x13dc29045858b1e)) (q (w 0x305e3408bf8982b 0x306647d83451091 0x306419e833f10c5 0x10e428488089833) (w 0x14263408aeb182e 0x81260bc261045d 0x1a6c35e4c1b80aa 0x30562648c14983b))) (q (q (w 0xe8a60fc23b0399 0x1542610c413006a 0x14043654c2383b2 0x105c35e4c258662) (w 0x1a5c5098509184f 0x105c26c88088a13 0x30a634b8a130d7a 0x142e287850b1011)) (q (w 0xb0a615c6010d89 0x443c34c2d83ae 0x2fe2617c9990016 0x17f42a64c318dce) (w 0xcb619686c89867 0xe8a61ac9c90d91 0x284a61bc415005e 0xd445fc4c398dce))))))) (q (q (q (q (q (q (w 0xc5c18a883c9877 0x30fe18b8a54987b 0x2b2a620c4410f01 0x1bdc47a4c43862e) (w 0x1bdc48b4c4591f2 0xecc1e54c47923e 0x312e2e486c49893 0x313637386f7133d)) (q (w 0x31344ce86ed1349 0x149421286c4989b 0xd41bd442589fe 0x31462f581cc989f) (w 0x2c00a80110ef9 0x315634489aa98a7 0x2cd262bc77b0fb5 0x313a59ac317113e))) (q (q (w 0x1ed43ec4c4f8346 0xc842f58a1298b3 0x316e115822e8643 0x317604e845b0175) (w 0x158262fc7670f01 0x1e6a630c60d03d6 0x255c00a800b0022 0x319619d836a98c7)) (q (w 0x149a54fca9f0799 0x2aac62d4aa19542 0x13a426e880898b7 0x1bb419c8bc698cf) (w 0xa0419c8bac978f 0x1aea634c6ed051a 0x303c3644c6b8d36 0x2144280894e981f)))) (q (q (q (w 0x31be0088c4e98db 0x13de27f84f70f01 0x30be4cc8015185d 0x1b82638c6e31425) (w 0x10ac2304c73886a 0x2c6c1358ad898eb 0x2d7e0c68b3916be 0x31de1468281045d)) (q (w 0x31e62e886d71331 0x31ee0d381a3055d 0xce263cc5cd18f1 0x196c15943218642) (w 0x31fe63b836a98fb 0x320632d8bf50d75 0x5a54fca9f0a39 0x2032641c0f301ea))) (q (q (w 0x21f44a3885116be 0x321e14b8372990b 0x3226411831518f5 0x322e4ba8b5f1025) (w 0x263400a80110f11 0x18b456685228f13 0x320e0708c82991b 0x15942af826703e1)) (q (w 0x32461928524991f 0x1982298c5cf0a61 0x2fac1584c938d9e 0x3256135861c97d7) (w 0x1b1264bcc2718e1 0x27124fdc52113f6 0xad22f4c5e909c6 0x8ac63f447988f2))))) (q (q (q (q (w 0x2fac62882ae98ff 0x314632786550d76 0x181264cc4130745 0xf1c47e46058f7a) (w 0x2ea64dc37906ee 0xb3264ec0bd0046 0x32c0a34c9f83be 0x328e226851c9943)) (q (w 0x13b627883ed09d9 0xac2278c7a90fb5 0x3fc2414ca581da 0x32a618b82b0994f) (w 0x22a655c44f0a49 0x32b605d80bd0046 0x2292657c0e50561 0x55c0454cb18cea))) (q (q (w 0x2f411f802b0832 0x199445a402b816e 0x178c17786ba82af 0x9745918299045e) (w 0x219c45d831706e6 0x1bbc15683389967 0x32d633188c0855b 0x22ba65bc6f90a55)) (q (w 0x198c45f4cb98cce 0x32f63418aea9977 0xa6265fc46b0cc1 0x2e0453e8b6b1646) (w 0x22ec37c83171696 0x30fa5c0c19910ce 0x2e065c0809101d2 0xa62660c5e30d71)))) (q (q (q (w 0x1a0c3f34cc38482 0x330c36047e7867e 0x31dc5f24cc386e6 0x2d9e5b3830b1772) (w 0x22942578669117d 0x11640154b819702 0x32cc008805f0132 0x364074836d0ede)) (q (w 0x22ec65b831717da 0x138426b86f910ce 0x9745ea40999962 0x229418b836d06e6) (w 0x26425788bf05b2 0x2e0445388671176 0x26628c89f50df2 0x26222cc7f50d95))) (q (q (w 0x1a1c5bb40998332 0x26433688c09703 0x19fc3048c688133 0x32ce33388be97ab) (w 0x27d254bc043152d 0x120204cc5190132 0xeac55149f59366 0x331e53b851e998b)) (q (w 0x1492664ca770a41 0x160445e4ccb89e2 0x18cc61c4ccd916a 0x2bac3088bb906d6) (w 0x1f9e37387e68c67 0x2d9a667c6e715d5 0x26cc4d34b678dee 0x120c15d86c899a3)))))) (q (q (q (q (q (w 0x18b2669c9b31392 0x19d44574cd588a6 0x33662298ada99af 0x149a66dc5fd0d95) (w 0xdb266ec62b159a 0x200266fcbcd0672 0x5dc0cb827119b2 0x22da66cc36d06d6)) (q (w 0x22ba670c8ad0af6 0x31445fb4ce38cda 0x32a632a8ca898a3 0xeac4d38c090a99) (w 0xf7621f83dc9813 0x1da41c84ce58706 0x2b8c0e643918e06 0x1a1c0f94ce78566))) (q (q (w 0x17c435f4ce984ca 0x47c572809099d7 0x22ec5fe82a1059e 0x33b60c9836910ce) (w 0xa64677c2410d7d 0x32cc4574cf18cb6 0x33d625484b119e7 0x295467bc6691149)) (q (w 0xc7433388af01ce 0x1bd45288b4499f3 0x22ec19d8cf9117e 0x33e618e819310ce) (w 0x1ec05980910255 0x2ce0af823f0532 0x1a246768cf1059d 0x2cc08f80e70966)))) (q (q (q (w 0xc741b686f506d2 0x119423d40b38326 0xbc259814719db 0x454086815f02ba) (w 0xb2c08f81070122 0x1bd405982271512 0x33e40c9831d06da 0x1bd465940918c46)) (q (w 0x22bc18e819306da 0x1472059c09109ce 0x21144618501064a 0x2cc193833d067e) (w 0x22b42268091098a 0x24604c88b319ea 0x230c280817b1921 0xc9c19e833f108a))) (q (q (w 0x289c61f40b3889a 0x324645f8669114a 0x32e4678c46d0956 0x30fc08f89aa99f3) (w 0x33e445f867d1962 0x20940598cf1115e 0x22cc67a88ad0122 0x12ac67140918132)) (q (w 0x244658c8c10167 0x24604888c11976 0x2f1c422828d148d 0x22ec2798af709fa) (w 0x282a146c8b110ce 0x35c22788b50716 0x20042d488a5099a 0x65c34a8c3f104a))))) (q (q (q (q (w 0x2d9c0bb81250326 0x22bc146866d1182 0x128433e84ab0df6 0x324406bc8671176) (w 0x22fc2598cb508da 0x22b404888bd01ae 0xa3604c88b319ea 0x35c45f84971971)) (q (w 0x22b4048828d117a 0x24604c88b319ea 0x35e24b84a119e5 0xac4146c3171969) (w 0xb6423688a5144e 0x195433b88bf0966 0x244453809919ea 0xa7460b86e09417))) (q (q (w 0xac415b823b0cb6 0x2294076828d06d2 0x22ec34582d90966 0x229c67a809910ce) (w 0x291a146ca0b0122 0xa3445f86eb17c6 0x21140c583451416 0x22cc43388b109fa)) (q (w 0xa3606b84f30132 0x282e2f381c50a85 0x22cc14680d715ed 0x122c0b940d78132) (w 0x2f1e66987a0851b 0x22f25f1c17b1991 0xc5c6584c178b1a 0x324618b88c11976)))) (q (q (q (w 0x2304658c0b31975 0x22fc2558cd6996b 0x32444528cb985b2 0x229a648c091114e) (w 0x22c265cc0911972 0xce466c4cbb8942 0x22d42f185f1117a 0x219c45d86650d1a)) (q (w 0x1b9c34b86bb0ba6 0x2644598cb11182 0x49415b468d9922 0x1a5c35d87ed0a76) (w 0x19c445a4cd78dce 0x19dc457869519ae 0x1b9c34688bf0956 0x219c45d8cb11182))) (q (q (w 0x65c643468d9922 0x113c2268801117a 0x62c4d68844990f 0x336628e87a11392) (w 0x3364671ca3f06d9 0x321c28e87a11392 0x33d445680991166 0x324404888a701ae)) (q (w 0x22c2643c68d1186 0x334c4578cd9892e 0x113428e87a10cce 0x1bdc37a88bd117e) (w 0x33d445680991166 0x32d404888a701ae 0x24634688c3190e 0x11ec01a853f1931))))))))) (q (q (q (q (q (q (q (q (w 0xac432d865f0d7e 0xa9c4578a27056e 0x1bd445f866701af 0x1a362628cb11182) (w 0x196c26689b11049 0x35e26286bd01ae 0xdb41b9829d14ad 0x289c0c982b70562)) (q (w 0x230426984cb104a 0xa9c048868d01ae 0x33d404c88b31176 0x32e445240919922) (w 0x167434a40918122 0x158206bc6790133 0x116218fc55f063e 0x11664d385fd156a))) (q (q (w 0x1a52346c52f0a85 0x1a40954c878b52 0x14bc2a04c9181c6 0x32c62e98c998b2e) (w 0x2f6a4e3c26b138d 0x2ede14d867d176e 0x18ca65ac6f1190d 0xeac2434cb98642)) (q (w 0x185c5de8b7099e3 0x1340f94bbd83d6 0xc7427389ec99e7 0x17ec138862899eb) (w 0x33ee2628c0e99f3 0x19e42cb852f063d 0x19e42cb869499fb 0x3406120836a99ff)))) (q (q (q (w 0x18041d484270851 0x276465a44279366 0x1fac31344298bc6 0x1b7413083088fd7) (w 0x2b040c3834506da 0x2b0633b8bf893b3 0x340e0c68bfd06d1 0x512682c6eb0db5)) (q (w 0x5d60ba8173030e 0x295a683c2610db9 0xf2a684cacb066a 0x66c5f34d0b8ee6) (w 0x2f9e0d082be8337 0xdcc1b682ed14ad 0x343e29786609a1b 0x313a688c66d123d))) (q (q (w 0x11ec15b82b1053e 0x345607983151a27 0x243468bc5fb19f9 0x1fd44888add0d96) (w 0x231a68cc4590ef2 0x184436e4d1b8cea 0x1b7413681729a3b 0x34860be8ac29a3f)) (q (w 0x3fc5f1c4fd17c5 0x3496331891e9a47 0x2402693c6691235 0x34ae2528d298cce) (w 0xddc1bc858d15ad 0x34be0df82b69a5b 0x34c655784fb0e29 0x2c1ba4d3386f2))))) (q (q (q (q (w 0xc540a24d35802a 0x19944864d3785d2 0x34ee18e86c09a73 0xada69ec3791845) (w 0x315c3474d0d9a1a 0x34fe29f847a98af 0x350630785110db9 0x1aea6a1c4e70d7d)) (q (w 0x17c434b8d458636 0x232646487989a8f 0x24226a4c5ef0d7d 0x12844824d4b895e) (w 0x2b063718ac09a9b 0x34f26a7c4ab1235 0x19ac4864d518afe 0x355619383709aa7))) (q (q (w 0x2b5a6abc4af1235 0x150a56bc37706f2 0xe842a24d598bc6 0x2432558cab11ab7) (w 0x325436d4d5d8ce2 0x357e33b8c958dae 0x1a526b0c3970a81 0xa543254d638ad6)) (q (w 0x11342fd8807122e 0xf1c2a6843f089e 0x2c92403c37706f2 0x1bec48b4d6589f6) (w 0x35a603182169acf 0x315a6b5c4a91a51 0x240262bcd2d0b1a 0xda26b6c667092e)))) (q (q (q (w 0x35b448d4d6f93b6 0x35ce33488c69ae3 0x4aa6bac6671235 0x62c2954d7780c6) (w 0x5dc2904d7981da 0xc5c6974d7b898a 0x198c332891f121a 0x35fe0768d289afb)) (q (w 0x31da6c0c2930c99 0x4469a4d838d36 0x84c13183709a6b 0x31ae2f18c6a9b0b) (w 0x17da69ac9131a69 0x14bc2a24d87849a 0x362e14883729b13 0x3636216842f0db9))) (q (q (w 0x231a6c7c24b0bed 0x354c48f4d918ce6 0x364e11d8ae69aa7 0x248c48885771865) (w 0x30ce1bc86770cf2 0x24226abcd2b1aad 0x1de42b58d5715ae 0x22a469e89109b2b)) (q (w 0x365447e85bb0b46 0x168e2b588e30f6a 0x243425586711201 0x1edc3bd8c9a9b2b) (w 0x36542cb89111aa2 0x23f4226856b11c6 0x365e6ab89090962 0x29b46a986971811)))))) (q (q (q (q (q (w 0x326c49187730cee 0x24442508905155e 0x365c45485a50b62 0x1e5425888fd089a) (w 0x24241bc856b0b46 0x30cc34a45a39aae 0x2442619c5a314da 0x1dcc64d857715fa)) (q (w 0x242447e844d1866 0x168e25885a31aae 0x24442fd8cfd1aa5 0x2ad43fa8d650d8a) (w 0x242427d83790902 0x1bd437589231aae 0x113468c45a38b46 0x23f44808795156a))) (q (q (w 0xde425884ab0902 0x26d464d4c3389f6 0x23f422689a70aee 0x168e2d18d4c9937) (w 0x1a5268cc9fd0d95 0x168c48b8d538df6 0x35942d48d5c9acb 0x12ac48085a3122e)) (q (w 0x150c0df8d1a9abb 0x201c2b8890d0bc6 0x19b46a8891f1152 0x2abc3ca87790f6a) (w 0x19e434889231222 0x1bec6ae86510cee 0x128425589051202 0x355c48488e306f2)))) (q (q (q (w 0x12c447e85a3122e 0x117c04080be8b47 0x19342178646900f 0x3546332891a9a37) (w 0x29b469e4d5d8b46 0x1a3c45489110fa6 0x238c2b585ad0b2a 0x246c69c85a31236)) (q (w 0x183c3224d398b46 0xf1c491843f0dca 0x1f6c4d9877b155e 0xddc1bc868f0fa6) (w 0x168c48d8d571212 0xdde6ae890d0bc6 0x14bc2a181bf1ae5 0x164c2bd88a91222))) (q (q (w 0x357448685e306ee 0x245c69c85a31236 0x34e625488fc86ef 0x315c69c437786ee) (w 0x125c482837718af 0x242427184d91a6a 0xdde2d1891b1aae 0x22a446380ed1af9)) (q (w 0x246c1bb82db05b2 0x246c69288e30b46 0x363432443778b46 0x246c1bb8d289a6b) (w 0x3940ae43778b46 0x349448d4d398326 0x168c6934d258b46 0x34941bb89f69a4f))))) (q (q (q (q (w 0x311a1bbcd27118e 0x199c1b6890118ae 0xcc418b884b0316 0xddc4918d33064e) (w 0x1a944718d27118e 0x246c6ab89091a4a 0x35fc46343778b46 0x168c48d88e305b2)) (q (w 0xb6445488c71afa 0x246c471837705b6 0x168c6b843778b46 0xb421bbc377120a) (w 0x212a2d1c8c70536 0x13ec27e89231412 0x79c10a48e386ee 0x3ac14d87aa9413))) (q (q (w 0x199c3348901118e 0x444083837506ee 0x7042a24c4786ee 0x164448888a90a5e) (w 0x245c56b8c9b0ad6 0x19b427e891f196a 0x12ac48488fd1202 0x246c33e84af0962)) (q (w 0x12143ca8779188e 0x45448280f706f2 0x212c088810706ea 0x1a521bac377021a) (w 0xd243f04c478dd6 0x315e1bb891310e6 0xddc3348bab118d 0x34966958908918f)))) (q (q (q (w 0x231a471c8e31ae5 0x91c2a248c786ea 0x246c2cb8c9918ae 0x231e2978375118e) (w 0x1f8448b83271865 0x1a5418f82470c62 0x32642a28909120a 0x244c25784a10b2e)) (q (w 0x14bc1bb868706ea 0x2412619c8c71246 0x231c4918d331ada 0xc9c6928c331236) (w 0xddc1ba89130fc2 0x15141238c331236 0x34b262bc52f0a82 0x24244828aaf136a))) (q (q (w 0x34a41bc84a5092e 0x16542cc891711fa 0x248c619891b18ae 0x1b9435c48c7918e) (w 0x168a4dac6970bc6 0x1ed42a881d30cd2 0x168e1bb83790f2a 0x1a0c2d188e30901)) (q (w 0x15ec1bb83791246 0x74c51f82ca8b47 0x2ad43da87f50aa2 0x168c55784fb0f2a) (w 0x129424b8909120a 0xde42bd86671202 0x35ac47e45a386ee 0x231c48883750b46))))))) (q (q (q (q (q (q (w 0x358c2bb8d668b47 0x3442471c3770cfa 0x30ce1bb867d196a 0x29b450381d30aa1) (w 0x13f43b989231096 0x245c64d8ad709f6 0x23f448088e31866 0x12c42558909120a)) (q (w 0x168c48d84af0942 0xde41ba88c71222 0x35446ca837586ee 0x2a0a1bac375121a) (w 0x1bc434a45a380e6 0x231e19f82ca9097 0xaca482c1e705a1 0xfb428b4a0781da))) (q (q (w 0x12ac331891a8a2f 0x315e0768c3e9867 0xddc619891f1ae6 0x326e6808a129867) (w 0x3642619cc331a9d 0x32d46ca4d01955a 0x19b456b891f122e 0x1dec257890915af)) (q (w 0xddc33e8c331202 0xcc6804d1191fa 0xddc48683a51592 0x24421d2cc3306ea) (w 0x1a5c34a85971812 0xe94336891f0dc6 0x24041bc8aaf1246 0x23f41bb867d1866)))) (q (q (q (w 0xe966a58d110f6e 0x2402486c59d1095 0xddc33e8c3315ae 0xe943ca87791a96) (w 0xe962588d4d11fa 0x245c2c88a091151 0xa401a85430c62 0xa6297856b06ee)) (q (w 0xb2c150826b045d 0x21cc0f381bb05a2 0x359a48bc3771226 0x150c48b88a90b22) (w 0xa441583a10826 0x365467e852f0d2a 0x242447e88e31222 0xe942b584af0962))) (q (q (w 0xdd41bb88730cfa 0x36415940299866 0xa46ba4375837e 0x2bba014cc331202) (w 0x4ec17a43a58d06 0x21ce0df8aac8277 0x1e0a23bc4770a89 0x251c008800b002a)) (q (w 0x23f61a58b6e91c7 0x240606c80e90f05 0xaba484c2610c3d 0x286a488c1bf053a) (w 0x9f410b491784f2 0x1a1c166491f83c6 0x282633f855e9247 0x15842b186850781))))) (q (q (q (q (w 0x1c4634387109437 0x22aa56bc0350395 0x3840684aef8a5e 0xbb40a240e188ce) (w 0x15ec2c6898296df 0x30ce1a48cbc9813 0x1e264c6800b0f11 0x14aa0b6cb6f02d9)) (q (w 0x5f42924b6f8dea 0x1c42594cbd889e 0x17cc2a34d018256 0x2bbe2cd8aee8be7) (w 0x1cdc0808c2d0369 0x6d63a687490e1a 0x1cde136843d0c39 0x21ea210c4210761))) (q (q (w 0x121a688c4ab0cda 0x28161d58b11140a 0x1db2692c0e90f55 0xa6c15880c50222) (w 0x223c19d8aab15c2 0xbbc5da4d27833a 0x79c117876d0a62 0x223c0ce81b703ca)) (q (w 0xdca298c67d0536 0xa6c15886f5024a 0xb442988c5b0476 0xac4570867d1a4e) (w 0x223c19d8aab055e 0xabc5b6829b033a 0x223c0ce833b1556 0x47c61f45318536)))) (q (q (q (w 0x2a82298c53117b6 0xcec64f4b6d889a 0x2e9e0d08ba6976b 0x14c464fcd111139) (w 0x344633188988a63 0x46451e4d278a62 0x34a63338898947b 0x315c43d45318a62)) (q (w 0x14c6693889d0a62 0x1db2693c277033d 0x2d023b6c0d901d2 0xcec1664b4183d6) (w 0x21ea695c68703d6 0x198c333889d141a 0x34b6333887a941b 0x199444e85e3110d))) (q (q (w 0x178c3464d338cc6 0x15ec443888b037e 0x153a69ec56b0b0e 0x1aea6a5c7590f6a) (w 0x22526a6c4e10bea 0x34a269ec58d1a7a 0x34a6252887b095e 0x34f669e859310c9)) (q (w 0x8bc48b81e30425 0x219444581bf1222 0x17c444a858f0aea 0xc5c447819d0bc6) (w 0x12ac43d4d4f8ad6 0x1edc3bd8add1aa3 0x225458883ab089a 0x16dc43b88871116)))))) (q (q (q (q (q (w 0x6842dd85b10b4a 0x128443f8d291106 0x6fc6ac889495bb 0x2c445d388870aee) (w 0xeac24087950f6a 0x2284445887709f6 0x194433b86790962 0x128443f8add0d2a)) (q (w 0x2b7669488830342 0x2e9c3db8ab5155d 0x21da5d3c57f0756 0x21fc4458ba70962) (w 0x19dc33d86791142 0x7145734ba78d2a 0x34a45d388829aaf 0xdb25d3cadd10ca))) (q (q (w 0x2c8c4ed4d5d8316 0x6740c5837306da 0x316a6b1c317111e 0x19dc36c8cd704c2) (w 0xdac4508b230d2e 0x223c0ce83270662 0x358c4208317174e 0x1e5c56e853110da)) (q (w 0x358c42080ff09fa 0x220c298886d0342 0x128443f41a19a52 0x14bc50641a18342) (w 0x21dc4458797910e 0x15ac69e857d0b12 0x163c44a487f8d1e 0x2baa43fc68f10fe)))) (q (q (q (w 0x31fa506c6090cfe 0xc5c1b58b8b0526 0x21ea56ec88f033a 0x219443b888713ce) (w 0x34f42b786671a66 0x21fe347887f0ad6 0x223c0ce832115b9 0x1e5c43b49e78d2e)) (q (w 0x1a3c2b58d3d0cca 0x279e4f388a08f2f 0x1db4117829d0561 0x1cc033891f14e6) (w 0x1684149888f033a 0x21dc1928cbc80cf 0x1ff4193850100ce 0x358c0cb836b1082))) (q (q (w 0x219418b8a210526 0x14c4436879705b6 0x220c0d0889913ce 0x26ec42040679a52) (w 0x279c298886d1ac6 0x1f4c4e48d291106 0x2b746c1836a8edb 0x1e5e18b888f033a)) (q (w 0x34ba033c76d00cd 0x21ec443876d81da 0xb6c43286670cca 0x2264441c53110da) (w 0x21fa4ddc3170342 0x26ec5f389b90fa6 0x14c44368797064e 0x19c44581a11132))))) (q (q (q (q (w 0x14bc5498d2c80cf 0x21944458887037e 0x163c2ba858110ee 0x1a3c3cbc56b1a7a) (w 0x68444c8067112a 0x6843cb889890ff 0xdaa033c067112a 0x1cfc0cf8271062e)) (q (w 0x1f743a28be7064e 0x19c298886d10fe 0x684332889880cf 0xdac48889168f2f) (w 0x21943cb8887062e 0x1d145f3832700ce 0x223c0ce887f0fba 0x220a033c53110da))) (q (q (w 0x68444c8067062e 0x6fc2d9891c80cf 0x686262851c833b 0x2ba23cbc17f1585) (w 0x349c0cf87fd04e2 0x1ff60c58368833f 0x21040cf876d10c9 0x1cfc5f383270662)) (q (w 0x221c34787dd0e8a 0x199c332888310f6 0x1bd437388991142 0x19c298886d062e) (w 0x14c63d9854e833f 0x19c0cf86f71129 0x221c6a7819c833f 0x16342c0886510ee)))) (q (q (q (w 0x1bd444a88990b1e 0x67c03383170dee 0x16dc374869480cf 0x67e20983a0833b) (w 0x1b122c0c067193d 0x19dc623476d89f6 0x210633f86da8f67 0x2442432c18b1add)) (q (w 0xce43d7486d860e 0x1ebe66f8bcd15b2 0x19c44e85811a21 0x160621a83c080cf) (w 0x19d443448778ac2 0x9342fa487b80ce 0x1cc259487f8836 0x21ec6a848838256))) (q (q (w 0x221e32c847a90f7 0x2ee2445c19706e1 0xffc26a488f8c22 0x22763438b40912b) (w 0x2286341833f199d 0xb2c48ec0f70905 0x19a444c49b989f6 0x19e033886910f6)) (q (w 0x262434c2410be9 0x65c1b940998dd2 0x193421786208dd3 0x154100487b8c8e) (w 0x26ee01a83a09133 0x361a4f3c33f1491 0x1b9c6a34a938836 0x1b963728a0c95bb)))))))) (q (q (q (q (q (q (q (w 0x262480c0ed1201 0x19e418f40998cfe 0x283633b8d04863f 0x28f2214c6f10851) (w 0x168448f4a3d8d12 0x2ba618a8d38923f 0x325a5a0c5791801 0x1b9c5264ba78d2e)) (q (w 0x1ee62e387b8949b 0x1eba5e6c8891915 0x1bb419047af8dda 0x2f9e13c8d848643) (w 0x66a5dec6871779 0x1414213419b8df2 0x14163768cb8884f 0x159a319c6e70c65))) (q (q (w 0xdd22b1c5630ca2 0x1b8c5d34375853e 0xd3e1a78bbc8acf 0x109a22cc4fb08b1) (w 0x6dc62144278886 0x2ef600a8c6e974f 0x3cc1918b63149d 0x2df46704a4f89ce)) (q (w 0x21fe43f815e96c7 0xb0a1c8c0670721 0x16dc4254b7d83b2 0x311e20986c09803) (w 0x15042a184111375 0x2f7262dc5e30852 0x1a0c61d4c6f8b6e 0x15361d5854c9877)))) (q (q (q (w 0x23ba63fc9f50fa5 0x1b9c4204c8b98ae 0x25d462948418d2e 0x1a5c341866098a7) (w 0x327e332897c992f 0xb0a65cc3ab0909 0x19ac4ba4cd781f6 0x33865b089a099bf)) (q (w 0x206a682cb6112f1 0x19ac6824d118cc6 0xadc682c31719c2 0x16b45494d27837a) (w 0xe7c5768547006e 0x29bc18b84ab1a4e 0x3b403581bd056e 0x34a6277847a9a4f))) (q (q (w 0x34b61f583f706f6 0x257a699c3a308f5 0x218a69cc50109fa 0x34e669c885309f6) (w 0x341269ec66b1429 0x161c49a4d058956 0x2cd248cc91912ee 0x9e448b8d4796f2)) (q (w 0x197c696804d0422 0xdd40df82b3034e 0x349c07681231a0a 0xc5418383170956) (w 0x8440f08b7a9a9f 0x34b4031812b06c2 0x6fc15981a70cbe 0x12ac69380ed06ea))))) (q (q (q (q (w 0x2dee6a78315062e 0x14a6a7c44f1565 0x35461368613077e 0x14541f684bb1a65) (w 0x2dee5bd8d049a67 0x2962682c3a31a51 0x35a4694c77d0cca 0xac414f8d2f0956)) (q (w 0x34a26b1c27901da 0xa7c69784ab03c2 0x1b82694c0ed0562 0x13cc69c8d658c2e) (w 0x215c07f8cc89acf 0x35ae33288ef12a6 0x217c47b8ca712b5 0x14843d089b31ad6))) (q (q (w 0x34e419c8d669adb 0x2d726b3c2291ada 0x4ac1b4811b04d6 0x34cc6b2870096bb) (w 0xe8c20983e90d7e 0xd7c6b384c508f6 0x16f44328b5d02ee 0x9e46948d63041e)) (q (w 0x125c2548d270452 0x295463d8d2f0956 0x197c32e865b0caa 0xadc0db82b1053e) (w 0x2642107c0ed16f6 0x8bc50a8b5d8cca 0xac414e8c7b041e 0x3b45bd82b7036e)))) (q (q (q (w 0x34f44ca420f8956 0xdcc2958279122e 0x1aec6824a15856e 0x34a61f783f90b96) (w 0x2d8441d84d31341 0x34e46b684c5148a 0x34a448b836b0672 0x28540bb81930316)) (q (w 0x31ec69784a91a4e 0xac414e865f0cb6 0x2dec52a82b7036e 0x83c24b84ab01da) (w 0x34bc5ae8974841f 0x285625580ed16f6 0x1bc2ac8641042d 0x33863318ce08ab3))) (q (q (w 0x23dc40d8d4f1345 0x35aa694c85f13ca 0x198c430881d02fa 0xe8c23d84c51a52) (w 0x197c69784a908da 0x12ac0768a550562 0x125c3768d390dee 0x113c0be8af09a67)) (q (w 0x256c4c2881b0756 0x3dc670885f13ca 0xfac031891f0256 0x2a2413485591a66) (w 0x31ec697846d06d2 0x12ac07682b1053e 0x1bb469c86f70526 0x134c41d4559892e)))))) (q (q (q (q (q (w 0x2d844d08d2919c3 0x1bb42ac8193032e 0x34bc693846d0dee 0xa7411784ab14aa) (w 0xa4c50a88650562 0x3b415b81b7041e 0x34122accb7b18f6 0x14c1df83e907e6)) (q (w 0x34e46b54d059a5a 0x147c4fc84869a53 0x206c22780ff0756 0x279447b895b130a) (w 0x29142628d2910be 0x9a448f8d391a0a 0x65c09081290672 0xdac38581770326))) (q (q (w 0x8bc43285591442 0x6dc1078293142a 0x196c32f829f053a 0xac463d8a55056e) (w 0x3b42368b7b1a5e 0x12ac24b84a91a4e 0x15663328960841f 0x285607f85070905)) (q (w 0x3b4697855912d5 0x25b2522c4ab041e 0x25ac52283170cc6 0x25aa107c4ab041e) (w 0x5fc4104a458cc6 0x5f43fc47fb8ff6 0x2cba3fcc7fb02f6 0x19fc2b487fb8b9a)))) (q (q (q (w 0x24cc5fe880a965f 0x24d25bdc44d08a6 0x1f7a682c453089e 0x205c008800b002a) (w 0x94c12b862a9a4f 0x18ac11a87b884a7 0x27f459242358c4e 0x2ca659486ca93fb)) (q (w 0xec2694c5030d89 0x16343474d2d8ee2 0x14941ff85209a67 0x2c9e0338b2687ff) (w 0x1c0a200c0670801 0x19c001470380ce 0x1c3e033870e8007 0x1c32384c0670e11))) (q (q (w 0x19c3a6470d80ce 0x23e033808e8e9b 0x1d223a7c0670e9d 0x19c383474980ce) (w 0x876033821c8e0f 0x6d251cc0671471 0x125c4ad406780ce 0x16c44b841b58956)) (q (w 0x128449e4d3d8b4a 0x253437889489a9f 0x359e25589489ac7 0xb426b5c6f118dd) (w 0x1d1c3ce4d6d90e2 0x1d3244ac8950f3b 0x6d46a74d6f8e1a 0x26fc1684d4f8d16))))) (q (q (q (q (w 0x79c2cd85609ae3 0x113c40e4d738a5e 0x11345944d759272 0x35fe226862a9afb) (w 0x26226c1c4fb0d95 0x1efa6c2c6770cf2 0x259c00a800b0022 0x364638783e69b0f)) (q (w 0x13aa623c411188d 0x365635d86c10d32 0x84a447c88f199d 0x1ae26cbc217004e) (w 0x92c0af4d998cb6 0x6945674d9b849a 0x5126cec563159f 0x2d26cfc0cf0982))) (q (q (w 0x36860348bfd00fa 0x368e125824106dd 0x1e02393c0030e4d 0x2226d2c4f909ea) (w 0x1a1c4824089849a 0x24163358c52849b 0x174435d8cff132a 0x172c1fc83f507de)) (q (w 0x259a6d3c35706ba 0x19a44c84da9895e 0x263414988ba9b57 0x36be04381589b5b) (w 0x36c62e585d10d75 0x26ee2a089bb0a85 0x26ea6d9c6671321 0x26ee2e785cb07de)))) (q (q (q (w 0x172c2e88663171d 0x2e3e4c8835706ba 0x16346d64da79b4e 0x1a1c6b94db58b26) (w 0x172c2cc8d609b6f 0x34e43644db98b9e 0x205c14b898c9b77 0x36fe02283c09b7b)) (q (w 0x370602e84a91265 0x370e51580ed14a9 0x1462b080510abd 0x251a6e2c5cf0b9a) (w 0x1d9c1d84dc79b66 0x1d743ee43b18f02 0x372633889468ebb 0x12846e5c4971b8d))) (q (q (w 0x373e33689469b9b 0x374632a82b101da 0x266463c83450a29 0x34c463cc3f907ea) (w 0x12bc4998d870756 0xfbc6e88b8f0962 0x265419383f907ea 0x255c1ae83571b62)) (q (w 0xd5e6d389811b9a 0x1d925c7c66911b1 0x251a3b2c1070222 0x19dc63c4d318cea) (w 0x361c4ab84591332 0x12c425784a11266 0xc9c1fc83f507de 0x173414b8ac49b4f))))))) (q (q (q (q (q (q (w 0x2b162e583f507de 0x36b62ba857d1b59 0x19a44c884ab1a61 0xd5e1ab88d91b9b) (w 0x35862e785cb1ac1 0xf4c56284a31375 0x1bec2d485410c8a 0xf4e2e785cb0b9a)) (q (w 0x198c4ca8b350d75 0x8a42e8866911b2 0x19164c884a38b96 0x1bdc5c44ac587a6) (w 0xf4e1e98991158a 0x1a2c2e083971729 0x1a4c4c84ac58a96 0x6ac2a18547158a))) (q (q (w 0x15e42e785cb03fe 0x17020ffc8bb131a 0xe5c6e34ac58d26 0x1d925c4cac50b5e) (w 0x172c5c48543006a 0x23cc165854b0b9e 0xd60e988bb03b2 0x76447987650595)) (q (w 0x2da5c4c1d31176 0x8a408683d90152 0x2e24002802d07ea 0x22ec0ec88f30596) (w 0x15042a38ac503a6 0x173c2e58055006a 0x45c63140358a96 0x2cac28084fb10b6)))) (q (q (q (w 0x361c4cc8b7b0bfa 0x9c42e086fd0dd6 0xfd41f7822d1126 0x26342bc854b07f2) (w 0xe643b241179176 0x6ac2a18547022e 0x23cc1658035040a 0x9c40ff81d303b2)) (q (w 0xa641ab85cf0b96 0x26342bc82290446 0xd9c45d897507a6 0x318c24e8b7a806b) (w 0x26642fe862b0eda 0x264437e86eb1b0e 0x27243ec87cf0d1e 0xd439e87050e7e))) (q (q (w 0xfbc116889304e2 0x26342bc83f907ea 0xd645d897507a6 0x1a4c08bc4951375) (w 0x2dec59584fb18c6 0xfbc116889304e2 0x17f42bc83f907ea 0x373a0ffc6eb1332)) (q (w 0x7fc1b3c5af1ac2 0x1c020ffc6f5132a 0x1d942758a490d7e 0x7246e1829b1362) (w 0x28ac16e88d91596 0x49c6c381ff1322 0xfbc2e88363006a 0xd5c2e583f907ea))))) (q (q (q (q (w 0x25d41e9898d1176 0x35820ffc645006b 0xd9c5bd449d8b5e 0x224c13884fb1656) (w 0x12846314367845a 0xfd41f783670c8b 0x7fc45d857907f2 0x25d41e9898d0bfa)) (q (w 0x34c21b3c1ff1b52 0x17442e586b909be 0x113454787cc8dfb 0x127449947cf9afe) (w 0x361c27584fb0f9e 0x13141fc83f507de 0x17f42bc86fd093b 0x1bf62e885cb0d72))) (q (q (w 0x318c24c849509d5 0xc5c35c88d90dfa 0xd9c4ca8db1063a 0xfd41f785d104e2) (w 0x263445d85cb07f2 0x25d40ff803507a6 0xf4e33b86d886cf 0xd40ff83671332)) (q (w 0xd61ab85cd0ba2 0x2d740ffc6eb07a5 0xd42e885cd06ae 0xf4e0f982cc86cf) (w 0x125616d81d90405 0x36c224cc6650069 0x33cc16746fd8dea 0x45416547cf859a)))) (q (q (q (w 0x263421189949493 0x2362211c6fb0dea 0xa6c1e94a8f8ce6 0x26521e9c67d176e) (w 0x2cd46d84ac58cda 0x373a595c229132a 0x7642118b2b0956 0x8a413883d311e6)) (q (w 0xd445d854b06ae 0x26421b3c3671332 0x13aa1b3c3670932 0xd9c54743d3863a) (w 0x1b9c6d84035806a 0xd9e1148995166a 0x17442e681ff16f1 0x1b9c251442386ae))) (q (q (w 0x7fc4c88423132a 0x108e1ab85cd0ba2 0x19a44a38c5711b1 0x83c5ca44998cce) (w 0x23cc16c88d9151f 0x1f1c3ea868f0932 0x1be46c384531402 0x349c1388dad0946)) (q (w 0xfbc1fc83f50522 0x263421189990bfa 0x12664ca80350526 0x251c4ba84df0939) (w 0x17f413886750ce6 0xa4c4c684231332 0xc742e885cb0d72 0x255c59588d90dfa)))))) (q (q (q (q (q (w 0x12644c886f50942 0x24ca24ec035132a 0x263424e85770962 0x12644c880350526) (w 0x255c1d583c68933 0x16c42a081170706 0x24141e185cf0b96 0x114431587c7153a)) (q (w 0xfe41fa83ef0aee 0x129c6e741178bfa 0x9c45bc81171266 0xfe41fa82911a4e) (w 0xa4c4c6849907de 0xd62118999006a 0xaca08bc67f0db1 0x1c3c69644238caa))) (q (q (w 0x2dec2278dbc8933 0x1276499822d1126 0x129e257831f1b0d 0x1ae23e3cdb91729) (w 0x3722482c5cb0ba2 0x370c45d4a018956 0xd8c4a386f9041e 0x128c333899511b2)) (q (w 0x1a2c34786630cd2 0x36d43e389328947 0x260433289750946 0x12ac1e944a3806a) (w 0x265437a86fd120a 0x129c2cb84af19be 0xfbc2e684a31322 0x26042e783f907ea)))) (q (q (q (w 0xfe432243d3806a 0x1502251c3ef07ea 0x36aa322c54315ae 0xfbc1fa83f9094e) (w 0xd44c085cd0b9e 0x165c5008c528dfb 0x26041fc83f507de 0x1b844cc47c7806a)) (q (w 0x2b5e24384f30a0e 0x36aa5aec0e30255 0x120a37ec6fd0f8e 0x19fc6674b7b81f6) (w 0x49c65e8d869713 0x1744cc82030a0e 0xa5c3218d27022e 0x174413889330b86))) (q (q (w 0xfe41fa83ef0b9a 0x1f6c3d487dd0e7e 0x4544ab81d307a6 0x43442d87651a4a) (w 0x15ac45d86871356 0xa6c49181e70f8e 0x26041ab86fd11b2 0x12a45ca4643806a)) (q (w 0x190e3e389910c86 0x190c2af83a715ad 0x454086895710b6 0x174434389ab01ee) (w 0x26041ab85cf0b9a 0xf4c3e989b3006a 0x1452321c6fd11b2 0x19fc36c86e10dde))))) (q (q (q (q (w 0x17440b08a151332 0x11f41fc83f50b9a 0x2b5e1d384808ecb 0x19fc3708a0909e6) (w 0x2e562e785cd0ba2 0x12042798af50909 0xe9c0f88291160e 0x8a42b0855f1b8a)) (q (w 0x173c3b2885b0316 0x190c47985cd07ea 0x26041e987d31366 0x5d257ac357006a) (w 0x2ede006804f0096 0x8b45db84ad0781 0x5d266fc3f907ea 0x5d6006804d0092))) (q (q (w 0xabc0b880d91a6d 0xa441038b070846 0x8b4114817503e2 0x23641ab83f907ea) (w 0x19540c586430dfa 0x337c5578d8682eb 0x11f40ba8563074e 0xfd41fc876510b6)) (q (w 0x266447985cd07de 0x1f4c4d98643172a 0xd5c01a898107a6 0x49c048417595ea) (w 0x12b42898174840f 0x286c33f868512ae 0xfe41fa85cd0ac2 0x5d601a89810b9e)))) (q (q (q (w 0x15741da8af512ad 0x108e01a898102ea 0x7c414880a70519 0x108c1e08c11021e) (w 0xd5c1fa822902ea 0x3640a241758316 0x29c058812b01ca 0x8b4114816f02e6)) (q (w 0x62c1ab83f907ea 0xf02053c10f0916 0xfd40ba80a7079e 0x29c37e88d8814f) (w 0x23cc4d98764814f 0x255c1e986430fa6 0x216c01a898106ae 0x2c624d80a7814e))) (q (q (w 0x65c08480d90255 0x166c0e4829906fa 0x25d44dd85950a8e 0xf1c02a83830716) (w 0x2c44b3849d0796 0x8a4449822308da 0x23641d385cf0b96 0xf4c3ed877b0dfa)) (w 0x11f425189911b6a 0x260405383b51266 0xb1806a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(3,963870386419851397),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(16,126033025614159698469126149),(18,103366240837765),(20,67),(21,66800826099900788803485832),(26,15772033127),(40,9076870068535266394247),(51,28317776298909169624835093184972281478579321192452),(68,1067465272343003277),(71,3189150858733424164177580376726053472253952017),(72,11274756136),(73,15089787958356128948230),(76,140204444623079),(83,1058463573532352646),(88,1058455325718397013),(89,136900472971304),(97,1878015339741216787),(104,7748447747163028619411),(107,140754200436967),(110,103366241001619),(112,959366236768223379),(119,846776247090651269),(139,9445881521099197178046),(147,15099961385),(156,66499000599473590939918484),(157,75564874335441879278280851),(168,240188175866838092727716053004),(171,125355600846888),(182,4503234731599910820776388678795406),(205,9335106467317178187921),(206,1148554810687889577),(207,1067469673342738564),(208,1585388571379613776),(218,14295171158),(229,810742502202318980),(230,1026915284316102788),(231,1026919682362613892),(232,1026919682631049348),(238,10847144907794660253702),(248,819750800968704134),(249,1035923583082487942),(250,1035927981531652230),(255,1148555360645005502),(259,15100870713),(263,123159597981865),(270,1806001728584532012),(277,1026924081684324520),(282,500916249433740747871160036878566971506754),(294,1040432131183288470),(297,13577312602188096593959),(342,631420150497886516220074918036),(355,77380587521248097834647712),(356,136354743689336),(357,104465886920854),(361,2892073),(369,1878035133500973082),(376,1108009767241474203),(388,1053946228331790493),(390,8633927506343123763357),(392,9335106447525364908189),(399,9187550532977523703905),(400,77078356138430072796651682),(402,194072325898302),(406,1720444882952609823),(412,1148546560659128482),(420,9408893424920318804130),(423,1153061707843035311),(427,15772147889),(435,140203504607356),(442,125906229469331),(443,1491011),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(456,247610980104290664207699984388),(457,11953940565911115702276),(464,954875284611965060),(465,1026932878649892996),(466,9408965508355497320607),(472,2150187984958800258232302042628102),(473,12027736550504854511622),(479,1035945575865450695),(480,963883583378350214),(489,25234858161),(494,8560194582591139020881),(499,15053020595190753755202),(501,923326993851793540),(504,932334193106534532),(507,986377388634980484),(509,119860593524899),(511,1585320401457225760),(512,172884213875445638383925584918761343156265),(528,12027736547755672788998),(530,14094897809208430420000),(531,15237582624165011775561),(532,1139547611097506012),(556,38387564200849228427763774),(565,981902380739747986),(571,8560320698775009263765),(572,66801010733996155004666020),(586,732897077100375133605813624840),(588,252563344724350999821138575364),(593,16712032342),(595,616566079210716153310258774220),(604,1891563526716874778),(630,1135030266232471708),(632,3088737),(635,119688342092277903713206338),(642,77078356160951922109882530),(644,633902378470284645573112332408),(645,9150589481488032718968),(651,9371954918370355814558),(661,9445872475961690423444),(662,124807187701924),(664,1896075923242672166),(678,13208364209916567281737),(684,125359358943328),(689,1071984270166769830),(691,1148557009912176828),(704,1076477972109123718),(706,1117018059497611305),(721,132504641413286),(752,13429788191944442740780),(756,9445881522748665798861),(761,8449626711987856973988),(762,1080994217999302828),(763,1135039063399170220),(764,1135037413527748780),(770,14462814868921438027822),(771,13503584176538181550126),(782,1080995317645164718),(783,1144046262788145326),(784,1144045712428351662),(793,77078356160951922109956258),(799,5213203265182545509298726564601992),(801,15772082353),(802,71335183677961894102401192),(838,1062977070912282788),(849,138552827387990),(867,1720444882482815007),(870,314470925933343368481358725158),(878,1153061708313116862),(879,8486322015906839584791),(882,1148557009375518910),(884,140750106263697),(894,15772033077),(897,1751936540138848260),(898,3481897),(899,1769972931565568044),(900,1787965337157812228),(901,140750106255527),(902,1823994134176776196),(903,1842008532686258180),(904,9224412492627606724791),(905,14352044320389790793794),(906,188574767759422),(907,1544791853705510950),(908,188574767890526),(909,3547445),(910,1860017436120891414),(911,7047444454062500708488),(912,3547409),(913,14499618272979467206722),(914,3186967),(915,19949268407121976427069444),(918,500954135271504611083693451522241779335200),(919,3547421),(920,3547423),(923,131957436235919),(927,3547433),(928,3210048751589394792470),(929,2695465),(930,3547447),(931,14794766178158820032578),(932,1783483730447679532),(933,14942340130748496445506),(934,1819512527466643500),(935,1842030525603495980),(938,1031427681043259565),(939,66497856775239681491239059),(942,1697891148137685030),(943,3252549),(945,3350847),(947,3252551),(949,3219781),(950,1720444884026662999),(951,756685010740740136),(955,4169450589554852831249),(956,3481929),(957,3514697),(958,1026900988382969956),(959,900800198816596040),(960,14610298737421724516418),(961,954843394345042004),(962,1134987379439861884),(963,1143994578694602878),(964,1080983771162443888),(966,3416405),(967,139104933036264),(969,3449175),(971,12987016787982039621649),(973,963850593599782998),(974,12876304794493026664514),(975,819735405523927094),(980,3514721),(981,1031423832416747653),(983,9408924973757076095136),(985,17114800360),(986,3481959),(988,307042076661112988414421516332),(991,1008886589873487968),(995,136904970150065),(996,3481969),(997,117661972275286),(999,74357424264358147099312296),(1000,810728206269186100),(1002,3449209),(1003,14429905059),(1007,657604719426961424),(1008,8634116662475879710870),(1010,3416445),(1011,9408979016952738758816),(1013,14130714927699797540944),(1014,77078356106902125954744480),(1020,711654512695975969),(1021,9408915964908889538722),(1022,104466222547103),(1023,8412530547011919970441),(1027,72845344589573134576918664),(1028,1117012568181407864),(1045,887309742778802308),(1056,1148557008704356542),(1061,1139547611433148648),(1062,83021986971678),(1074,8633922999994583105695),(1076,1080994217999302833),(1078,125906632220841),(1080,1116993323036344440),(1081,1031424932129874068),(1082,8560329705973257527462),(1083,4990047236500344315685013342699654),(1085,633902075796053850299794063534),(1087,594282856124500891624589729940),(1089,614085967227608355171910992020),(1091,1130524467044843668),(1093,140750240481425),(1095,631425893670518145924761886882),(1098,20605184100368234344513846969725632540),(1100,89465565527763905669283876),(1102,8781695141208258961583),(1104,140204713033911),(1109,8560329705973257527465),(1123,140200014823574),(1124,1544768760807088150),(1137,981901280825409620),(1138,1724912745901907990),(1150,77078245219249011094184093),(1151,9445872513899875238061),(1152,99515802632276),(1153,77077654900915705845399702),(1154,140754468823260),(1155,125358553636948),(1156,1144046262788145329),(1157,15302557817),(1158,1139547611433148647),(1159,8486403092793753395252),(1160,1031427681311695017),(1162,8855473082259450224692),(1163,1053944579265732770),(1164,1080989268317249641),(1166,188026622558295),(1167,1085494515534733448),(1168,8412616117600708796470),(1169,1040435979809603750),(1170,8412670170691841892436),(1235,1540287703718486089),(1236,99517413433477),(1237,1107989974220185750),(1238,1720444882952577055),(1239,108313439240333),(1240,12148162717),(1241,3383639),(1242,1148557009375502556),(1243,31133308234815862091358230),(1244,103370168164048803864518743),(1246,11437553313642615005225),(1247,1071984270166614182),(1248,1720444884228038718),(1249,11437373172956122243103),(1250,1153061709319864540),(1251,1108016912255041711),(1252,3383679),(1253,99136086640974748669059080),(1254,1540278906014588959),(1255,572008835561537558),(1256,69824827285535),(1257,981885336094474395),(1258,8744567407048492089396),(1259,8744711522236567945300),(1260,77380661348778228520837277),(1261,1053947327709200543),(1262,136903425425480),(1263,16710795336),(1264,136352931709012),(1265,136347495596104),(1266,8053751880),(1267,140200014921878),(1268,8053850184),(1269,98961684234292),(1270,140204712886460),(1271,87970863448087),(1272,10805313566),(1273,1148505326489878670),(1274,227055460081734),(1275,140204712886453),(1276,2892119),(1277,4685968444013859799072),(1278,38387564200849228897583136),(1279,6443139144),(1280,16712032357),(1281,141295700902008),(1282,31133566520765789206003734),(1283,117110136520868),(1284,9408911461862038323398),(1285,8892375604550803300525),(1286,1148555360644874430),(1287,12654903335411828523040),(1288,3579091739247999762464),(1289,1153061709319864508),(1290,1540300897387995167),(1291,100061195862070),(1292,81919253839900),(1294,98964100153396),(1295,954868135906754644),(1296,1153054008375845024),(1297,9335178522163913654413),(1298,136905774579798),(1299,756686656652083240),(1300,900801844728102964),(1301,1117021912418426921),(1302,819737051435286580),(1303,1116974629257904180),(1304,9445872508951536042172),(1305,1153060608666992819),(1306,1143996227424780340),(1307,1080945831702069300),(1308,262470492037476332793191841836),(1309,9408979020804787773602),(1310,968374537145360519),(1311,210019539738718),(1312,117110606307475),(1313,1153054008510218409),(1314,136354475253856),(1315,140754602557599),(1316,118210252169382),(1317,855784545856962695),(1318,77078356106875737340190885),(1319,1153060607123431581),(1320,633901773306272447823716139170),(1321,314466089898014505589134327839),(1322,103366375415956),(1323,1053947328648847525),(1324,1116972980930379896),(1325,13489864790),(1326,8053768264),(1327,1139511323186667668),(1328,855784546259771542),(1329,140204713124072),(1330,116559037857876),(1331,117658549485654),(1332,1085495064887853192),(1333,127554691555464),(1334,3383655),(1335,124806717800596),(1336,1121500773102272671),(1337,1044934630963486856),(1338,227055460081686),(1339,194070111248406),(1340,3579091736498750619670),(1341,954846142989500446),(1342,1153022121666150550),(1343,633902378470221580884208165026),(1344,4685909891720205828118),(1345,1085478022457639048),(1346,140754468339869),(1347,106389051217826614903808017),(1348,103365838430368),(1349,1157562007659987028),(1350,1157565308678602836),(1351,1058469069882466425),(1352,5152286701149998147341654684778638),(1353,138554573168781),(1354,9076816018191838306482),(1355,9076843046387410083975),(1356,210562785665046),(1357,210562785665094),(1358,3449161),(1359,257520848090887012944982867976),(1360,257520848017045989606123896840),(1361,257520848090832965900962103304),(1362,9445881522749001547998),(1363,623994323983129723818510745796),(1364,76171182140357687318487176),(1365,9335106447525834768546),(1366,100617461989524),(1367,1540300898059345990),(1368,626467786025566783427505848452),(1369,4685909894468985085983),(1370,3514711),(1371,3210048754887929675798),(1372,8855464092651978825812),(1373,4685909894469454970912),(1374,1148555905367113890),(1375,1544765462204956694),(1376,1148557009912316094),(1377,12987016787982039646225),(1378,16913358933),(1379,5192920853161189796119410466226348),(1380,1026937276696404133),(1381,103366375415972),(1382,3023201),(1383,8634116660276118233255),(1384,99136086609449551411879944),(1385,4868332964281059952614886513688712),(1386,257520848017045989605989679112),(1387,188029843783767),(1388,1053946228801650850),(1389,279807093712985204193264795680),(1390,140204712960173),(1391,9482747975546707083364),(1392,103366375415941),(1393,99517749108884),(1394,66497856775238581375606917),(1395,9335097462319832473764),(1396,120958427046042),(1397,9445881522749001547966),(1398,8560320698775009263749),(1399,1040457421293019305),(1400,29319919505397767626555414),(1401,1153052908998484128),(1403,9371909852130196578344),(1404,9224480046622218576019),(1405,4868332964281059952613237246247048),(1406,140754200363239),(1407,139104932921575),(1408,1544788004811014224),(1409,87970997764105),(1410,38387564223371075324862505),(1412,240188780588218512398285537311),(1413,549711270910478344857154977934),(1414,77380661420849018577494191),(1415,1044961022799618212),(1416,13208332683068834390054),(1417,4685864846376405614623),(1418,9445818464106941358256),(1419,9445818463005818871968),(1420,125356405858356),(1421,77379886387346209127006353),(1422,633901773896626827518304231602),(1423,138553766936697),(1424,77380661348759536823173265),(1425,1153060604975915181),(1426,1720444884228038750),(1427,2150128559605231334346751075393563),(1428,314470926191642825358326612016),(1429,140753260421244),(1430,66497856833787026402869393),(1431,631419243840446821342454792354),(1432,77380107968956423587758224),(1433,99135754491495030840434705),(1434,103915996954748),(1435,38387564200843729929814038),(1436,9445786911417061073041),(1437,1107994922022486151),(1438,74960337616136971368841336),(1439,1144046262788087982),(1440,13208440776058034642985),(1441,1153025969956905120),(1442,77379886355818262956343453),(1443,38387453524891684802379814),(1444,314470925970277389024216006687),(1445,77380144839922725451743392),(1446,77380144839925472955728031),(1447,9408970012502665863330),(1448,9445840951864884322464),(1449,9076870067985174544455),(1450,9076838540034976899143),(1451,77380661420841874503426226),(1452,1080989263015518249),(1453,103366241058973),(1454,720662262109503621),(1455,9445786907568770375825),(1456,16913301625),(1457,1035937876733272169),(1458,9445872497403912167572),(1459,9335137997462372106400),(1460,9076838520244908998831),(1461,77379886378340109383893137),(1462,279805884528888644087987830792),(1463,9335173997120923631764),(1464,140200014921894),(1465,1135043455539413044),(1466,1107986125795221654),(1467,9076838516396282527879),(1468,16644923517),(1469,1540282755446136851),(1470,11437445227251558064150),(1471,138552693194873),(1472,1040432131183132807),(1473,136353669947512),(1474,626473528607483721824894992534),(1475,138555109081173),(1476,1148557009174192318),(1477,9445872513900143747260),(1478,31133049917342388060471318),(1479,15772057721),(1480,9372026932528314458153),(1481,5152261938117344593524729722486806),(1483,8855473099851636269140),(1484,8855256897381701705751),(1485,9150296699128104280119),(1486,67102393539577835217404049),(1487,1040435979809628310),(1488,9076816013242291151026),(1489,1116992775226073129),(1490,77077654900917355112841366),(1491,1139511323186798761),(1492,9445872497403912102053),(1493,140200014946454),(1494,633902378211985178799935684770),(1495,9298239956233342033961),(1496,8855391997672062066729),(1497,532369531816794499237045960839),(1498,1107986125593895081),(1499,67103426665348848495616135),(1500,1139539361270186146),(1501,15302295673),(1502,8634058124478226407589),(1503,136351522422869),(1504,138555109081141),(1505,1116992766971650089),(1506,138550545391668),(1507,13023973324874504937527),(1508,1080973869852729385),(1509,9297978755151536250903),(1510,9445759885970804342800),(1511,1130533264211607716),(1512,77380587570812985120686244),(1513,5192928282312435154891671529078943),(1514,9408924973760431661218),(1515,7896021713497137275014),(1516,125355601207437),(1517,1121500773102297238),(1518,140754200363191),(1519,135802303979668),(1520,824257697989820468),(1521,3579082729296207519766),(1522,1153022121733382304),(1523,9445777897071450554528),(1524,12987503176741796053024),(1525,103366241173637),(1526,633901773306308472771840327840),(1527,564567155771003225575670390932),(1528,99136086640987943144554504),(1529,1080994217999302821),(1530,1080994217999442085),(1531,77380587620358628872519861),(1532,9445881522749001416894),(1533,77380587534779238151790760),(1534,1053944579265675409),(1535,7822131125818600448055),(1536,1139547611433148585),(1537,1720444883154198590),(1538,123314603042287727034376258),(1539,1139540462862303411),(1540,1080990362527146057),(1541,1116994974048518160),(1542,837769598127751184),(1543,4685909895569302077472),(1544,118209782390943),(1545,9150553433993678077982),(1546,12987079838376621506589),(1547,8855193826645483528232),(1548,105011816611870),(1549,89465565527763906139070500),(1550,1153060607593251003),(1551,1026918033095172228),(1552,1067478469435760805),(1553,13208337187766832390185),(1554,14093884489946423025695),(1555,9445872513899875115196),(1556,633902378470284644474674446456),(1557,1720444884227965007),(1558,11437233557518376157191),(1559,1144034165945630846),(1560,1148557009710989502),(1561,633902378470239620021729198242),(1562,227057674731582),(1563,125357748953229),(1564,140204713017532),(1565,9445881522747390484639),(1566,103915996545052),(1567,139100503318676),(1568,980480551227314684194674253890),(1569,139100503318692),(1570,1157525168114761782),(1571,1153060606586691772),(1572,54504960150234700186573878032471228422),(1573,210015244607582),(1574,141295700902000),(1575,108312969494662),(1576,77380587620352029118341288),(1577,1026940575633997924),(1578,968378385771700374),(1579,139102516601013),(1580,3088743),(1581,626472924403049034315885871304),(1582,72845418376549429549342860),(1583,12064648055249806393410),(1584,74357830281905344559374511),(1585,981902380337037398),(1586,1153024870982221999),(1587,9335169515514481582200),(1588,77078097884015242771832994),(1589,9445872508951535780027),(1590,9371900839433383698516),(1591,1153058409979240617),(1592,1148557009912430780),(1593,77078245480477032680317118),(1594,8855446076609772716231),(1595,1085496165540438178),(1596,77380329311889604377829502),(1597,12617949347),(1598,138000857333908),(1599,207264250781766),(1600,633901773527669423647929819301),(1601,959366236432547868),(1602,9445687828371732676624),(1603,1153058410315260133),(1604,12148039708),(1605,9335079439122209472566),(1606,2292179711696774801765023678332960),(1607,609136625549358428175966994566),(1608,720662262109577349),(1609,77682892857727284460273842),(1610,633902378359595187678180262094),(1611,9408979012556504359090),(1612,1121526065091354820),(1613,9445881522745243041965),(1614,7674638256168252850309),(1615,139653278580857),(1616,981886983952621719),(1617,12987016787982040137801),(1618,117110606307506),(1619,1540282755446136863),(1620,139104798285972),(1621,12986944728737324990481),(1622,515044718053547161499015979150),(1623,103366241173661),(1624,1121523316177797229),(1625,136350716829736),(1626,1139547611433148645),(1627,9335065910729866739860),(1628,1540287703248609302),(1629,136900472651816),(1630,12986944728737324982289),(1631,619044376919506660841263349906),(1632,9445872513900143747292),(1633,5192923328738372621992176704028816),(1634,2109625643747786017824911181217800),(1635,29319919527919614725193750),(1636,3579091739247999451158),(1637,1697910392141512736),(1638,8855464068462723014696),(1639,1148557009711120574),(1640,1860043277261791305),(1641,15237582613719651131447),(1642,111225344855152483302244369),(1643,11437373169657520111635),(1644,117109263351848),(1645,14093884491596093440062),(1646,279807698175895011507852148768),(1648,9150287690829337993309),(1649,14094465497183535751262),(1650,8560194582587112038469),(1651,8412530547011919970436),(1652,9113515823514512384134),(1653,9335178527112722612397),(1654,990912328840544404),(1655,9335178522162772713645),(1656,12618036868861838041110),(1658,140204712829085),(1659,98967321780264),(1660,13577880095875534782568),(1661,8154032891064920555552),(1662,1121527164602982497),(1663,140754200355045),(1664,614085967227608350223437562001),(1665,70729171056982811749900433),(1666,1080973868241920017),(1667,9445881505702812721327),(1668,8633936517391273337009),(1669,15200585535083281694728),(1670,77379886378339009738006676),(1671,9224480049372071608498),(1672,136349106544656),(1673,66498779337639292866560134),(1674,8117526774613701533830),(1675,1121523316177100897),(1676,38387453493361538668937248),(1677,9445818463007429746864),(1678,9445881516150320775343),(1679,633902377326325282232486584470),(1680,12987016787982039638033),(1681,3579082729297818148893),(1682,125906229543045),(1684,1720444884026613847),(1685,127005875388591),(1687,1031427680908943508),(1689,1693419987928686648),(1690,633902378027517763353822347440),(1691,981888634763567250),(1692,1144031963700273247),(1693,1153060608667254941),(1694,1121524411662123108),(1695,71637304411861567680061588),(1696,9445881516149314142367),(1697,9335178530960543547549),(1698,1153060609606910125),(1699,1117021912889204910),(1700,9335178527112722751676),(1701,1400679964231917606),(1702,5192923331761425220963724221186220),(1703,16710811732),(1704,40047841438432966402568670886589694087),(1705,136905708413160),(1706,140749300826175),(1707,9335097462319832539309),(1708,9335137996365948010660),(1709,574473397570472581674774593668),(1710,140750240579743),(1711,633902378359608698477062373582),(1712,1058473471150563529),(1713,9482747966750479745108),(1714,77078245480481981489201327),(1715,136905304703060),(1716,1044931881915957383),(1717,1139547611097129129),(1718,74962477438447873416003704),(1719,262463237744553761983627837444),(1720,74357719601440899416244374),(1721,9076870067985376010409),(1722,9298059812248247607377),(1723,761196308023378055),(1724,9445872493555151552671),(1725,1585388575674605662),(1726,2576145827361938038853907807453232),(1727,111225344864159682557190192),(1728,9445818463007429755049),(1729,14093884489946423287870),(1730,136905774579814),(1731,1008926177124515936),(1732,1044962122512498852),(1733,1153024870042566801),(1734,1153061706366836926),(1735,1135039063399170237),(1736,262470492037476332790507159556),(1737,9335097462319832506541),(1738,633901773380077451713015414940),(1739,1044931881915957381),(1740,1153060608667254963),(1741,8744747577974843482260),(1742,589330189420618157237992784041),(1743,116010960257179),(1744,579412159819473169523215024261),(1745,1153051809486839968),(1746,119687567288493311217205314),(1747,9445854491251940663399),(1748,16712032352),(1751,4138077076589425978151056727736452),(1752,140754468823228),(1753,16644923477),(1755,1071983720276615337),(1756,1058472921394749641),(1757,115461787683043720836161598),(1759,963883583378350217),(1760,1058463013172027401),(1765,16644923607),(1766,1925173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c0588497128d 0x13cc5db885a814f 0x23cc4d98481139a 0x8b41e986430fa6) (w 0x255c1d3835707f2 0xd44c080a7077a 0x65c6e08816814f 0x10c515812b0406)) (q (w 0x15ac45d87c7009a 0x157c0e9820d03e2 0x173c11485cd0ad2 0x29c01a898104e2) (w 0x1bf446c80ed0c86 0x2c61e987dd0e7e 0x195433c8d470561 0x1bf446c80ed0162))) (q (q (w 0x2c601a89810452 0x1afa084c6791b65 0x265459586f909d6 0x172c1fc83ef0ba2) (w 0x157c3e38db282eb 0x260405385cd0212 0x2c44a385cf006a 0x29e04580b6806b)) (q (w 0x4aa058c10d0595 0x35844994109821e 0x43e2b7857b12ea 0x131426589051329) (w 0x8362698c8c83e3 0x7ca111c655055d 0x1f02105c0430416 0x5dc55d42298e9e)))) (q (q (q (w 0xeac0ff83711332 0x255c4998da703e2 0x12c44c08967128e 0x129c25784ab0942) (w 0xfe41fa83ef0ba2 0xd4323898d0b9e 0x2b120f8c5cb0b9a 0x251a0f8c1f10dea)) (q (w 0x27f20f8c1f10956 0x13aa116c4fb089a 0xfe41f784ab095e 0xc742e885cb0d72) (w 0x7fa146c6f51b62 0x17342e8899918f2 0x5dc6d3837086af 0xd423e8357045a))) (q (q (w 0x16bc49985971302 0x25d42d4898d0a32 0x36a425181f11402 0x27040c68d5486af) (w 0x1ed413b87f3102e 0x2d242a9840110b6 0x255c2fe81d90756 0x19f433d899911e6)) (q (w 0x244c2e283570cee 0xa344ca856b006a 0x16a44c685b11176 0x16bc49985971302) (w 0xa360f88a0112ea 0x1db43f88793134d 0x1a4c146435789f6 0x13ec28e41f183e2))))) (q (q (q (q (w 0x2c921c5c44d051b 0x72a1e7c3ab1536 0x7c45bc43d38062 0xf34201852687df) (w 0x36e44ba43f5888e 0x1d240eb870887f3 0x108e30187488803 0x122e0ee87070e71)) (q (w 0x12764ca86f91655 0x12721fcc3f91265 0x2e3c0f889910cc6 0x12760f8899112ce) (w 0x5d21b3c66306cd 0x1a9418b8c571362 0xfbc4ca41758536 0x10820bac1750947))) (q (q (w 0x11140eb8aaf18be 0x1d7466d8c030896 0xda426283270a3a 0x17142e883170d7e) (w 0x13ec01a89130b96 0x216c0c587db0f52 0x272424e89b3142a 0x13141c540358fa6)) (q (w 0x128c18b86bf006a 0x172c2e8817511e6 0x266434787db0f52 0xd60f88991093a) (w 0xfbc4ca86f71655 0x2a3c45d8035131a 0x7c44c8849d0a32 0xd60f88991171e)))) (q (q (q (w 0x75e5158a8f1175 0x75c6e6817511b1 0x264428c8dcd11b2 0xd601a849d03e2) (w 0x23620bac06b16b9 0xd40f8899106ce 0x75e0808708806b 0x7c44c886690069)) (q (w 0xd46e58956806b 0x8e4316403583e2 0xd9e0f88db28473 0x26042c4859307f1) (w 0x26441b38947021e 0xd601a856b03e2 0x127428c820f171d 0xd9c4a380351176))) (q (q (w 0x210201ac1f11322 0x30fc4bd410f868a 0xf141c841f191de 0x8743b043678036) (w 0xc545f74305860a 0x297a1e2c19301ca 0x7c10043ef81ca 0xd9c1d581d90722)) (q (w 0xc5c37c837286cf 0xfe614d89b08723 0x10864d28bab11f1 0x159224ec0351709) (w 0xfe447c44a383de 0x193c51f82ce87f3 0xcec0d2822e894f 0xd416782d1066a)))))) (q (q (q (q (q (w 0x25402f80528abb 0x172e0cc83908b8b 0x1b222e6c33d06d9 0x25402945cf8656) (w 0x190e17086c88ba3 0x2baa342c31d1051 0x1d2237ec683067e 0x25b239cc27504e6)) (q (w 0x1d864b788d113ee 0x1d964708c3f11f5 0x26923e3cb35056d 0xcfc61848178eca) (w 0x1be44b748418d06 0xcfc5fc485b8dce 0x182408b48938d06 0x1a0c19f86da822f))) (q (q (w 0xeb402b83c89177 0x154e0ec855291b3 0x1e12479c04919d1 0x224c46249058222) (w 0x195c2a0489391c2 0x238437388929227 0x24ce2ca85409127 0x1c3c00f801b0401)) (q (w 0xc74413401f99ae 0x664156836c928f 0x14bc49942ad806a 0xce601a83389267) (w 0x276a117c035045d 0xd45264957806a 0x1f8601a87e092cf 0x2b1a31fc0350c7d)))) (q (q (q (w 0xd41884975806a 0xc3601a830c8623 0x2b624c0c035154d 0xd4184498d806a) (w 0x1fb601a87ec8613 0x2d324c8c0351689 0xd45a54995806a 0x26ee01a8a569333)) (q (w 0x2ce21a4c0350691 0xd45dc49c1806a 0x276e01a8aaa939b 0x29fa4fec03517a5) (w 0xd45d24a01806a 0x28ae01a8b1a9437 0x2a481c0351205 0xd45f6400b806a))) (q (q (w 0x293601a8b6a947f 0x294252bc0351641 0xd45fe4a51806a 0x4601a801094bf) (w 0x31a200ac0350029 0xd42824a7f806a 0x18ce01a86328a0b 0x31da547c03516bd)) (q (w 0xd43d74aa7806a 0xc8601a83208f5f 0x2d9a555c03517a9 0xd43f34ac5806a) (w 0x2b1e01a8d028fcf 0x276256cc0351a19 0xd40cd49d9806a 0x2bd601a8d088337))))) (q (q (q (q (w 0x245a583c0351865 0xd44324917806a 0x2c6e01a8bbc90cb 0x3682590c0351b39) (w 0xd45674b2b806a 0xd601a888e959f 0x211c470810f11a9 0x223e0bf8526821f)) (q (w 0x30601480c10e4d 0x189c30382730c59 0x2ce608287848e4f 0x9140438a5f10c9) (w 0x57c15b8137005a 0x2d1661e8c8915d2 0x1a0c19f8b510f9d 0x1bfc4cc4b4b8536))) (q (q (w 0x2d7600587d0969b 0xb2c16788f302e5 0x23ce14d810d067a 0x1e7a5afca5511d9) (w 0xc5c15b4b6796e2 0x2de663d8a3e96d7 0x224c46f4b85862e 0x2c00a879e9127)) (q (w 0x2e5600a8784971f 0xdcc5d2c3130671 0xce41b64bb786e2 0x2edc13c8285131a) (w 0xdcc18c8338976f 0x445ae4bb986e2 0xa1419c4b5d802a 0xaca5dec36d06e6)))) (q (q (q (w 0xdc25e9c1a70346 0x6945b34bd58682 0x4c0d38009001e 0x255c48b836896cf) (w 0x259c14e891697db 0xc5c63d82b70562 0x2ef4185891692cf 0x21ac423818b148e)) (q (w 0xc845214bef8dce 0x2c00a876e97fb 0x30ce48b83708edf 0x2ef418d830b0672) (w 0x1b9c5fe4bbd8dce 0x8625fec31718f6 0x353261ec8650376 0x245c528886d0d36))) (q (q (w 0xe4451082791646 0xcd448b4c5f862e 0x2f92634c37306da 0x31a418589cd122e) (w 0x31a61a98d1c97cb 0x5ca63bca0114a9 0x28e08580a302da 0x2e520b6c59b1b11)) (q (w 0x5ca5cac00b0022 0xd2c36e87378e6e 0xd2e4fe822f0cfe 0x1aea4fec3531a3d) (w 0x2042fa4c798be2 0x32260af86bf00fe 0x337e33f83531ac9 0x33a600980090f3d))))))) (q (q (q (q (q (q (w 0x4d411780830f3d 0x33a40af815d026e 0x33ce2fd86dc99d3 0x5b21a5c9fd0695) (w 0x2bbc487416d837e 0x44452549fd874e 0x9f4144822e9497 0x21bc1888ce89a07)) (q (w 0x33a65b387e690df 0x57403f8137045d 0x2b2a684c31102be 0xd1c1174d0d837e) (w 0x2bbc4c44347869a 0x196c0df8c88869b 0x322619182b1056e 0x1452210c42111bd))) (q (q (w 0x347e5fc8aeb0872 0x5a693c0a100a5 0x5e00580150022 0x1dba482c90511f1) (w 0x445c7476f8022 0x34b619a822e971f 0x22aa698c29b0499 0x351e2d3824d0cba)) (q (w 0x6dc043865b1445 0xadc0af82b11912 0x4dc5f640ef81de 0xa14511c15d026f) (w 0xa440434bed86d2 0x288c0ac83690832 0x317a09bc13712ae 0x30fc4b64a238df2)))) (q (q (q (w 0x310c44f4c5f91da 0x30fc4144c898346 0xc5c5b24d4d907a 0x355617a822e96cb) (w 0xb12681cd03042d 0x245c10c4d6183a6 0x35960df886d0b66 0x3626031810b0255)) (q (w 0x4ac0ef81e70415 0xcf408680b106d2 0xdcc14289568163 0xcec6964d5d9aba) (w 0x367663d8a229a5b 0x36860f080630421 0x22344c389db1a19 0x166c10a4da792e2))) (q (q (w 0x2cfc6b94da983d2 0x21ba6b9c68715de 0x340a437c1e303d2 0x351c12683d10542) (w 0x22321e8c5b903ce 0x244a681c1a7049a 0x244e66085ad0bc6 0x330a6a3c43f0a49)) (q (w 0x6645114cc3939a 0x68c556886a9447 0x169443b8564955b 0x36ae59f856090ef) (w 0x18aa6d6ca93006d 0x21c450d4db1959a 0x36ce438855c9437 0x15726dac17b10bd))))) (q (q (q (q (w 0x26326dcc29b15c6 0x34b45304bb5976a 0x2ed2530c313131a 0x1fd45924bb58536) (w 0x36fc10b4dbd956a 0x8bc14483d11b83 0x22ac1358b3f086a 0x197416585a5137e)) (q (w 0xa2633e82d10542 0x26844bc81bf1885 0x2bf62d28afc87a3 0x13ec4bb85fd168d) (w 0x370e4bd89611ad6 0x371615c811f03e1 0x37166e2811f10e5 0x6946e18a611a19))) (q (q (w 0xb441938da703a6 0x37146988bdb16ea 0xf4433e829b095e 0x2986333866d0ce2) (w 0x22244be811f18ed 0x6dc2ae897b15be 0x32245da8acb1a1a 0x199c1e8867d14c2)) (q (w 0xf4614d86710cda 0x2c943628d1711a9 0x2b7e0dd8ae694c3 0x1e4c24084b113f9) (w 0x238427d8a610fe2 0x2f7437986e311a2 0x234c6b585b111b6 0x19c41e888dd11be)))) (q (q (q (w 0x29621e8c6670cda 0x1582379c1050216 0x2af447e4c778c1a 0x13f424148fd845e) (w 0x78410b4c8981fe 0x348c42f427d84fa 0x345e30986489a1b 0x2022698c06314b1)) (q (w 0x14340a24da78a1a 0x109c1d48d0a9b87 0x2d6e1918b5a9a17 0x37162f185ad0a85) (w 0xe826e3cae7045d 0x226c51144118822 0x24442968dc69b93 0x85410c825b13b6))) (q (q (w 0x6fc03985b31223 0x371c6e484b29b8f 0x25e423e889b08da 0x372e0ca83689b93) (w 0x19c43368dc91341 0x18c3c24dc98cce 0xa746574dcd80d6 0x215a6e7c30d045e)) (q (w 0x1bec2fb4dd19b12 0x195412584130d2a 0x29bc15985450a86 0x374e0df85b11a5e) (w 0x5ec42b86eb1799 0x67c2a14bcd82fe 0x39418682b69bab 0x3ec3848da49baf)))))) (q (q (q (q (q (w 0x32e42408385071a 0x1edc3c68ab508de 0x261c1d585510f62 0x3a43c280391b52) (w 0x20f46e984cd01a6 0x74c12d896d1bae 0x373410c8215095e 0x25ec2d881bf06ea)) (q (w 0x19c447c889f1272 0x37241e883770cda 0xdca1c2cdc90962 0xabc092829d122e) (w 0x2dac18b86f518f6 0x21dc1308d68871b 0x32bc0f1865d0ac2 0x31c23d8c3231b9e))) (q (q (w 0x1ec26d2c5670bea 0x1ec62d281b70346 0x8b419881771ba1 0x25c44be877d08b2) (w 0x32bc3d88da5053e 0x6f40db847d0646 0x25dc2578961125a 0x27e455744599802)) (q (w 0xd4c560477d8716 0x369450889db09e6 0x25dc3be897d179a 0xeac69e878e8f63) (w 0x133469188570f62 0x39422c47b19802 0x12bc4b087b1106a 0x116649681b70346)))) (q (q (q (w 0x25dc40986f1151d 0x348c3be817f10ae 0x258427d84cd1422 0x32a40728835095e) (w 0x19e44be89710756 0x24b447784590cee 0xf441c681a30ce2 0x24421c6c3851b92)) (q (w 0x2ac21e8c1bf14d6 0xf4403580630702 0xe342d881bf06ea 0x12c41c28dc908da) (w 0x17f41ab43859b92 0x150c019819e871b 0x1954159819f8a8a 0x6dc11744598ca2))) (q (q (w 0x1bc615882b7053a 0x18fa3bec6eb1311 0x76c2a7463f87ae 0xe145e241db8bfe) (w 0x17fe1a28a0c8a9f 0x12bc46e47b1908e 0x2bf2488c667070a 0xe1458c49f98dea)) (q (w 0x15040e084109423 0x10a465a86511b8a 0x14cc35288db13aa 0x27e44874ab18b62) (w 0x238433388dd155e 0x2ad43fa8a6095fb 0x2ac447084fb15fa 0x12c4236866711ba))))) (q (q (q (q (w 0x237450885b114c6 0x2444468854f0cce 0x186c3704385870a 0x24461d089808a9f) (w 0x16c40df84590d29 0x28460928bde88b3 0x4944b34a619442 0x18c1c04967976e)) (q (w 0x16b41e88dc500d6 0x369a1c0c1bf06ea 0x12ec27543d18a22 0x34bc296819e95fb) (w 0x2f363388978978b 0x672654c1bf0445 0xc5c530419d8cee 0x19c44bb4a619802))) (q (q (w 0x11b4258845914c2 0x13cc27e87b094c3 0x32be4648cb88f63 0x1aec1b685f112ad) (w 0x2ce60858b389a7b 0x15226d3c5fb0ac5 0x16ce2d981c10732 0x16ca6c8c3ad1b21)) (q (w 0x16ce0e083991b5a 0x1e1a43bc1e710ed 0x26fa3c3c10b020a 0x79c12682cb0da2) (w 0x36b659d837c9b53 0x2aa26e4c5a51b51 0x572554c41300d6 0x2fb65f6816982d2)))) (q (q (q (w 0x269a6e6c6750709 0x32c2580c44d1602 0xdc2658c6270706 0x11743264dcf84d2) (w 0x21de33e88769ba3 0x29c26e9c10705a1 0x16c434a4dd786a2 0x68c0d282128b63)) (q (w 0x369e1d38da69bb3 0x9ee143827b045d 0x25aa143c8c90905 0x1a9450186f909f6) (w 0x376e21f83c69193 0x15a26eec18b1779 0x18545524ddf8782 0xc2c4ab8c328c2b))) (q (q (w 0x2a960c58d5d0636 0x2a1418e827914a1 0x378642089a29867 0x149211bc2370609) (w 0x225a566c627159a 0x30926f1c1a31b8a 0x2a6627d80ff1532 0x120a612c95706d9)) (q (w 0x9745284abf957e 0x258c67f89609bcb 0x379e258882c92c3 0xf02169c2d30409) (w 0x27245924de98096 0x272e02e89ca9bd7 0x1ba26f6c44f1665 0x25c2374c805181a)))))))) (q (q (q (q (q (q (q (w 0x23ba6f7c59d0b52 0xce22d7c8e70b5e 0x37ce36d8df195ba 0x24ec19c82411425) (w 0x64c258836d10f2 0x379e6f3831d150a 0x24ea31cc63914fd 0x18f45424a7f8962)) (q (w 0x32fa6fac5bf106a 0xdb419c8013034e 0x27b434b819309ba 0xce425d8bf8997f) (w 0x14d465f882309d6 0x159c4f68df515ba 0x14d625786951426 0x357a65fc05d15a1))) (q (q (w 0xfcc25d86d70c5e 0x284c2b389ed09d6 0x14cc2df4d5f8d2e 0x52454285350c7a) (w 0x12bc34a8a131abe 0x1b6421c8bf88a6b 0x764162463d8d2e 0x1e642ce8745125e)) (q (w 0x105c12384830bea 0x1aec19880ff0a76 0x62c473865b109e 0x2d9415b84fb0562) (w 0x24ec18b852b187e 0x28744f488ad10f2 0x167634586950962 0x37d634582b11439)))) (q (q (q (w 0x17f46fbca99109d 0x24d449789570b5e 0x32d42cb8b2315ea 0x28fc1b683730a66) (w 0x49443c893b062e 0x16742588a1d13d2 0x2c622cec68b0d2a 0x12c449745af98a2)) (q (w 0x49469e8df69bf3 0x239c49a85fd13d2 0x2e2c6fc84b110f2 0x19e4327868b0b5e) (w 0x19546fa8a7f0cfa 0x12c4465459d8b3a 0x19d46e6859d062e 0xadc64082b08b3b))) (q (q (w 0x37ba53fcb1916ca 0x76445a4c818ce2 0x19c40f888571626 0x2c645e98a3f0316) (w 0x1a9453f8c810756 0x14ec5194a7f8d2a 0x236a519c2b70562 0x2c4e46a88d1071a)) (q (w 0x29fc65a85971466 0x25f253fc4af0d2a 0x29fc47086711466 0xe3446a4a338d2a) (w 0x2c6465a859711b6 0x29fe18b88e111a2 0x28ce34a84af1466 0x32061c684af11a1))))) (q (q (q (q (w 0x235458c853313aa 0x1a945ef86bb11c2 0x37be51986790c9e 0x23441c689d50c89) (w 0x236a6fac533095e 0x2c646fa85a91902 0xc6c18b88e111aa 0x28cc32886791bde)) (q (w 0x2c8c4ab4a338d4a 0x2c621c8c39106da 0xa7458e4c8196f2 0x31ec591822f0d36) (w 0x2c7458988e0963b 0x9746408cb50b2e 0x29fc34a836d06e6 0x29fe34a84af024a))) (q (q (w 0x2cdc69e80ff108d 0x275458981d90332 0x238443588d5118a 0x14cc35d86a5114a) (w 0x348c42c4b139716 0x25864b0883711e2 0x23d45cc81d9156d 0x3fc59b4ab7917a)) (q (w 0x23b4459885503b2 0x25841d58ab7071a 0x76407f8b9292c3 0x230c6c288fb10c6) (w 0x34f41b6832712c2 0x31ec07284af024a 0x16bc2998b8b1626 0xf0c23e86bd098a)))) (q (q (q (w 0x29fc33e86790c9e 0x2c643488df48b5f 0xc6c18b88e111aa 0x29fc32886790b5e) (w 0x3734352859d1466 0x4945b5459d8cea 0x165c6d28b79048e 0xc5c2828d5f1426)) (q (w 0x379c50e88790292 0x12c425786c30d16 0x2c62348ca630cee 0x91c1b98125056e) (w 0x165c04c8da50482 0x12c423e8a130a6a 0x2662368a630cee 0x11344d38177141d))) (q (q (w 0x98446d88d506e2 0x133436c86330c2e 0x209c4e683390f62 0xc7418b886b11a2) (w 0x12bc34880990636 0x11b42ce86970cee 0x323a29ac6751b9a 0x1bd429a45818b02)) (q (w 0x167618d87e08a6b 0xa1e2838331050d 0x1a46166870b0f9d 0x284c1b682410671) (w 0x1ec618e8193150a 0x235c18b89670131 0xe344c540998cea 0x1f3e2cb8cb512fe)))))) (q (q (q (q (q (w 0x24c43e7867112e5 0x14d437a86950962 0x2586133861c8f9f 0x22443e78099132d) (w 0x259204cc5350dea 0x26629a8099095e 0x12c40df85af1261 0xac4111867112e6)) (q (w 0x235c18b86770caa 0x30922d7c6f50cea 0x16bc04c47cf831e 0x17ac19c40998a6a) (w 0x2642b5878e8a6b 0x1e3e25888ac8b5f 0x1aec1b585eb12ad 0x116433a88d49123))) (q (q (w 0x316c4c18591116e 0x11b44b884b1125e 0x1bd433c86510ad6 0x24d462d892c91af) (w 0x19442bc857f0962 0x316c45e49318ad6 0x1e3c45a84b10aee 0x19d446949658ad6)) (q (w 0x12c4496857714c2 0x1a2c33a8a1c92e7 0x15dc33a8ab09317 0x12c44b984591316) (w 0x11b446b893112ca 0x1bd42d786510132 0x14d450940998ce2 0x182c32545af8dca)))) (q (q (q (w 0x105c25d880891af 0x185c4e68a1313da 0xce45fc8b890c7a 0x57a498c89b15ba) (w 0x15142a0802d0d62 0xa1e07f82868d63 0x24c22e6c18b0b99 0x364c69649318cfe)) (q (w 0x64c072852a92cb 0x2c8c4ab8d0c92e7 0xc5c44d836d06e6 0x15041ca8d949317) (w 0x348c0c5885e941f 0x226c4b9883b1316 0x1a1c6928db2943b 0x17c450e88f70536))) (q (q (w 0x25cc41d84cd141e 0x166433a88dd062e 0x14bc44d846d126e 0x2644c2867112f2) (w 0x331a507c5190cce 0x206c519c0ff089e 0x5dc0c5819710be 0x20ec26684fb1316)) (q (w 0x36ca4c5c89b12e6 0x310c3438d25038a 0x23744c588f70536 0x24c44d18a0f0cea) (w 0x199c4c2867112f2 0x25941b94a0f8132 0x2bcc44e496586da 0x259418d89cd1a5a))))) (q (q (q (q (w 0xa1c42f49658a5e 0x2c8c57a87cf11ee 0x237418b85cb06da 0x25ac09381990cea) (w 0x25e449889a3141e 0x22fc4c2889b0ce2 0xa1e04c86671b9a 0x1ac23e7c6031471)) (q (w 0x4aa358c39901c6 0x29643798a0f80ca 0x26a607280dd1352 0xedc03281ed1a4d) (w 0xa7452c822f0de6 0x26c406e89a90d62 0x166429783171136 0xa6412d85629353))) (q (q (w 0x150c31581c50bf6 0x1e9c1d385d30f92 0x5fc28e8abb15b6 0x9c429780ab08a6) (w 0x10b41f480a694c3 0x296404a81730a26 0x2fac15880c70de6 0x1a6c14e82f5027e)) (q (w 0x206c60580710516 0x11f44d4883b14c2 0x25ac37b899b0dce 0xd742cc83170df2) (w 0x3fc0be8cc8814f 0xfbc14e88f71816 0x3dc5cf40c79362 0x29866918be311ee)))) (q (q (q (w 0x29c42f80c71076 0x29e37c896b06ba 0x26c43a28d61137d 0x120c2fd883b0f32) (w 0x217c07f8a991a46 0xc9c696895711ee 0x29c1b449bf9136 0x2e7c47b40a7862e)) (q (w 0x332442f80f701fe 0x26fc05381770316 0x355c33386f912d6 0x1592053c52f0b32) (w 0x296411783b703da 0x3743588655053a 0x133441d89b10326 0x14bc2cc8d57014e))) (q (q (w 0x237418b867112f2 0x226c6e689370cea 0x23243528a03130a 0x26414386f912d6) (w 0x133453040a78cce 0x62c1af883b10be 0xf0c25945998326 0x11b414386f9014e)) (q (w 0x217a053c09908fa 0x14d4323428781fe 0x14d655586090dca 0x1ac64bc85831335) (w 0x30fc5cf811d12c9 0x28746ab88f7137e 0x20ec26684fb0a5e 0x15ac5e6889b12e6))))))) (q (q (q (q (q (q (w 0x29ca372c9e9023b 0x105c45f85f500e6 0x24c4509899b0b0a 0x268c33f89f70a0a) (w 0xc5c44d856b0dca 0x31c42f46e5926e 0x31e37c896b1352 0x72414f806514b1)) (q (w 0x24c615b82b10256 0xe661cc81c90a89 0x1fd428e86250d89 0x25964d98ab50f42) (w 0x1e340fe801b08dd 0x1eb43d181ab0e7e 0x157c28e84990446 0x189430082bd0576))) (q (q (w 0x15ac36286c90bf6 0x259424180fb155e 0x11bc672851c8037 0x1fbc3fa878d0f52) (w 0xe41db80650036 0x24c406980d914b2 0x25ac691885f0de6 0x16144c2852f0732)) (q (w 0x2e7a00dc56b126e 0x20ec00d88f710e2 0x26fc1b48271018e 0x355c37c896b062e) (w 0x16144c2852f0732 0x15ac49b86f71336 0x31e02685648037 0x19544988a59076e)))) (q (q (q (w 0x20ec4d880e501ba 0x25ac18b801b099a 0x261429783990df2 0x24dc37b899b0b0a) (w 0x371c5e6401b8ad6 0x25ac2cc801b117e 0x1b9437c8a031192 0x29c01486a5126e)) (q (w 0x19d446e89851136 0x311c1d0401b8132 0x178c2a185410392 0x16444bc899b0a5e) (w 0x7f61e1856b0b16 0x22fc511811d12d5 0xc5c44d846d03fa 0x34bc0df819e823b))) (q (q (w 0x160c45f89790a5e 0x7f61e1856b0b22 0x1bdc29a811d1345 0xc5c00d81fd1336) (w 0x226c4c2867511ba 0x29c2b5809908da 0x29e2fd86468037 0xe5458d84550c99)) (q (w 0x150c2a08699154e 0x7f616e8090823b 0x219c2c48d591111 0x88e2b581a30352) (w 0x22b216ecb591999 0x199c00d44999792 0x14d615089228037 0x16265358917042d))))) (q (q (q (q (w 0x2e2c63586570239 0x185c5c4411d8bc6 0x2fe425d8d1e8b33 0x189633f8df113da) (w 0x1b9643c807314d5 0x1e3646d858f1149 0x84a3f7c0d90561 0x6fc56f8917159e)) (q (w 0x37024b2c52f10da 0x18343258b210856 0x2b3c1498dd9139a 0x263a215c30b0636) (w 0x6e00d80990cce 0x24dc44d811d1799 0x26fe62885049353 0x24dc4d485ab1799))) (q (q (w 0x20ec2668a1c9447 0x23744f4889b12e6 0x4945bc4a1d8cea 0x1c2c14c4a61987e) (w 0xdac1b682cb032e 0x21c453081c51a5a 0x226c61f8c4301d2 0xa6425d8d0694c3)) (q (w 0x6640cb836b09d6 0x298450e88f694ff 0x3734511867511ba 0x4744bc4a1d931e) (w 0x226c2bc85731336 0x371c5df45738ad6 0x266c2b68a2392f2 0x15ac2b988bf1352)))) (q (q (q (w 0x24dc44d801b143a 0xf7431545738132 0x2abc138820b074e 0xb2c6de83691512) (w 0x17f42a5810d067a 0xd9a105cdeb0f86 0x14742258b470576 0x1cf43c587a108de)) (q (w 0x39441d84cd1bd6 0x3dc07d893101a6 0x36f45578483075e 0x19c442f89790316) (w 0x22fc2fe81d91532 0x1afa15dc98f1b9a 0x25424e853b0056 0x217c40d81c50416))) (q (q (w 0x5ec0bf843f12f2 0x194338838302ee 0x133423785210a3a 0x1e2c3d0887114b2) (w 0x34c07480d91076 0x30fc62183ef1bd6 0x19d446e82bb11ee 0x266c49b889b0052)) (q (w 0x82e37c896b0dee 0x15e42b68a23117d 0x280c464899b0416 0x226c49b85730dee) (w 0x82e00d80990d4a 0xaee427811d10ad 0x29f2105c6670415 0x2efa1b3c18b021a)))))) (q (q (q (q (q (w 0x199c10583170132 0x262c69688f68417 0x172c157896b038a 0x2e2c553865b06d6) (w 0x32ba1d7c89b18d6 0x255c47b885f01fe 0xdb45918af5064e 0x25ac0cc85cb040e)) (q (w 0x226c1d7899b071a 0x81e338897903ee 0x37c45c5841714fd 0x284c4f687ed15ba) (w 0x25e410389a30d2e 0x25cc23681f70ce2 0xe044cd42079136 0xe142b8857712f2))) (q (q (w 0x19d446e8207117e 0x2644c7820b0036 0x81c18b8bbe840f 0xe344b542078132) (w 0x1bdc37c8a031336 0x6c04c86a5040e 0x159200dc6670416 0xce42cc40999b56)) (q (w 0x472103c9cd0636 0x352c161411d8b56 0xebe5d38d2c8417 0x163c0fb8223112d) (w 0x2c008877e8447 0x47449d43dd802a 0x31ac553446f92fa 0x15b60df8bc4893b)))) (q (q (q (w 0x8ba2b9c45511ad 0x1a1c6b845998bd6 0x99c12d86468eff 0x18be3178b068f17) (w 0x18ba46bc1d31b4d 0x3184117462f8bd6 0x1a32498c6570d36 0x1874575468d8b2a)) (q (w 0xd1e1a387e08c3b 0x30ec28685110f11 0x143428883dc92e7 0x1ae432b86449317) (w 0x187631e861c9353 0xe923a1c74317e1 0xd461a8810d0e6e 0x51a071c0e315c9))) (q (q (w 0x130423543a5897e 0x9b46ef40cf819e 0x222052c0a50142 0xa6c69240898836) (w 0x1cde0d48de28983 0x125250ec68718c1 0xc3447e44958afa 0x288e15c8ce891fb)) (q (w 0x272a036c06d0b65 0x140469045b38b22 0x1bc663d86f09397 0x2caa317c63b0c5d) (w 0xde41d8463b8012 0xab637782ac8763 0x3572051c00d0145 0x1b9c3d84a618316))))) (q (q (q (q (w 0x29fe2d48c5a8f63 0x2924b2c59b12c9 0x18346a840a584ca 0x129e32d84a69557) (w 0x342a077c32301dd 0x79c43744438886 0x4de0c3813690df 0x23a0c3c18717d9)) (q (w 0x60c5a2408f82f2 0xf5413e85f48307 0x8bc20983a307ae 0x91c0e68c7b053a) (w 0x11ec29f8d13000a 0xac432d86bf0cbe 0xc8c07982b709ce 0xe8e2b8854c84fb))) (q (q (w 0x18ea1eac3171b39 0xfcc05143d7832e 0x104e0c588f28147 0x2aaa058c18b0161) (w 0x1b9c4b3454d84ce 0x60e07281828c77 0x2f7a479c6791219 0x29fa486c32301ca)) (q (w 0x16624b3ccb50ca2 0x166635e86c10d36 0xdca53fc1bf1b89 0xb52434c6bb10d2) (w 0x217a555c64f0cb6 0x309c5094ab18a0e 0x4fe09f82f4956f 0x181a17ac67f0c29)))) (q (q (q (w 0xc3c11542298452 0x1d0e3a182048c2b 0xd4e28883530a9d 0xa6c2608ae31435) (w 0x7645c6454f9136 0x1d663e487589437 0x2aee2ba857d1179 0x12665e48c170931)) (q (w 0x1b2a111c22310cd 0x13ec557875d11ae 0x235e3e989c91366 0x14bc34682430c89) (w 0x276c60e822e8487 0x22242b7888c95cb 0x161c2b7892e95d7 0x24b42bd897095e7))) (q (q (w 0x9ac6b94af395e6 0x24d42ba892e95eb 0x1364271876e960f 0x2c666d885249627) (w 0x43a58dc33f0c79 0x43e27984fb09fa 0x27b258ec4e71a75 0x9fc5284b21840e)) (q (w 0x13ec2534a5186de 0x1a5c47f89c49657 0x208c273878291ff 0x2cde0098009001e) (w 0x8ba5a2c4030725 0x3c40af4b4783d6 0x138447140f180f6 0x37941b944d789ae))))))))) (q (q (q (q (q (q (q (q (w 0x340c14444e186da 0xa260f3854b1b92 0x169443b804f1155 0x1364271880890ef) (w 0x2dae12e822e96b3 0x2de626c84e3171d 0x5a5c4c4490c4d 0x2bb200bc4d909c6)) (q (w 0x36da5c6c52f0382 0x140c25c4af595ea 0xf9c2eb8b888973 0xbf43a645039a52) (w 0x13ec24145d785f2 0x1d5a5c7c9b31713 0x12ec47140df81be 0xb0c01e84868eaf))) (q (q (w 0x441e0403d8202 0xe6c2b28561086a 0x1a6c34c847b159e 0x166c297864f0cb2) (w 0x2b5e56b8aee9727 0xfec008801506f5 0x36425d3c39f0736 0xe1e1e683cb070e)) (q (w 0x2efe699844d1995 0x19a5e2c7a11a8d 0x2f72033c1b1035a 0x19a0d8c5a50512) (w 0x270a033c2b906ee 0xfb428a4289864e 0x177c211437787d2 0x1ce4224862d0c56)))) (q (q (q (w 0x3f424144498f02 0x61468445df8e12 0x149460a8c408e13 0x2d54240473987fe) (w 0x1b2a5aac6c51387 0x17410149c39386 0x19a44b54bc984ee 0x234260ac4a517db)) (q (w 0x34c260acc15094a 0x3fc4e74c1780d6 0x40461649cf8662 0x2fb65f688d0983b) (w 0x3052612cd2d0fc1 0x14a40b94c158956 0x30b6334894a984f 0x12bc00d8c15119a))) (q (q (w 0x30ee00d8c15127e 0xdc41b982631399 0x2c6e3418b1a9883 0xf445ac85ef1389) (w 0x76438e4c478a22 0x16be10385ae98b7 0x14344f68a3b0db9 0x35042f4876f1626)) (q (w 0x1364629476f868a 0x17a434b89ed1716 0x318633288889477 0x136435b8d350a29) (w 0x10ec28945158dba 0x25e235bc16f02d6 0x33443b94c818ce6 0x15fc02e844f0796))))) (q (q (q (q (w 0x62c5624caf8756 0x178c2ca8242998f 0x316e07f8c5a999b 0x184428a89b51775) (w 0x21ac19c8aa7045e 0x145618b831b0616 0x30e4352866513a9 0x26d623e85190a2a)) (q (w 0x347c4da8bfd18a1 0x136434b8b8b0672 0x145461c85eb13da 0x2e2c630847d0a32) (w 0x1a5c23e85190a2a 0xb6c0ec8abe8a2b 0x19944db846e936b 0x1502237c0ff1146))) (q (q (w 0x14bc2ca8a3108ea 0x83c46149d58bc6 0x83a237c31708de 0x18341174abf8a32) (w 0x127463586471aae 0x25f42f1852f0b2a 0x146423789890cca 0x11be47083171146)) (q (w 0x2d74117850d18d1 0xc5c18d830b10d6 0x28ea630c3451a82 0x17a46a08c610cca) (w 0x14cc5fb45e9868a 0x62c1a54a3b862e 0x7641058c6181ee 0x21b445e8abb05b6)))) (q (q (q (w 0x28ec4bb8add045e 0x19fc2fd861b1306 0x144431e88f50dba 0x1364271878912e6) (w 0x17a446d889713ee 0x6dc15745e9868a 0x71423c854692e7 0x195c32d836b12ae)) (q (w 0x178c5188b8b093a 0xc5c451866512fa 0x196c4b9447991c2 0xa4c521889112ae) (w 0x62c51f4891862e 0x11e62f484789477 0x5945bd8131070d 0x6439889b3153a))) (q (q (w 0x7343d687a10f4a 0x25e42f5851f0b16 0x1aec20f844f00ba 0xcc407f881b1716) (w 0x196c2628b59126e 0x12a415b88f7032e 0x315c29582b116ca 0x226c4c7891b01da)) (q (w 0x293c41d817b09fa 0x4c642f88bf062e 0xe1e10f822106a9 0xd618d83390069) (w 0xd419c85eb18e1 0xb5c048451f8cee 0x74c07b8a04947f 0x2e9a634c2cd059e)))))) (q (q (q (q (q (w 0x244e66089130d32 0xadc32d8bf30d75 0x151c1e9847a97e7 0x27345538d1687a7) (w 0x7645884ce58616 0x2e2c32d8ca499d3 0x27342cc4d03862e 0x341e1a28d408b33)) (q (w 0x342626c84e31b0d 0x68c0d38317055d 0x1f1e07687c69a17 0x34362fa821f048e) (w 0x1d8268bc20f11a1 0x1d863528d090cd2 0x19a446883171949 0x37c43b0863d0caa))) (q (q (w 0x11ea3b0c96f110a 0x32a2690c465024a 0xeec2b44ca9862e 0x2c1a692c61903da) (w 0x25c0294b079812 0x8bc1fb81e100c2 0x186310864880a7 0x1d5a0f0c3fb06fd)) (q (w 0x2b0431e89ed0ace 0x21f433b851f006a 0x66456246219296 0x26fe18b89be8eaf) (w 0x1452560c2811399 0x65c5624c098bd2 0x34e423788629a4f 0x11be311847d08f2)))) (q (q (q (w 0x32b223ccd7b1709 0x149a698c21f0506 0x28ec42b4d3589a2 0x1dbc33485149a77) (w 0x145643386231186 0x16623b7c6231811 0x2746564b7996f2 0xc5c5fd4c09852e)) (q (w 0x3506334876e9a7b 0x273c69d4d4792fa 0x322e64584fb1112 0x234a5c2c1771709) (w 0x19946a386691916 0xc5c67b4c8b8ab2 0x29a6a3ca311a77 0x15ac18b89fb093a))) (q (q (w 0x1f54334868f114a 0x219c2f185210f4a 0x21146bc8cf6814f 0x351c26280a702f6) (w 0x2c74412851509f6 0x29e64585e310ce 0xc5c28ac66911c1 0x19a43b788e0963b)) (q (w 0x1dbe153876e9a8f 0x310c63281c5045d 0xc5c47d8c6b093a 0xa9c3b788a308de) (w 0x376a3b7cd4708df 0xe0c32488cb121e 0x26a41e98aa70b56 0xc5c18d8ccd10d6))))) (q (q (q (q (w 0x196432b8a310bc6 0x17ec3348cc10d36 0x27243b784fb0d8a 0x1a3c3ed877b0fa6) (w 0x5dc58b89cc8b57 0x1f7c60488429353 0x208c1fd817f02f6 0x26a40098009001e)) (q (w 0x138c26c84e70636 0x5fc3ef43fb82ee 0x4c004800f1046 0x17ec3248297093a) (w 0x13ec2f183fb0d8a 0x92465643fb89ce 0x33945ae47df8176 0xfea411c31710d6))) (q (q (w 0x1314290851d087e 0x1f6c4e487a90b56 0x1dbc27d868f0fa6 0xc6c18b864487f7) (w 0x178c6608a310cae 0xc5c12188d48b57 0x182c32342438bc6 0x47424e8b6307ba)) (q (w 0x136427186690486 0x15f42c982230b56 0x178c05383fb0ad6 0x20ac2ae40a79916) (w 0xf4c5d1886b073e 0x1964048831b062e 0x28c46cc864f0cae 0x2a82111c5e31982)))) (q (q (q (w 0x15f4465890f00ba 0x235422a81771006 0x33345ae8ac51a4e 0xc5c21f8ba310d6) (w 0x7f42f1868b1046 0x11bc47042438122 0x1484193832487a7 0x2a9c0bb836b064b)) (q (w 0x2445d1886b158a 0x196c1e984fb194a 0x90c5c58c6b1426 0x138c26c84c50bc6) (w 0x29c34581fd0446 0x340c5f640a79916 0x29e0538c8b0d16 0x2eea111c283045d))) (q (q (w 0x5ec4224243862e 0x1b7427985110a42 0x32b2141c3430c36 0x1b7204fca5f013e) (w 0xc6c4e683390c36 0xc2c04f89cc87a7 0xd14422409f8636 0x5dc0bd836f07bb)) (q (w 0x11560cb8a5087f7 0xdba237c9ed193d 0x14822aec3450316 0x3b40f8457d970a) (w 0x1a3c16d81f18cca 0x138c6868a128b57 0x186e2378bbb0d4a 0x186c4518a3b1a71))))))) (q (q (q (q (q (q (w 0x1f6c3d4847908fa 0x11bc5dd86a50b56 0x2172237c2dd02ae 0x2eea23cc8f5142a) (w 0x90c35e865b194a 0x1dbe6d185f48c37 0x16ac3ed87a90af9 0x1a9430d84c51776)) (q (w 0x11bc27d815705ba 0x236a121c0a70486 0x15f618b846f8cd2 0xde424045ab814e) (w 0x19a400d89ea86f3 0x1f7a30dc317177e 0x82a411ca5f031a 0x1b742fd855308fe))) (q (q (w 0x224c6f8820b83b2 0x1a94334886b021e 0x163c34787d314da 0x43e58e831709e6) (w 0x186a415c317128d 0xe7c5f0410f821e 0x99c5ae82cb1a42 0x37c437e8b1b0fce)) (q (w 0xc5c5b3822f1746 0x27142f788ff0616 0x1f9e51a88168c37 0x43c0fe82db0c36) (w 0x16ac345801b0d4a 0x2d72087c2431a76 0xf4e18b886b07a6 0x1ea429084f30cd2)))) (q (q (q (w 0x186e2c7868f0fb6 0x207c185809d1045 0x186c4518d39185e 0x1484293843f08a6) (w 0x11f434787db0f52 0x10e437e461b8b1e 0xc5c1e98ba316ba 0x186c0fe82db0fce)) (q (w 0x131427384d909c6 0x1a9469d85ab021e 0x1182087c68b0036 0x26c6568d8d0952) (w 0x211c6f889cd14be 0xc2c18b886b1006 0x5ec4e285ef11fe 0x19a4415814902fe))) (q (q (w 0x255c1b845ab82ee 0x5ec40f886314be 0xc2c18d883f02fe 0x5dc2d588a3063a) (w 0x2d7428888468b57 0x20ac0bd831707a6 0xf4e27184d90cd2 0x27c1a0842d1615)) (q (w 0x5ec40f88630136 0x30bc18589cd02fe 0x138c1e988a3107e 0x29c2d584e709b2) (w 0x27e08781770486 0x2114314851119e5 0x43e1fd817b04e2 0x1d8c1998c610581))))) (q (q (q (q (w 0x13f4602884503b6 0x148429384f309ea 0xa0c11782df021e 0x1d1453687a90f92) (w 0x1f743e987db0fb2 0x19fc45b8abb0d1e 0x2c4c58d863d114e 0x27b441285d3098a)) (q (w 0x37c467a8add1426 0x219c45c88bd1186 0x1572087c8a90122 0x1b742fd862904e2) (w 0x12a442741db868a 0x12a44c5428382f6 0x13cc28e844d0506 0x33e436e4283898a))) (q (q (w 0x76c4218df106de 0x17bc2e9817b0506 0x5dc34b86bd1426 0x316c28888208507) (w 0x18a441b85fb0dba 0xdbc31e82710cfe 0x2cdc58d8df11052 0x174c00d8283002e)) (q (w 0x1a5c35e84e71426 0x26d44c1401782ee 0x2e6431288f509fa 0x1e242f48b1b10ba) (w 0x29c087847d112e 0x13641218a130bde 0x19a404f86970d7a 0x37c410588588507)))) (q (q (q (w 0x11f442488430c4a 0x13cc34787d314da 0x13cc27e88bb03b6 0x1f643d487c90a42) (w 0x284c2e9868f0fb6 0x163c34b86bd098a 0x90c04f810f0506 0x114c60641db814e)) (q (w 0x347c56d82270d06 0x65c0c582710532 0x2d9c6f8836d06d6 0x174c23e81db05b6) (w 0x13642628a130be2 0xa0c2c786970d7a 0x29c121809f021e 0x1ea43e4801683b7))) (q (q (w 0x1a3c3e987db0fb2 0x27c08782830b1e 0x5e0ed80a70486 0xb6c1b68b671be1) (w 0x90c04f810f002e 0x5e0ed8177014e 0x2efc0edc4a91275 0x335440f420b89fa)) (q (w 0x218a141c99f1722 0x228c10583339af2 0xb6c3f3420b933e 0x1a9433488e10416) (w 0xcca087c10f0036 0x2384527883f02f6 0x5c08786691146 0x5e12180a7013e)))))) (q (q (q (q (q (w 0x32742f781cb17a1 0x27e04d818d0fbe 0x222a087c27f17a9 0x9fc4e788c50676) (w 0x72c04f88468397 0x131421f880304fe 0x1ea429085251586 0x1a3c46587db072e)) (q (w 0x21ac3c68bbf139a 0xc7427d866911b6 0x222a04fc3170636 0x7ac4dc41cb84fe) (w 0x2c644d989150417 0x2b0c22982770f42 0x34b44e681cb1006 0x2e8c46d886b0f1a))) (q (q (w 0x13ec345809f03fa 0x27e18b831b1a76 0x1fe43428d2d0395 0xc6c18e816102f6) (w 0x43c4234333939a 0x5fc0bd89cd1006 0xc5c334882b10d6 0x90c00b809f02ee)) (q (w 0x12a4456409f814e 0x13ec45e810f977e 0x20642548d0486df 0x1314364832708aa) (w 0x27243d485210a4a 0xe5e44b87d30fb6 0x1a3c1e9c4a90931 0x5c04f84fb072e)))) (q (q (q (w 0x11544054397814e 0x1b2419384a910f2 0x1ea42908ac3098a 0x1a3c3e987db1392) (w 0xdbc1cb858f177e 0x27c00b84fb014e 0x236c62b88f486df 0x2cac63c87e0872f)) (q (w 0x120c36480f7064e 0x23543d089b31392 0x13ec226822d0a4a 0x1a2c00d8ba313d6) (w 0x3232116c2db072e 0x1ba42e9845304ee 0x196c14e84c50d76 0x3b462b8ca516ca))) (q (q (w 0xe5c2c784fb045a 0x7bc491422d85b6 0x7f4116809087f7 0x5c12180a706de) (w 0x139c3fc422d813e 0x5dc2708a4d0b9a 0x21746bc88da8487 0x90c47a89cf0cd2)) (q (w 0x338a1b7c89709f6 0x14aa22ac7d31392 0x138643388a5144e 0x13842c784550d1d) (w 0x5dc27d801b0cd2 0x27c00b80a706de 0x31ec4354017845a 0x2e8c516852a86df))))) (q (q (q (q (w 0xb6c1b781770486 0x8b400b81fd0122 0x5e04f868b0036 0xc5c04fc66911a1) (w 0x90e076847a845b 0x1f4a116c0170459 0xa2431e44559bd6 0x234435287c68513)) (q (w 0x29c2fa821f048e 0x1a5c35e8a13082e 0x19a43b08017045a 0x3292116c01712de) (w 0x2152270c0ed17e6 0x3b46bc8c5f13a2 0x19a446888850d4a 0x2d7a00bc017045a))) (q (q (w 0x26cc105422d81da 0x30da105c35b139a 0x350c32c847b0952 0x39c0c9887f02be) (w 0x34d22d5c31d09ce 0x3e42ef45e98896 0x1e7426a45df8906 0x146437b801689ab)) (q (w 0x11ec2548c208c37 0xadc32d865f0d7e 0x236c51b8317194a 0x13144bb86730036) (w 0x344c54b80be8c53 0x197c52f8bd9125e 0xadc5ef8b410cba 0xc5c4738ca50c2a)))) (q (q (q (w 0x202c4658c3f032e 0x12a42e18a2910f2 0x1f4c536868b0036 0x76c33982dd0d1e) (w 0x1966373843f098a 0x114c32c84a91259 0x146400b8629177e 0x1ea4292852102ae)) (q (w 0x186c16e868f0fb6 0x186c332897682af 0xb3c1508ac68c53 0x1966343833d0416) (w 0x200c42388d5118a 0x1afc12388648d0b 0x2b1a374ca5f0d77 0x1f8410586fd8442))) (q (q (w 0xcf40868deb12e2 0x82e373897d1112 0x2b1c2e1832711ad 0x25c418b86150952) (w 0x23bc3348deb11a6 0x215c373897d0416 0x18a433288891026 0x1a2c0ab817f02f6)) (q (w 0x1a3c3e98519002e 0x1aea0abc61b05ba 0x149c39684c504e2 0x329415b844d0cb6) (w 0x28d4470831703b6 0x11f43738d391146 0x4aa105c4fb0036 0x1b9c4be42dd80be)))))))) (q (q (q (q (q (q (w 0x5c0ab84fb0cca 0xe3c5f841578a32 0x21fc6a1462980b6 0x16ae2d588348d77) (w 0x16aa35dc4e70d75 0x55e30d81570cca 0x1f743a2803d0e1d 0x1f4c4d98b7b06f2)) (q (w 0x112c268851c807b 0x1f4c4e484248b57 0x265a212c7db0f52 0x2bdc087472d9896) (w 0x1bdc45e847d0dce 0x11e2087c519002e 0x196c14e82b70dd2 0x28dc18b8ca518ae))) (q (q (w 0x113c40c866911b6 0x1a3c3e989b30036 0x1ba644b86a5189a 0x1ba43b0c4a91269) (w 0x1ea42928521098a 0x1a3a374c68f0fb6 0xec1d8445588aa 0x115401dc4810906)) (q (w 0x1114373872d03b6 0x149426486e9177e 0x1f4c4e489b30a42 0xec634787db0f52) (w 0x2b441e3805b0725 0x86c3dc4455889a 0x11541d587270c0e 0x1c4c39187690f7a)))) (q (q (q (w 0x86e22682350b92 0x1f6c3d486690415 0x313434787d90f92 0x82e1d886a509f6) (w 0x86a0edc6e703b5 0x1f243ed877b0052 0x76a10dc68f0fb2 0xec63528c4d177e)) (q (w 0x19a423c818311b5 0x1a3c3e989b30572 0x1f8462241839072 0x57c040807f0306) (w 0xc7441c819501ce 0x269c41c88191306 0xc9c262844d089e 0x225424180f71806))) (q (q (w 0x14841d88c4b084a 0x1f6c3d485251392 0x146400b861b0416 0x26cc352801b06f2) (w 0x232a040c68f0fa6 0x20b413e81838cd2 0x82c04083b18952 0x20628c80170c36)) (q (w 0x86c105c4fb03b5 0x13ec27c84f5189a 0x5c00d86a50102 0x43c0ab85330a32) (w 0x306418e8ac68103 0x20fc69c88a30506 0xc16f8cd70dce 0xeac39387bd0e0e))))) (q (q (q (q (w 0xf1c46c805b03f2 0xf941ef847d07ea 0x17a431184fd07c2 0x18b413a82730806) (w 0x31342258527080e 0x82c35283ff09f6 0x1ea43e4808107fe 0x1f6c3ec87450ef6)) (q (w 0x146400b868f0fba 0x1bdc1e94081821e 0x146400b8081021f 0xa0e14e8ac68103) (w 0xc9c4528317194a 0x219c34786690eba 0x5ec422817f1002 0x196445343d38102))) (q (q (w 0xeb407b81dd07a6 0x180c39d84810906 0x8d43a58801108a 0x16ac264817f02f6) (w 0x2040ab85330d4a 0xa43ec87c91366 0x1f4c21388b910ce 0x1f6c3d4838b089a)) (q (w 0x230c1e788b70d1e 0x1b9c57b86f7117a 0x77623e8519002e 0x120a11ac27d19ed) (w 0x8d441243d393de 0x1bdc2be41dd83ba 0x197c02f8d12846b 0x236c51b8ca50256)))) (q (q (q (w 0x120c07b82350cd2 0x1f4c4d981770036 0x1bdc0bf88190d1e 0xcf437e87e0846b) (w 0x3294193828287bf 0x1ad433488db0d92 0x5ec40c885d046a 0x1a3c3e989c902fe)) (q (w 0x1bdc44b86a5189a 0x20e413e846e846b 0x120211ac6f7046a 0x16ac264821b0752) (w 0x113428e87d31366 0xa0e34787db0f52 0xa0c41f827d0a29 0xa0e299801b0d4a))) (q (q (w 0x2fc400f82bd1869 0xf9c3a2803d00b6 0x1f6c3bd84270906 0x1f4c4d987dd0e7e) (w 0x21ac342403d8d1e 0x154334812b01da 0x40c000839317e2 0xeb424180f7007a)) (q (w 0x1d1c3b4872908aa 0x5fc0bd84c90e26 0x26cc0bb801b0b56 0x1b9c39680290ef6) (w 0x1ea4226851d1392 0x1a3c3e984270fb6 0x9d4101403d879e 0xe001870700b6)))))) (q (q (q (q (q (w 0xc39a8bc90301 0xa45bd82bd0656 0x2864581400382c6 0x41c9866917e2) (w 0x1ccc3b587250206 0x5dc00d81810e6a 0x1702000c16301ee 0x6ac2a385490a5e)) (q (w 0x18b410283830ba6 0xf0c13b805d1666 0x1cfc001875c8207 0x58e3e989b30fba) (w 0x80e19685df0891 0x190c1548a190255 0x60406087350e0e 0x15402d81630406))) (q (q (w 0x180c13a81fb03f2 0x100c313862d17e2 0x1c6c0bb84d5080e 0x12041d680290fba) (w 0x1474213848301ee 0x1b9c39687a9089a 0x1f6c3bd87d90f92 0x26cc352801b1392)) (q (w 0x2060c68f0fa6 0x300c69482590006 0xeb408180c107c6 0xa0c01e84810906) (w 0x1a2c3968235089a 0x1cfc04081570a66 0x1f4c4e489b30fba 0x1f643e487db0ef6)))) (q (q (q (w 0x1bdc37381dd0d1e 0x2b1a000c519002e 0x329414e82c1064e 0x1d1433488e1062e) (w 0xe451868f0fba 0x3064086859d07bd 0x32e44c4800311f6 0x228c34787d31366)) (q (w 0x1f042a887268007 0x1f9a00fc029003e 0x18b40fc801f0cd2 0x2b441e38057080a) (w 0x1cfc3a2800308fe 0x11f469c84fd0fba 0x13ec27c84f50436 0x1f24352801b0a66))) (q (q (w 0x29b43ed877b0fb2 0x40c40f868f0fa6 0x427d851b189a 0x1a2c35286e70dee) (w 0x2040ab8519002e 0x1f6c3bd87dd0e7e 0x77434787d90f92 0x5c37b87608003)) (q (w 0xea001c0010a32 0x27244d984c91856 0x1f6c3d485ab0fa6 0x4b435b401f8d1e) (w 0x12d460184b9064e 0x11f428e84450076 0x120c07b872d0a32 0x5dc4278deb003e))))) (q (q (q (q (w 0x1cb40bd89b30faa 0x16ac3e989c90dce 0x7e34787db0f52 0x7a01dc66911a9) (w 0x400181db0952 0x82c0408519002e 0xec428c80170002 0x43c00b40018002)) (q (w 0x23c2000c0010a32 0x2eea001c8d518ae 0x24416d86a503e2 0x1b9c3f3401f8002) (w 0xf600d86a509f6 0x1f441cf81c70a8d 0xb2c57c85f103de 0x3dc1938b2b0fc2))) (q (q (w 0x26cc4e484830d92 0xb6c01e85250f42 0x236c2268519002e 0x1a1c297861b03fa) (w 0x434580911746 0xd1c18d83de80af 0x5ec4018847021a 0x200a040c86b02fe)) (q (w 0x2f84423807b02fa 0x196c5bb407b821a 0x17c403f8d4300ea 0x1ec0958023184a) (w 0x209c50c84e702be 0x15c0bb80811056 0xf0c1e780030d0e 0x236c3458ba3007a)))) (q (q (q (w 0x1b9c3f3886b0c36 0xb6c0fe8519002e 0x1a9400d80010122 0x7f400f801b13d6) (w 0x27245aa40238002 0x113429287a11366 0x3034432884880af 0x7b402b817f02f6)) (q (w 0x72411780030f3e 0xa7414f83cf038a 0x1d9415b8bdf0cba 0xc5c6528c571a9a) (w 0x186c35286e7072e 0x7f404882db007a 0x3b45e98519002e 0x315c50b800104fa))) (q (q (w 0xb6c00f801b0046 0x1662000c0010122 0x10fc262864b0c1a 0xe37b85250a42) (w 0x14641078bbf08dd 0x2a94423401f8002 0xf61078bba8047 0x212202bc0010a32)) (w 0x5dc1998aa517ca 0x1ec6c587f880f7 0xf4a03dc177154a 0x20641c80e70322))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335011860384760733783),(1,58491163860923247436664194955603591200),(3,963870386419851397),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,77380587516760990008942679),(13,16979255381),(15,42041703672401871202191721759517376544),(16,126033025614159698469126149),(17,77380587318578416745611294),(18,103366240837765),(20,67),(21,66800826099900788803485832),(26,9408979023553701060770),(29,126455917781094),(30,1026943874638356601),(40,9076870068535266394247),(41,36391632762279279711619713674549272708),(43,9335079439118182916183),(48,5192925804921273132636621099106478),(51,3456759799952352037430425803351889702669139972),(54,76171182104311845520310405),(61,633901770907934491865531203617),(64,6937178360048378330333419125006364),(68,130302598054029),(71,389300641935232441916208542080267184160785),(72,11274756136),(73,15089787958356128948230),(76,628947897750361596845895303334),(79,123157382897760),(81,8191286701821508419719),(82,609136323133382041685091147919),(83,633901773564544892997450276951),(88,846777346602295444),(89,136900472971304),(97,1878015339741216787),(99,74357498236005667501695111),(103,117661972979867),(104,7748447747163028619411),(107,140754200436967),(110,103366241001619),(111,66498779238544706425299091),(112,959366236768223379),(113,8117414157133615865989),(119,626470203544961933733667250324),(120,66498779238544706290983045),(129,275400256583752577118091414211905448412201756540608529),(132,968361891486400648),(139,9445881521099398504638),(142,77380587593330981982404770),(147,15099961385),(152,2854839792378200209305635814319107790204575831),(155,465517444817275579891757252740),(156,66499000599473590939918484),(157,75564874335441879278280851),(159,75565944255605904046964895),(168,240188175866838092727716053004),(180,544751350430150354575589302420),(182,1040457421158785193),(186,761196308493156485),(193,109963243364424),(195,544750443034818376002000052372),(205,1139534413065109649),(206,140204444623017),(207,70126147164364328548991125),(208,1585388571379613776),(216,9187518997881305768086),(218,14295171158),(229,140750240473233),(230,1026915284316102788),(231,1026919682362613892),(232,1026919682631049348),(235,119989097627488584571437060),(240,65894242622850078675615876),(249,1035923583082487942),(250,1035927981531652230),(255,1148555360645005502),(259,1148557008704086178),(262,20771479613851007288923743741341335581),(263,123159597981865),(270,1806001728584532012),(273,8892168410377017901201),(276,311994441502579288907440308268),(277,1026924081684324520),(278,8265100715108749541430),(279,102266259734690),(283,37480611392548597034950684),(284,111225344837124888237309997),(289,990909030104334517),(294,1040432131183288470),(297,13577312602188096593959),(317,837766848812695697),(318,139102516584605),(323,9150296695277598728215),(324,51512777764949918573015996796525535263),(326,12987079838376689066064),(342,9408852890874270728340),(349,42540427911504255375335467299612721182),(355,77380587521248097834647712),(356,136354743689336),(357,104465886920854),(361,106691540755986326418128904),(366,720658413684662407),(369,1878035133500973082),(376,1108009767241474203),(378,9445881522747994783951),(386,37480611392548597035008028),(388,103915527094429),(390,851279847053607069),(392,1139514621251829917),(399,9187550532977523703905),(400,9408979020801566482594),(402,7047228246642347704352),(406,1720444882952609823),(412,140200551743650),(420,1148522920622260386),(421,5192928280498603478425379494158486),(422,76775239046128054444212326),(423,1153061707843035311),(424,631424986754742959874925396127),(425,9408965512752537133215),(427,4685968447312595968073),(435,140749770711199),(439,12617801780),(442,125906229469331),(443,1008928926440464542),(444,188022797295683),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,1139543212245295273),(450,6235476935654773530676),(451,1144019320927789214),(453,106390158108042179981795401),(454,4685981958111478079561),(456,633901772974086935459570909343),(457,11953940565911115702276),(460,8560320698774204096645),(464,954875284611965060),(465,13208364209366677250121),(466,1004404982089474194),(471,9334912789443322912930),(473,12027736550504854511622),(479,1035945575865450695),(480,963883583378350214),(482,1026941673467609245),(487,4685981958111276752969),(488,9408956492908697215096),(490,1139534412930949280),(491,837764648178663557),(494,1148522919614545950),(501,923326993851793540),(503,139100503318685),(504,932334193106534532),(506,871608923411475771952847912968),(507,986377388634980484),(508,1135006622436786230),(509,1040435979809603719),(512,17613609726801645310645872814238875652),(520,995412079304810628),(521,999899734738272415),(528,9297834622371274080308),(529,119688342123810798424244268),(531,15237582624165011775561),(532,1139547611097506012),(533,5192923329041046992430379384152233),(545,38387564205347329960124424),(556,77380439965325850861543593),(565,981902380739747986),(567,131953475919984),(571,8560320698775009263765),(581,262474118076930293647676858374),(586,89464975227449398050234376),(588,1080973873006977129),(590,77380587593330981109899426),(593,74357498236005667501957255),(595,14094442976435948740702),(608,125906363785349),(619,9335065932723455115348),(624,633901773527669419250957123765),(630,1135030266232471708),(632,3088737),(635,119688342092277903713206338),(641,37272551695187691657453164375678201947836954255426),(642,9408979023553700995234),(644,633902378470284645573112332408),(645,9150589481488032718968),(650,139650057355385),(651,9371954918370355814558),(655,9408979025202968518818),(661,9445872475961690423444),(662,124807187701924),(664,1896075923242672166),(666,1040435980078080166),(678,596759340149382546285063635079),(679,77078171616918101954822264),(681,108202919607636518030991401),(684,125359358943328),(686,1153061704957296799),(689,1071984270166769830),(691,1148557009912176828),(694,70126147101307335890870441),(697,77380144830941916221218992),(704,40878608940755437874414784485063458950),(706,1117018059497611305),(708,1044937379474096264),(716,9445872508950931685538),(721,132504641413286),(727,9445881522748665946274),(728,1153058410315161769),(729,12101573059248096878609),(738,7305658338148367868039),(741,139103321890992),(742,140750106321055),(743,1720444882952609847),(744,59847953106111429574983815),(747,14905446626656480772125),(751,119998505593084561080967172),(752,13429788191944442740780),(761,8449626711987856973988),(762,1080994217999302828),(763,1135039063399170220),(764,1135037413527748780),(767,1148555360644874399),(770,14462814868921438027822),(771,13503584176538181550126),(778,1139536062601142440),(782,633902378470275652120437309614),(783,1144046262788145326),(784,77380661434357070156464212),(786,42540468506033722902982806147712696478),(788,812122821762991257833175326725),(791,77078356138431724882682018),(793,9408979023553701068962),(796,9408947495606993428642),(797,1148557005348479138),(798,9445881522749001294014),(799,5213203265182361028333447765467305),(801,1720444882952626235),(802,71335183677961894102401192),(838,1085497268072390820),(840,633899657538379061644565561512),(849,138552827387990),(856,9150666049822886010953),(861,5132068672287477158941551637012628),(867,1720444882482815007),(870,314470925933343368481358725158),(878,1153061708313116862),(879,8486322015906839584791),(882,127554691555400),(888,846776247426293908),(889,1116980128896811128),(897,1751936540138848260),(898,3481897),(900,626464157218677831915835392145),(901,140750106255527),(902,1823994134176776196),(903,1842008532686258180),(904,9224412492627606724791),(906,188574767759422),(907,1544791853705510950),(908,188574767890526),(909,3547445),(910,1860017436120891414),(911,7047444454062500708488),(912,3547409),(913,14499618272979467206722),(919,3547421),(920,3547423),(923,1139536611148849264),(924,65803925514002631188525785215066701853),(927,3547433),(928,3210048751589394792470),(929,18777455051243149505071527548124692488),(930,3547447),(932,1783483730447679532),(933,14942340130748496445506),(934,1819512527466643500),(935,1842030525603495980),(938,1031427681043259565),(939,1139543211976876194),(940,3023159),(942,1697891148137685030),(943,3252549),(947,3252551),(950,1720444884026662999),(951,77380107959970117470109856),(955,4169450589554852831249),(956,3481929),(957,3514697),(958,1157562008867946598),(959,8781695141205171814550),(960,14610298737421724516418),(961,954843394345042004),(962,1134987379439861884),(963,1144001726661034110),(965,9445818463007429484711),(967,136900472537128),(969,3449175),(971,12987016787982039621649),(973,963850593599782998),(980,3514721),(981,1031423832416747653),(983,1148550408278655136),(984,140204712411293),(985,17114800360),(986,3481959),(991,1008886589873487968),(995,959366238110515324),(996,3481969),(997,117661972275286),(999,21103786620225480697445307646606786604),(1000,810728206269186100),(1002,3449209),(1003,14429905059),(1007,515044718533180521813973803150),(1008,1040435979809554582),(1010,3416445),(1013,14130714927699797540944),(1014,9408979014203825471648),(1015,103366241173651),(1020,711654512695975969),(1021,9408915964908889538722),(1022,104466222547103),(1023,8412530547011919970441),(1027,72845344589573134576918664),(1028,1117012568181407864),(1045,139100904914972),(1056,140204712902839),(1061,1139547611433148648),(1062,83021986971678),(1069,141304223744096),(1074,846773498512949407),(1076,633901773896658352167013810336),(1078,125906632220841),(1079,42041521148061108579830053115740192822),(1080,1116993323036344440),(1081,1031424932129874068),(1082,8560329705973257527462),(1083,616563963369094323335022846103),(1085,633902075796053850299794063534),(1089,614085967227608355171910992020),(1091,1130524467044843668),(1093,140750240481425),(1095,12986944727638283100177),(1096,77380587593304591555641503),(1100,89465565527763905669283876),(1102,8781695141208258961583),(1104,140204713033911),(1109,8560329705973257527465),(1123,140200014823574),(1124,9482766000939929952343),(1137,981901280825409620),(1138,1724912745901907990),(1145,139104932995303),(1150,77075699505508196780597405),(1152,99515802632276),(1153,9408663734191759048854),(1154,9297839136966555172918),(1155,125358553636948),(1156,1144046262788145329),(1157,15302557817),(1158,139104798285981),(1160,5111761501465225093730987721425028),(1161,633901773564567414846898421929),(1163,102266461036706),(1164,1080989268317249641),(1166,188026622558295),(1167,1085494515534733448),(1168,8412616117600708796470),(1170,8412670170691841892436),(1176,5132071149981424160061995609325730),(1177,1085497268072390852),(1195,105014904504479),(1200,1080995317645164711),(1202,9335092958717185171618),(1203,9335174030110769184968),(1209,846776247694762153),(1210,633901471333153050184327233708),(1216,76171182117838041390874820),(1222,103915996954786),(1224,9445557221238995419293),(1226,9445818436614452674719),(1228,9445818433866948690080),(1235,1540287703718486089),(1237,1107989974220185750),(1238,1720444882952577055),(1239,108313439240333),(1240,12148162717),(1241,3383639),(1243,31133308234815862091358230),(1245,105015844151461),(1246,11437553313642615005225),(1247,633902378470253127521942175906),(1248,1153024869572796561),(1249,63477573991950504935607605853692813374),(1251,1108016912255041711),(1252,3383679),(1253,12987079847173117173777),(1254,139100905914530),(1255,572008835561480223),(1256,69824827285535),(1257,981885336094474395),(1258,77380587593332083373285564),(1259,8744711522236567945300),(1260,9445881505700933525661),(1261,1139514621721690274),(1262,136903425425480),(1263,16710795336),(1264,136352931709012),(1265,136347495596104),(1266,8053751880),(1267,140200014921878),(1268,8053850184),(1270,140204712886460),(1271,87970863448087),(1272,10805313566),(1273,1148505326489878670),(1274,227055460081734),(1275,140204712886453),(1276,139104932913321),(1277,4685968444013859799072),(1278,567036991036003969187728384052),(1279,6443139144),(1280,77380661434328480908484770),(1281,141295700902008),(1282,31133566520765789206003734),(1283,117110136520868),(1284,9408911461862038323398),(1285,8892375604550803300525),(1286,1148555360644874430),(1287,905311496099233927),(1288,135802303979681),(1290,1540300897387995167),(1291,100061195862070),(1292,81919253839900),(1293,31133049917342388060495894),(1294,8892375605650314944687),(1295,954868135906754644),(1296,1153054008375845024),(1297,140204712583328),(1298,136905774579798),(1300,900801844728102964),(1301,9445588749185166082193),(1302,819737051435286580),(1303,1116974629257904180),(1304,9445872508951536042172),(1305,1967626492090101596012872405868561),(1307,1080945831702069300),(1308,262470492037476332793191841836),(1310,968374537145360519),(1311,92362802389045),(1312,117110606307475),(1313,1153054008510218409),(1314,136354475253856),(1315,140754602557599),(1316,118210252169382),(1317,104465886945415),(1318,9445579743085422968977),(1321,314466089898014505589134327839),(1322,103366375415956),(1323,9445881487009235861649),(1324,1116972980930379896),(1325,13489864790),(1326,8053768264),(1327,102266460979345),(1328,1153024870042583199),(1329,140204713124072),(1330,116559037857876),(1331,117658549485654),(1332,1085495064887853192),(1333,127554691555464),(1334,3383655),(1335,124806717800596),(1336,1121500773102272671),(1337,1044934630963486856),(1338,227055460081686),(1339,194070111248406),(1340,3579091736498750619670),(1341,954846142989500446),(1342,1153022121666150550),(1343,9335137994716478873769),(1344,4685909891720205828118),(1345,1085478022457639048),(1346,140754468339869),(1347,106389051217826614903808017),(1348,103365838430368),(1349,1157562007659987028),(1350,1157565308678602836),(1351,1153021021282099345),(1352,5152286701149998147341654684778638),(1353,138554573168781),(1354,9076816018191838306482),(1355,9076843046387410083975),(1356,4685968444013389733919),(1357,210562785665094),(1358,3449161),(1359,257520848090887012944982867976),(1360,257520848017045989606123896840),(1361,257520848090832965900962103304),(1362,1153060604170485919),(1363,132503634845858),(1364,76171182140357686848725125),(1365,1130507972356915350),(1366,100616253898804),(1367,1540300898059345990),(1368,9150296699128104345687),(1369,4685909894468985085983),(1370,3514711),(1371,9445881522749269713084),(1372,8855464092651978825812),(1374,1148555905367113890),(1375,117110136447073),(1376,1139543209560907938),(1378,1139543209158131872),(1379,7010609527005029589137),(1380,1026937276696404133),(1381,103366375415972),(1382,279807698323500492044639010848),(1383,1040433780048076967),(1385,4868332964281059952614886513688712),(1386,257520848017045989605989679112),(1387,103371681004237779574177879),(1388,9445579741985777082516),(1389,279807093712985204193264795680),(1390,140204712960173),(1391,9335097462319832473769),(1392,103366375415941),(1393,99517749108884),(1394,77380587498728999716487330),(1395,9335097462319832473764),(1396,120958427046042),(1397,1035953269560516713),(1398,8560320698775009263749),(1399,1040457421293019305),(1400,29319919505397767626555414),(1401,1035953272043544681),(1402,76775645023141754001875113),(1405,4868332964281059952613237246247048),(1406,8265145769249046364316),(1407,139104932921575),(1408,34155954870293305429254217),(1410,38387564223371075324862505),(1411,1080990367828877417),(1412,240188780588218512398285537311),(1413,549711270910478344857154977934),(1414,77380661420849018577494191),(1415,1044961022799618212),(1416,13208332683068834390054),(1417,9335047913926496157736),(1418,9445818464106941358256),(1420,279807698175895012607363776544),(1421,1153061709319626935),(1423,138553766936697),(1424,1148557008704340130),(1425,1153060604975915181),(1426,1720444884228038750),(1427,2150128559605231334346751075393563),(1428,314470926191642825358326612016),(1430,66497856833787026402869393),(1431,631419243840446821342454792354),(1432,77380107968956423587758224),(1434,103915996954748),(1436,1134994527406293116),(1437,1107994922022486151),(1438,74960337616136971368841336),(1439,1144046262788087982),(1441,1153025969956905120),(1442,11953940570859454898180),(1443,8523233532201361793186),(1444,314470925970277389024216006687),(1445,77380661330742390809755808),(1446,8892344054061624213664),(1447,9408970012502665863330),(1448,9445840951864884322464),(1449,9076870067985174544455),(1451,77380661420841874503426226),(1452,9335169515514951745656),(1453,139100368961693),(1454,981897982156111924),(1456,16913301625),(1460,9076838520244908998831),(1461,860289795288826018),(1462,279805884528888644087987830792),(1463,9335173997120923631764),(1464,140200014921894),(1465,1135043455539413044),(1466,1107986125795221654),(1467,9076838516396282527879),(1468,5192923329040345903547993805832246),(1469,1540282755446136851),(1470,11437445227251558064150),(1471,138552693194873),(1472,1040432131183132807),(1473,136353669947512),(1475,138555109081173),(1476,1540300898059345942),(1477,9445872513900143747260),(1478,8560329707623531487365),(1479,1860056471602651158),(1481,344407464538161138240792276410020205502612),(1482,1135026966690889852),(1483,8855473099851636269140),(1485,9150296699128104280119),(1486,67102393539577835217404049),(1487,1040435979809628310),(1488,9076816013242291151026),(1490,1148522921024987298),(1491,1031444175731146949),(1492,9445872497403912102053),(1493,140200014946454),(1494,633902378211985178799935684770),(1495,9298239956233342033961),(1496,8855391997672062066729),(1497,532369531816794499237045960839),(1498,9076649365212134449314),(1499,9445881483161414942880),(1500,9445881480412166095005),(1502,1148557004543115424),(1503,36574175444404036694376480),(1504,138555109081141),(1505,1116992766971650089),(1506,1855597951952076832),(1507,13023973324874504937527),(1509,9297978755151536250903),(1510,136354743648341),(1511,1130533264211607716),(1515,7896021713497137275014),(1516,125355601207437),(1517,1121500773102297238),(1518,140754200363191),(1519,135802303979668),(1521,3579082729296207519766),(1522,9445872477061671829664),(1523,9445777897071450554528),(1524,12987503176741796053024),(1525,103366241173637),(1527,9408978987264984383518),(1528,99136086640987943144554504),(1530,1080994217999442085),(1531,77380587620358628872519861),(1532,9445881522749001416894),(1533,77380587534779238151790760),(1534,1148557009375109289),(1535,7822131125818600448055),(1536,1139547611433148585),(1539,1139540462862303411),(1541,1116994974048518160),(1543,4685909895569302077472),(1544,118209782390943),(1545,9150553433993678077982),(1546,14295662688),(1547,1116985626119446648),(1549,89465565527763906139070500),(1550,11437373169657520136199),(1551,1026918033095172228),(1553,13208337187766832390185),(1554,1040432130780577942),(1555,77681785800844994575253646),(1556,633902378470284644474674446456),(1558,136353669611573),(1560,1148557009710989502),(1561,9445872497402636943517),(1562,227057674731582),(1564,140204713017532),(1565,139100301295703),(1566,574473396168357883242259669128),(1567,139100503318676),(1568,9445872473213246914720),(1569,139100503318692),(1571,5192928284428571879603474630172792),(1572,54504960150234700186573878032471228422),(1575,108312969494662),(1576,77380587620352029118341288),(1577,1026940575633997924),(1578,968378385771700374),(1579,139102516601013),(1580,3088743),(1582,72845418376549429549342860),(1585,981902380337037398),(1586,1153024870982221999),(1587,9335169515514481582200),(1588,4989943235028163120981304092057673),(1590,9371900839433383698516),(1591,1153058409979240617),(1592,1148557009912430780),(1593,77078245480477032680317118),(1594,8855446076609772716231),(1595,74357830281905344559308966),(1598,138000857333908),(1599,207264250781766),(1600,136354743648309),(1601,959366236432547868),(1602,9445687828371732676624),(1603,1153058410315260133),(1604,1540284404713578527),(1606,2292179711696774801765023678332960),(1607,609136625549358428175966994566),(1608,720662262109577349),(1609,77682892857727284460273842),(1610,633902378359595187678180262094),(1611,9408979012556504359090),(1612,1121526065091354820),(1613,9445881522745243041965),(1614,7674638256168252850309),(1616,981886983952621719),(1617,12987016787982040137801),(1618,117110606307506),(1619,1540282755446136863),(1620,1139546510780178601),(1621,12986944728737324990481),(1622,515044718053547161499015979150),(1623,31133418946813199529615377),(1624,7464543298107294035887320063410245),(1625,136350716829736),(1626,1139547611433148645),(1627,9335065910729866739860),(1628,1540287703248609302),(1629,136900472651816),(1630,12986944728737324982289),(1631,99136086609449551411879953),(1632,9445872513900143747292),(1633,5192923328738372558938482983305360),(1634,2109625643747786017824911181217800),(1635,1139543209158131871),(1636,3579091739247999451158),(1637,1697910392141512736),(1639,1148557009711120574),(1640,1860043277261791305),(1641,15237582613719651131447),(1642,111225344855152483302244369),(1644,117109263351848),(1645,14093884491596093440062),(1646,279807698175895011507852148768),(1647,9408965504507206557855),(1648,9150287690829337993309),(1651,8412530547011919970436),(1652,108202661339699891323461673),(1653,9335178527112722612397),(1654,990912328840544404),(1655,9335178522162772713645),(1656,12618036868861838041110),(1658,140204712829085),(1661,8154032891064920555552),(1662,1121527164602982497),(1663,140754200355045),(1664,614085967227608350223437562001),(1667,1153061708514320543),(1668,9335061429123894853728),(1669,16980025507),(1671,9224480049372071608498),(1672,136349106544656),(1673,66498779337639292866560134),(1674,8117526774613701533830),(1675,1008923425861533748),(1676,38387453493361538668937248),(1677,9445818463007429746864),(1678,9445881516150320775343),(1681,3579082729297818148893),(1682,9076838540037728886919),(1683,1139543209158131857),(1685,127005875388591),(1686,105015642783906),(1687,1031427680908943508),(1688,596749970605233053198149886094),(1689,1693419987928686648),(1691,981888634763567250),(1692,1144031963700273247),(1694,9445872501804106162344),(1695,71637304411861567680061588),(1696,633902378470253119271577854039),(1697,9335178530960543547549),(1698,1153060609606910125),(1700,9335178527112722751676),(1703,16710811732),(1705,136905708413160),(1706,619027450555899340452879679642),(1707,9335097462319832539309),(1709,574473397570472581674774593668),(1713,9482747966750479745108),(1714,8449514108801221148808),(1715,136905304703060),(1716,1044931881915957383),(1717,1139547611097129129),(1718,74962477438447873416003704),(1719,262463237744553761983627837444),(1722,9298059812248247607377),(1723,761196308023378055),(1724,9445872493555151552671),(1726,2576145827361938038853907807453232),(1727,111225344864159682557190192),(1728,9445818463007429755049),(1729,14093884489946423287870),(1732,761196308627357831),(1734,1153061706366836926),(1735,1135039063399170237),(1738,633901773380077451713015414940),(1739,1044931881915957381),(1741,8744747577974843482260),(1743,116010960257179),(1744,792729753027379335),(1748,77682892794679635771465878),(1750,74356280534697629862477956),(1751,4138077076589425978151056727736452),(1754,9150296695278269636637),(1755,1071983720276615337),(1756,1107986125795016852),(1757,115461787683043720836161598),(1759,963883583378350217),(1761,77077249086046436683112594),(1765,855787295105851537),(1767,1153018273375453327),(1768,77380144848956864352297136),(1769,1107986125593821331),(1770,574473397570472579475550011524),(1771,1148554806459515039),(1772,127555161366691),(1774,1148557004543115423),(1776,9335169516062693638264),(1780,963883583378350223),(1781,1860056472676524126),(1782,99135754568056224505733137),(1784,1148557008569884834),(1785,633902378470293669817414828194),(1788,136904633532488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c060c6f71b01 0x1ea4292843f0b5a 0x15c000801f0fb6 0x19a4011401f8d1e) (w 0x188c39b83810dee 0x7c0bd800100ae 0x85c0f189cc8047 0x23542cd810f987a)) (q (w 0xa4403788e1079e 0x211c435880317de 0x1464107866911b6 0x5fc0bd80570002) (w 0x329a011c023003e 0x5d43e841579366 0x3624273818701be 0x34bc1b78827108e))) (q (q (w 0x6c3348a191056 0x8c00f815702ee 0x434787d300ae 0x149421f80c0803f) (w 0x16b434787db0f52 0x1bdc03d41578bc6 0x1cdc37b8293150a 0x15c00f81570c46)) (q (w 0x33443e9407b8002 0x2064037808082af 0x2062928bbf089e 0x23d456b81571305) (w 0x1a3c3e989b30002 0x55e03d801f00ae 0x20fc1e78ad7106d 0x23ea0b1c8291446)))) (q (q (q (w 0x32c08d4175869a 0x158c095811b83d2 0x2014478806f0b36 0xda44468d2c8303) (w 0x2bbc40a829100fe 0x5dc0b0817d0302 0x2bbc05888588303 0x166c43785628163)) (q (w 0x604058884911e2 0x5740ba86c50bf6 0xeac67a831d02be 0x58c0738c7f074e) (w 0x55c226851d098a 0x5dc02b89c908fa 0x7c011807b0102 0x1f4c4d987db0f52))) (q (q (w 0x60a00fc0010d1e 0x7c28c8023841e 0x30d200fc4a90002 0x1bdc552407b864e) (w 0x83c423886b11b6 0x26cc5e280c08103 0x42d685e3194e 0x55e2268a788163)) (q (w 0x2c40ab820f11b5 0x15c000851901fe 0x1492058c01f05b2 0x2fbc22688e1178e) (w 0x428c820f0102 0x7e00f80b105b2 0x1364271866916b9 0x304323842f1226))))) (q (q (q (q (w 0x178c2d686f70526 0x2c602b80010702 0x23143d089fd13e9 0x11bc22686690a4a) (w 0xf0c0008519041e 0x7e058801f00ae 0x11c060c3f315f5 0x32c17687d1028e)) (q (w 0xa4437b812b06d2 0x30cc0ae80f100de 0xdbc413880309ce 0x5f450c882b1a5e) (w 0x5dc28c816102f6 0x1bc148810e82af 0x4dc413410f8b36 0x200c0bf8a191056))) (q (q (w 0x166c5c68adf021e 0x23841e788d50a5e 0x204423886b17de 0x146400d83c302ae) (w 0x428c8669041e 0x232a00fc057003e 0x428c84a9041e 0x8a00fc669003e)) (q (w 0x3ec0eb40238952 0x83c5f788e0826f 0x17241d1897e82af 0x1c8c12b860482c7) (w 0x58e0b183a31622 0x55a0bac4f10d1d 0x13ec00085190cd2 0x224200fc01f09fa)))) (q (q (q (w 0x1bdc52141578dee 0x11ba0c0c317075e 0x7c2ba86e71a82 0x71e2bd8a16830f) (w 0x2734039878b1505 0x215c15d884f0bc6 0x6c55281c7139e 0x15ec2b7856b0002)) (q (w 0x15ac37286f7003e 0x1454000801f0af6 0x15d423741c7830e 0x14520e3c01f038e) (w 0x61e0e384fb030e 0x2c1a0e3c6e71a81 0x189401e41d78952 0x11f455281d7040e))) (q (q (w 0x1b9c00f80010a32 0x1634372403d838e 0x15ac000846f007a 0x262201ec1c7003e) (w 0x71e4788859139e 0x146450a86690101 0x10ac4ea40818002 0x1bdc2b583c31242)) (q (w 0x15cc48f8b7883b7 0x2040ed88e700e6 0xc3d089b30a2a 0x37645528d39038e) (w 0x11f431182930dee 0x11bc000801f0ad6 0x8a001c187007a 0x7c2c680010a32)))))) (q (q (q (q (q (w 0x10242a040038006 0xf62308023881a 0xe0018abf0001 0xa4c37b8c410b45) (w 0x45798aeb0103 0x15ec0c14187803e 0x1cdc0404183803e 0x61c01d81830c46)) (q (w 0x1464107800102ee 0xdca01dc0030002 0x12a414986f70856 0xc0bb856b08fa) (w 0xee01d8001003e 0xec040c1d7003d 0x2064087885c8307 0x43c4274187912e))) (q (q (w 0x61c2c688791016 0x20e2087c17b02fe 0x85a0c3c82d0b1a 0x29ac0958c3d0236) (w 0x17bc043806f0522 0x2e4c0af815d1a86 0x61c27380e7063a 0x2e3456f84a9021e)) (q (w 0x11f40c180570a5e 0x5dc00f856b0002 0x202001c03b0006 0xcd429a403b8162) (w 0xd2457a40818b12 0x12a41e0800f1496 0x2bbc297843515be 0x2c401d80571b6e)))) (q (q (q (w 0x400f856b0006 0x1294053400188fa 0x404f40038dee 0x154c62c868e801f) (w 0x3c18b822d05b6 0x22cc00b885b0bfa 0x25a4000892b0756 0xc24c800112c6)) (q (w 0x42ac4003894a 0xe2548002801f 0x21aa007c4a5001d 0x19a468b40179a16) (w 0xe25280010006 0x255c219843702e1 0x7e00281c3191e 0xee32a865d191d))) (q (q (w 0x15e4ed8ba915c9 0x1afa04fc0011829 0xadc32d865f1a7e 0x1efa053c317194a) (w 0x7140e4822f1a4a 0x2f7c15b829f053a 0x3424442852f194a 0xc5c0078003014e)) (q (w 0x27c0768001013e 0x137c07680a68003 0x60078001013e 0xe0e4839f0a8d) (w 0x25e4007c67311b9 0x29e255809f8002 0x26144cd88c9079d 0x1bdc3528a03126e))))) (q (q (q (q (w 0x147c31940b18dea 0x26fc09889a2821f 0x46e000889b1af2 0x12ac00080a712d6) (w 0x13842718bfa8263 0x29c0988171862e 0x29e25280010162 0x3a058c11b013d)) (q (w 0x25ac058897902e2 0x1a94501400f8002 0x1c3c28140b18002 0x1f242fd8b7b0c52) (w 0x157c4d989c9153a 0xeec3d087a50f4e 0x13145ac838b083e 0x73401c82470d7e))) (q (q (w 0x162c4c7891b14b2 0x13ec00088bf12f2 0x5140c5801e8237 0x273c26c8b5910be) (w 0xa7c08d80051a26 0xadc32d865d0cbe 0x329447b861517be 0x226c00d8c57145e)) (q (w 0xc5c27d82a70002 0x25ac4cd80b104fa 0x29c2e1809f0002 0x1bdc0078001126e) (w 0x3e25284ab001e 0x35403b80590041 0x1eaa00fc1b3071e 0x18bc2fa402181ea)))) (q (q (q (w 0x31c42b3853b048e 0x1665ee8a011596 0x35fa04fc1d50801 0xc1c55340a78b22) (w 0x46e5cd88f68163 0x2332098c2631685 0x17440641718cd2 0x233400d88ce8307)) (q (w 0x400d8782830f 0x71e257895a8367 0x756440801b10f9 0x75e3f881d30a61) (w 0x14bc2b481a5168d 0x6c333895a83b7 0x7c6485894a83bb 0x7e6631801b11c5))) (q (q (w 0x19d40c384af1859 0xcec1b68317030e 0x2f940cd849b1986 0x66e0cc86f90eae) (w 0x66c0eac7d703a9 0x12bc0ee419b894a 0x137c0ea82c683bb 0x7560cc86f90336)) (q (w 0x75461d81dd1279 0x126c28c819b09be 0x75633388cc8337 0x28220b8c66702e1) (w 0x10242308c75085e 0x7f618d895683f7 0x4ee34d830b0275 0x80e11082270531))))))) (q (q (q (q (q (q (w 0x82e0e48a6f15d9 0x86e475801b11d1 0x1782116c4510205 0x2b8a11ac74f0f76) (w 0xb341688349023e 0xd245d642578536 0x7ac2aa890115c6 0x20ba12cc29b03de)) (q (w 0x1e8428e84d31362 0x13f414d844d19a2 0x250419f8c6884eb 0x250c13a89490b52) (w 0x2f7402c894d04b2 0x214427e8257151a 0xa6c33e887d1bae 0x27946a784af127e))) (q (q (w 0x4946dc40598d16 0x1bec4cc42578242 0x27944a1838d1292 0x12bc49f894f0d16) (w 0x19f402c82571a9e 0x2da44c6405990fa 0x21f457182b11a5a 0x96633e80590536)) (q (w 0x96408f8b771201 0x16633e829b00b2 0x8bc55e82e716ad 0xd3c1b8836d047a) (w 0x1d4095411f867e 0x9d6339894084b3 0xa0e02c88cd0b2e 0x2bfc15dc66f1299)))) (q (q (q (w 0xa0e1418059119a 0xb1e02c866f1199 0x2a8a185c2a1154d 0x34e4406805d089e) (w 0x2b143108d2702ee 0x15ac1d5887d198e 0x24fc4f28d4f115e 0x12bc6b5884b0942)) (q (w 0x19f4345894d1ac6 0xb1c31182831286 0x7fc21c8960858f 0x279c165865b141a) (w 0x24fc1c6894f067e 0x1a2c25789e51a9e 0xb1c4a482831286 0xe34511894e83ff))) (q (q (w 0x250c34589e50242 0x24f416389490506 0x12bc49f81ff022a 0x16602c88cd0576) (w 0x7fe00d8001127d 0xa6c5da89731a59 0x21b42de428398aa 0x84410a8293122e)) (q (w 0x6940d48564842b 0x233c00081868577 0x19a43e3886a858f 0x89611281a30cc6) (w 0xcce1d5844d15e1 0xd1e0d181a7140d 0x1e0a1a6c17f1955 0x12ac44d434f892e))))) (q (q (q (q (w 0x19d443e436f8cd2 0x19b444f436f86de 0x21ac503887d002e 0x69e0d181a706de) (w 0x2c3a1b7c66714b1 0x1e0a0d4c1a90346 0x99c30f438f8cce 0xdca1cbc5650abe)) (q (w 0x1e121d1c36d1376 0xec652c83af8cc6 0x128452c8667069d 0xf4e5a7836c869f) (w 0x6ce52c81b3075d 0x13142698c8308f5 0x7e43368784875f 0xfc41a784ab0f06))) (q (q (w 0x6cc0d383f707d6 0xfc41f5834f18c6 0x2e1a0d9c1a707ee 0x16444cd41f98036) (w 0x41c088879a87bf 0x1a402f879a87c3 0x6c26589a487c7 0x196c35682b087cb)) (q (w 0xfae255894e87cf 0x87c11d824710f5 0xffe1f589a287ef 0x100605f84310169) (w 0x1502201c6fb190d 0x9fc18444098bca 0x7641d587408613 0x10ae27e8332884b)))) (q (q (q (w 0x110627c844115e1 0x253a222c6631349 0x31c6474449892e 0xa0e3448282818f) (w 0x51a09fc6a1027d 0x1774355444b897a 0x422243038606 0xffc4a7844912be)) (q (w 0x1116553870087ff 0x26c41b4836d053a 0xc5c6c74449862a 0x11be2f68dd088ab) (w 0x11e61f483f309dd 0x61a23fcb310db1 0x61e46f84ab0942 0x7042a18aa90a89))) (q (q (w 0x135633681868973 0x2ee2185c30b06d5 0x135446e44e18326 0x80415e86c889ab) (w 0x138e37d80d68403 0x237426a84ab1199 0x13be47286c889ab 0xc264c883091499)) (q (w 0x127226ac66309a9 0x149a24ec281139a 0x1404529417582ea 0x13e62298a8689e3) (w 0x140e35f86310d79 0x1f7a24ec6f70939 0x63613f818d0136 0x145637386811be5)))))) (q (q (q (q (q (w 0x22a28bc3e90a2d 0x13dc39c451b8492 0x2f40c8808a89ef 0x62c441451f8172) (w 0xbc20a83a08a63 0xb9411e8b6a8a6b 0x154e2c9868e8a93 0x31ca0b1c54b02c5)) (q (w 0x128a2aac3c10866 0x2b2a2acc687076e 0x15be0e285430496 0x22742b9c26b05a9) (w 0x29522bac68703d6 0x3345cf42e585ca 0x2e7a064c0c905ca 0xbac1778a55018a))) (q (q (w 0x14bc34380c90cc2 0x15bc11740c98536 0x324009852f03d6 0xa6c06282d0819b) (w 0xad2172c687019a 0x92e0e285430496 0xb9412589c7045d 0x4c06480cd0ac2)) (q (w 0x4e14d852f0d0e 0x7241cc819f0f55 0xe5c0f783f08193 0x1a1c0648dad0aca) (w 0x336009829b0a5e 0xad4117846b1741 0xf040cf85e707e6 0x140e483990a86)))) (q (q (q (w 0x140c208854085cb 0x187c4ed85e31262 0x158402783bb0aea 0x1a1c2ac81ef10ea) (w 0xbae2978d570536 0xbac2f1837b0a81 0x14bc0d380c9019a 0x8ba064c0130536)) (q (w 0x92c15a85f7061e 0x15142a1819f073a 0xdf40e4839905ca 0x157c44e81a503de) (w 0xa6c29786870ac2 0x276c6aa40cd8026 0x1a5c30b8349019e 0x14bc6ab80c9192e))) (q (q (w 0xe82064c0cd0536 0x150c0e48c4f0ab2 0x11ac1f685f71302 0x14bc3438abd0cc2) (w 0x182406480130536 0x15641bd40c9819a 0x92c2a28033033e 0x4c14d852f038a)) (q (w 0x7bc59d8874819f 0xb9614d852f0d0e 0x15043188bdd06dd 0xfc43c1837b072e) (w 0x14bc34382e506fa 0x33c06480cd0026 0xe641e040c98982 0x15d443a804f06fa))))) (q (q (q (q (w 0x14bc06481eb0c32 0x69c06680130536 0x2e9c20480108193 0xb54177866108ca) (w 0xa6c2ad83c1009e 0x14bc50e8a0b045e 0x182c34380c9034e 0x1514576837a819b)) (q (w 0x18c45ee83b085cb 0x7bc17281c90bc6 0x14bc00980cd0aca 0x150434380c9034e) (w 0x15940f782e5189e 0x69c009852f019a 0xb92066c6870192 0x157c0f7837d0392))) (q (q (w 0x69c009852f0ac2 0x6ca175c6870192 0x1512172c2e50392 0x19840e2824b08e6) (w 0xb5459f86d30692 0x7bc43a804f0aea 0x4c14d852f05ca 0xbac34380c9034e)) (q (w 0x92c25480cc8497 0x125c064c0c905d6 0x1a1c1de84a2819b 0xc3c30585f68497) (w 0xe7415a85430016 0x14bc1bd8033189e 0x15140e4834e8067 0x33c1178a950066)))) (q (q (q (w 0x15942af82bb03d6 0x334009829b0d0e 0xce29780c90496 0x7ac63b86af0bed) (w 0x2a54234822f0cc2 0x67c1ce82b50016 0xdf40e485450a86 0x4c14d8687019e)) (q (w 0xed4297824b019a 0x4e06480330772 0x240d181a91ab5 0x33401983b50026) (w 0x36b2004c52f0192 0x155c14d84c11ba6 0x263438009034e 0x8bc0ed81eb0ae5))) (q (q (w 0x240d3829b0d0e 0xce4e381da8027 0x29545718307131a 0x240d3829b0d0e) (w 0x3360e285f28193 0x33e696898d0ea9 0x33a0cfc1111701 0x69c14d83fb138e)) (q (w 0x14bc34381ef0ad2 0x2dd406741a98012 0x76e0d38687173e 0xc1c4c683130065) (w 0x76c06281b317d6 0xa6c34380c90352 0x2e02004c009034e 0x14d42a340338232)))))))) (q (q (q (q (q (q (q (w 0x22bc00d88b0818b 0x6a65d385408233 0x126445f83df126d 0x252c00d895a83b7) (w 0x106c20a8c9883df 0x36c0758a588497 0xc5c37c839081d7 0x97c585418f831e)) (q (w 0x144a15ac2030532 0xb7215dc3e907da 0xa7c0d942d58216 0xb7615b81c90562) (w 0xce43618225143d 0x199c0fc42258cce 0xb963738b1a83f3 0x135a175c6ed1a0d))) (q (q (w 0x4541f042ef89be 0xc3e6858b6e822b 0x25921a7c22107ad 0x644071436f834e) (w 0xdee0c58d8881c7 0x72a0c0cd0b0301 0x68c02b41cb8676 0x3d607a820a80af)) (q (w 0x33a09dc3370275 0x342c31d40cf8676 0xcde37385ae8417 0x166208ec6f70239) (w 0x694620437d8dee 0xe4616b89bc834b 0xd2a11ac5c70469 0x162c314434b834e)))) (q (q (q (w 0xe761d484408733 0x19a1bcc3790bbd 0x7dc116406785ae 0x40e2c88102845b) (w 0x195c55e825b0ac1 0x2c0d943a18cfe 0x5b40df8dd48763 0x164c46043b58a5e)) (q (w 0x16dc6a943b99272 0x14041988d188777 0x254c00d8940877b 0xf7e4e889f087af) (w 0x2d221f0c0e9056d 0xc446a143f183b2 0x26bc13f83688623 0x71423d8225045e))) (q (q (w 0xadc32f829d02be 0x26c40c9820f078a 0x22ba079c0f3062a 0x2dfa112c8c10002) (w 0x19c44bd43fb894a 0x2d440f98b708813 0x237a08fc111023e 0xe6c2a244118cea)) (q (w 0x21b448b8212882b 0x1bec637441b837e 0x11a625889388883 0x12bc235c6671341) (w 0x126611d88fc88e7 0x11ac460858b08d1 0x128c67f897a8947 0x11a2251c46b0df6))))) (q (q (q (q (w 0x11ac25189870afe 0x11a2251c99d1182 0x230423584a30b22 0xf040278a9088d3) (w 0x2cfc21a80a504d6 0xfa400289108947 0xe5e2978397191e 0x265226bc3c1191d)) (q (w 0x138c23544df8df6 0x33fc2044503930e 0x128a289c46b130e 0xe5c43084a38316) (w 0x12c450186eb1532 0x1a2c15c846d08fa 0x165c28985030cf2 0x102467e85fb0a5e))) (q (q (w 0x11cc4b6898708d6 0x140e258846a8813 0x24e41d58717134d 0x10240ec84690a06) (w 0x8f415a44099182 0x27643d7836d0d3a 0xd145068a8f148e 0x21844d28a030316)) (q (w 0x102427984fd09f6 0x11cc4b6889f0822 0x47a11ec46b0d16 0x2f7414d8bab0242) (w 0x11ac44f84110cfa 0x11ac375823d11f2 0xad619e8a70823f 0x3dc3d0807b17b5)))) (q (q (q (w 0x21840bd8be30a42 0x26c441e84cd056a 0x13ec23581870536 0x19d4239896d134a) (w 0x1ee11e88f9023e 0x25ea08fc5fb1af9 0x12c449c84590ae2 0xeec37d8679130e)) (q (w 0xe14235818708da 0x8f64c9807b0cea 0x25ec29784b90769 0x24e42bb8583130e) (w 0x8f4258899d0ad6 0xe14235818708da 0x1ee4c9807b0cea 0x83a083c1071209))) (q (q (w 0x8f603d894d095e 0x253410783fb1341 0x5d211ec23d00f6 0x29d43b942b585b6) (w 0x131412183831bda 0xa6c47c8bcb056a 0x13f403d894d0cbe 0x12c137440990c2)) (q (w 0x10462ca81ed0ac6 0xb6c5df899d0a9a 0x33144c3801311f2 0x2cd4183836106b2) (w 0x102457182b119ce 0x5dc1dc847d0f0a 0x207402e8d750252 0x12a449c88c1032e)))))) (q (q (q (q (q (w 0x218427e807b129a 0x4e1fd896d0316 0x14bc01b80890a8d 0x4a458f839f0392) (w 0xde03d894d032e 0x14fc5df864d1339 0x118c67682db0a7a 0xfcc1f684bd11f2)) (q (w 0x50c1b28361184a 0x2b8c1598ce705d2 0x119c14f80d11482 0x33144c380370026) (w 0x35d4430805d09fa 0x5dc0cb818b103a 0xfec4b688c1113e 0x253425483b91272))) (q (q (w 0x1a3a009c23d00f6 0xa6c3ff40379996 0x1c843ee40898192 0x2ebc0468d33015a) (w 0xd143d78173133a 0x13f427d8861134a 0x207444f803709e6 0x13ec6628986806f)) (q (w 0xb6c47c84210112 0x20746ba817f006e 0xee449c88c1054e 0x106405d403780aa) (w 0xe0c21f82431a62 0x33443b983c90796 0x261c16583ab04ca 0x22406784fb0e02)))) (q (q (q (w 0x23e421081cb1756 0x24e434582a7113e 0x1ffc23380550772 0x290459a827f053e) (w 0xdc02f80690f0a 0x253425480130256 0x8f41fd896d00f6 0xaec0b94089907a)) (q (w 0x21840c689570136 0x26743d789a513a2 0x11f444f843f089a 0x90a046cb3512da) (w 0xf3428e8383098a 0x1a3c3ed877b0f52 0x21844ab8b9c8177 0x23405d84f309fa))) (q (q (w 0x2b8c59a808905b6 0x1e14233829f1482 0x15401b806900be 0x24e41dc80130256) (w 0x227c1fd896d0952 0x230441e807b129a 0x12ac4d04013847a 0x1ec4a68013006f)) (q (w 0x5d2044c1210027 0x20f440e8d7502fe 0x185c380408d8772 0x15a45638635166a) (w 0xb0c16081d3064e 0x2a3c34787dd0e8a 0x11e41e0803b011a 0x1a2c23e889f098a))))) (q (q (q (q (w 0x1954002896d0772 0x10944c3829d0cba 0x23e449c88c105b6 0xe7c58f403b8536) (w 0x197c5eb803b08f6 0x3dc03d894d08fa 0x845b0403b800a 0x8f403d894d0076)) (q (w 0x23e201dc3fb0026 0x27444d2408d820e 0xb6c5df899d0f5e 0x218427e817b011a) (w 0xfec4b6803b1672 0x230441e889f1272 0xdc0448013047a 0x4e03d894d0952))) (q (q (w 0x1ff201bc4a512d9 0x21841a283530932 0x2e54226851d09fa 0x131427284db133a) (w 0x195444f80f30f5e 0xc5415b89b10cb6 0x64c2a987db0f52 0x3b424b895d0026)) (q (w 0x230416d84a91272 0x268401b8519041e 0x2d4c4c3403b8956 0x33440e985fb155e) (w 0x13ec19382bf1b06 0x272401d89a50892 0x1f743e987451366 0xb6c32a865d0aa6)))) (q (q (q (w 0x4c46089b10326 0x1464076889f041e 0x26842548939006e 0xfe424b895d0956) (w 0x3b424b895d0026 0xde0c482d48027 0x253403d84a112b9 0x4c4a6846b0026)) (q (w 0xee18d8c9a8027 0x202044c25d0531 0x125c0ea408183ce 0x61c46e88df058e) (w 0xa3c111408d89aa 0x32620c81588177 0x3ce1178abd0e21 0x84c10c804303e9))) (q (q (w 0xc9c4ab8dba820f 0xc5c1b9836d1646 0x199c49e41438d86 0x2b1c14e813e82eb) (w 0x61e3328952827f 0x12a449e866714b5 0x118421680a28397 0x17c05e80b5081e)) (q (w 0xa7c3f740a3812a 0x4ac07280a2816b 0xd6c05a83e30f36 0x1bec0e5818b06ba) (w 0x5844268881151e 0x4c25587ca8397 0x65c4408a2b0dea 0x2f4207808a83ab))))))) (q (q (q (q (q (q (w 0x152413481f58e3e 0x7d2109c98d0626 0x4a0fac21f04fe 0x3b449e86f50cda) (w 0x257c69c8c0e8447 0x84c193822314ae 0x22040cb80d907c6 0x5ec076893d099a)) (q (w 0x254407481cb10a6 0x75425780e51062 0xc5c37a836c8397 0xdb4058837083ab) (w 0x8ac55340b18df6 0x172c1ea8213893a 0x84a111c199062e 0x2fea109c293062e))) (q (q (w 0x5dc192423d9462 0xdcc0c58d3912be 0xdac190822312a2 0x8f426288810426) (w 0x3002147c3170dee 0x19c44a942bf9422 0x83c1c0893d0583 0xa3e4408223051e)) (q (w 0xa3c161c6630025 0x289422784f0858f 0x12c41dd88eb1252 0x134c163895b0882) (w 0x299c4298831101e 0x29840bb8193032e 0xa3c00988811442 0x16240948370858f)))) (q (q (q (w 0x11644ba826704d6 0x12bc25885b7041e 0x198c4ad41298526 0x2634189812904cf) (w 0x4c16383071102 0x1bec1334129851e 0x4a6094828f0026 0x45626081151355)) (q (w 0x232133c7af0119 0xa3c04642c7931a 0xc86436808c851f 0xada1acc3170119) (w 0xd044ab898d038a 0x1ea41fa84f68773 0xf2634787db0ef6 0xada171c32b05c5))) (q (q (w 0x25321eac52d08ee 0x136c09c43f5899a 0x1bec12b89988273 0x19b403d42578cfa) (w 0x1a2c52e83f98036 0x4140d943fb93be 0x339c06c81b28813 0x257403d894c881f)) (q (w 0xc5c10983728833 0x110627d8cc88843 0x1126000801b1291 0x1026298837b0811) (w 0x267222cc2b7037a 0x266c4ac84490cc6 0x199c4a4446987f6 0xada235c99b0926))))) (q (q (q (q (w 0xc5c61c89f717ea 0xfec235846888e7 0x1cc6b24469926a 0x11de334808c88d7) (w 0x5be0b7843b02d5 0x253a185c30b0d21 0x17b4030443b8cce 0xcd4696833b154e)) (q (w 0x198c49c406187d2 0xcee0cd84ad066b 0x232249c66f0119 0x12b618b84998cea) (w 0x19a40468c570669 0x23219ac667124e 0xc5c11e44d58302 0xf8227bc6f70302))) (q (q (w 0x134c41741c38386 0xb0c04645038996 0x144e333893e8587 0x1174237859f00c1) (w 0x315c6ca4061867e 0x5540e685eb00c2 0x13dc5f5811d06d6 0x310c61f84210426)) (q (w 0x5c37b8181062e 0x11a4046829b0586 0x2542030c3350676 0xa041b5415583fe) (w 0x12ac250821a8303 0x5b431f83b483ff 0x23a20b6c5970a5e 0x12ac0ff88f90cda)))) (q (q (q (w 0x16446588bf083ff 0x14bc18f85fb089a 0x21dc0d8431f8b2e 0x2a743e4831e8363) (w 0x126218fc7f10fe6 0x7fc25580590012 0xcd6257896c83ff 0x6c219dc01b12a1)) (q (w 0x6c632e88ab091e 0x19e46d486d1059a 0x11762d28bdd03ce 0x19e416681b10595) (w 0x2020d8c5a503ce 0x197412680818246 0x11741358b3f1156 0x6c625881b10b4a))) (q (q (w 0x6c43bf85a50101 0x6ca040c5a503ce 0x23a20d8c0f101be 0x23e4336824d8956) (w 0x28e2040c9f90102 0x19c4477426b960a 0x1db2126c24d03fe 0xcfc01d42cd8fd6)) (q (w 0x2b84695898c8077 0x19b420c445d8536 0x123e4d9891c88df 0x250400d866f12f5) (w 0x128433984ab12a6 0x1174207449983fe 0x23414d81a7033e 0x93404081ff0932)))))) (q (q (q (q (q (w 0x7fe339808c8103 0x2502126c44b02b1 0x238a22ec66d0cd6 0x20224cc4dd09d2) (w 0x20604086fb01ae 0xfac25083f912bd 0x14bc25c816c81af 0xeb4243416d8b4a)) (q (w 0x6fc1ea43eb8202 0xeec0b6845c87ab 0x27e44a686790d2a 0x27e44a684930b4a) (w 0x27e4237416d8956 0x5b6250816d08da 0x12bc237c4ab127d 0x24fa25cc66d0927))) (q (q (w 0x12ac25784a10676 0xcd625c83350677 0x12e600d800f10a1 0x1404198817b181d) (w 0x19cc69e808c89bb 0x1bd467f816d098a 0x12e40c5814289d3 0x1e844d989c9142a)) (q (w 0x49443441438716 0x11cc34b856709ef 0x20418b814301ae 0x12c4250833502da) (w 0x7fc37a8cff11e6 0x33fc6b3894109d2 0x253443e86f511e6 0x1a2c2558d4f13ca)))) (q (q (q (w 0x6c67f82c08287 0x50c23684190dea 0x128c42941438942 0x1ecc06b83971566) (w 0x254c297859719fa 0x138c4ac844d0ce2 0x146404082b90cf2 0x132c0b684b10d4a)) (q (w 0xcd425584a1127a 0x128e5d28a2a83ff 0x295a271c4ab08b9 0x138c0a144a38946) (w 0xf405c818289c7 0x22bc6b3831f1212 0x1db421a804b0496 0x35c1cb89110cda))) (q (q (w 0x16043758005152e 0x33f42018cff0bf6 0x7fc271852f0b2e 0x5b404082b90cf2) (w 0x1a9425083350a32 0xf625584b10286 0x50c01e866d13bd 0x206158808c807b)) (q (w 0x2e625084ab07ad 0x22a005c00b03c1 0x2de05e80b7047e 0x5600a80110761) (w 0x2a06bc6011a31 0x1324664400b8022 0x12ec00a401189ea 0x1a5c37185670d7a))))) (q (q (q (q (w 0x18b420283928287 0x16443bc87c90b66 0x32720b6c27708a2 0xc5404640bb8176) (w 0x19141fb85428307 0xf464385a90ca2 0xf0c0078cba83c3 0x7fe1fd85331182)) (q (w 0x23040ff84a10231 0x10bc58989668233 0x178c24e864d0c8e 0x46445a85a90852) (w 0xf0c37d88671182 0x32ea059c0b307f6 0xf445b878f071a 0x2cc45e84af1166))) (q (q (w 0x13f41ee86dc8233 0x12ac45741ff89e6 0x291c0c583d2847f 0x21142ff83450dd6) (w 0x219c27984fd03fe 0x230c37584af1166 0x2c043c741198232 0x6c46084cb0232)) (q (w 0x2cc45e803d116e 0x32ec11f84af1166 0x4662fe83bc8167 0x22bc0ffc0b31965) (w 0x7fc3318224847f 0x92e1d7808c83ff 0x232158c6670449 0x94c245431597d6)))) (q (q (q (w 0xc7e251808c84a7 0xcd61b88ac106d9 0x22fa1c9c52b0119 0x39404640b38166) (w 0xa7e14f808c81cb 0x2415882db11d1 0x1a3c0b8890b06de 0xac600086a50cce)) (q (w 0x11f4345818f0965 0x2854428817110fa 0x26cc1e186670002 0x2bf21cbc2b10fa6) (w 0x2fe42f7849905de 0x1b9c61c867f0c7a 0xe5c4a78df113ee 0x21f40b8890b062e))) (q (q (w 0xcd20b8c6670002 0x47448542ef8dee 0xe044854317924e 0x28544284381811a) (w 0x1bdc5fe8891129e 0x241a1cbc01b10fa 0xb6c046822508d6 0x6c43e86a505b2)) (q (w 0x21f4235890a844b 0xb6600084770036 0x2320dbc1b70119 0xabc04643af9362) (w 0xace159808c855f 0x232183c3070119 0x3b404643138626 0xade15b808c81db))))))))) (q (q (q (q (q (q (q (q (w 0x23206cc0d90119 0x6f404640e981d2 0xa6e14d808c837b 0x232155c2ab0119) (w 0x6fc046429d853a 0x7160e2808c837f 0x73a0e4c1c90119 0xa9c0e841cf854e)) (q (w 0xc8e191808c83a3 0x2321d8ca730119 0xc3404643d39596 0xf5e3f6808c861b) (w 0x232012c0250119 0x2b8c04643dd9646 0x101659e808c87ef 0x232214c7ab0119))) (q (q (w 0x14b4046442f9456 0x1146537808c886b 0x23223bcc130119 0x2fdc046422b8456) (w 0x128e5eb808c8933 0x232271cc550119 0x295404644e9987e 0x14ae608808c89eb)) (q (w 0x232296c9f70119 0x14140464533990a 0x14d6547808c8a0b 0x23229fcc510119) (w 0x34dc04645459a5e 0x153656c808c8a93 0x2322abcd150119 0x2404046430f861e)))) (q (q (q (w 0x156e503808c8ab3 0x2322b3cae90119 0x38404640d181a2 0x15be439808c81c3) (w 0x2321bac3750119 0x1304046420f841e 0x15c62e5808c8983 0x2321f7c3ef0119)) (q (w 0xf1404642ad855a 0x15ce6dc808c878b 0x232209c4130119 0x2ed404645759696) (w 0x16065db808c8afb 0x2322c1ccb70119 0x3bc0464589969a 0x162e5ef808c81df))) (q (q (w 0x2322cbcbfd0119 0x2d6c046420b8416 0x37606e808c8b33 0x23213ec27d0119) (w 0x1bc4046436f86de 0x15b62b6808c8b3b 0x2322cfc90d0119 0x1854046454f8a9e)) (q (w 0x16a653f808c8b4b 0x2322d5cca50119 0x55c04645af9952 0x15e02b808c82af) (w 0x232001c0030119 0x85404640f581ea 0xa0e141808c842b 0x2321a3c3470119))))) (q (q (q (q (w 0x115404642438486 0xf9e1f3808c88ab 0x2322e3ca410119 0x63c04640cf819e) (w 0x336066808c831f 0x2321dac3b50119 0x8404642dd85ba 0x26004808c8043)) (q (w 0x23220dc41b0119 0x31f404640138026 0xf861f0808c8b97 0x23208ac1150119) (w 0x1084046445988b2 0x88e111808c8843 0x232058c0b10119 0x4a404641cb8396))) (q (q (w 0x4fe09f808c8253 0x2321dcc3b90119 0x70c04641d583aa 0x103e207808c8387) (w 0x232109c2130119 0x2d4046423d847a 0xf561ea808c816b 0x23215fc2bf0119)) (q (w 0x95c046446b88d6 0x11ce239808c84af 0x2320f0c2a703c1 0xf44a1408d872e) (w 0x274450f42a79296 0x268a1cbc93d10a2 0x159a08dc95b0236 0x139400a454d8a9a)))) (q (q (q (w 0x50c36d44db89b6 0x289434b8df10c7a 0x50e37a888112be 0x1396000801b10a1) (w 0x1776428801b10a5 0x177e153801b12a9 0x178634f829d0cc1 0x146a0c6c18d058d)) (q (w 0x14bc00182b70306 0x12a43528a930b82 0x2964023851e8a37 0xc043805304f6) (w 0x305c12483bf05ce 0x15142cd82b308a2 0x2a4c44d851b06ea 0x202424b84a90d4a))) (q (q (w 0x25e4228854280a7 0xb1a124c66f0cd6 0x13cc27e885f19be 0x26cc55784811346) (w 0x19bc44d83c70ee6 0x134021812a84f7 0x17ec56a856902ee 0x1743bb862b0d4e)) (q (w 0x217a026c44d04ee 0x13440d80371912 0x1dcc3bd89b30f9a 0x25e400488f70a5e) (w 0x2fa026c66f0cd6 0x1e8429281771816 0x3fc27e84831366 0x206c02a803710be)))))) (q (q (q (q (q (w 0xe9c02685b3079a 0x151c52c838304f6 0xa7c1738d8f0006 0xacc2e582b70caa) (w 0x11340da86a500a6 0x1294230899b12d6 0x252c4f2856b0952 0x2447b852f0cda)) (q (w 0x25e42cd88bf0cde 0x1dc0b6404d8cd6 0x1e04390875f015e 0x176c1d487ad0f4e) (w 0x5fc56d8b6d0a4e 0xdc40d827700ba 0x217c37980e114b2 0x136c25e883b1a46))) (q (q (w 0x72429e8ced098a 0x166c47b88bf009a 0x25e448d898f0012 0x25ac22681b50cd6) (w 0x15ac25a899b094a 0x19b44a589e51012 0x83c2e0404d8cde 0x1294254866f009a)) (q (w 0x922026c66d1296 0x1a940df83d51b1e 0x252c33589790cde 0x62442f40538cda) (w 0x206c27e80f70256 0x32fc4d38cb900aa 0x1edc3bd8ab50796 0xeac2bb844d1846)))) (q (q (q (w 0x14c228841480ab 0x19b44a5866f037e 0x23da029c66b12f2 0xe3402a89a30a9e) (w 0x15633589790cde 0x1f941868ce10d55 0x189c4d187c50c2e 0xbdc02885fb059a)) (q (w 0x197c23385ab06fe 0x174c20b847b0ca6 0xe6c07a889b0a82 0x121403a89ee80ef) (w 0xd942ab89b3195a 0x10cc1e386dd0ee6 0x2e9c1d3826304ca 0xe842af80510ac2))) (q (q (w 0x8bc68786170d3a 0x363c12481c50556 0x7ec1c180f51136 0x11340ed80771302) (w 0x1784352866d1296 0x2614297867f0cde 0x266c4b588bf00aa 0x1fea070c66b12f2)) (q (w 0xb7415b8051038a 0x11d423885e101c2 0x1a9444d80771302 0x12a40ed844d0cde) (w 0x19fc33589790a5e 0x25ac45f8055130a 0x27944a581b5094a 0xb1a028c99b0cda))))) (q (q (q (q (w 0xa7c52c80779a4a 0xe7c29e82b3056e 0x38633f852f1136 0x11e203bc67f00ed) (w 0x2964233847b075e 0xc2a382ab00ee 0x14bc352889b1b1e 0x71414e822e8007)) (q (w 0xb7415b80811a4a 0x226c02680e10006 0x19ac4bc852f0cde 0x25ac02a89850cfe) (w 0x27944a581b5094a 0x217a001c99b0cda 0x348c027804b13e6 0x7b441d8145165e))) (q (q (w 0x11ec11784c509b6 0x2042e3865f053a 0x19b44a5889b05ba 0x25e400488f70a5e) (w 0x151a026c66f0cd6 0x197c155847b082e 0xd8413740778736 0x13c025812b0686)) (q (w 0x185c0f68b2f1b7e 0xb1a025c3e9044e 0x1b3c0b940e19136 0x217c379818b148e) (w 0x92c26d883b1a46 0x98c132847b1a1e 0x29642b4846704b6 0x8430b804b0782)))) (q (q (q (w 0x334026807701c2 0xc1f483ed0736 0x12a444d859b117e 0x12944b581b5092e) (w 0x23dc297866d1296 0x19bc33589790012 0x14c02840038cfe 0x317412c40038006)) (q (w 0x22c40482810316 0xba409a813d045e 0x296444d86f301a2 0x7241cd84710013) (w 0x17ec34689330822 0x269c36285d3130a 0x1f944d989c90d56 0x13ec14687a30f42))) (q (q (w 0xb1c13382811346 0x83c1dc818b0626 0x146433589791136 0x19bc51789e5036a) (w 0xbdc336894b0952 0x21c2010c83b09a6 0xb2c025c9790982 0xfdc4d08d2d0cd6)) (q (w 0x23dc0e9829b09d2 0x22fc2bf8c230aa2 0x1ed41d5889b041e 0x102c404404d8f2a) (w 0x3fc21540538976 0x5dc15f88511292 0x12c41b98aa5124e 0x16437a894311d2))))))) (q (q (q (q (q (q (w 0x24fc1ac887d007a 0xdbc55c408b8ae2 0x1f544a1808d0562 0x1e843d283ab1366) (w 0x3fc2278cbd15e2 0x11ac485408d89fa 0x2144406808d124e 0x21f40bb818b032e)) (q (w 0x22c4a58571127e 0x1a542d784988117 0x2361ac86f50b76 0x24f404682d91295) (w 0x108404588e8811b 0x23414986f709aa 0x242a045c93d10fa 0xb6c2a9408d9716))) (q (q (w 0x19944a085a9115e 0x21f418b808d0cae 0x15a046c6f706b2 0x1404290870b098a) (w 0x168c428894f0432 0x16e40bb807314ca 0x84c21081570b2e 0xd6443e82db0122)) (q (w 0x74c3ae40578dee 0xd6452183270b46 0x1f6c3d480570dee 0x1314636852080af) (w 0x24fc0bb818b0a0a 0x88c210853f047a 0x47402b87db0f52 0xd6443e86f7011a)))) (q (q (q (w 0x1e5c50c839280af 0x21f442885330316 0x23648e8d0080e7 0x24f428c818b1432) (w 0x24f428c808c8123 0x238c22b80b6811b 0xc9c0b9813f0576 0x2542e881d30eba)) (q (w 0x3a42ac8a7b076e 0x1c40488149011a 0x21440c586c310fa 0x37ac4a183590a32) (w 0x8942c7868f0fa6 0x22c457893d1296 0x13141f386be811b 0x335428e8a190ba6))) (q (q (w 0x20345d884530f2e 0x1f643d487c9011a 0x8942c7868f0fb6 0x24f44a486f51296) (w 0x127c04588af06b2 0xdb41ee8088811b 0x22c04689c106e6 0x127c0c5887d06b2)) (q (w 0x198c153408990a2 0x2534048cb25011b 0x163c34740b79292 0x33637a894b044a) (w 0x26cc3d087d300e6 0x2dc0458089115e 0x22624f893d1292 0x22c03980cd115d))))) (q (q (q (q (w 0x198c4a64073927a 0x1fd43ea87a900e6 0x127c4a480890fe2 0xf0c4ff83c313ca) (w 0x21440c7893f09f6 0x24f2039c87d13a2 0x1b82039c073093e 0x252a044c6d706be)) (q (w 0x65c13340b78cc6 0x3fc27e8a04819b 0x62c33980b081a3 0x100c4a0887d068a) (w 0x13f424940e18cee 0x38442880ff19e2 0x23a461187b7156a 0x15fc49e80590756))) (q (q (w 0xf44a188af07f6 0x1ee00d807a81c3 0x45208ec6550565 0x256c344889b019e) (w 0xa0a08ac8f707f2 0x15f414d8a3d080a 0x2f3209ec6891136 0x1b9c01d4115822a)) (q (w 0x4fe13e895c8077 0x6d20a2c4a5041d 0x55e1ac895d0cc6 0x5b613f819706d1) (w 0x34ca0c0c6ed0301 0x163c10287050fb2 0x9dc494805d05b6 0x256414786a283f7)))) (q (q (q (w 0x3b415b81ab03f6 0x7d4331813e83f7 0x65c1f1809702da 0x12a40da81fb101e) (w 0xa743cd88eb045e 0x171c27a81c9038a 0x3b444082b70102 0x4fe0ab81451162)) (q (w 0x1bdc19a81fd1329 0x254c3388d4e828b 0x7ee3368d4e82af 0x2f9c08341fd92b6) (w 0x353c2d882c0820f 0x256c0fe895d0dea 0x5ec5f486b8840b 0x2a1431388310ba6))) (q (q (w 0x1fd413887c90f52 0x113466d8b290fe6 0xf44aa85770bfa 0x34e425889290c9e) (w 0xcc40e389510cee 0x220437a8aa510a6 0x814512867d11d6 0x365c0e8422392b6)) (q (w 0x259c1c381a5020e 0x12ac19a82930b6e 0x2a9411189590252 0xf444086f50962) (w 0x256c10286770cfa 0x41c0fd895c820f 0x114c4ac410792b6 0x134c33784f10252)))))) (q (q (q (q (q (w 0x12ac4b381568253 0x257411184b112b2 0x20c440788530252 0x5dc0c981970316) (w 0x19f451288eb020e 0x71c4a8895b040a 0x254c2f181e0820f 0x1bd4083828f0ce6)) (q (w 0x9dc594412992b6 0x55e2bc85fd08a6 0x25440ab812912b1 0x41c45886c3038e) (w 0x4a64ad803d12aa 0xcc40948197101d 0x4a60e389510a02 0x4844a986730ae5))) (q (q (w 0x23ac33e8cb5024a 0x2c62090c95b0252 0x203c52e844f04ee 0x25642bc85fd032e) (w 0xf44aa85010242 0x22c40e3895112b6 0x50a090c177020e 0x353c52d85bf095a)) (q (w 0x257c083803d14c6 0x43c4ae812112b6 0x2574090895f144a 0x43e0fe895b1102) (w 0x43e087818b10a5 0x48619180e50101 0xf7412e8203045d 0xa3c1ac81cb06e6)))) (q (q (q (w 0x220418786f503aa 0x41e4ad810f020e 0x19ac49e813f12a5 0x41e083895d0cda) (w 0x41c33a8d4f12b5 0x43e2b58218820f 0x4a62e5811d08fd 0x4fe083813f02e9)) (q (w 0x2a0a1ca430615 0x268a005c46708ca 0x33c16541759736 0x13ec2fe89fa838f) (w 0xc740ca80f08397 0x7fc66c40f189ce 0x4aa059c23f0166 0xf820e8c05f0226))) (q (q (w 0x33c44ad41d58392 0x12bc0f741e1926e 0x7ee25286690936 0xdb41ee80ed072d) (w 0x5c2b8818f0b06 0x1be424d819903ba 0x24920c7c1fb06b2 0x164c059856b0ada)) (q (w 0x6f415b41dd924e 0x7f60cd88f683f7 0x3a0c4c1890145 0x106a038c06f00e2) (w 0xec42cd8321159e 0xfd441e41ff8b36 0x6c4af42058a06 0x114c4474223929e))))) (q (q (q (q (w 0x8fe1e789e8844b 0x9261f483f309d5 0x4fe083813f030d 0x14142394187892e) (w 0x96633680128497 0x60c15b425d86b2 0x9be1ac808084c7 0x4fc0c3849b0a25)) (q (w 0x61c250896a830f 0x30e20c3c13f0936 0x9ee1ac852d082e 0xb0a13fc5cb0db1) (w 0x1974040428f86b2 0x98e07282628563 0x5ca0e1c3130385 0xace04a80a306ba))) (q (q (w 0x13d2084c18b0211 0x138a15fc359024a 0x1bdc21042c19a5a 0x217426e899e859b) (w 0xb7216cc8f51072 0x65c15942e783a2 0x36414f826e8567 0xabc29c86be85d3)) (q (w 0x123414e82f305e2 0xd7452f816b0912 0x44c05180950566 0xba41ac81d50366) (w 0xabe00b8197059a 0xc545ec8bb3081d 0x7d2178c29b07a6 0x17c0518355012e)))) (q (q (q (w 0x93204bc197000a 0x9401683c50212 0x64c072878305ba 0x4ac5d88c1a849b) (w 0x1cfc126811303a2 0x6ac16d85530fba 0x166449388e9053a 0xfbc07281930242)) (q (w 0xba41ac80b304fa 0x1dec24a8c48849b 0x1f6c3b384ff0e7e 0x154c1e48bbf0fba) (w 0x55a179c44d05b6 0x214419389430a02 0xa6c29584e30066 0x5fc02e82f311d2))) (q (q (w 0x251401c880d1762 0x33c17840339292 0x25e52f8369012e 0x33e280817b177d) (w 0xacc15784f30341 0x1ea406788510a66 0x23a416d85530fb6 0x146411085a50582)) (q (w 0x20bc08980170166 0x125c4938949089a 0x65c04b40cf8156 0x253c4178033019e) (w 0xa40898497124e 0x5c1ac80b30a32 0x198c0098667049a 0x242a019c13f030e)))))))) (q (q (q (q (q (q (w 0x6cc15b81c9092e 0xd6409f80330ab2 0x199c331801305d2 0x23a422782b48067) (w 0x5dc49382bf101a 0xb3411e84c5032e 0x61c0ee80330dee 0xd6424b80170166)) (q (w 0x127c09f86630026 0x92a019c667027e 0x1ec457e851509ee 0x1b9c296869704f6) (w 0x125c01986810a0a 0x198c0098359002e 0x5e0c38519027e 0xce00b820b0585))) (q (q (w 0x4c28c820f0701 0x25e00b81870cc6 0x3940c181930a99 0x131428c8701040a) (w 0x3be07280ee819f 0x7ec0d981131aed 0x2e5a0abc2e906b2 0x5ec1de890b06de)) (q (w 0x25244178851089a 0x7a42de41a1929e 0x21940db83b10422 0x28b20eec063034e) (w 0x83c3338a290342 0x151448541a18a32 0x64c0c582bf0342 0x1464107849f06b2)))) (q (q (q (w 0x68607281a08417 0x93a11ec3211215 0x6dc2f88435018a 0xd640d3886503ba) (w 0x31411e8916818b 0x6cc08982830342 0x127c105815701d2 0x69c28c820f05d2)) (q (w 0xcc04b82c30d16 0x5e0c3813f002e 0x61c28c820f08b9 0x298409882c68067) (w 0x85426e885f0316 0x305c41d88f703fe 0x12844d18701027a 0xcc1ba81bf04c6))) (q (q (w 0x127c0d385190d4a 0xce09f8187002e 0x31442f817b0231 0x245c13181b31076) (w 0xc840df81d5130a 0xba41ac81a706de 0x24dc2268519041e 0x4f447b8bcd1336)) (q (w 0x4c250894b1346 0x127c28c820f0066 0xce09f8187002e 0x133441d819301dd) (w 0x146410784a11296 0x12840674097898a 0x5c09f8033012e 0xce0c38519041e))))) (q (q (q (q (w 0x45204bc67b0775 0x862062c4cd09ba 0xdd40df85ad182e 0x25c4a58bcd019f) (w 0x5c09f80330526 0xce0c38519041e 0x62c41d80c510bd 0x1bdc10982cd150a)) (q (w 0xe946d740979136 0xa7402284910a2e 0xb9c09581c50cbe 0x394131859f0242) (w 0x44c28c80c51076 0x252c0ea82e914b2 0x3be42f89a3092e 0x3bc0c980c51075))) (q (q (w 0x268c24b894b10be 0x180c03c8234818b 0x17466a8b19015e 0x1e6226827702fe) (w 0xabc04a80530055 0x206c0e8805f0a6a 0x27243e485cf00f2 0x1eb43d087a70e42)) (q (w 0x143c285851d07fa 0x25e444d851909e6 0x58423b818b0d4a 0xae41d8937089a) (w 0x1dc2029c2b30a69 0x1c841d980ad0126 0x1eb430085fd0c06 0x1742938cdd1542)))) (q (q (q (w 0x14c40d827702fe 0x146441d84cd0056 0x58408980391136 0x127c49b899b089a) (w 0xae0c38017027e 0x143c2858c671a91 0xe4c1f3803f02e6 0xac07283b90212)) (q (w 0x3140c5849f03b6 0xba452c8113012e 0x226c01980b3030e 0x252c4bc81d51346) (w 0xae00b813f092e 0xdcc1b6829d1375 0x64c13183af0067 0x14e24b8b828073))) (q (q (w 0x4fc015805f8026 0x12a45c1402b802e 0x17a049c93700f3 0x5c09f802b06b2) (w 0x125c338894a8057 0x128400b802b027e 0x1284029402b827e 0x4fc1ac801300a7)) (q (w 0x14c09f405f802e 0x37c42844053802e 0x2f3402980131406 0x125c4a5889b0d86) (w 0x5c015805f0942 0x14b40094017827e 0xb22015c4c50996 0x123c095405383aa)))))) (q (q (q (q (q (w 0x12cc28e80650f42 0x5c23e846d0056 0x261469284da8057 0x1e841c18cd108f6) (w 0x266c2c8851d153e 0x57c4d7824280bf 0x279402e805f098a 0x1b84279802b1296)) (q (w 0x9844cd870108a6 0xda40b682811816 0x226c117801712d6 0x5d2015c19301ca) (w 0x17e01583430682 0xa6c0e2822f11ee 0x196c32e865f053a 0x98c01c8a590caa))) (q (q (w 0x3740ea8017075e 0x256352889b024e 0xa740e2805f045d 0x162c158865b0cbe) (w 0x60c1d782630072 0x28bc47b889b04fa 0x217a02fc0171296 0x1c044e8828110ca)) (q (w 0xb4a04bc89b1346 0x206c13b822500ba 0xce44cd81db02da 0x7dc44d80970dda) (w 0x134c3528519126e 0x2be0f68568815b 0x17ec4c2867f0a5e 0x2db466e83a70756)))) (q (q (q (w 0x17441d84d302fe 0x114c04a82770b22 0x6fc13c8da0812b 0x2d452c80950166) (w 0x206c164801703aa 0x266c44d833902da 0x8bc19c81810126 0xce401540939136)) (q (w 0x29643528039012e 0x226c11781d5016a 0x13d447b82b10b16 0x20432f865b002e) (w 0xaec37981728057 0x5c23e818d0176 0xb1c04d83070306 0x62c44d842f0e02))) (q (q (w 0x3d4004409586b2 0x116c22f86410016 0x28bc25482d5012a 0x1c04067866d1296) (w 0x146440d8c0b085e 0x226c18389570316 0x82004c3591342 0x252c2548937089e)) (q (w 0x2e1ac89a10306 0x12a449b8cd30205 0x2a743e4866b12f2 0x1e943d388f70e7e) (w 0x114c1b387ad0f42 0x266c38080b309f2 0x19b44a5800b041e 0xb1c00b84fb0a32))))) (q (q (q (w 0x20ec26989a31136 0x2e1ac89a10306 0x268400580090591 0x2962004c3590626) (w 0x1bcc16a8d010b8e 0x2c1fc8a2e8017 0x146414b88650386 0x226c00b847d0316)) (q (w 0xb5416e800e8043 0x7bc517820f0952 0x14d401087010036 0x11f40c585191136) (w 0x15a2010c009002e 0xe9c432822f04b6 0x2a8c4c281c50bf6 0x1741c6800f1632))) (q (w 0x12a40bf859104ee 0xa7422980b313ca 0x9bc4cd820f1076 0x51400d81ef04fa) (w 0xadc23e818b1136 0x13ec28c82b10b16 0x8440d80171346 0x43)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,77078171666484083920183416),(3,963870386419851397),(4,76775939981857261332734004),(5,337597330710354102399237206691150690189364),(7,9335079439123485098071),(8,3579078225696647258134),(9,16912449588),(10,14631420108),(11,704564),(13,16979255381),(15,126034243265919892595023877),(16,5152358511947740198134137072918580),(17,1044961022799651021),(18,103363288014900),(20,67),(21,2765604140488094284731776689644236031681527849),(25,9445579740886601039924),(26,9408979023553701060770),(27,87421107708039),(28,140750106107956),(29,140204712583341),(30,2040039),(37,9150409302312928182324),(38,56995680911521492025537443190199099444),(40,631424382291842130070429737080),(41,9150431810415796092980),(42,41209069975475014272602355414034096169),(43,626470505481358977810775334964),(44,136903426236500),(47,41210713095783777810073622642321424425),(48,824225259779063860),(51,421967749017621098016838501415330152333316),(54,76171182104311845520310405),(56,9335079439119793856599),(57,626470203249904077452016541748),(59,567044850160748709691912257588),(60,136352931750008),(61,8322211925),(64,103366039601204),(68,9408965512754617893025),(69,76472454251962476251480116),(70,116556621987924),(71,389300641935232441916208542080267184160785),(72,115460237764710218771185748),(73,42374172868747575231232029870164222004),(76,628947897750361596845895303334),(79,2150098843603716459575852614696964),(81,4868332962466785707419261637632135),(82,609136323133382041685091147919),(83,111225344864155832655675433),(86,1575591009912902450032508713281837091161997009793417773085),(87,74357719596934552016511111),(88,9187564020682030579764),(89,1376296),(90,12617670708),(91,136353669947476),(92,139104932888676),(96,4868332968210068866360782064042120),(97,1878015339741216787),(99,609136625549358428175966994583),(100,66800715545543184231907476),(102,1148550407003447348),(104,255046177048793809618980880415),(107,314470925711982435748956061728),(108,10000425012),(111,66498779238544706425299091),(112,77078208564466489413140564),(113,990895282651799685),(114,10537312308),(116,10000310324),(117,1117009815576559736),(118,14295408692),(120,1139527814250373253),(121,631419243840500862888850063522),(131,14362280022),(135,792726454156722281),(139,9445881521099398504638),(141,9372062999811999383672),(142,135800693096500),(143,4847810366198719481694669007994928),(148,42540468473834888141138846391588749364),(155,14647106643980540108804),(156,66196547783641049131622548),(157,1139513522008613011),(161,633899657944387576351117729954),(162,1139543207748829343),(168,240188175866838092727716053004),(170,1139533865389334624),(177,487305287043602413890328299680920874065986),(180,544751350430150354575589302420),(183,7637807818416556556438),(184,76473081031380084468555831),(193,12684861492),(196,594278926082371301625245606023),(199,16980385847),(205,16980385975),(206,140204444623017),(207,127005875388551),(210,1153060604640288928),(211,163),(212,71335183677961896652873934),(216,544757999522158235036050137222),(217,9798992004),(218,14295171158),(219,95119098552372),(222,92919806599220),(223,125905424130100),(225,11610923060),(226,125905692565556),(227,8449433035761121411124),(228,125905155432500),(229,38387564200849228763422752),(230,1026915284316102788),(231,1026913085091250229),(234,125906698936372),(235,1724970473886646375),(237,1117024662406365289),(240,846825948168123464490605592598),(247,1139547059529613432),(248,136354744402004),(249,1035923583082487942),(250,472945991415284149890908749956),(252,16643711061),(253,846769648611401780),(254,1139547060267057206),(256,520000640667161553663090387956015116247048),(257,1080966726785761424),(258,1135023664799686749),(259,1148557008704086178),(262,20771479613851007288923743741341335581),(263,123159597883444),(269,1139528367697477686),(270,1806001728584532012),(273,1144053407936053374),(274,12987016787981905403921),(276,311994441502579288907440308268),(277,1026924081684217908),(278,4103783616181501405210663050946293773055107089),(279,102266259734690),(282,37480722248663321169739820),(283,37480611392548597034950684),(284,111225344837124888237309997),(287,38387822500305555774226519),(292,1008927826794635420),(293,77078356160944770452193332),(297,500914421603254820500600752907684732526598),(299,1121528810648649780),(300,16912130100),(302,12684271668),(307,1148550407003570228),(309,11601929385437355783842170190130058251726380957737),(311,139100167503924),(314,125358553333813),(317,140204712763444),(318,139102516387892),(319,633902378211985178799264399412),(323,9150296695277598728215),(324,51512777764949918573015996796525535263),(326,12987079838376689066064),(327,12684566580),(333,12282388532),(334,12550823988),(335,12013690932),(339,116556286443604),(341,103915862663220),(342,9408852890872995545140),(344,124807187431476),(347,103365100077108),(353,16912425012),(355,103915527094324),(356,136354743689336),(357,104465886920854),(358,1139543207748829236),(364,628946082221476554740062756956),(366,1031427678694064180),(369,15385156547615750807578),(370,140204712779959),(373,140203907473567),(375,1139543209627893920),(378,9445881522747994783951),(385,14020088508101261893661),(386,37480611392548597035008028),(387,12685107252),(388,9445557213542279782545),(392,76473782525628771802038429),(393,12684992564),(399,9445881472715450359860),(402,7047228246642347704352),(406,1720444882952609823),(409,279805582297442755326731616278),(411,1148557009375518882),(412,140200551743650),(413,16980582496),(419,14295523380),(420,1148522920622260386),(421,633902377990552182424838856854),(422,12986944728737324965905),(423,95117487751301),(424,631424986754742959874925396127),(425,9408965512752537133215),(427,4685968447312595968073),(428,16980090932),(443,1008928926440464542),(444,14648255077280829923332),(445,92919404068999),(446,1139543211641258146),(450,6235476935654773530676),(451,1144019320927789214),(453,106390158108042179981795401),(454,4685981958111478079561),(455,954843394345042041),(456,11437553313092724973609),(460,99136086627477144262221829),(462,3579060206902842753046),(465,1153024871183458464),(474,574474002144062851230515363892),(476,8449469062358915776564),(477,136905708413097),(478,38387453493353840409575455),(480,963883583378350214),(482,1026941672595103796),(488,9408956492908697215096),(491,9408979014202550386740),(495,725149365438177335),(498,9371513496330056687701),(501,12617996332615961337863),(504,314470925970277389024216031263),(508,712789),(509,2039880),(511,17046683732),(512,7637744768020833730696),(513,136905708413157),(516,614085967227608355171843866756),(521,999899733865783348),(524,138552828133500),(529,119688342123810798424244268),(530,31133049917339089525612566),(531,15237582624165011775561),(532,1031422181135917108),(533,279805582297411222430007156758),(535,9445588738739671277620),(541,139652204839033),(544,4685909894469454659606),(545,38387564205347329960124424),(546,636377956280507019265731600546),(548,1139542655241158743),(549,995397782834733202),(552,124805576818740),(554,1080994216388567092),(556,5030592243528567731141636172972084),(558,15302557821),(564,16107044936),(567,136904230830164),(581,262474118076930293647676858374),(590,1139543212245262498),(593,7896012694752540540980),(595,14094442976435948740702),(604,76472970706735201910448158),(619,40878466961410820634118651451989622918),(622,4685909894467307167773),(623,9187564019582518952095),(624,1153061704151875741),(626,1139497575264215070),(628,139100503048244),(630,1135030266232471708),(631,4685896367175817945110),(632,38386973855489925824380959),(634,103366375145524),(636,106389641527148872808505361),(641,954848891298914397),(642,9408979023553700839476),(662,140204712886324),(664,614085967227608355171843883156),(665,9445687775043271245840),(666,1153010575720194100),(671,77380587620352029118234676),(676,981888633018662964),(679,77078171616918099740000308),(682,631424986976031819071848169606),(684,81922609545268),(685,117109935079476),(686,1153061704957296799),(689,1071984270166769830),(691,120956816408628),(695,1031424931324395572),(697,1107986123714625588),(698,77380661330742389937274932),(704,9445881476563875397684),(705,9335065900284371959860),(706,1117018059497611305),(708,8892344054060349128756),(709,135802303709236),(718,846772398799880244),(725,117110606282804),(738,7305658338148367868039),(741,137999716352052),(742,140750106321055),(743,1720444882952609847),(747,14905446626656480772125),(750,1139528367697281054),(751,9335088446873300566118),(764,1135037413527748780),(771,13503584176538181550126),(782,633902378470275652120437309614),(796,9408947495606993428642),(798,9445881522749001294014),(801,1720444882952626235),(856,9150666049822886010953),(861,5132068672287477158941551637012628),(867,1720444882482815007),(870,314470925933343368481358725158),(878,1153061708313116862),(879,8486322015906839584791),(889,1116980128896811128),(897,1751936540138848260),(898,3481897),(900,626464157218677831915835392145),(902,1823994134176776196),(906,188574767759422),(908,188574767890526),(909,3547445),(910,1860017436120891414),(919,3547421),(920,3547423),(927,3547433),(928,3210048751589394792470),(929,18777455051243149505071527548124692488),(930,3547447),(932,1783483730447679532),(933,14942340130748496445506),(934,1819512527466643500),(935,1842030525603495980),(940,3023159),(951,77380107959970117470109856),(955,4169450589554852831249),(956,3481929),(958,1157562008867946598),(960,14610298737421724516418),(963,1144001726661034110),(969,3449175),(971,12987016787982039621649),(980,3514721),(985,17114800360),(986,3481959),(996,3481969),(999,21103786620225480697445307646606786604),(1008,1040435979809554582),(1010,3416445),(1020,711654512695975969),(1027,72845344589573134576918664),(1056,140204712902839),(1074,846773498512949407),(1076,633901773896658352167013810336),(1080,1116993323036344440),(1091,1130524467044843668),(1093,140750240481425),(1100,89465565527763905669283876),(1104,140204713033911),(1123,140200014823574),(1153,9408663734191759048854),(1156,1144046262788145329),(1157,15302557817),(1160,5111761501465225093730987721425028),(1163,102266461036706),(1164,1080989268317249641),(1177,1085497268072390852),(1195,105014904504479),(1200,1080995317645164711),(1203,9335174030110769184968),(1224,9445557221238995419293),(1235,1540287703718486089),(1238,1720444882952577055),(1239,108313439240333),(1241,3383639),(1243,31133308234815862091358230),(1249,63477573991950504935607605853692813374),(1252,3383679),(1253,12987079847173117173777),(1254,139100905914530),(1256,69824827285535),(1257,981885336094474395),(1259,8744711522236567945300),(1262,136903425425480),(1263,16710795336),(1264,136352931709012),(1265,136347495596104),(1266,8053751880),(1267,140200014921878),(1270,140204712886460),(1273,1148505326489878670),(1281,141295700902008),(1287,905311496099233927),(1290,1540300897387995167),(1292,81919253839900),(1293,31133049917342388060495894),(1297,140204712583328),(1300,900801844728102964),(1303,1116974629257904180),(1305,1967626492090101596012872405868561),(1307,1080945831702069300),(1311,92362802389045),(1314,136354475253856),(1315,140754602557599),(1316,118210252169382),(1324,1116972980930379896),(1327,102266460979345),(1329,140204713124072),(1332,1085495064887853192),(1334,3383655),(1338,227055460081686),(1339,194070111248406),(1340,3579091736498750619670),(1341,954846142989500446),(1342,1153022121666150550),(1344,4685909891720205828118),(1346,140754468339869),(1348,103365838430368),(1349,1157562007659987028),(1352,5152286701149998147341654684778638),(1357,210562785665094),(1358,3449161),(1359,257520848090887012944982867976),(1361,257520848090832965900962103304),(1363,132503634845858),(1365,1130507972356915350),(1366,100616253898804),(1367,1540300898059345990),(1368,9150296699128104345687),(1370,3514711),(1371,9445881522749269713084),(1378,1139543209158131872),(1380,1026937276696404133),(1382,279807698323500492044639010848),(1385,4868332964281059952614886513688712),(1389,279807093712985204193264795680),(1390,140204712960173),(1395,9335097462319832473764),(1398,8560320698775009263749),(1400,29319919505397767626555414),(1406,8265145769249046364316),(1411,1080990367828877417),(1412,240188780588218512398285537311),(1414,77380661420849018577494191),(1418,9445818464106941358256),(1420,279807698175895012607363776544),(1424,1148557008704340130),(1426,1720444884228038750),(1427,2150128559605231334346751075393563),(1430,66497856833787026402869393),(1431,631419243840446821342454792354),(1442,11953940570859454898180),(1452,9335169515514951745656),(1462,279805884528888644087987830792),(1464,140200014921894),(1465,1135043455539413044),(1469,1540282755446136851),(1470,11437445227251558064150),(1476,1540300898059345942),(1477,9445872513900143747260),(1479,1860056471602651158),(1483,8855473099851636269140),(1502,1148557004543115424),(1504,138555109081141),(1505,1116992766971650089),(1511,1130533264211607716),(1516,125355601207437),(1528,99136086640987943144554504),(1535,7822131125818600448055),(1539,1139540462862303411),(1541,1116994974048518160),(1543,4685909895569302077472),(1550,11437373169657520136199),(1551,1026918033095172228),(1554,1040432130780577942),(1555,77681785800844994575253646),(1556,633902378470284644474674446456),(1560,1148557009710989502),(1564,140204713017532),(1571,5192928284428571879603474630172792),(1577,1026940575633997924),(1586,1153024870982221999),(1595,74357830281905344559308966),(1600,136354743648309),(1606,2292179711696774801765023678332960),(1608,720662262109577349),(1609,77682892857727284460273842),(1610,633902378359595187678180262094),(1616,981886983952621719),(1617,12987016787982040137801),(1623,31133418946813199529615377),(1630,12986944728737324982289),(1632,9445872513900143747292),(1635,1139543209158131871),(1639,1148557009711120574),(1640,1860043277261791305),(1646,279807698175895011507852148768),(1647,9408965504507206557855),(1652,108202661339699891323461673),(1653,9335178527112722612397),(1655,9335178522162772713645),(1658,140204712829085),(1661,8154032891064920555552),(1672,136349106544656),(1676,38387453493361538668937248),(1677,9445818463007429746864),(1678,9445881516150320775343),(1681,3579082729297818148893),(1683,1139543209158131857),(1685,127005875388591),(1686,105015642783906),(1692,1144031963700273247),(1697,9335178530960543547549),(1698,1153060609606910125),(1715,136905304703060),(1716,1044931881915957383),(1718,74962477438447873416003704),(1719,262463237744553761983627837444),(1734,1153061706366836926),(1741,8744747577974843482260),(1743,116010960257179),(1754,9150296695278269636637),(1761,77077249086046436683112594),(1765,855787295105851537),(1767,1153018273375453327),(1774,1148557004543115423),(1776,9335169516062693638264),(1780,963883583378350223),(1784,1148557008569884834),(1788,136904633532488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219404ac1c50591 0xa741d18701154e 0xadc0c5889b0b56 0x25e01089a10a32) (w 0x25c09580650965 0x62c4b586f314b2 0x283a032c01708fa 0xe3c259809b8216)) (q (w 0x198c03240bb88fa 0x68c43281c3053e 0x16ac0008013056e 0x5c0c58c1f0176) (w 0x83c22c4065856e 0x12ca05dc01708fa 0xa7455387010002 0xee4040886506da))) (q (q (w 0x11f40c58065038a 0x2ec15b81a3002e 0x19404d81b280cb 0x86a032c0b50316) (w 0x1c0400d822300e6 0x11f4254822b154e 0x26e0c5836d002e 0x12cc000822b0889)) (q (w 0x4ac1b6810d0136 0x754012895710ca 0x11f40c580650386 0xadc0d180bb002e) (w 0x252c0108258804b 0x86012896b012e 0x2d44f98dc302e5 0x80c16e803f0056)))) (q (q (q (w 0x1bcc0058c1f0256 0x2ec059801708fa 0x1b9c00983690476 0x84133834506da) (w 0x14c15b81a30316 0xd141b686e70026 0x202005c0210316 0xfe400b40258cb6)) (q (w 0x217c2658d228057 0x1ec4b588f71076 0x8bc586836a807f 0x6dc2df40538672) (w 0x1bac2588053038a 0xa740d1803d0f66 0x4c2ea820c80cb 0x25e42c2845304ee))) (q (q (w 0x71441d881b0496 0x14c0bb8193032e 0x217c27e829d0746 0x2cc4b580170016) (w 0x188c032894b041e 0xab4015858b004a 0xf12005c2b70346 0x2b204bc1590896)) (q (w 0x8bc02f883b0126 0xb240e282dd00f2 0x83c059800b1406 0x1944b588f71296) (w 0x162c00b829d0536 0xab436181ab004a 0xac31182b70346 0x254029400b8102))))) (q (q (q (q (w 0x266c28286ed0026 0xadc0d180250b16 0x2e040829d0016 0x19241bb842d08c5) (w 0x19c4629405f8112 0x183c31b84c3083a 0x9140a0805f0daa 0xdac07084ed048e)) (q (w 0x334564855d09c2 0x14c0ce84030a0a 0x16d431c84ab0746 0x2c3d986eb00ca) (w 0x20432f829d053e 0x942c5801708fa 0x2e15b81a3055a 0x17e49f84fd10a1))) (q (q (w 0x162c02986e70585 0xa7415b81a3004a 0xb0a029c00b0102 0x162c02981c50496) (w 0x2e00582b70346 0x5ec493844d1501 0x23a4417807301fe 0x55427280010892)) (q (w 0x2792029c01708fa 0x5c153893f071a 0xe9c057822e80cb 0x2bc40e282dd0bf6) (w 0x11340078985077a 0xac42c583c3071a 0x279407f84fb0346 0x217c41d88f702f6)))) (q (q (q (w 0x19410784ab12d6 0xffc029826f053a 0x1ec27482b70016 0x266a007c013002e) (w 0xffc029800f1ace 0x5c009807b09d2 0x134c16c400f8016 0x23da029c9691072)) (q (w 0x2162032c85f135a 0x19401e88f10d8e 0x140c255883a80cb 0x1fd43d4838b09a6) (w 0x5c27d838d00ca 0x1e601e8df880cb 0x20b40bd84d30395 0x5c03c84b1109e))) (q (q (w 0x1e401f89e280f3 0x258a01fc01700ca 0x215401e8507047e 0xfe00b803f12d6) (w 0x218c41f83e51a45 0xfc47d83ff12de 0x3c005801700a6 0x3e007866309ea)) (q (w 0x6cc54486931ad1 0x68c0fd859d122e 0x2d401c8193056e 0x25a01fc081053a) (w 0x1960c982b717b2 0xfb40a380c90acd 0x12c425586931222 0xa7401f806503aa)))))) (q (q (q (q (q (w 0xac43808081016a 0x3c01c81930016 0x23a44e888508073 0x13a413e83ff007f) (w 0x5c00780390036 0x198c08d400f8016 0x12bc27a801708fa 0x68c2c180130016)) (q (w 0x3e0078199056e 0x68c2c1845d0025 0x6e007818b056e 0x8bc08580a1184d) (w 0x7540e283b90366 0xa741d1829f0346 0x3c0c582b70102 0xa9a00dc4a50036))) (q (q (w 0x25244ef893f071a 0x12ac1fc868b07fe 0x5c007801b0042 0x137c010400f8016) (w 0x3c00582b70346 0xe616d84ee8037 0x239c49b884f01fe 0x23c401c898480cb)) (q (w 0x1b7a01cc4870756 0x1e4c0328039134e 0x11f469c86c90fe2 0x21544e888ec8073) (w 0xe42ca8c7680cb 0xd540e68a8900ca 0x2a9c1b48327070e 0x15cc1ff80b3053a)))) (q (q (q (w 0x48c236820f0b56 0xac42c5847d0966 0x6c00781a30016 0x9e00b82b7004e) (w 0xce04086fb0065 0xe40e68595018d 0x13c1b48327070e 0x128c0038065154e)) (q (w 0xffc27a80b3053a 0x12cc236820f0b56 0x6c01980270256 0xac42c5801708fa) (w 0x3c00582b70346 0x20ec26984dc800f 0x198c00dc8f710be 0x64c1ff8065004f))) (q (q (w 0x5c00580070316 0x199c08d40338536 0x2c00b847d0066 0xce14d80070316) (w 0x1102000c0011215 0x23dc4b5885f01fe 0x1af45c584c50002 0x4c03d86f707fe)) (q (w 0x3c012829b0066 0x2c003818b02ee 0x342000c081002e 0x177c25c821b03b2) (w 0xf423e80b90676 0x2622012c0b30d16 0x23ec43180ff1436 0x34e41028c0e8067))))) (q (q (q (q (w 0xe41ef88ec8073 0xdac19380250066 0x12ac14e80b3154e 0x100c12b86fb07f6) (w 0x401e80810776 0x1c0bb81930316 0x68c2c5801708fa 0x6007800b056e)) (q (w 0x1e00b806512dd 0x9625881f9002d 0x8401284a9007d 0x5c00580010962) (w 0x9633189a28043 0x2c00084b10042 0x15c10d400b89ea 0x1ec27484a903de))) (q (q (w 0x4258800b0026 0x6007801708fa 0x1bfc1d1829d0101 0xadc00780010332) (w 0x198c0fc894a8003 0x41ac8013094a 0x2005c017095e 0x12a405b400f84ba)) (q (w 0x2c543258d8d08c6 0xb1c19c80cd0c22 0x41ac80130626 0x2a9c3d9800f0016) (w 0x860008307034e 0xddc6c683d908c5 0x14ec08e827e8067 0xddc01986490bf2)))) (q (q (q (w 0xce406686111a3a 0xc4c00b847d058e 0x84005800106b2 0xd1c43e4021948e) (w 0xc1c55380208067 0x8600780330002 0x252c153833313bd 0x252407f8663002e)) (q (w 0x24fc474805f10a2 0xfe1ac8013002e 0x181a032c28f0001 0x1f0466e81e1073a) (w 0x12a43a781db126e 0xc0c2ed808f0652 0x1cc43f289b30d56 0x13e43d687a30f42))) (q (q (w 0x13f407f845304ee 0x217c40d899b09a6 0x25ac4c788f71076 0x83c25580b300ca) (w 0xdc40bb8197007e 0x5c23e8029148e 0xd64009818305ee 0xc4c19c86c30016)) (q (w 0xcc16382510042 0x348a014c001001e 0x23dc41d885f09a6 0x4c0c1896b00f3) (w 0x2042040c01706b2 0x1fe442a883302f2 0x12ac33180808113 0x4c0c18089007e))))))) (q (q (q (q (q (q (w 0x297c010800b06b2 0x3c0198029060e 0xc4c2403f8002 0x1e84254893719a2) (w 0x206c4cd84d309f2 0x12ac032896b1076 0xd640098183002e 0xc1c52f80210016)) (q (w 0xa413086dd09e6 0x3c0198339058e 0x1072001c0010626 0x3403a839507b6) (w 0x29ec095816b0a92 0x17544a081c9010a 0x1e8c3f286ab0ba6 0x20344a4850309f2))) (q (q (w 0xc49f882f09da 0x5842868511002a 0x4a436e84f3007e 0x245c52f826104be) (w 0xce4010802906c2 0xbdc0078033058e 0x4c18383130306 0xe005800106b2)) (q (w 0x13e43d089c90121 0x253c406850309f6 0x13c442f400d905e 0x198c47b89a30012) (w 0x4c269845302fe 0xd640098d1106b2 0x84331883a8043 0x60c00b800d0956)))) (q (q (q (w 0x2912006c3590026 0x4c006893f0956 0xd64009866d06b2 0x3600080030016) (w 0x253c299857907e1 0xf4255894311d2 0x92010c0b3002e 0x60c0108025804e)) (q (w 0x14d405583590026 0x5ec01c4021834e 0x9e417894f0a66 0x19b40038021041e) (w 0x65c29a842f064e 0x11f40d3800d0156 0xd640098183002e 0x36001800b0002))) (q (q (w 0x92010c47d004d 0x1c19380210956 0x5c0198535085e 0x41ac80130306) (w 0x65c05580030016 0x244b54007801e 0x252425586630013 0xb1c4ab83710502)) (q (w 0xc4c0c5802b0066 0x2c00083590026 0x268a006c00d0006 0x1944b580218036) (w 0x41ac80130306 0x9600680030016 0x19b401c8bff11d1 0x28cc431402788fa))))) (q (q (q (q (w 0x140c01388fb103e 0x24fa013c47d1a72 0xfec255802707f2 0x1c0068089004a) (w 0x4c0c180170006 0xe005800106b2 0x24ac05981d90d99 0x19b449f84a9041e)) (q (w 0xf437d896300a6 0x1b0c1ac80130306 0x215428388ed0662 0xd640098a45002e) (w 0x1e00580030002 0x1c4b786eb1489 0xd64009800b0006 0x19403c40078002))) (q (q (w 0x4c0c180170dd6 0x1c000800306b2 0x188c2558700801b 0xd6400680030016) (w 0x137442840258002 0x140c4a7882f11d2 0x4c0c180250cda 0x1c006800106b2)) (q (w 0x14c37d8020804b 0xd640098183004a 0x1c001800b0002 0xd640098663001a) (w 0xd5c49340078002 0x12c43368b97054e 0xc37d803d002e 0x2425583590026)))) (q (q (q (w 0x2c361800700ca 0x6f410c400d8002 0x8608281230366 0x267c49d85770709) (w 0x12c4545877d132e 0x5c01e86eb0df6 0x199c4c78384804b 0x84036856b03e2)) (q (w 0xd8c1ac84090966 0x14c41bd80010006 0x5c23e820f000e 0x6f408740218016) (w 0x253c3c3838500d6 0x14c401086ed132e 0x5c23e820f004a 0x400183630016))) (q (q (w 0x3c05b4021800e 0x9600083590026 0x142013c5c300a1 0x114425480270a6e) (w 0x4c012800d0042 0x1c00486ed06b2 0x19400180010016 0x5cc6cf8c92804f)) (q (w 0xa633f80a502d6 0x1bcc01480551309 0x11f42548429126e 0xa605982ab0592) (w 0x33a42e184d71309 0x206c4f284a90146 0x1fa453687a9044a 0x25e42ea86ab0fc6)))))) (q (q (q (q (q (w 0x11b405982f708fa 0xd4c41d84d311ee 0x9c014811d0b96 0x3401086ed1336) (w 0xc1b1835b06ca 0x60c18383590026 0x941a382c7002e 0x400580650012)) (q (w 0x337c2e04039800e 0x1dc22a83d10a86 0x172c2ad80390952 0x60c00b80270052) (w 0xd6c1ac8013060e 0xb1c006802106ca 0x1bb44cd8025068e 0x400580070012))) (q (q (w 0x253a003c0650006 0x1c37584ab0cda 0xc1ac8013001a 0x19b423740038002) (w 0x400183590026 0x1944b540078016 0xe0058003000e 0xc00780591295)) (q (w 0x26255800780ca 0x194003846d13c9 0xffc0268aae8017 0x4c33589790a9e) (w 0x26141d5846d06b2 0xd1c1638d2b0012 0xc14d8001000e 0x25ac00b800b00ca)))) (q (q (q (w 0x15d2003c0650012 0x29f2004c6ef0b02 0xd64009866b0096 0x6645568001058e) (w 0x2e0018007095e 0x14a411f84131561 0x261428c80170ade 0x244d185891336)) (q (w 0xa6c00082c71a56 0x1c2578199155a 0x4c164800b0006 0x1c257800106b2) (w 0x41ac80130cc6 0xe0cd82c28003 0xc474818f0585 0xe00080ed0cce))) (q (q (w 0xc1fc84af145d 0x2dca001c0170002 0x198c517400783de 0x2e21d89a28013) (w 0x4258866d0011 0x14fc09283d68013 0x9ec1248afd192a 0xd64373852d0d2e)) (q (w 0x3b407280090026 0x188c00181a70a96 0x1cc16140098002 0x40768a2f11d2) (w 0x75c0e3400d8c46 0x13ec088890b164a 0xfe4517893f001a 0x12c4004800b0bfa))))) (q (q (q (q (w 0x3b407481b30af2 0x5c0d3800101b2 0x1a004c0b30006 0x3b400b847d00c2) (w 0xb0a003c3fb0002 0x28bc474800b80ae 0xfec23480070056 0xf0c00080ed0012)) (q (w 0x28bc04582c2800f 0xfec076801708fa 0xfe400383c30002 0x19945174007802e) (w 0x17c64640098002 0x5dc0c58271089a 0xdac26285d313ae 0x14b461c83d71be2))) (q (q (w 0x69c00983590dce 0x15ec00b8003127e 0x3b44a080071452 0x28bc00486630002) (w 0x33443d040098002 0x65c428880d197a 0x198c00982cd0316 0x253c1c684fb146e)) (q (w 0x28a40d38a2f0012 0x4076893f000e 0xb32004c0170006 0x3600081a7024a) (w 0x62c0bf83250161 0x81426e88510a66 0x13ec51b86fb001a 0x28640d380e5071a)))) (q (q (q (w 0xc49f80071452 0x2402c88e9002e 0x2db2006c00101da 0x5fc02e83d7040a) (w 0x252440680b30b7e 0x494133831f0b02 0x253c54587b30ad6 0x28a41d58009001a)) (q (w 0x39400b8a19127e 0x69c2a5800101da 0x5c1fc80070006 0x6fc0f489708007) (w 0xc1498a69042e 0xed448c400780c6 0x6cc0598007160e 0x3a41e185870b26))) (q (q (w 0x15ac00080d901da 0x2603180b2800f 0x232006c29b033d 0x401580ed0006) (w 0x9ec1eb8868801f 0x1cc4a786e70d2e 0xcc007801306b2 0xc4a1800d11d2)) (q (w 0x4076802b0ab2 0x3e00081250c46 0x1634009c1710585 0x28a44a1800d11d2) (w 0x156400182a7001e 0x5c00080ed0056 0x28a40038012801f 0x344748017054e)))))))) (q (q (q (q (q (q (q (w 0x3b42ac80031286 0x28dc005802b0002 0x250c00688e9001e 0x3b40158559054e) (w 0x1092000c0030002 0x2a2001c0b3147e 0xa2c1a780bf0862 0x1e0348197043e)) (q (w 0x1062005c6750001 0x2772006c4a10956 0xa9c2508107071a 0x23a40c7893f0d16) (w 0x2c255800d00b2 0x17c0bb8b08801f 0x69c6ee8bbd10a2 0x128408382a70756))) (q (q (w 0x3c4a789e5089a 0x23a40c7893f0d16 0x2c255800d00b2 0x18741308a468027) (w 0x3fc6f885dd199e 0x279400980030b7e 0x253c33b8a630962 0x69c0008623001e)) (q (w 0x1bd42508107007a 0x23a434582a7001a 0xe255800b00b2 0x25241e1896704e9) (w 0x34255800307f6 0x2001c00b0002 0x6d2001c0030cde 0x17ac6a2400b89f6)))) (q (q (q (w 0x3e34b8ab6801b 0x4ea009cbcf0d7d 0x6446484017854a 0x960ca83088043) (w 0x1a013c5c90451 0x6140d84005800a 0xa613481f4800f 0x1d0a015c1af00cd)) (q (w 0xa1405940338b22 0xf60dc80b28073 0x2ca01fc2790165 0xa4c059404b8522) (w 0x1462d680b2809b 0x2ca029c59b0165 0x169c05940558b42 0x16614a80b280af))) (q (q (w 0x2ca02fc06f0165 0x77c059406180d6 0x1960f180b280c7 0x2ca033c1e90165) (w 0x6ec059406983ce 0x1b60e080b280d7 0x2ca037c2090165 0x844059407383ca)) (q (w 0x1e610b80b280ef 0x73a040c1f703e5 0x7dc14c408583ee 0x1d60fb80748113) (w 0x1592045c6230459 0xcfc0a1408d80d2 0x236343808c811f 0x2dc2048c0690595))))) (q (q (q (q (w 0x13c3f0409380d2 0x13e0468d2d0782 0xb44193865d1385 0x1a453a80f70596) (w 0x2364e489b30d0e 0x231a01ec03d00ed 0x2bb2039c11100e6 0x1b6029852f00da)) (q (w 0x8ba04ac01d02a5 0xd2415082cb00c6 0x15403c40639206 0x1603e800480ab) (w 0x6cc01c80610079 0x197432f82a301e6 0xf6049807300d2 0x2cbc2b080570aa9))) (q (q (w 0x89c30b865b0cba 0x24c0398069043e 0xf619f867f007a 0x150a02bc04d1509) (w 0x6ca035c5f100d6 0x8e2004c00900c2 0x27400a40618466 0x1e60258dca80e7)) (q (w 0x1004127840d08c1 0xda203ec07f017e 0x292401e40938326 0xf60d3833f00d2) (w 0x25e4508961118d 0x2aac02482650101 0x126086817306a2 0x2b4a040c33f1115)))) (q (q (q (w 0x15a020c0470082 0x1cc05e40478dee 0x17c02c8185100e 0x69c0c5814480af) (w 0xda432d8cee80b3 0x26e0d38d2680e7 0x2763018273014d 0x34643e784ff01ad)) (q (w 0x113c02b881a8143 0x8c00a4057887e 0x193432386570c26 0x319200accc10bc6) (w 0x1a6400a4023807e 0xdf40268cc100a2 0x122a00ac1a70dee 0x63c0fe40a384aa))) (q (q (w 0x264401c8d2c814b 0x6d44a540a7834e 0x2a6001867508fa 0x1442f18d1b16b1) (w 0x5637b804d002a 0x8ba028c1a70671 0x69c4ab40ab834e 0x2be0d389cc815b)) (q (w 0x34b2058c1a71589 0x69c19b40b3834e 0x2de0d38206816b 0x2c8205cc1a71be1) (w 0x69c01a40bb834e 0x2fe0d3837c806b 0x331a062c1a70e11 0x69c61240c7834e)))))) (q (q (q (q (q (w 0x960d380248193 0xc42066c1a70939 0x69c17740cf834e 0x35e0d3814481a3) (w 0x13a047c1a7011d 0x69c031404f834e 0xe443ac809c80c7 0x37633a89e081b3)) (q (w 0x1dc05780310051 0x69406883730256 0xa6026819700be 0x8601b802114b1) (w 0x158410f8619009d 0x14c34380690132 0x133c13540318a5e 0x268a01bc4fb098e))) (q (q (w 0x2a44ad804f9502 0xdb203bc937089a 0x62c1a2803f015e 0x23da04cc6e7148e) (w 0x19fc3a28b590512 0x26143d680bb007a 0x217c27e842b0a4a 0x7bc03b86e70132)) (q (w 0x1134054895b1342 0x19fc4c240d1926e 0x23dc1a28c31084a 0x13cc27e884110be) (w 0x386054895b126e 0x18f433980b912f1 0x261405d867f16b2 0x1dc37380e10666)))) (q (q (q (w 0x256c4d081ef01a2 0x6ca03bc9370152 0x19403380ab002e 0x1b4297856315ce) (w 0x1bc095401780a6 0x1b400b85630de6 0x13a00bc18b00a6 0x2a44ad899b089a)) (q (w 0x4bc129404f926e 0x59416286b10462 0x18f419380b900a2 0x1cc43e48b5911ee) (w 0x2ec01e867f0e8a 0x26141d687ad0f4e 0x13f42158af10a4a 0x1b9c04c883b10be))) (q (q (w 0x7bc4c7804f19ea 0x1134054895b1342 0x378201ec99b126e 0x29e4005c4f30016) (w 0x7bc03b803d1786 0x1134054895b1342 0x217a01ec99b126e 0x13ec27e89a30132)) (q (w 0x146438812a809f 0x33d404c8db51075 0x36c03381b280cb 0x1b402980170ac6) (w 0x17ec38c8b88802f 0x268402781ef002e 0x2a44ad838d130a 0x12dc09940679336))))) (q (q (q (q (w 0x1cac38680c30296 0x37a2037c21d0e9a 0x19c03bca91086e 0x14bc379806b015a) (w 0x5dc28c805300da 0x1944d1838d130a 0x2a44ad89a103de 0xf464089371336)) (q (w 0x29641f9804080cf 0x4ac17680cb1942 0x17c071804b00f2 0x39c18e84e702ba) (w 0x5ec0be883b1036 0x7bc28c806710be 0xf40bb80a91342 0x2dec2e7809e8083))) (q (q (w 0x19e4d989c90e3a 0x1e4438a832b00dd 0x19c3d0838b1712 0x36427d81ad035e) (w 0xaa453a875080cf 0x1be27d83ad00ce 0x1c6c60e80670551 0x1bc24387990e8a)) (q (w 0x7b42e2406789f6 0x38c00380c50de6 0x13140a6883b063a 0x1f0c045838b1036) (w 0x164439e87730f42 0xe9c5c7800781a6 0x19c212898503de 0x256c4d0816105ae)))) (q (q (q (w 0x1be48d898f0152 0x53437980f11075 0x22c1c580771036 0x1f243d08007064e) (w 0x26cc38a873f0ef2 0x1bc24387990f2a 0x26142c8817703de 0x19c27d86c3084a)) (q (w 0x24dc28c816105ae 0x263c054895b1342 0x1e4cd8c811236 0x280c1a280b706d9) (w 0x10944c280071346 0x256c49b89a105ae 0x10401e81770152 0x33c0bf883a800f))) (q (q (w 0x196c1b482411816 0x7ac16782210636 0xe344c286870192 0x43419e89a30596) (w 0x256c00388f71446 0x266c05489a103de 0x1e01e8177126e 0x274447b88710191)) (q (w 0x57c1c6807f130a 0xc7427380e31346 0x20ec40d80e719ea 0x1c42f817b02fa) (w 0x256c49b803d02ee 0x266c05489a103de 0x2a44d081ef0952 0x2a425481ee800f))))))) (q (q (q (q (q (q (w 0x2f2020c9a1007b 0x10fc02f81971b9e 0x32f429280bf1036 0x29d422087a1098a) (w 0x20ec0bd804f009a 0x24dc02c885f008e 0x7bc4ad84a90dee 0x111c0b140678152)) (q (w 0x443ca8af10f6a 0x24dc0f0839d0756 0x2614254895b1236 0x5ec03389a3016a) (w 0x13c42f89791076 0x256c02c8015008e 0x4631180a903de 0x191c3068475017d))) (q (q (w 0x3342f189330b2a 0x7bc4db89851902 0x5649b80a912b6 0x217c40d8a771979) (w 0x5447b80c70136 0x2a44ad84fb126e 0x7643a04015807a 0xd4047403d85ae)) (q (w 0x3840f040358d06 0x2df43ad8ab50952 0x261401a88f71786 0x4400a89a3016a) (w 0x26840f780070dee 0x64c00d40078152 0xc644d740158316 0x119c06f847b02b6)))) (q (q (q (w 0xf447b401b826a 0x256c4c280490756 0xa5c04040358152 0x1e8465e881b0093) (w 0x78401e89b311ee 0x256c27e89370756 0x1a01ec6ed0152 0xec03140078cde)) (q (w 0x26442f80ff11ee 0x2ba031c9a101ee 0x19e1b68371007e 0x5cc0b584bf0351) (w 0x2bc359826d0c32 0x10e40b9406f8a5e 0x1bc1b48909087a 0x2b403b801700ce))) (q (q (w 0x7bc297805300d6 0x17643a640178316 0x1f24301870d0c5a 0x1e8c3d38b19003e) (w 0x2ac3cb817f05be 0x12c01f80391036 0x11344c7891b04e2 0x3ac095403f926e)) (q (w 0x3202029c05f0312 0x261407f885f002e 0x18c4cd89a3071a 0x146407b89a112b6) (w 0x4aa033c9370152 0x91c03e406b8012 0x1afc004881b1076 0x13140bb817d02f6))))) (q (q (q (q (w 0x149442f865b0546 0xb4418d80391946 0x1a1c06487a1067a 0x23dc04680690122) (w 0x11341c6898500ce 0x146449b80f71336 0x18c4d189a1009e 0x261201cc0a912b6)) (q (w 0x32f43d0808d19a2 0xa407f881b11ee 0x1bdc02c804710be 0x13c03189a30072) (w 0x24dc00380f71342 0x6a014c0a912b6 0x39c095800900be 0x132c269894b1076))) (q (q (w 0xa2004c18b098a 0x1dda00dc0dd0cde 0x4c3b485d3168a 0x64016839f0e06) (w 0x17bc2f880868027 0x101c17182348033 0x2fc43bb82310eea 0x350c4438383135e)) (q (w 0x19cc4bc80130032 0x3ec48d881b00ba 0x3642c8807b0202 0x4b40af89370036) (w 0x217c0c580e702ba 0xc744ad800701fe 0x268405481ef09ce 0x2b74623834a8053)))) (q (q (q (w 0x1c14100402d8dce 0xaa43a887531392 0x4dc02d81af01aa 0xb5c26884c90f02) (w 0x2a6c362403989f6 0x82023c6010752 0xc74073802901be 0x62c4d081ef01ee)) (q (w 0x256c00380ff10be 0xe2014c4c50152 0x20ec27d8591008e 0x1c4c7891b0052) (w 0x24dc00d80a912b6 0x4ac15e88988053 0xac15480d30d92 0x1cfc38d89c90b9e))) (q (q (w 0x328c3d687a10e8a 0x263c27d80d90052 0xb5c49b859101ee 0x217c0c580fb0036) (w 0x2a44ad800701fe 0x268c0168c808053 0x3fc42f818b0052 0x266c00380f712b6)) (q (w 0xa605489a103de 0x5ec41d80e71659 0x217c65e85251036 0x1fd419e835f0f52) (w 0x1b0460384a7059e 0xc6c00585f119d6 0xcf403982ce8073 0x32418d86870316)))))) (q (q (q (q (q (w 0x20ec042807c808f 0x5dc0bd800500e2 0x32f4292881b1816 0x266c226895b0a32) (w 0x88405481ef126e 0x35ba033c85f0636 0x1f241968399013a 0x1e943d389c9153a)) (q (w 0x3e407e80670f42 0xe44bc804710be 0x2c226898f1236 0x324118868703de) (w 0x256c4d1838d130a 0x3dc49b899b0152 0xb3c4e9816e8073 0x2a7a023c18b067a))) (q (q (w 0x1c3402d80d5012a 0x3f40bd832d0e9a 0x274023885f01f2 0x1e9c39789c90f92) (w 0x328c41d87ad0f42 0x13145ac84d909ce 0x1a1c06482310072 0x246c4d1838d130a)) (q (w 0x11344ad80f7131e 0x2c49b899b0b22 0x25a005c0a903de 0x2c01d82e50192) (w 0x3dc4d0802911ee 0x2e337801b000e 0x62c014c0d71781 0x2a44ad80ff10be)))) (q (q (q (w 0xeac2bf8aa28077 0x261400680c880cf 0x1e844e484a700ce 0x206c02e844f197a) (w 0x31c04d817710be 0x13ec4d086f70162 0x3dc337800d9346 0x23dc054895b126e)) (q (w 0x1c00d800b0076 0x13cc657898480cf 0x196c36d81171036 0x279c341833f0092) (w 0xec47b80670dda 0x2a44ad89370016 0x37400d800701ee 0xcac0308304800f))) (q (q (w 0x2e3ca87150f92 0xda00dcb8f0f41 0x109c3d040378d52 0x134426485250e96) (w 0x113427d814f0bae 0x38c009881a8077 0x25e4262894b1236 0xcc1c188868027)) (q (w 0x6402e82771a86 0x19cc00940339036 0x252c073815f126e 0x4e262800705ee) (w 0xac386805b0401 0x1f242e780610e9a 0x1e9c3a2873f1392 0x13ec1c587ad0f42))))) (q (q (q (q (w 0x3ec06c8591089a 0xcbc050402b8202 0xec0a784d10992 0x113427d82f905fa) (w 0xbc44386ba8077 0x1aa024c15f00da 0x19e07380df0de6 0x2ac65082690181)) (q (w 0x1e403f812b05da 0x12e0c9805f0096 0x29d440d87a11395 0x19c42f804b01fe) (w 0x39c0af815d0092 0x131401d883b0326 0x1c17b898f1236 0xfe44a584fb0a32))) (q (q (w 0x256c4cd838d130a 0x12e49b89a30152 0x1ae0548b8f12b5 0x7c36581370845) (w 0x14c1b4881b064e 0x263c48d883b007e 0x2dec1fc894b05ee 0x62c27d85cf07d6)) (q (w 0x5c358806112f2 0x217c3d1806b01ee 0x1e844d989c9142a 0x113428c838d130a) (w 0xe2c3d387c9000e 0x268c49b899b0096 0x19a00bc0a912b6 0x5c27380e70092)))) (q (q (q (w 0x26cc50a885f0316 0xbdc025838b0f42 0x26141fc894b000e 0x2a44ad899b071a) (w 0x5e5e089371346 0x256c02c82870021 0x5a400440118152 0x4e402b828d098a)) (q (w 0x252c180883b01ce 0xc9c36487f50f52 0x13415c801506d2 0x268427d800705ee) (w 0x24dc1fc80170022 0x26054895b1346 0x74c4c2805f00a9 0x32f416281e11036))) (q (q (w 0x1ea4004885f01fe 0x1fc43fa87450f26 0xda419386c90fee 0x13400889a1002a) (w 0x1c17b82b9002e 0x256c4d184fb126e 0x196c6b640098152 0x7bc07386bb0092)) (q (w 0xdb200ac68700d2 0x20ec00a8701014e 0x14942628177029e 0xc404687a10716) (w 0x266c226838d130a 0x13ec28c893705ee 0x2fa00ac95b1346 0x8c0bb832719f6))))))))) (q (q (q (q (q (w 0x268437b80b106d6 0x14200bc04d09f6 0x39c40d805f000a 0x19d43d4894b197a) (w 0x2cc364885f0fea 0x64c0498327067a 0x13400b83011076 0xbdc00488f7002a)) (q (w 0x268c27d8937000e 0x120a002c0a912b6 0x164422684fb0016 0x246c4c7803b01b2) (w 0x256c49b8007000a 0x15a2004c9a30152 0x8dc32782e1023e 0x14bc00c80331a86))) (q (q (w 0x10c13b867312f2 0x4c40d8075008a 0x3ec08080210256 0x37c0af800901ee) (w 0x131401d883b01ce 0x1c17b898f1236 0xfe44a582d709f6 0x16444e8885f0316)) (q (w 0xe344c2800501b2 0x24dc4d180a912b6 0xac00d40099342 0x263c48d80090716) (w 0xb5c054895b000e 0x19bc49b80051346 0x217c0c580291336 0x2a44ad89a313a2)))) (q (q (q (w 0x5dc00d85248013 0x1134054895b09f6 0x53c53c400b926e 0x67a009c44d09f6) (w 0x20c03f8075180e 0x57c064812b1b36 0x197c6958088802b 0xbc059847b06d2)) (q (w 0x5443880e30106 0x4c41d80e702be 0xbdc26280390016 0x2447b8005000e) (w 0x268c4cd838d130a 0x256c4d081ef126e 0x2c9c0a8400b8152 0x35454f8389003a))) (q (q (w 0x217c0bd837900b6 0xe45ac84d9008e 0xc140a48a7501ee 0x190c04e80610e92) (w 0x26cc4e484270f92 0x2c1c587a10f4e 0x263c48d89a103de 0x164422684fb000e)) (q (w 0xe344c28687000a 0x268c054895b1336 0x2e00488f7126e 0xc9c2218037181d) (w 0x217c1b6805d02fa 0x942e681931036 0xbec17f87011076 0x164400586a50602))))) (q (q (q (q (w 0xbdc4c7891b1336 0x13ec28c8937000e 0x14054895b1346 0xd32005c00911ee) (w 0x64c40d883b14ee 0x34058809b01ee 0x268c27d89371342 0x2447b800b0cde)) (q (w 0x16054895b000a 0xbd401680f70069 0x62c1a283d10ede 0x9a004c0a903de) (w 0x26dc56d8acd04e6 0x217c27e80ff02f6 0x59a004c5910012 0x18f419382c50146))) (q (q (w 0x1eb433f87450e62 0xccc29183ad130a 0x194027885f15e2 0x23dc4c7809900c6) (w 0x2422689a105ca 0x3c49b899b089a 0x30e42e989ed098a 0xbf417c841f12b6)) (q (w 0xb9447b8cf51076 0xbdc3618a031852 0x268405481ef000e 0x3fc01e4009800a) (w 0x2d4008885f130a 0xb9447b800905d6 0x268450181ef1852 0x1c17b80a912b6)))) (q (w 0x10433780050d86 0x2945e040058cde 0x19a4001800512d6 0x2) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h76 h92 h96 h108
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3900,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1013,(R u37 Z1908 37),Z2814⟩,⟨⟨Z288,Z3998,Z288,Z288⟩,(R u96 Z1217 96),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨Z532,Z4081,Z532,Z532⟩,Z1519,Z2392,Z3311⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4149,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,(R u101 (R u65 Z1704 65) 101),Z2658,Z3665⟩⟩,⟨⟨⟨Z61,Z3940,Z61,Z61⟩,(R u85 Z1062 85),(R u37 Z1959 37),Z2858⟩,⟨⟨Z343,Z4015,Z343,Z343⟩,(R u121 Z1274 121),(R u108 (R u76 Z2259 76) 108),(R u121 Z3150 121)⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z4100,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,Z1544,(R (R Z2458 u44 44) u64 64),Z3399⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4165,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1760,Z2680,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3961,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),Z2016,Z2902⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1364 u25 25) u59 59),(R u101 Z2320 101),(R Z3210 u122 122)⟩,⟨⟨(R Z665 u69 69),Z4116,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1587 96),(R Z2588 u122 122),Z3512⟩,⟨Z925,Z1813,Z2698,Z3825⟩⟩,⟨⟨⟨Z173,Z3979,Z173,Z173⟩,(R u85 Z1159 85),Z2058,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z495,Z4049,Z495,Z495⟩,(R u21 Z1449 21),Z2369,Z3263⟩,⟨⟨Z724,Z4133,Z724,Z724⟩,(R u96 Z1646 96),Z2642,Z3602⟩,⟨Z968,(R u37 Z1874 37),Z2778,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1018,(R u101 Z1932 101),Z2837⟩,⟨⟨(R Z297 u69 69),Z4002,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1221,(R u108 Z2197 108),(R u121 Z3041 121)⟩,⟨⟨(R u76 Z542 76),Z4085,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1529 96),Z2420,Z3321⟩,⟨⟨(R u76 Z808 76),Z4153,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1725,Z2662,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),Z1983,(R Z2881 u64 64)⟩,⟨⟨(R Z352 u69 69),Z4020,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1309 u25 25),(R u108 (R u76 Z2264 76) 108),Z3178⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4104,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,Z1565,(R u108 Z2467 108),Z3427⟩,⟨(R u85 (R u65 Z875 65) 85),Z1770,Z2684,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),Z2023,Z2909⟩,⟨⟨(R u65 Z441 65),Z4037,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1385,Z2333,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z671,Z4120,Z671,Z671⟩,Z1592,(R Z2593 u122 122),Z3521⟩,⟨Z929,(R Z1842 u44 44),(R u37 (R u21 Z2716 21) 37),Z3829⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3983,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u76 Z499 76),Z4054,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1481 85),Z2375,Z3295⟩,⟨⟨Z762,Z4137,Z762,Z762⟩,(R u96 (R Z1653 u92 92) 96),Z2646,Z3632⟩,⟨Z972,(R u101 Z1889 101),Z2793,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2841⟩,⟨⟨Z309,Z4007,Z309,Z309⟩,(R u96 Z1225 96),Z2222,(R u108 Z3086 108)⟩,⟨⟨(R u76 Z546 76),Z4089,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1536,Z2428,Z3328⟩,⟨⟨(R u76 Z814 76),Z4157,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1735,Z2666,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3951,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u101 Z1988 101),Z2887⟩,⟨⟨Z385,Z4024,Z385,Z385⟩,(R (R Z1337 u92 92) u122 122),(R u108 (R u76 Z2269 76) 108),Z3198⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,Z1572,Z2537,Z3467⟩,⟨Z898,Z1788,Z2688,Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3970,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2030,(R u121 Z2936 121)⟩,⟨⟨Z455,Z4041,Z455,Z455⟩,(R Z1391 u92 92),Z2344,Z3246⟩,⟨⟨Z693,Z4124,Z693,Z693⟩,Z1598,(R (R Z2618 u49 49) u59 59),Z3563⟩,⟨Z934,(R u108 Z1853 108),(R u101 (R u85 Z2746 85) 101),Z3854⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3990,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1182,(R u108 Z2145 108),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,(R u85 Z1490 85),Z2381,Z3301⟩,⟨⟨Z774,Z4141,Z774,Z774⟩,(R u96 (R Z1657 u92 92) 96),Z2650,Z3651⟩,⟨Z983,(R u101 Z1894 101),Z2797,Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z3914,Z35,Z35⟩,(R Z1041 u92 92),(R u101 Z1940 101),Z2851⟩,⟨⟨Z333,Z4011,Z333,Z333⟩,Z1231,(R u108 Z2255 108),(R u121 Z3137 121)⟩,⟨⟨Z558,Z4096,Z558,Z558⟩,(R u96 Z1540 96),Z2435,Z3337⟩,⟨⟨(R u96 (R u76 Z822 76) 96),Z4161,(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,Z1754,Z2676,Z3724⟩⟩,⟨⟨⟨Z88,Z3957,Z88,Z88⟩,(R u21 Z1085 21),(R u101 Z1998 101),Z2892⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,Z1341,(R (R Z2299 u41 41) u61 61),(R Z3205 u122 122)⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,(R u96 Z1583 96),Z2574,Z3500⟩,⟨Z921,Z1808,Z2692,Z3816⟩⟩,⟨⟨⟨Z154,Z3974,Z154,Z154⟩,(R u21 Z1144 21),Z2046,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z488 76),Z4045,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1398,Z2361,Z3259⟩,⟨⟨Z718,Z4129,Z718,Z718⟩,(R u96 Z1635 96),Z2636,Z3577⟩,⟨Z945,(R u108 Z1861 108),Z2766,Z3862⟩⟩,⟨⟨⟨Z261,Z3994,Z261,Z261⟩,(R u96 Z1213 96),Z2161,(R u121 Z3027 121)⟩,⟨⟨Z525,Z4063,Z525,Z525⟩,Z1506,Z2387,(R u96 Z3306 96)⟩,⟨⟨Z779,Z4145,Z779,Z779⟩,(R u37 (R u1 Z1672 1) 37),Z2654,Z3656⟩,⟨Z995,(R u101 Z1901 101),Z2804,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1014,(R u37 Z1910 37),Z2815⟩,⟨⟨Z290,Z3999,Z290,Z290⟩,Z1218,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z3038 121)⟩,⟨⟨(R Z533 u12 12),Z4082,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1520,Z2394,Z3317⟩,⟨⟨(R u76 Z804 76),Z4150,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1712,Z2659,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3942,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u37 Z1960 37),Z2859⟩,⟨⟨Z344,Z4016,Z344,Z344⟩,(R u121 Z1277 121),(R u108 Z2261 108),Z3155⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4101,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1545,(R Z2459 u64 64),Z3403⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4166,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1761,Z2681,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3962,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),Z2017,Z2903⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4033,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R (R Z1365 u25 25) u59 59),Z2325,Z3211⟩,⟨⟨(R Z668 u69 69),Z4117,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1588 96),(R Z2589 u122 122),Z3514⟩,⟨Z926,Z1818,Z2699,Z3826⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3980,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1166 85),Z2059,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u76 Z496 76),Z4051,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1470 u25 25) u61 61),Z2372,Z3291⟩,⟨⟨Z730,Z4134,Z730,Z730⟩,(R u96 Z1647 96),Z2643,Z3612⟩,⟨Z969,(R u37 Z1875 37),Z2790,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1021,(R u101 Z1933 101),Z2838⟩,⟨⟨(R Z298 u69 69),Z4003,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1222 96),(R u108 Z2201 108),Z3052⟩,⟨⟨(R u76 Z543 76),Z4086,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1530 96),Z2421,Z3322⟩,⟨⟨(R u96 (R u76 Z809 76) 96),Z4154,(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,Z1726,Z2663,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3948,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R Z2884 u64 64)⟩,⟨⟨Z353,Z4021,Z353,Z353⟩,Z1319,(R u108 (R u76 Z2265 76) 108),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4105,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1566,(R u108 Z2472 108),Z3446⟩,⟨Z883,Z1773,Z2685,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3967,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),Z2025,Z2910⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1388 u92 92),Z2341,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z675,Z4121,Z675,Z675⟩,Z1595,Z2594,Z3522⟩,⟨Z930,(R Z1843 u44 44),(R u101 (R u85 Z2736 85) 101),Z3830⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3984,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1170 85),Z2112,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u76 Z500 76),Z4055,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u85 Z1482 85),Z2377,(R u96 Z3297 96)⟩,⟨⟨Z771,Z4138,Z771,Z771⟩,(R u96 (R Z1654 u92 92) 96),Z2647,Z3633⟩,⟨Z980,(R u101 Z1890 101),Z2794,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z2842⟩,⟨⟨(R Z326 u5 5),Z4008,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1226 96),(R u108 Z2251 108),(R u108 Z3095 108)⟩,⟨⟨(R u76 Z547 76),Z4092,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1537 96),Z2429,Z3330⟩,⟨⟨(R u96 (R u76 Z815 76) 96),Z4158,(R u96 (R u76 Z815 76) 96),(R u96 (R u76 Z815 76) 96)⟩,Z1737,Z2667,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3952,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z2889⟩,⟨⟨Z391,Z4025,Z391,Z391⟩,(R (R Z1338 u92 92) u122 122),(R u108 Z2270 108),Z3199⟩,⟨⟨(R Z642 u5 5),Z4109,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1577 u32 32),Z2541,Z3469⟩,⟨Z903,Z1791,Z2689,Z3787⟩⟩,⟨⟨⟨Z139,Z3971,Z139,Z139⟩,(R u21 Z1130 21),Z2031,(R u121 Z2937 121)⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,(R Z1392 u92 92),Z2345,Z3252⟩,⟨⟨Z697,Z4125,Z697,Z697⟩,Z1599,(R Z2619 u59 59),Z3568⟩,⟨Z936,(R u108 Z1855 108),Z2753,Z3858⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3991,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1189,Z2152,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z504,Z4060,Z504,Z504⟩,(R u85 Z1493 85),Z2382,Z3302⟩,⟨⟨Z775,Z4142,Z775,Z775⟩,(R u96 (R Z1658 u92 92) 96),Z2651,Z3652⟩,⟨Z985,(R u101 Z1895 101),Z2798,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u101 Z1941 101),Z2852⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,(R u121 Z1265 121),(R u108 (R u76 Z2256 76) 108),(R u121 Z3138 121)⟩,⟨⟨Z564,Z4097,Z564,Z564⟩,(R u96 Z1541 96),Z2444,Z3339⟩,⟨⟨(R u96 Z823 96),Z4162,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1755,Z2677,Z3737⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1999 101),Z2896⟩,⟨⟨Z403,Z4029,Z403,Z403⟩,Z1347,(R u101 Z2304 101),(R Z3206 u122 122)⟩,⟨⟨Z656,Z4113,Z656,Z656⟩,(R u96 Z1584 96),Z2580,Z3505⟩,⟨Z922,Z1810,Z2693,Z3817⟩⟩,⟨⟨⟨Z157,Z3976,Z157,Z157⟩,(R u85 Z1156 85),Z2047,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z489 76),Z4046,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1403,Z2362,Z3260⟩,⟨⟨Z719,Z4130,Z719,Z719⟩,(R u96 Z1636 96),Z2639,Z3578⟩,⟨Z954,(R u108 Z1862 108),Z2767,Z3863⟩⟩,⟨⟨⟨Z284,Z3995,Z284,Z284⟩,Z1214,(R Z2168 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z528,Z4064,Z528,Z528⟩,Z1507,Z2388,(R u96 Z3308 96)⟩,⟨⟨Z781,Z4146,Z781,Z781⟩,(R u101 (R u65 Z1692 65) 101),Z2655,Z3658⟩,⟨Z1001,(R u101 (R Z1904 u69 69) 101),Z2806,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3902,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1015,(R u37 Z1911 37),Z2830⟩,⟨⟨(R Z294 u69 69),Z4000,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1219 96),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z539 76),Z4083,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1524 u32 32),Z2399,Z3318⟩,⟨⟨Z805,Z4151,Z805,Z805⟩,Z1723,Z2660,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R u37 Z1961 37),Z2865⟩,⟨⟨Z346,Z4017,Z346,Z346⟩,(R u121 Z1280 121),(R u108 (R u76 Z2262 76) 108),Z3158⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4102,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,Z1546,(R (R Z2460 u44 44) u64 64),Z3422⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4167,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1762,Z2682,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),Z2019,Z2906⟩,⟨⟨(R u65 Z434 65),Z4034,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1367 u25 25) u59 59),Z2329,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4118,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1589 96),(R Z2591 u122 122),Z3515⟩,⟨Z927,Z1822,Z2700,Z3827⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3981,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1167 85),(R u121 Z2096 121),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u76 Z497 76),Z4052,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1475 85),Z2373,Z3292⟩,⟨⟨Z747,Z4135,Z747,Z747⟩,(R u96 Z1648 96),Z2644,Z3613⟩,⟨Z970,(R u37 Z1876 37),Z2791,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,(R u101 Z1934 101),Z2839⟩,⟨⟨Z300,Z4004,Z300,Z300⟩,(R u96 Z1223 96),(R u108 Z2202 108),(R u58 Z3067 58)⟩,⟨⟨(R u76 Z544 76),Z4087,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1532,Z2424,Z3325⟩,⟨⟨(R u96 Z811 96),Z4155,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1727,Z2664,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3949,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R Z2885 u64 64)⟩,⟨⟨Z378,Z4022,Z378,Z378⟩,Z1320,(R u108 (R u76 Z2267 76) 108),Z3188⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,Z1569,(R u108 Z2478 108),Z3452⟩,⟨Z894,Z1774,Z2686,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3968,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),Z2028,Z2911⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1389 u92 92),Z2342,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z684,Z4122,Z684,Z684⟩,Z1596,(R (R Z2615 u49 49) u59 59),Z3524⟩,⟨Z932,(R Z1844 u44 44),(R u101 (R u85 Z2742 85) 101),Z3831⟩⟩,⟨⟨⟨Z183,Z3985,Z183,Z183⟩,(R u85 Z1171 85),Z2117,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u76 Z501 76),Z4056,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1487 85),Z2378,(R u96 Z3299 96)⟩,⟨⟨Z772,Z4139,Z772,Z772⟩,(R u96 (R Z1655 u92 92) 96),Z2648,Z3635⟩,⟨Z981,(R u101 Z1891 101),Z2795,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u92 92),(R u101 Z1938 101),Z2849⟩,⟨⟨Z331,Z4009,Z331,Z331⟩,Z1227,(R u108 Z2252 108),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u76 Z548 76),Z4094,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u96 Z1538 96),Z2430,Z3333⟩,⟨⟨(R u96 Z817 96),Z4159,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1750,Z2674,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u101 Z1996 101),Z2890⟩,⟨⟨Z400,Z4026,Z400,Z400⟩,(R Z1339 u122 122),Z2276,Z3200⟩,⟨⟨Z645,Z4110,Z645,Z645⟩,(R u96 Z1580 96),Z2568,Z3470⟩,⟨Z906,Z1799,Z2690,Z3789⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,(R u21 Z1141 21),Z2043,(R u121 Z2938 121)⟩,⟨⟨Z476,Z4043,Z476,Z476⟩,Z1393,Z2354,Z3257⟩,⟨⟨Z710,Z4126,Z710,Z710⟩,Z1605,Z2627,Z3570⟩,⟨Z941,(R u108 Z1858 108),Z2764,Z3860⟩⟩,⟨⟨⟨Z190,Z3992,Z190,Z190⟩,Z1195,(R u108 Z2154 108),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z505,Z4061,Z505,Z505⟩,Z1496,Z2383,(R u96 Z3303 96)⟩,⟨⟨Z776,Z4143,Z776,Z776⟩,Z1659,Z2652,Z3653⟩,⟨Z988,(R u101 Z1896 101),Z2802,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3916,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,Z2855⟩,⟨⟨Z335,Z4013,Z335,Z335⟩,(R u121 Z1268 121),(R u108 Z2257 108),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z592 76),Z4098,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u96 Z1542 96),(R (R Z2456 u44 44) u64 64),Z3341⟩,⟨⟨Z830,Z4163,Z830,Z830⟩,Z1757,Z2678,Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u101 Z2000 101),Z2898⟩,⟨⟨Z404,Z4030,Z404,Z404⟩,Z1358,(R u101 Z2311 101),(R Z3207 u122 122)⟩,⟨⟨Z657,Z4114,Z657,Z657⟩,(R u96 Z1585 96),Z2583,Z3508⟩,⟨Z923,Z1811,Z2694,Z3820⟩⟩,⟨⟨⟨Z160,Z3977,Z160,Z160⟩,(R u85 Z1157 85),Z2049,(R u121 Z2943 121)⟩,⟨⟨Z491,Z4047,Z491,Z491⟩,Z1409,Z2365,Z3261⟩,⟨⟨Z720,Z4131,Z720,Z720⟩,(R u96 Z1641 96),Z2640,Z3579⟩,⟨Z959,Z1867,Z2768,Z3864⟩⟩,⟨⟨⟨Z285,Z3996,Z285,Z285⟩,Z1215,Z2170,(R u121 Z3029 121)⟩,⟨⟨Z530,Z4079,Z530,Z530⟩,Z1517,Z2389,(R u96 Z3309 96)⟩,⟨⟨Z786,Z4147,Z786,Z786⟩,(R u101 (R u65 Z1698 65) 101),Z2656,Z3661⟩,⟨Z1010,Z1905,Z2811,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,(R u37 Z1913 37),Z2832⟩,⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,(R (R Z2195 u44 44) u59 59),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z541 76),Z4084,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u96 Z1527 96),Z2401,Z3319⟩,⟨⟨(R u96 Z806 96),Z4152,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1724,Z2661,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u37 Z1971 37),(R Z2880 u64 64)⟩,⟨⟨(R Z349 u69 69),Z4018,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,(R u108 Z2263 108),(R u58 Z3175 58)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4103,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1553,(R (R Z2461 u44 44) u64 64),Z3424⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z2683,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3964,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),Z2022,Z2907⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1384,Z2332,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4119,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1591,(R Z2592 u122 122),Z3519⟩,⟨Z928,(R Z1839 u44 44),(R u37 (R u21 Z2710 21) 37),Z3828⟩⟩,⟨⟨⟨Z177,Z3982,Z177,Z177⟩,(R u85 Z1168 85),(R u121 Z2100 121),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u76 Z498 76),Z4053,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u85 Z1478 85),Z2374,(R u96 Z3294 96)⟩,⟨⟨Z749,Z4136,Z749,Z749⟩,(R u96 Z1652 96),Z2645,Z3620⟩,⟨Z971,(R u37 (R Z1888 u5 5) 37),Z2792,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R u101 Z1935 101),Z2840⟩,⟨⟨Z308,Z4006,Z308,Z308⟩,Z1224,(R u108 Z2205 108),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u76 Z545 76),Z4088,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1533,Z2426,Z3327⟩,⟨⟨(R u96 Z813 96),Z4156,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1728,Z2665,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3950,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z2886⟩,⟨⟨Z379,Z4023,Z379,Z379⟩,(R (R Z1336 u92 92) u122 122),(R u108 (R u76 Z2268 76) 108),Z3193⟩,⟨⟨Z621,Z4107,Z621,Z621⟩,Z1571,(R u121 Z2516 121),Z3458⟩,⟨Z897,Z1785,Z2687,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3969,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,Z2029,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),Z4040,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1390 u92 92),Z2343,Z3240⟩,⟨⟨Z687,Z4123,Z687,Z687⟩,Z1597,(R (R Z2616 u49 49) u59 59),Z3525⟩,⟨Z933,(R u108 Z1852 108),(R u101 (R u85 Z2745 85) 101),Z3832⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3986,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1180,(R (R Z2139 u41 41) u44 44),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z502,Z4057,Z502,Z502⟩,(R u85 Z1488 85),Z2379,(R u96 Z3300 96)⟩,⟨⟨Z773,Z4140,Z773,Z773⟩,(R u96 Z1656 96),Z2649,Z3645⟩,⟨Z982,(R u101 Z1892 101),Z2796,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3913,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1040 u92 92),(R u101 Z1939 101),Z2850⟩,⟨⟨Z332,Z4010,Z332,Z332⟩,(R u96 Z1228 96),(R u108 (R u76 Z2253 76) 108),(R u121 Z3132 121)⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,(R u96 Z1539 96),Z2432,Z3335⟩,⟨⟨(R u96 (R u76 Z820 76) 96),Z4160,(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,Z1752,Z2675,Z3722⟩⟩,⟨⟨⟨Z87,Z3954,Z87,Z87⟩,(R u21 Z1081 21),(R u101 Z1997 101),Z2891⟩,⟨⟨Z401,Z4027,Z401,Z401⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2285 37),Z3204⟩,⟨⟨Z647,Z4111,Z647,Z647⟩,(R u96 Z1582 96),Z2571,Z3491⟩,⟨Z920,Z1801,Z2691,Z3791⟩⟩,⟨⟨⟨Z151,Z3973,Z151,Z151⟩,(R u21 Z1142 21),Z2044,(R u121 Z2939 121)⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,Z1396,Z2358,Z3258⟩,⟨⟨Z715,Z4128,Z715,Z715⟩,(R u96 Z1634 96),Z2630,Z3572⟩,⟨Z944,(R u108 Z1859 108),Z2765,Z3861⟩⟩,⟨⟨⟨Z258,Z3993,Z258,Z258⟩,Z1201,(R u108 Z2158 108),(R u121 Z3026 121)⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,Z1500,Z2385,(R u96 Z3305 96)⟩,⟨⟨Z777,Z4144,Z777,Z777⟩,(R u37 (R u1 Z1666 1) 37),Z2653,Z3654⟩,⟨Z989,(R u101 Z1898 101),Z2803,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3917,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),Z1958,Z2856⟩,⟨⟨Z336,Z4014,Z336,Z336⟩,(R u121 Z1271 121),(R u108 (R u76 Z2258 76) 108),(R u121 Z3144 121)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4099,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1543,(R Z2457 u44 44),Z3390⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4164,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1758,Z2679,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3960,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1105 85),Z2011,Z2900⟩,⟨⟨Z405,Z4031,Z405,Z405⟩,(R (R Z1363 u25 25) u59 59),(R u101 Z2317 101),(R Z3209 u122 122)⟩,⟨⟨Z660,Z4115,Z660,Z660⟩,(R u96 Z1586 96),Z2586,Z3510⟩,⟨Z924,Z1812,Z2696,Z3823⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3978,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1158 85),Z2053,(R u121 Z2944 121)⟩,⟨⟨Z492,Z4048,Z492,Z492⟩,Z1447,Z2367,Z3262⟩,⟨⟨Z723,Z4132,Z723,Z723⟩,(R u96 Z1642 96),Z2641,Z3591⟩,⟨Z967,(R u37 Z1873 37),Z2769,Z3866⟩⟩,⟨⟨⟨Z287,Z3997,Z287,Z287⟩,(R u96 Z1216 96),Z2188,(R u121 Z3036 121)⟩,⟨⟨Z531,Z4080,Z531,Z531⟩,Z1518,Z2390,(R u96 Z3310 96)⟩,⟨⟨Z792,Z4148,Z792,Z792⟩,(R u101 (R u65 Z1703 65) 101),Z2657,Z3663⟩,⟨Z1011,(R u37 Z1907 37),Z2813,Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
