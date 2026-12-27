import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 417827) (lf 15033172022) (lf 417827) (lf 417827)) (lf 8560262142083443769480) (lf 106389051217826615441096736)) (node (node (lf 13490069641) (lf 3227973) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 15772450916) (lf 1433647) (lf 1433647)) (lf 62128917192721) (lf 66528037642313)) (node (node (lf 14295408787) (lf 3342701) (lf 14295408787) (lf 14295408787)) (lf 94905178124558541550665754) (lf 12617996333166656798742) (lf 140203773255855)) (node (node (lf 85837127663781805736280084) (lf 1335336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042054213) (lf 123709890978005) (lf 8255135803))) (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 15436636262) (lf 1368103) (lf 1368103)) (lf 7315529805) (lf 1859683)) (node (node (lf 25840603766799) (lf 3195211) (lf 25840603766799) (lf 25840603766799)) (node (lf 11745419407) (lf 17047576702) (lf 11745419407) (lf 11745419407)) (lf 132506252353681) (lf 1007723)) (node (node (lf 14429642899) (lf 3539315) (lf 14429642899) (lf 14429642899)) (lf 12685107357) (lf 53332287348809) (lf 132507192074417)) (node (node (lf 52231030448159) (lf 15302156388) (lf 52231030448159) (lf 52231030448159)) (lf 125908377182341) (lf 9298167940976811344076) (lf 139104664527069))) (node (node (node (lf 13221798021) (lf 3522857) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 13422649416) (lf 26940786663433) (lf 26940786663433)) (lf 1695823) (lf 9003056068993060733092)) (node (node (lf 82209907429036952849055752) (lf 3490135) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686289) (lf 14698602707) (lf 110016824868412175078228012)) (node (node (lf 1777825) (lf 3473791) (lf 1777825) (lf 1777825)) (lf 17114325179) (lf 15101272265) (lf 2023669)) (node (node (lf 8191210140627843104910) (lf 548904) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 118211393167559) (lf 69825364451415) (lf 1720444884026638398))) (node (node (node (lf 11208417415) (lf 3408183) (lf 11208417415) (lf 11208417415)) (node (lf 4094042157) (lf 125358687682646) (lf 4094042157) (lf 4094042157)) (lf 13893165199) (lf 62129454243941)) (node (node (lf 10403094675) (lf 3309923) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125460) (lf 9003002018649834406084) (lf 62129856897071)) (node (node (lf 120407194820755) (lf 10603487262) (lf 120407194820755) (lf 120407194820755)) (lf 2105521) (lf 1810525) (lf 16443547861)) (node (node (lf 10805829777) (lf 1597492) (lf 10805829777) (lf 10805829777)) (lf 40136939708425) (lf 122610245099679) (lf 17249050849)))) (node (node (node (node (lf 286739) (lf 3490065) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 983094) (lf 1466531) (lf 1466531)) (lf 1695949) (lf 12986944727638820388896)) (node (node (lf 24740957921293) (lf 3162439) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 132506252353743) (lf 132506789404901)) (node (node (lf 14295408773) (lf 3309935) (lf 14295408773) (lf 14295408773)) (lf 12819325083) (lf 135804653068487) (lf 9372022478413690945710)) (node (node (lf 121506572230805) (lf 1597475) (lf 121506572230805) (lf 121506572230805)) (lf 97926090784102505085681668) (lf 121510733455517) (lf 17114816731))) (node (node (node (lf 2483200005) (lf 3178785) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 16107724912) (lf 56628540153895) (lf 56628540153895)) (lf 7315496973) (lf 1876069)) (node (node (lf 113809185431687) (lf 3342667) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040452239) (lf 16912449656) (lf 16040452239) (lf 16040452239)) (lf 8855446076609906933904) (lf 2056427)) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (lf 16980091053) (lf 66526963769429) (lf 9445818464107210014896)) (node (node (lf 86441664369572614550798358) (lf 1335403) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8412670172895966150788) (lf 9298154428528259072156) (lf 9445872513900345000124))) (node (node (node (lf 2617319431) (lf 3260715) (lf 2617319431) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 138551887888456) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 6375989319) (lf 61029808365639)) (node (node (lf 6493974569610265067656) (lf 3490139) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691421747) (lf 51133264076821) (lf 139104396091597)) (node (node (lf 17044376608787) (lf 125353990062096) (lf 17044376608787) (lf 17044376608787)) (lf 140200551866527) (lf 6376087635) (lf 2007219)) (node (node (lf 18144022470673) (lf 14362001448) (lf 18144022470673) (lf 18144022470673)) (lf 118210990497927) (lf 69825364353055) (lf 9445881521099733975230))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 14362280022) (lf 7315365933) (lf 7315365933)) (lf 8781650092566125265038) (lf 66528037642343)) (node (node (lf 12013756563) (lf 3424613) (lf 12013756563) (lf 12013756563)) (lf 34638307680279) (lf 9003002017000365523092) (lf 69826438291503)) (node (node (lf 981886983818403986) (lf 10603749406) (lf 981886983818403986) (lf 981886983818403986)) (lf 565315) (lf 68725718605909) (lf 8121024600)) (node (node (lf 1319069) (lf 15033172020) (lf 1319069) (lf 1319069)) (lf 99135754527523827993837576) (lf 140202699579551) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 14228676692) (lf 29139809902597) (lf 29139809902597)) (lf 1695939) (lf 141302345490641)) (node (node (lf 95118293082253) (lf 3342663) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 15436021862) (lf 7449600047) (lf 7449600047)) (lf 132505178579145) (lf 131957033582820)) (node (node (lf 30238650327059) (lf 3441009) (lf 30238650327059) (lf 30238650327059)) (lf 1548349) (lf 9076798002144061571222) (lf 62129856913489)) (node (node (lf 6936696433977169445004) (lf 13423108168) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 125907840344261) (lf 123709890928797) (lf 68726792364093))) (node (node (node (lf 10000343173) (lf 3326241) (lf 10000343173) (lf 10000343173)) (node (lf 127005338427527) (lf 16913031292) (lf 127005338427527) (lf 127005338427527)) (lf 14027432077) (lf 13134568226422340206628)) (node (node (lf 113810124955783) (lf 3424597) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688745) (lf 6107603027) (lf 62129722662957)) (node (node (lf 10134659209) (lf 3441021) (lf 10134659209) (lf 10134659209)) (lf 34638576148511) (lf 119311441764553) (lf 9445818463007429755056)) (node (node (lf 87421577519247) (lf 983075) (lf 87421577519247) (lf 87421577519247)) (lf 56630687899719) (lf 69825498701915) (lf 2089087))) (node (node (node (lf 4764917767) (lf 3178801) (lf 4764917767) (lf 4764917767)) (node (lf 1433773) (lf 125358553464916) (lf 1433773) (lf 1433773)) (lf 7449731087) (lf 13208364209916567142438)) (node (node (lf 7674638256168252850312) (lf 3375457) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691405331) (lf 12544200349672429731860) (lf 139104127590573)) (node (node (lf 10404368998033204142098) (lf 10469310492) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564833) (lf 16846135515) (lf 2023603)) (node (node (lf 1297054836638056464) (lf 876584) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 127007486173319) (lf 123710025195679) (lf 141304359002353))) (node (node (node (lf 40134926016521) (lf 3178813) (lf 40134926016521) (lf 40134926016521)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 62128917192783) (lf 66527500754985)) (node (node (lf 29139004465171) (lf 3359079) (lf 29139004465171) (lf 29139004465171)) (lf 1396146124410372118) (lf 52232775720983) (lf 132507192058063)) (node (node (lf 33537051025429) (lf 117658348077086) (lf 33537051025429) (lf 33537051025429)) (lf 1614019) (lf 68725987057749) (lf 8121024600)) (node (node (lf 15100813469) (lf 16107044916) (lf 15100813469) (lf 15100813469)) (lf 128107132035271) (lf 9371954918371161194654) (lf 3260675)))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 15033983072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1925339) (lf 9445746397716005191840)) (node (node (lf 112711552966797) (lf 3457353) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 16108052592) (lf 12819243183) (lf 12819243183)) (lf 132505178579089) (lf 1925227)) (node (node (lf 47832447049751) (lf 3359091) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810925) (lf 1777753) (lf 13577312605488242360368)) (node (node (lf 8117414155484147122316) (lf 14362632278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907571875973) (lf 139103053717709) (lf 14020088513050138345532))) (node (node (node (lf 11074117765) (lf 3408169) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 117661166649416) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15906611405) (lf 130307766132901)) (node (node (lf 927837191354318991) (lf 3359063) (lf 927837191354318991) (lf 927837191354318991)) (lf 11216124826914795126800) (lf 6107586579) (lf 68726792429645)) (node (node (lf 1777815) (lf 3359103) (lf 1777815) (lf 1777815)) (lf 69823216672815) (lf 14564384969) (lf 811091)) (node (node (lf 122608365592731) (lf 17046683683) (lf 122608365592731) (lf 122608365592731)) (lf 56630151012359) (lf 53332690001951) (lf 69826438225983))) (node (node (node (lf 11208302727) (lf 3473717) (lf 11208302727) (lf 11208302727)) (node (lf 1925295) (lf 14228062292) (lf 1925295) (lf 1925295)) (lf 16040730831) (lf 9076843046387410583718)) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 29140480991253) (lf 121510330785941) (lf 9298226494919463764140)) (node (node (lf 102814874558611) (lf 117658213859356) (lf 102814874558611) (lf 102814874558611)) (lf 2105533) (lf 14967070875) (lf 1859763)) (node (node (lf 123705863954589) (lf 16912449576) (lf 123705863954589) (lf 123705863954589)) (lf 8486466157489704943750) (lf 140202833862863) (lf 17249067249))) (node (node (node (lf 13490004103) (lf 3277119) (lf 13490004103) (lf 13490004103)) (node (lf 12684992653) (lf 138553498501216) (lf 12684992653) (lf 12684992653)) (lf 53331750395921) (lf 62129454227497)) (node (node (lf 46732801122309) (lf 3506535) (lf 46732801122309) (lf 46732801122309)) (lf 4094124083) (lf 52232641372183) (lf 132507191861423)) (node (node (lf 51131384602653) (lf 15771877406) (lf 51131384602653) (lf 51131384602653)) (lf 1613893) (lf 68725987057693) (lf 8389615707)) (node (node (lf 15100813457) (lf 548918) (lf 15100813457) (lf 15100813457)) (lf 8560262142083443769540) (lf 1843297) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 811043) (lf 15301640246) (lf 811043) (lf 811043)) (lf 8560262142083443753096) (lf 12986944728738600517664)) (node (node (lf 900799099506311300) (lf 3260741) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 131956697071716) (lf 3288719399) (lf 3288719399)) (lf 123709085573321) (lf 66528037642281)) (node (node (lf 117108525670547) (lf 3211631) (lf 117108525670547) (lf 117108525670547)) (lf 12819341499) (lf 12617996332616565440534) (lf 9372026984762366017742)) (node (node (lf 85837127663781805736230924) (lf 426019) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 46734143692805) (lf 139103322218715) (lf 17114833147))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 1925187) (lf 30239724216359) (lf 30239724216359)) (lf 6241755205) (lf 6913040483)) (node (node (lf 9961593105864873598982) (lf 3244363) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16040452263) (lf 16107110512) (lf 16040452263) (lf 16040452263)) (lf 8855446076609906966728) (lf 1941739)) (node (node (lf 10671546503) (lf 3252619) (lf 10671546503) (lf 10671546503)) (lf 16980091067) (lf 66526963769431) (lf 132507057856721)) (node (node (lf 34636696870935) (lf 15435874339) (lf 34636696870935) (lf 34636696870935)) (lf 7822338331541218279556) (lf 8265136760400524181660) (lf 139104127525053))) (node (node (node (lf 7231862348606289805445) (lf 3162411) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 15772221512) (lf 26940786647049) (lf 26940786647049)) (lf 5436465223) (lf 9003074083391570215076)) (node (node (lf 97316511015053) (lf 3539287) (lf 97316511015053) (lf 97316511015053)) (lf 16174686381) (lf 14430134419) (lf 139104396091621)) (node (node (lf 1777801) (lf 3506559) (lf 1777801) (lf 1777801)) (lf 12819226783) (lf 1008925627905638600) (lf 2056437)) (node (node (lf 8191210140627843072142) (lf 1597480) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 127007486189767) (lf 69825364418639) (lf 14093884496544365527102))) (node (node (node (lf 13355901063) (lf 3424567) (lf 13355901063) (lf 13355901063)) (node (lf 7315267629) (lf 126458199326806) (lf 7315267629) (lf 7315267629)) (lf 16040845519) (lf 66527500755045)) (node (node (lf 12013707411) (lf 3342691) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 8117540287063797563540) (lf 69826572574799)) (node (node (lf 120409073901723) (lf 10940039198) (lf 120409073901723) (lf 120409073901723)) (lf 2105505) (lf 53332555817045) (lf 17114783975)) (node (node (lf 123705863954577) (lf 13422362676) (lf 123705863954577) (lf 123705863954577)) (lf 99135754527527676485877828) (lf 140202699612319) (lf 17248952545)))) (node (node (node (node (lf 9518817198302440767492) (lf 3358995) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1859747) (lf 13422362691) (lf 1859747) (lf 1859747)) (lf 1679555) (lf 123710025212121)) (node (node (lf 42333143965709) (lf 3211591) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154436111) (lf 15435915366) (lf 3154436111) (lf 3154436111)) (lf 123709085573265) (lf 128108608659657)) (node (node (lf 117108525670533) (lf 3342703) (lf 117108525670533) (lf 117108525670533)) (lf 12550824091) (lf 122609976533143) (lf 1974385)) (node (node (lf 103914386186381) (lf 1335363) (lf 103914386186381) (lf 103914386186381)) (lf 97926681079912863791333380) (lf 139103053766813) (lf 17114816699))) (node (node (node (lf 4630683653) (lf 3211553) (lf 4630683653) (lf 4630683653)) (node (lf 56627600613383) (lf 983107) (lf 56627600613383) (lf 56627600613383)) (lf 14027432133) (lf 59930162520133)) (node (node (lf 96217938927759) (lf 3359055) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 17046683768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8855446076609772716176) (lf 1941613)) (node (node (lf 118208171532423) (lf 3375485) (lf 118208171532423) (lf 118208171532423)) (lf 16980091037) (lf 66526426865737) (lf 8892402629997261095088)) (node (node (lf 86441664369572614550765582) (lf 1925283) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1630279) (lf 9298167940976408625308) (lf 9445872513899808129212))) (node (node (node (lf 4764803079) (lf 3309867) (lf 4764803079) (lf 4764803079)) (node (lf 10920940892388331929608) (lf 139651399532616) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7449731143) (lf 13208364209916567371846)) (node (node (lf 7674566190327676371080) (lf 3277149) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959857203) (lf 48933972254741) (lf 139104396091565)) (node (node (lf 32437673631771) (lf 9664659472) (lf 32437673631771) (lf 32437673631771)) (lf 140200551768223) (lf 104576584825608357357961242) (lf 2056439)) (node (node (lf 53328528793629) (lf 15033172008) (lf 53328528793629) (lf 53328528793629)) (lf 127007083520135) (lf 105785658223678075989245982) (lf 9445881521099197104318))) (node (node (node (lf 40134925950983) (lf 3359035) (lf 40134925950983) (lf 40134925950983)) (node (lf 7315234829) (lf 138552827412566) (lf 7315234829) (lf 7315234829)) (lf 1712209) (lf 62129454243913)) (node (node (lf 14161240211) (lf 3457381) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 9003002018649834291348) (lf 110620845065368920025317422)) (node (node (lf 981886983952621714) (lf 13087522846) (lf 981886983952621714) (lf 981886983952621714)) (lf 581699) (lf 51133398294557) (lf 991336)) (node (node (lf 15100813469) (lf 15301640244) (lf 15100813469) (lf 15100813469)) (lf 99135754527527676485877768) (lf 140202699514015) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 14362001475) (lf 55528894308389) (lf 55528894308389)) (lf 1794255) (lf 123709890961617)) (node (node (lf 112710479126669) (lf 3375433) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468943) (lf 138553901154406) (lf 7449468943) (lf 7449468943)) (lf 114912724066449) (lf 128108541542600)) (node (node (lf 47830836371475) (lf 3457393) (lf 47830836371475) (lf 47830836371475)) (lf 33539064504349) (lf 9076770979996205891734) (lf 13577312605488510992464)) (node (node (lf 8117288054694580748428) (lf 14227767331) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 112713432342661) (lf 139103322218701) (lf 1711436586065690716))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (node (lf 95668720124038) (lf 17046683715) (lf 95668720124038) (lf 95668720124038)) (lf 14832738501) (lf 13134550210374361710628)) (node (node (lf 113811198697607) (lf 3473749) (lf 113811198697607) (lf 113811198697607)) (lf 26941055115281) (lf 5704933395) (lf 68727060930637)) (node (node (lf 1237141) (lf 3473789) (lf 1237141) (lf 1237141)) (lf 69823216705591) (lf 14564384981) (lf 1007715)) (node (node (lf 122606218076311) (lf 1335416) (lf 122606218076311) (lf 122606218076311)) (lf 47833655336967) (lf 53332690034719) (lf 69827243663455))) (node (node (node (lf 4765048839) (lf 3375413) (lf 4765048839) (lf 4765048839)) (node (lf 1532077) (lf 126458065109076) (lf 1532077) (lf 1532077)) (lf 100949364644900102929432590) (lf 9076870068535266394310)) (node (node (lf 7674638256168252833928) (lf 3408225) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 12544182333624451366932) (lf 130307497500845)) (node (node (lf 87421711769747) (lf 10469531676) (lf 87421711769747) (lf 87421711769747)) (lf 2105535) (lf 14832853147) (lf 2056419)) (node (node (lf 10805829789) (lf 1925160) (lf 10805829789) (lf 10805829789)) (lf 127008023044231) (lf 123710025162959) (lf 141304359002337))) (node (node (node (lf 9740205138888510980100) (lf 3277117) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12684992677) (lf 15772418144) (lf 12684992677) (lf 12684992677)) (lf 53331750395977) (lf 57731273269289)) (node (node (lf 46732801122323) (lf 3408231) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973036613654) (lf 48934106488855) (lf 132507192058031)) (node (node (lf 51131384569883) (lf 123155906297886) (lf 51131384569883) (lf 51131384569883)) (lf 1630403) (lf 53332555767837) (lf 8121024600)) (node (node (lf 1319057) (lf 983092) (lf 1319057) (lf 1319057)) (lf 128106595147913) (lf 9371954918371161129118) (lf 3293443)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 15301640259) (lf 125905692565637) (lf 125905692565637)) (lf 1053962173398220994) (lf 9445746397716005126304)) (node (node (lf 918828891648401540) (lf 3490121) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702671) (lf 983147) (lf 11879702671) (lf 11879702671)) (lf 132506252353737) (lf 893035)) (node (node (lf 47832446984199) (lf 3391859) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810909) (lf 53332287348821) (lf 13577312604388730732592)) (node (node (lf 8117414157133615890572) (lf 15033172003) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125908377247941) (lf 121510330736797) (lf 1711436585126035516))) (node (node (node (lf 13221601413) (lf 3424553) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 123158724870216) (lf 26940786663461) (lf 26940786663461)) (lf 14832738445) (lf 9003074085041039229124)) (node (node (lf 927837191354310790) (lf 3408215) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702673) (lf 14430150867) (lf 68726792429613)) (node (node (lf 1319061) (lf 3383707) (lf 1319061) (lf 1319061)) (lf 69823216672799) (lf 123709622493385) (lf 811059)) (node (node (lf 7010483411371519295630) (lf 17046986878) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 56630687883271) (lf 69825498701903) (lf 1720444884832075870))) (node (node (node (lf 13355786375) (lf 3506485) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064430754) (lf 138552693194836) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14027448463) (lf 9076870068535266164902)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (lf 33538661720085) (lf 121510599237829) (lf 1957999)) (node (node (lf 120407060603027) (lf 123155772080156) (lf 120407060603027) (lf 120407060603027)) (lf 12685025441) (lf 14698569883) (lf 9224480056518695862450)) (node (node (lf 10805829777) (lf 17046683688) (lf 10805829777) (lf 10805829777)) (lf 1646665) (lf 123710025097375) (lf 17249067233))) (node (node (node (lf 9731907717) (lf 3350935) (lf 9731907717) (lf 9731907717)) (node (lf 15906349229) (lf 139653010145376) (lf 15906349229) (lf 15906349229)) (lf 62128917192777) (lf 66527500738633)) (node (node (lf 10182836931262867980292) (lf 3539303) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094124059) (lf 12617996333166656897094) (lf 140203773452495)) (node (node (lf 33537050976269) (lf 131951999451166) (lf 33537050976269) (lf 33537050976269)) (lf 46734412161093) (lf 68725718556749) (lf 8389615675)) (node (node (lf 1335331) (lf 13422362678) (lf 1335331) (lf 1335331)) (lf 7969930299079227113608) (lf 53332690018337) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 1925174) (lf 1351843) (lf 1351843)) (lf 647245) (lf 12986944728738600452128)) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 15301804132) (lf 4228259887) (lf 4228259887)) (lf 132505178595529) (lf 62129453998121)) (node (node (lf 10537312389) (lf 3244399) (lf 10537312389) (lf 10537312389)) (lf 12685107379) (lf 119311441649815) (lf 8855513644349823500462)) (node (node (lf 88521223397525) (lf 1335348) (lf 88521223397525) (lf 88521223397525)) (lf 55530236715013) (lf 123709890977949) (lf 16980599003))) (node (node (node (lf 2483101701) (lf 3522845) (lf 2483101701) (lf 2483101701)) (node (lf 56628003282983) (lf 1597547) (lf 56628003282983) (lf 56628003282983)) (lf 7315497029) (lf 106993846205060452603936802)) (node (node (lf 87420906365063) (lf 3260747) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819226767) (lf 138554572243056) (lf 12819226767) (lf 12819226767)) (lf 8855378520966094717072) (lf 1958123)) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (lf 139100906021021) (lf 66526426882121) (lf 132507057856689)) (node (node (lf 34636696838159) (lf 15436374118) (lf 34636696838159) (lf 34636696838159)) (lf 8412634141899923931268) (lf 9298167940976811344028) (lf 9445872513900345131228))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 10920688686960707141640) (lf 131954818023496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6376005711) (lf 9003074085041038983332)) (node (node (lf 114908697059465) (lf 3391835) (lf 114908697059465) (lf 114908697059465)) (lf 16174686353) (lf 14698569875) (lf 132507057823949)) (node (node (lf 972865490509791368) (lf 3539327) (lf 972865490509791368) (lf 972865490509791368)) (lf 17114325167) (lf 1794139) (lf 2007267)) (node (node (lf 8191210140077751713934) (lf 13422362664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 113812943986823) (lf 52232641437727) (lf 9445881521099734106334))) (node (node (node (lf 13356032135) (lf 3473719) (lf 13356032135) (lf 13356032135)) (node (lf 4094009381) (lf 15772336214) (lf 4094009381) (lf 4094009381)) (lf 14966972559) (lf 57731273498697)) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 9003002018649834406036) (lf 69826572574767)) (node (node (lf 837756402579759250) (lf 10603528222) (lf 837756402579759250) (lf 837756402579759250)) (lf 1153025970829394080) (lf 68725987057755) (lf 17114783959)) (node (node (lf 15100813471) (lf 14227767348) (lf 15100813471) (lf 15100813471)) (lf 99135164195684672269221896) (lf 140202699579599) (lf 1157564759124345056)))) (node (node (node (node (lf 1106053) (lf 3490067) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 13423370312) (lf 1351717) (lf 1351717)) (lf 1794253) (lf 123710025212113)) (node (node (lf 86321394720901) (lf 3227975) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 15772467302) (lf 7449468967) (lf 7449468967)) (lf 132505178595473) (lf 132506789404873)) (node (node (lf 954848892909928580) (lf 3375473) (lf 954848892909928580) (lf 954848892909928580)) (lf 16845856923) (lf 9076798002144061571270) (lf 62129856946257)) (node (node (lf 121506572230797) (lf 1597603) (lf 121506572230797) (lf 121506572230797)) (lf 97926681115943859833552900) (lf 123709890928845) (lf 2072701))) (node (node (node (lf 4630814725) (lf 3244321) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 1597560) (lf 56628540203047) (lf 56628540203047)) (lf 14832771277) (lf 59930430971973)) (node (node (lf 113810124972175) (lf 3375445) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 1728595) (lf 68727060930661)) (node (node (lf 963857191810515078) (lf 3391869) (lf 963857191810515078) (lf 963857191810515078)) (lf 139100905906333) (lf 66526963769417) (lf 9445818464107209818288)) (node (node (lf 122606352326811) (lf 16107044899) (lf 122606352326811) (lf 122606352326811)) (lf 47834058006599) (lf 1826911) (lf 9335178535360133824700))) (node (node (node (lf 4764852231) (lf 3326251) (lf 4764852231) (lf 4764852231)) (node (lf 10920940892388331913224) (lf 117661971955796) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 5302181903) (lf 13208364209916567371814)) (node (node (lf 7674638247921714299016) (lf 3211615) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 51132995510293) (lf 132507057627309)) (node (node (lf 50029859676187) (lf 86871887822876) (lf 50029859676187) (lf 50029859676187)) (lf 1564861) (lf 14967087323) (lf 2023651)) (node (node (lf 53328528793617) (lf 15301640232) (lf 53328528793617) (lf 53328528793617)) (lf 127008023109831) (lf 123710025195735) (lf 9445881518900173848766))) (node (node (node (lf 40133315338245) (lf 3391803) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 53331750412361) (lf 62129454243881)) (node (node (lf 7748434236364146507923) (lf 3506533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036711974) (lf 1761367) (lf 110621361574202983892762670)) (node (node (lf 1286173) (lf 109961766567966) (lf 1286173) (lf 1286173)) (lf 680003) (lf 68725718605853) (lf 991320)) (node (node (lf 10805813393) (lf 15435874356) (lf 10805813393) (lf 10805813393)) (lf 99135754527527676485861384) (lf 9371954918371161194702) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 55528088969221) (lf 14362894422) (lf 55528088969221) (lf 55528088969221)) (lf 1925327) (lf 9445746397716005191888)) (node (node (lf 95118293049477) (lf 3408201) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122137102) (lf 139653412798566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 132506252353741) (lf 131957033582792)) (node (node (lf 47832446984211) (lf 3482023) (lf 47832446984211) (lf 47832446984211)) (lf 68723570860085) (lf 9076798002144061472918) (lf 13577312605488510992432)) (node (node (lf 8117414157133615939732) (lf 14228414548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125908377215173) (lf 123709890863261) (lf 1711436586065690684))) (node (node (node (lf 13221568645) (lf 3227941) (lf 13221568645) (lf 13221568645)) (node (lf 126455515504802) (lf 17047249022) (lf 126455515504802) (lf 126455515504802)) (lf 15906480325) (lf 13134568226422339960868)) (node (node (lf 113811198828687) (lf 3490133) (lf 113811198828687) (lf 113811198828687)) (lf 62125695672361) (lf 6107619411) (lf 68727060930605)) (node (node (lf 1319063) (lf 3506557) (lf 1319063) (lf 1319063)) (lf 69823216705567) (lf 123709622509769) (lf 1007699)) (node (node (lf 105014032031887) (lf 16912449571) (lf 105014032031887) (lf 105014032031887)) (lf 56629748359175) (lf 53332690001999) (lf 69827243663423))) (node (node (node (lf 9597689991) (lf 3391797) (lf 9597689991) (lf 9597689991)) (node (lf 1925293) (lf 15772319828) (lf 1925293) (lf 1925293)) (lf 14027448519) (lf 9076870068535266394278)) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (lf 102266595197074) (lf 12544200348022960848916) (lf 8855504637150434525356)) (node (node (lf 102815008792731) (lf 109961632350236) (lf 102815008792731) (lf 102815008792731)) (lf 17248542881) (lf 14967070931) (lf 2056403)) (node (node (lf 88521357631633) (lf 16107044904) (lf 88521357631633) (lf 88521357631633)) (lf 7896134315035445444742) (lf 140202833862871) (lf 17249067261))) (node (node (node (lf 9731907719) (lf 3326269) (lf 9731907719) (lf 9731907719)) (node (lf 11611185293) (lf 131956428636256) (lf 11611185293) (lf 11611185293)) (lf 62127843418185) (lf 66528037642341)) (node (node (lf 29139004465157) (lf 3424615) (lf 29139004465157) (lf 29139004465157)) (lf 1531963) (lf 52232641470487) (lf 140203907735759)) (node (node (lf 33537319477269) (lf 125354929586206) (lf 33537319477269) (lf 33537319477269)) (lf 1728707) (lf 68725987057741) (lf 2056315)) (node (node (lf 15100813457) (lf 16912449588) (lf 15100813457) (lf 15100813457)) (lf 114912455598217) (lf 9371954918370892693662) (lf 3326211)))) (node (node (node (node (lf 1597587) (lf 3293467) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 15302418532) (lf 94569074278532) (lf 94569074278532)) (lf 1679437) (lf 9445746397715736690848)) (node (node (lf 918828892453707908) (lf 3539273) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040468655) (lf 1925240) (lf 16040468655) (lf 16040468655)) (lf 123709085524113) (lf 909419)) (node (node (lf 10256777031044682629126) (lf 3473779) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570745373) (lf 48934106603593) (lf 132507192107217)) (node (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (lf 117111747289221) (lf 139103053717661) (lf 141304224768237))) (node (node (node (lf 11074183301) (lf 3457321) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 125357748158536) (lf 22542605918217) (lf 22542605918217)) (lf 15906480269) (lf 9003074085041039229092)) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (lf 16174686383) (lf 14698586323) (lf 110016382146554406048989228)) (node (node (lf 1220745) (lf 3408255) (lf 1220745) (lf 1220745)) (lf 11732696719070832476190) (lf 15101272277) (lf 679987)) (node (node (lf 8191075032088930599054) (lf 426024) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 98531217785703672605851654) (lf 53332689936415) (lf 1720444884832075838))) (node (node (node (lf 11208351879) (lf 3522869) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (lf 14966972615) (lf 9076870067985174806694)) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464594523139899412) (lf 134705007206597) (lf 69826572574823)) (node (node (lf 120409073885339) (lf 131951865233436) (lf 120409073885339) (lf 120409073885339)) (lf 17248526513) (lf 16846119067) (lf 16980549861)) (node (node (lf 1319071) (lf 442420) (lf 1319071) (lf 1319071)) (lf 44535120453701) (lf 140202833862815) (lf 141304224686305))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906218125) (lf 126459138850916) (lf 15906218125) (lf 15906218125)) (lf 53331750363153) (lf 66527500738601)) (node (node (lf 10182981046450943836164) (lf 3178861) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8254890043) (lf 12617996333166656897046) (lf 140203773452463)) (node (node (lf 51131384569877) (lf 10604183582) (lf 51131384569877) (lf 51131384569877)) (lf 55530505183301) (lf 68725718556701) (lf 8523833435)) (node (node (lf 303139) (lf 14227767350) (lf 303139) (lf 303139)) (lf 8560226109437932765320) (lf 53332689952801) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 16107044918) (lf 1368227) (lf 1368227)) (lf 12175328519692063703106) (lf 12986944728738332016672)) (node (node (lf 15944059559941) (lf 3342661) (lf 15944059559941) (lf 15944059559941)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 114912858284177) (lf 66527500509225)) (node (node (lf 14295474325) (lf 3285391) (lf 14295474325) (lf 14295474325)) (lf 12685107355) (lf 122609976631495) (lf 9372026984762365821102)) (node (node (lf 86322065875085) (lf 442403) (lf 86322065875085) (lf 86322065875085)) (lf 55531042021381) (lf 139103053766869) (lf 16980598971))) (node (node (node (lf 4630585349) (lf 3490079) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546759) (lf 16107044931) (lf 30239321546759) (lf 30239321546759)) (lf 7315628109) (lf 15504023779)) (node (node (lf 96216999387271) (lf 3293515) (lf 96216999387271) (lf 96216999387271)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 8855446076609906966672) (lf 1925347)) (node (node (lf 14429642887) (lf 3187075) (lf 14429642887) (lf 14429642887)) (lf 12684992669) (lf 53332287332425) (lf 9445818464107210014928)) (node (node (lf 52231030431767) (lf 1925155) (lf 52231030431767) (lf 52231030431767)) (lf 8412670170696942895236) (lf 9298167940976811278492) (lf 9445872513900345131196))) (node (node (node (lf 1543577607) (lf 3244331) (lf 1543577607) (lf 1543577607)) (node (lf 10920940892388331929636) (lf 13422755912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 7449747535) (lf 1892455)) (node (node (lf 114910844559501) (lf 3440987) (lf 114910844559501) (lf 114910844559501)) (lf 1080961229026328720) (lf 1744981) (lf 132507057823917)) (node (node (lf 1269787) (lf 116557896908816) (lf 1269787) (lf 1269787)) (lf 17114325151) (lf 6376104027) (lf 2007251)) (node (node (lf 1318945) (lf 14227767336) (lf 1318945) (lf 1318945)) (lf 127008023060679) (lf 69825364418591) (lf 9445881521099734106302))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 131955757547606) (lf 7315234853) (lf 7315234853)) (lf 16040714383) (lf 57731273498665)) (node (node (lf 12013723795) (lf 3391845) (lf 12013723795) (lf 12013723795)) (lf 1387141674136010772) (lf 9002984002601856041108) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 10603626526) (lf 981871590655615122) (lf 981871590655615122)) (lf 1597507) (lf 53332555816989) (lf 16577781975)) (node (node (lf 10805813393) (lf 14362001460) (lf 10805813393) (lf 10805813393)) (lf 99135754491495030974873608) (lf 122609976598687) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3522835) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 14227767363) (lf 29140078370853) (lf 29140078370853)) (lf 1925325) (lf 123710025179345)) (node (node (lf 95117487743109) (lf 3293511) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228243471) (lf 131956831289446) (lf 4228243471) (lf 4228243471)) (lf 123709085556937) (lf 132506789388489)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 8191327264458147414166) (lf 62129856946225)) (node (node (lf 121506572181645) (lf 13422362659) (lf 121506572181645) (lf 121506572181645)) (lf 117111747322053) (lf 139103322218709) (lf 68727732019261))) (node (node (node (lf 9463472261) (lf 3293473) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137479) (lf 16912449603) (lf 56628540137479) (lf 56628540137479)) (lf 15906513101) (lf 13134568226422340206660)) (node (node (lf 96217938911367) (lf 3391829) (lf 96217938911367) (lf 96217938911367)) (lf 26941189333009) (lf 5839167571) (lf 62129722662989)) (node (node (lf 10805764245) (lf 3416479) (lf 10805764245) (lf 10805764245)) (lf 1564735) (lf 123709622509781) (lf 9445818464106941382832)) (node (node (lf 88521357582479) (lf 16107462768) (lf 88521357582479) (lf 88521357582479)) (lf 56630151028807) (lf 53332690034775) (lf 9445872510601273245884))) (node (node (node (lf 2617434119) (lf 3457327) (lf 2617434119) (lf 2617434119)) (node (lf 10994736881380318609442) (lf 123159530176596) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 7449862223) (lf 13208337187768711561254)) (node (node (lf 7674638256168252850316) (lf 3318163) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959873587) (lf 12544200349672429731908) (lf 139104127590605)) (node (node (lf 10404224882845128286226) (lf 10469269532) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1564849) (lf 14832853203) (lf 2023635)) (node (node (lf 53328528777233) (lf 15435874344) (lf 53328528777233) (lf 53328528777233)) (lf 118211393151111) (lf 140202833862875) (lf 9408965512754617893054))) (node (node (node (lf 40134925950981) (lf 3440955) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879686285) (lf 125359358771296) (lf 11879686285) (lf 11879686285)) (lf 62127843434569) (lf 66527500755017)) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (lf 1396149973036711958) (lf 52232775721031) (lf 140203907735783)) (node (node (lf 33537319477275) (lf 116558836432926) (lf 33537319477275) (lf 33537319477275)) (lf 811075) (lf 53332555767885) (lf 8121024600)) (node (node (lf 123705863938193) (lf 1925172) (lf 123705863938193) (lf 123705863938193)) (lf 114912455614661) (lf 8265145767599913156766) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 15033172035) (lf 55528894275589) (lf 55528894275589)) (lf 1794243) (lf 8302034753247350751392)) (node (node (lf 112710479093893) (lf 3424585) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 16107044971) (lf 11879702695) (lf 11879702695)) (lf 123709085556881) (lf 131957033566408)) (node (node (lf 30238650327047) (lf 3539313) (lf 30238650327047) (lf 30238650327047)) (lf 33538661785629) (lf 9076798001593970114710) (lf 13577312605488510795824)) (node (node (lf 8117414157133615939724) (lf 14362001443) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117111478853765) (lf 139103322218653) (lf 1711436586065559612))) (node (node (node (lf 10000375941) (lf 3375401) (lf 10000375941) (lf 10000375941)) (node (lf 126455045701766) (lf 116561655005256) (lf 126455045701766) (lf 126455045701766)) (lf 13758931085) (lf 130307766132933)) (node (node (lf 927837190414786694) (lf 3539285) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695639569) (lf 5839151123) (lf 62129722466349)) (node (node (lf 1237129) (lf 3539325) (lf 1237129) (lf 1237129)) (lf 34638307647519) (lf 15101272279) (lf 1007667)) (node (node (lf 122606218076303) (lf 16912769148) (lf 122606218076303) (lf 122606218076303)) (lf 56630687948871) (lf 69825498701911) (lf 69827243532351))) (node (node (node (lf 10134560903) (lf 3424565) (lf 10134560903) (lf 10134560903)) (node (lf 1532079) (lf 131955623329876) (lf 1532079) (lf 1532079)) (lf 14966989007) (lf 8781695141208057757862)) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (lf 33538661834773) (lf 12544200349672429617172) (lf 9298240007368015970476)) (node (node (lf 120407194837147) (lf 116558702215196) (lf 120407194837147) (lf 120407194837147)) (lf 1548465) (lf 16846151899) (lf 1859795)) (node (node (lf 10805829789) (lf 983080) (lf 10805829789) (lf 10805829789)) (lf 8486430125394151096454) (lf 123710025162911) (lf 141304358904033))) (node (node (node (lf 110510650499207) (lf 3211583) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218149) (lf 15033368672) (lf 15906218149) (lf 15906218149)) (lf 62128917192781) (lf 62129454227529)) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (lf 4228358203) (lf 47834326425623) (lf 140203907735727)) (node (node (lf 51129505521685) (lf 126454441230366) (lf 51129505521685) (lf 51129505521685)) (lf 1859779) (lf 53332555702301) (lf 8523849851)) (node (node (lf 1843361) (lf 17046683700) (lf 1843361) (lf 1843361)) (lf 128106595131529) (lf 9371950412022486253726) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3326235) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125355399856260) (lf 15435874371) (lf 125355399856260) (lf 125355399856260)) (lf 5436448837) (lf 9445746396616225063072)) (node (node (lf 17043571204103) (lf 3162443) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819226791) (lf 16913358972) (lf 12819226791) (lf 12819226791)) (lf 132505178546321) (lf 876643)) (node (node (lf 10671546515) (lf 3506547) (lf 10671546515) (lf 10671546515)) (lf 11658900734477227884572) (lf 66526426882133) (lf 132507192107185)) (node (node (lf 52229017165847) (lf 15301640227) (lf 52229017165847) (lf 52229017165847)) (lf 125907840311429) (lf 139103053652125) (lf 141304224653533))) (node (node (node (lf 13221666949) (lf 3506473) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 126457259802696) (lf 57727112241189) (lf 57727112241189)) (lf 8707854109071898083468) (lf 8707908163813707907236)) (node (node (lf 82209907429028706310520840) (lf 3473751) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132503030849681) (lf 14295916691) (lf 110016824881924623630434348)) (node (node (lf 1777813) (lf 3441023) (lf 1777813) (lf 1777813)) (lf 12819325087) (lf 14564368585) (lf 1666398938913718322)) (node (node (lf 8191210140627843104918) (lf 442408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 98531217821735768159698950) (lf 69825498701855) (lf 1720444884831944766))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 3288703013) (lf 123159664394326) (lf 3288703013) (lf 3288703013)) (lf 16040714439) (lf 1908841)) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (lf 1387141674136125476) (lf 121510330671253) (lf 62129856897103)) (node (node (lf 102815008776339) (lf 10469965852) (lf 102815008776339) (lf 102815008776339)) (lf 17248526497) (lf 9224371956933029675162) (lf 16980549845)) (node (node (lf 15100813471) (lf 548916) (lf 15100813471) (lf 15100813471)) (lf 48933166964805) (lf 140202699612375) (lf 17249050865))) (node (node (node (lf 13490004101) (lf 3178821) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 15301697636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 62127843385361) (lf 57731139051561)) (node (node (lf 10537312403) (lf 3309933) (lf 10537312403) (lf 10537312403)) (lf 8254906427) (lf 12617969311018801217558) (lf 131407143362735)) (node (node (lf 85837127537679366701088780) (lf 327715) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 42336097181701) (lf 105181121517887267174711324) (lf 8523833403)) (node (node (lf 319523) (lf 14362001462) (lf 319523) (lf 319523)) (lf 8560262138234951729288) (lf 12986944728738600517712) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2ab62968529146d 0x2abe1d8852109f5 0x2ac65268523149d 0x2ac4294851f14bd) (w 0x2ace49288d49563 0xcec55ac7770f7d 0x2ae625784fc956f 0x2aee13982750321)) (q (w 0x2af63c98735099d 0x1fec3fe89311166 0x19dc31a88e911d6 0x96a55fc6ad0702) (w 0x1efa1a0c341068a 0x1f6c30f4ac18e6a 0x2b1649788e69587 0x1eaa563c4370135))) (q (q (w 0x14323d5c7af0e86 0x22e23d7c7650bca 0x2b2e4498ac99276 0x219c327873b05e1) (w 0x23043fe87ff11ee 0x19cc1148501117e 0x24ec42f47fd8762 0x2b3e2df8ab6959b)) (q (w 0x234c568c92f1259 0x180c56ac79315a7 0x18fc3a2864495af 0xce411182ec8c7f) (w 0x20cc4238219049e 0x1f9c3f687e90fde 0xaa405b46458016 0x2b6636e87bc9067)))) (q (q (q (w 0x2b6e3a787550f89 0x1394361803f0749 0x1d7c3c287a509c2 0xc1c0b54add897a) (w 0xbba56fc1930336 0x219c570c7bf0e6e 0x23043fd87ff127e 0x1cf427e4ae3917a)) (q (w 0x13ac3a384e295cb 0x13ae3aa84e489c7 0xbba573c75f0f4a 0x2bae08c8ae98592) (w 0x2bb63af87830f49 0x2bbe257851d09a1 0x494578c7650a21 0x2bd649d893895e7))) (q (q (w 0x46427f4af79256 0x143c3a7851495f3 0x14562e983c10a1f 0x243a57dc39709cd) (w 0x1c4c3c98afd95a2 0x2c063a587a495ff 0x2c0e19f834304b5 0x2c16523853f14b1)) (q (w 0x2c1e53b8541148d 0x2c263c187d50f51 0x2c2e45c893b1159 0x2c3653b81e512f9) (w 0x208642b89251041 0xb7618b82dd0306 0x201c587c9291141 0x1c00080a3080e))))) (q (q (q (q (w 0x7dc0ee8972800f 0x271c29e89ca8147 0x2c4649d88d0900f 0x2c563038b139272) (w 0x147c27d8b0b09a5 0x246439f4b17895e 0x1f6c30c49199006 0x28ec29f8a4e9633)) (q (w 0x150429e8a369637 0x249442b4b1b9636 0x2c7e1e48066963b 0x2c8655487d51555) (w 0x2c8e47b8915117d 0x18ca592cacd10a5 0x24bc4574b278e72 0x22e2595c8d31653))) (q (q (w 0x2cb627d88b99622 0x2362597c3c70cb1 0x2cc630288d991b6 0x144a599c8d30c09) (w 0x24944584b35878e 0x2ce62eb8510966f 0x13ec59dc7350f75 0x2cfe5958600967b)) (q (w 0x1e9a5a0c38f09c1 0xf242874b438f06 0x2d1e3318a6e968b 0x6ea4a6c1e91299) (w 0xd0452e4b4983a6 0xbb25a5c99514aa 0x138a145c28f0516 0x74c0de428f871e)))) (q (q (q (w 0x2d3e42f82ec969b 0xb8a5a8c49b0c3d 0x24ec4864b538592 0x2d5e36187aa96ab) (w 0x2962411c7ff1045 0x233c4534b598ebe 0x2d6e12784071096 0x114622684511679)) (q (w 0x1ea259ec3c9003d 0x1fdc4264b5d8ebe 0xd1c0e1484d849e 0x2d8639d863296bf) (w 0x2bca5b1c78704b5 0x74c0a24af38bd2 0x16743af84e496cb 0xffc215840096cf))) (q (q (w 0x20663fb881896d3 0x7a5b5c92f10a9 0x1ea2516c9b3145a 0x1b243d54b6d8e8e) (w 0x236c42d4b6f8b3e 0x2dce1718b71916a 0x14e45344b7589a6 0x24544594b77948e)) (q (w 0x18cc2698b7991d6 0x2df6595860896f7 0x13525bfc3c90a25 0x135a5c0c2e50e7a) (w 0x236c45a4b7d96fa 0x2e160fb89e89707 0x1eaa59ec3731679 0x147c3b64b878d56)))))) (q (q (q (q (q (w 0x2e2e2e68b449713 0x143a5c6c1eb0289 0x24ec4784b8f8bae 0x1efa5c9c8e51723) (w 0x2e4c3274b958efa 0x2e661108066972f 0x512425c84b049d 0x177430e4b9b81fe)) (q (w 0x2d5449c4b9d83be 0x2d562a986189273 0x11742a684330835 0x157a5cfc61d0c3e) (w 0x2d7a0adc4c502b6 0x13f2262c1e50bba 0x25ac00f4b5f9582 0x15e40c1496392c6))) (q (q (w 0x2c7658e893092d7 0x1e5a5d0c9251261 0x15e43cb4ba3963a 0x2e9e2cd828e974b) (w 0x18125d4c0810289 0xe842734bab839e 0x21544978838975b 0x2ec62ac85ec975f)) (q (w 0x2ece0e181bb08ba 0x21a428188011185 0x2ede1ca8640976b 0xc6c2bc8ba305bd) (w 0x2eee39e82e09773 0x1bac2038b0f1205 0x22f649288bc977b 0x2f0627d8bbf927e)))) (q (q (q (w 0x23545e1c925112d 0x2f1e3c187c4978b 0x2f2649f892510c5 0x1fb25e5c7bf05da) (w 0x2c4238bcd9246 0x190413b86d6979f 0x249441d4bd18c76 0x2f561238bd39222)) (q (w 0x101c0058bcd1145 0x2b5656a85fe979b 0x2f5e3fc892d0f2d 0x217a5eccad30f2d) (w 0xb2416f4b119622 0x2f7649188a297b7 0x13ea5efc7330c61 0x24bc44a4be18b6e))) (q (q (w 0x162c2af4be3915e 0x1b3c31d4be582ae 0x2fa616482ec97cf 0xc96192832d04b5) (w 0x1fd2196cb130f7d 0x1ce431747f58fee 0x1fe445788e7099e 0x250c46c85fe8fef)) (q (w 0x2302473cacf0b7e 0x2fae43388c191b6 0x1e4a5f6c213048d 0x1e143ad4bef8eee) (w 0x15cc07b84d097e3 0x2fd619d8bca97e7 0x18225fbc7770b7e 0x19fc3194bf995a6))))) (q (q (q (q (w 0x2cb43014bfb8426 0x2ff65958602965b 0x180a5ffc4af09f5 0x9c43934c0197b2) (w 0x22e43014c038e5e 0x1c9c60186d8980b 0x1e2e3c5825a980f 0x226a5f5cbeb05e1)) (q (w 0x302641f889b91b6 0x133a605c4810c0d 0x2cdc4984c0d8702 0x1e5c39a84d0981f) (w 0x1fec3ff8931116a 0x2a3ffc85710b6 0x2d3a3f6c7ef0fda 0x22c426847ef9006))) (q (q (w 0xb84498873d0ff6 0x2f823fdc7ff0f2e 0x215e25784d11616 0x22c614f829706c9) (w 0x1ca4397842f0db1 0x30460aa81be969f 0x20ea609c4250f25 0x2004420483b9566)) (q (w 0x21a2559c24b1083 0x1a141f548699002 0x5540cb4c1588f6 0x2006400885c982f) (w 0x1e4a5e7cbcf049d 0x1ffc1704c198d56 0x306e23d83e28fff 0xbb2423c847049d)))) (q (q (q (w 0x303c2684c1d8e76 0x228c2034c1f8f26 0x308639a87969147 0x1fe4457892d099e) (w 0x244e48a8912915f 0x309638d8c2391ae 0x19dc1f14c278c12 0x55c2af4c298702)) (q (w 0x20e2615c7890bc6 0x245444c4c2d958a 0x3a607482d49133 0x1efa16ac08d0335) (w 0x15bc2674c2f8e6e 0x1fa43f3800a9863 0x1fa60a981be8fcf 0x13fa41ec9151079))) (q (q (w 0x1aa43c54c3397d6 0x1e242f187ce8f17 0x16dc6028be0986b 0x30de3c187c6980b) (w 0x190261cc2c905e1 0x19fc1244c3b8742 0x217c1784c3d8426 0x16b428848039006)) (q (w 0x31060a98194987f 0x1e5a621c091019d 0x311e1708c458e6e 0x1fe63fc8855125a) (w 0x215628088b90c0d 0x311a496c3a109c5 0x128a624c93510b6 0x79c06480d10126))))))) (q (q (q (q (q (q (w 0x215e2b988569897 0x313646d88ed0c69 0x215a627c07b0195 0x10c4251485781ee) (w 0x20da628c0d10192 0x217e42f8c539276 0x65262ac59d09c9 0x3dc3ff4c5782ae)) (q (w 0x1ab43c94c598636 0xc34185875a98b7 0x1ad418c879498bb 0x318623985fe98bf) (w 0x2332631c8b90bfd 0x172e2e58407161e 0x2da466c08d189d 0x24e438a4b0f8542))) (q (q (w 0x319637282b10f76 0x185a633cb2505c1 0xde42714c698bae 0x2f4e5e9824a98d7) (w 0x139a636c841048d 0x15f462c4c6f8976 0x31c639d863098b3 0x21744748c7385c6)) (q (w 0x24dc498887d124a 0x1cec26682e290bb 0x23943c986310c6a 0x19e4109892b10a6) (w 0x303c3cb4c758d5a 0xc6c07b857d15de 0x1cbc217872898ef 0x31ee15080ba98f3)))) (q (q (q (w 0x31f632587330f85 0x31fe27f87390c95 0x1342640c6dd0f75 0x5345ad4c838afa) (w 0x24e438c414d8296 0xffc24d8690990b 0x32143dd4c8787f6 0x321e29a8c869913)) (q (w 0x66a645c6270cb1 0x1bf412d4c8d8122 0x32465f183ec991f 0x14325d0cba111d1) (w 0x17342864c938ba6 0x2c2c2684c958982 0xc9c12d4b0b9572 0x17743e44c978642))) (q (q (w 0x326e22f87069933 0x2d6a64ec2750335 0x193a64fc6e70dd2 0x24944884ca18e72) (w 0xce42e08b5a9947 0x111421086b50666 0x1c6438a87bd0f76 0x24ec492890d127e)) (q (w 0x8a432888f111ea 0x1c62652c6dd0eee 0x171c55b4ca7921a 0xc6c2be8b809953) (w 0x123c30f4b8181ee 0x23a2656c5931957 0x249443748e9924a 0x18ba431c30110c6))))) (q (q (q (q (w 0x1ddc644486f96f2 0x23de48a88f69913 0x1872657c4890c39 0x174c30e4cb18bae) (w 0x165430f4cb38912 0x17342c28618996b 0x23c662988f0996f 0x52404f80a1179d)) (q (w 0x7240d481ab0296 0x314e1d5865c813f 0x313445a4cb98db6 0x22cc42c8b80916b) (w 0x31365b884d49703 0x225a475c91511d5 0xfb438d88979946 0x1da2651c07108fe))) (q (q (w 0x5541874cbb8a3e 0x32fe1bc83fa997b 0x6525dfcbbf1571 0x19c451f4cc182aa) (w 0x1841194cc38d0e 0x1b0c3d34cc5853e 0x171c5df8ca8998f 0x16c32c4bbf8232)) (q (w 0x1e4c57e871a9993 0x19743a987c69997 0x11fc1f64ccd8ec6 0x33463b3865c999f) (w 0x2a669c42f0c3d 0x2240a647f58fea 0x33560e481810306 0x2efa66bc7630ca9)))) (q (q (q (w 0x17342874cd98a3a 0x33763bb8cca99b7 0x189c34487670cb1 0x3386138864299bf) (w 0x2a0a671c07107d9 0x252a672c6830cfa 0x33644be4ce7856e 0x33a605280d099b3)) (q (w 0x100a675c57d0f2d 0x225c1f54ced8cbe 0x225e23f86dd0e32 0x1002677c6230c99) (w 0x17545784cf18796 0x3c006812c99e7 0x33d636e8714825b 0x193a67bc6db0f9d))) (q (q (w 0x33ee1d88cf98c46 0x295a67ec78b0f8d 0x100267fc947056e 0x322680c49b0d1a) (w 0x2ae2681c05900ba 0x249447a4d058a3a 0x24962c784e491eb 0x96a683c5ad0c31)) (q (w 0x320a684c3290646 0x189c3294d0b81ee 0x2c2e2578b0a9a1b 0x139a687c6271509) (w 0xec427d4d11806a 0x22d645a84ce9a27 0x1ef2683c5611a0d 0xf2c6804d158eee)))))) (q (q (q (q (q (w 0x1f2437b878a9a03 0x2f744404d178f9a 0x1acc5eec38b080e 0x1a0c5224d198d5a) (w 0x1d4c3214d1b8d0e 0x1f2268fc7a51a3b 0x34863c5825b0692 0x1f2e3e5874b0f99)) (q (w 0x2b1a3e6c4671065 0x17463d48338076 0x17602e8b0e958f 0x8da587c2071989) (w 0x81c11a4237840e 0x1c263528708846b 0xf62381c6a50e05 0x1a9438243d986e6))) (q (q (w 0xf5e1b983d68e0b 0xea21eac37307a9 0xdc41d143a986e2 0xe961b883a48747) (w 0x14521d3c371074d 0x81c11945158a6a 0x8e610382388467 0x1b52383c6a50e0d)) (q (w 0x1a8c36b46d58d46 0x1b6635186d88daf 0x87a10ec2050439 0xc2c074421f840a) (w 0xc2e3528c9a81d3 0x1afa360c69b0d81 0x1a6c35e46bf8d36 0xe361b4838c8d7b)))) (q (q (q (w 0xefa1c5c3690715 0xdac1de43bf86d6 0xe261b48388877b 0x1baa376c69d0dd9) (w 0x1a7c31246eb8d3a 0x8660fe82188c4b 0x23325dbc761176d 0x1d8461d48cd83ce)) (q (w 0x19963328cfa9877 0x2e7a63dc75d1a3d 0x105c56e4b9f86e2 0x11462e1845095bb) (w 0x346264dc2b71945 0x1a7464f4ca38d36 0x225e3358896993f 0x1912652c66d1949))) (q (q (w 0x1fcc005464583fa 0x1fae3f5800a8fe7 0x372005c7f10015 0x203406e47f19016) (w 0x37640780dc9017 0x93a406c843049d 0x2124127480f908a 0xa564278294849f)) (q (w 0xc02421c86b0601 0x227c203430190da 0x21264508406908b 0x101a427c8a5080d) (w 0x22a4203486b914e 0x114e4558452880f 0x152a436c8c50a95 0x231c2a5489f9192))))) (q (q (q (q (w 0x228646f86248a97 0x1892452c8e30c49 0x246c39f462591c2 0x22a6490873e914f) (w 0x1cfa455c91f0e7d 0x24ec3f8473f923a 0x210e49d88428fe3 0xc02229c93b08a5)) (q (w 0x24bc4364301925e 0x229e49788a690db 0x202214ac9150529 0x236c413480991b6) (w 0x202e46d880a904f 0x209244fc8db113d 0x21f406e482590fa 0x21f6493888881bb))) (q (q (w 0x2112406c9271019 0x24a43f54845924e 0x203e494880e8fd7 0x204a424c9291091) (w 0x248c41a48139246 0x22064918880906b 0x2282444c9231119 0x241c441488d9246)) (q (w 0x2e483800a9107 0x213a127c907049d 0x233c40e484f920e 0x20be467882e903b) (w 0x223a442c8cf1109 0x233c3f9488f919e 0x21ae467886a8fe7 0x21d240fc87b103d)))) (q (q (q (w 0x21ec418487590f6 0x1046208801e9063 0x7a1bac375003d 0x262400f437186e2) (w 0x2286512801e90f7 0x7a1b3c367003d 0xddc00f437386e6 0x102e205801e86ef)) (q (w 0x7a20bc417003d 0x287400f48c59386 0x2326506801e918f 0x7a467ca11003d) (w 0x28d400f48db9462 0x2386514801e91bf 0x7a471ca15003d 0x286400f49079442))) (q (q (w 0x7e4f0801e922b 0x106a00ec01d0835 0x4c20d491b931a 0x6600c841a8027) (w 0x3a220dc9ab1235 0x7ec43d40e98412 0x21ee4d488a08413 0xdda1b3c98b06cd)) (q (w 0x80c45243778416 0x189610186249143 0x2312446c2031119 0x268446348a59302) (w 0x231e4c888c8918b 0x236a464c995119d 0x26ec46f48cf936e 0x237e4d788e091b7)))))))) (q (q (q (q (q (q (q (w 0x241a470c99911c5 0x267448a48e3934a 0x7e4c2801e920f 0x2b7242bc51b10ad) (w 0x1a1464d4915881a 0x24761b48ca29237 0x18d248fc21318e5 0x2d8416f49218426)) (q (w 0x1e468049238426 0x12fc1cb8374924f 0x1d7c2c784e509c6 0x1a1c33e8a3c9253) (w 0xb341658bce925f 0xb9c17082111277 0x1a3c1ca84029313 0x2b14491498d8936))) (q (q (w 0x74516492396d6 0x26ae54e80130032 0x1a3c24d83990805 0x23a463882de936f) (w 0x1e5449b89311002 0x23a610986790d5a 0x25144e1c86905dd 0xb2419d8ca913c3)) (q (w 0x12543934a0d8232 0x176400c4a118d8a 0x9ec3d44a158b9e 0x1d5450ec6d51433) (w 0x1d7c27284e3086a 0x2baa510c58f15ce 0x4244524a258676 0x149451b4a298202)))) (q (q (q (w 0x10945ad4a318a3e 0x18c4319869b04c6 0x12dc1d987ec946b 0x2a9a51ec4fd0a02) (w 0x2a2256eca890cea 0x2a3a639ca4b0cf6 0x1e9264dc6630cea 0x138421a8a1d943a)) (q (w 0x278c33d89ea9947 0xb340a487f0998b 0xb246338aea99f7 0x34065718ab898cf) (w 0x1ccc42c88eb0c61 0x19e447482df1a33 0x34a68fc6ad0426 0x1cdc68f4d238926))) (q (q (w 0x347e18888e991d2 0x1dd432e86db0f79 0x11ac0694d258ea6 0x34a643f83889a4f) (w 0x2b4431887330f25 0x12c45e64d2b958a 0x2b3c5554bcd8966 0x34be23d83ec9a5b)) (q (w 0x1eac3d4827116c5 0x1fec39b87fe96c7 0x8941158bce8ff7 0x34c63c187c88fff) (w 0x34ce16082bb04b5 0x188c36e82290c99 0x34de2d88b949a6b 0x34e62388477080d))))) (q (q (q (q (w 0x144a06dc0db02a1 0x8a467741518eaa 0x17842608be49a77 0x124c4d54be58f0a) (w 0x130c09480ec9a7b 0x2a74699894a9a7f 0x23fc3604d419366 0xb441774d4390d6)) (q (w 0x1a0c33c8a849a8b 0x35263b28d309a8f 0x26aa6a5c4390da9 0x2940e14d4d8bbe) (w 0x17a41a38d489a9f 0xb0404e4d498faa 0x354e114864e9aa3 0x355619d85bf0f81))) (q (q (w 0x1ea26abc3c507f5 0xf043d74d598872 0x10e42c389aa9ab7 0x35763c18b430f52) (w 0x26aa6afc5991681 0xbc26b0c5e70bc2 0x1f40694d63844e 0x1f546984d65811a)) (q (w 0x33a603b8ce89acf 0x3226b4c34706c9 0xcd43df4d6b8122 0x35b60958b44866b) (w 0x23444348af515c1 0x1ab43174d6f91ba 0xda41b78a1b145e 0x1ab42b88d2a9ae3)))) (q (q (q (w 0xcf412788789ae7 0x3bc272487985ee 0x10dc01d83a49aeb 0x35e635087929aef) (w 0x143a6bdc53109c9 0x1dec3cb4d7d8bce 0x36063b287ce9aff 0x33a66b28ce91459)) (q (w 0x26aa6c1c7670a19 0x4ac5164d858b36 0x1f545a14d878252 0x362e0eb8d689b13) (w 0x1a6c42288fd0d7d 0x363e1d583ea9b1b 0x21426b4c7d91ad1 0xbb215cc2b9101a))) (q (q (w 0xf1c28648518666 0x98c35f4d918ece 0x214616788508d7f 0xac1c487f5110d) (w 0x14c4288488786d2 0x1f445e34d938976 0x365e34f86309b2b 0xbb26ccc73b0c9d)) (q (w 0x1a6c6bc4d9b850a 0x36760f08d689af3 0x193a6cfc1d71ad1 0xa0c6774da180a2) (w 0x13c6d04cef850e 0x368e19782ec9b43 0x35ea6d2c6ef0e5d 0x1a743dd4d7b8976)))))) (q (q (q (q (q (w 0x1bbc3e54da78d42 0x36ae1e386529b53 0x18c26d6c6ef0d1a 0x1a6c6cb4daf8c42) (w 0x1aec13087949b2f 0x36ce23683ea9b63 0x36c26dac04106e1 0x9225efc6bb17be)) (q (w 0x14c459a4db18052 0x20f41254db78976 0x36ee0eb816a9b73 0x1baa6dac2051b69) (w 0x1dfc3de4dbd920a 0x139c21985a69b7f 0x2b424680ce9b83 0x1bc41e684689b87))) (q (q (w 0x37162f380ad091a 0xd926e3c01d06e5 0xd1c0eb8d170586 0x23fc35e4dc98fb2) (w 0x242c3754dcb90d6 0x373e1a087c69b9b 0x74009801911c1 0x2f141f64dd194ca)) (q (w 0x33a60ea8ce8978b 0xfea6e9c7530f9d 0x15c4d58491071e 0x356c28685130bbe) (w 0x37561e484bb0eca 0x26aa6ebc4b1099d 0x1eb26ecc59f0b16 0x209c0d54ddb8f0e)))) (q (q (q (w 0x361c6b0850e9bbb 0x1f641a08d169b0f 0x3786478824a9bbf 0xb0c15e834119f9) (w 0x30b41244cfd8fb2 0x30b631182290c66 0x18ba6f1c7851355 0x7841b24de59742)) (q (w 0x112c3274de7858a 0x8a431186671a76 0x1a343778c789bd3 0x37ae3ec86ef19fa) (w 0x364629884bb1b21 0x3326f6c3391095 0x96a0d7c0d3035e 0x1e1c32c86530546))) (q (q (w 0x1eac3d486cb0ea6 0x1a341e384009bdf 0x121424889aa9be3 0x37d63c387a69be7) (w 0x36d26fbc7771801 0x4c1d24df98032 0x37ee27284e70866 0x23ea6fec7530ca9)) (q (w 0x16c44354dff90d2 0x16c44514e018b76 0x1fbc41b4e038b76 0x8a46f0864e8fdf) (w 0x1c6a6f0c6670c46 0xaf412d4e058d5a 0xeac28b4e078586 0x2f165e285fe9c13))))) (q (q (q (q (w 0x1fde2b886ad0fed 0x371e1e083c91b8d 0x2a6400e801911bd 0x383661186049c17) (w 0x55c0c84e0f8e36 0xf042f3850c9c23 0x2da41d483fe9c27 0x194c15182329c2b)) (q (w 0x181a70cc6591c2f 0x2cac26b4e1b9ade 0x10045b484a69c3b 0x100401a83f89c3f) (w 0x388e1d483f89c43 0x1342712c83b0495 0x1c12713c6031656 0x15c1fd4e29854e))) (q (q (w 0x38b624983fa9c57 0x1c52717c07d0726 0x130c1ba4e318476 0x180c58987ba9c67) (w 0x38de1d483fa9c6b 0x66a71cc7770f75 0x1bdc3e34e3b8126 0x1b242cc8aec9c7b)) (q (w 0xafc05580ce9c7f 0x39065898ab4857f 0x18ba55fc571157d 0xe92721c37d0d72) (w 0x221447f4e45886a 0x133a47fc6bd0716 0xbc2723c8ed1706 0xf8c5054e49845e)))) (q (q (q (w 0x26aa725c36b06d2 0x177c2864e4d8856 0x1bbc34686529c9f 0x36b63b28dac9ca3) (w 0x17fa729c0e502d5 0x10342d24e5588f6 0x198c3b545a58b56 0x395e23e86068b57)) (q (w 0x33c068802f0139 0x396e241861c9cb3 0x1ddc57f4e5d8bb6 0xa9405b4aff8dba) (w 0x24f272fc1bf037a 0x63c04e4e61914e 0x34413780370876 0x163c271418f8196))) (q (q (w 0x399636187a49cc7 0x1da2733cb8309a9 0x1bbc67e4e698a56 0xec444b4cfd8ec6) (w 0x39ae02d83d6912f 0x2ce629b81251671 0x1cc2664c0591991 0x2b4c3024e6d8d8a)) (q (w 0x39c609088a49cdf 0x13f2739c73509f9 0x275273ac6031172 0x24f273bc9cd0cea) (w 0xc6c55a877717ae 0x1f5461b4e798af2 0x39f605581ba9cf7 0xdd273fc4810e35))))))) (q (q (q (q (q (q (w 0x11741eb4e8180f2 0x1b743e04e838a22 0x1c6461186089d0b 0x271433789ce9d0f) (w 0x1f9c43f838a9d13 0x2fe65fc879a8717 0x1eb2745c4050779 0x2dc0e14e8d8da2)) (q (w 0x3a3e3bf87be816f 0x2752650cca1155d 0x11ac0684e918d02 0x4645854e938156) (w 0xe0445a4e9581ee 0x3a5e313863c916b 0x1cb274cc4bb0a25 0xec42804e9b88d6))) (q (q (w 0xcac2ce8b089d3b 0xcb619686029d3f 0x114a301c6e30f75 0x2b2437183ad08a2) (w 0x2c8c325445195ea 0x24e649c87129647 0x5a2750c4bb09c1 0x3a8e0e281c303ae)) (q (w 0x3a9629d839509c1 0x31fe5648b9118fd 0x1eaa753c89307d5 0x126c3984ea98b1e) (w 0x3ab60b981a89d57 0x3abe31186610c61 0x14d4758c49b0c39 0x151c2a484d09d67)))) (q (q (q (w 0x3ad6313875a8a93 0x3ade270803f09c9 0x1f2a75ccb7105c1 0xaa40e14ebb8dee) (w 0x7346054ebd8f96 0x3b06294876c9d7f 0x3b0e085839709c5 0x2be2762c6750ed5)) (q (w 0x194a57cc36d06d6 0x1d8c37d8ec78786 0x3b2e05a81c29d93 0x3b363b186ef0f89) (w 0x3b3e25d853315e5 0x59a768c09715bd 0x185a769c1eb03be 0x36aa76ac5d30906))) (q (q (w 0xa3c5054ed78ece 0x146428f8525141e 0x3b6e34389c09db3 0x1bd476ec5d90f95) (w 0x7400983669dbf 0x3882771c4891dc3 0x197c5098a0b0782 0x133c3b5851f0a56)) (q (w 0xda41b688ed1706 0x3b9e22d81c29dcb 0x282a76dcedb0edd 0x147c2958a130a2a) (w 0x3bae07b82e09dd3 0x3862776c7670a25 0x286c3b383c70c4e 0x19c433e8a0b143e))))) (q (q (q (q (w 0x3bbe4e0865f0d0e 0x1fc778c2770439 0xe544c68bb70c76 0x287c50d86270ec2) (w 0x1a0c338867d144e 0x1eaa779c9c10cbe 0x1d9c59a4ef58656 0xdbc1b58d52966b)) (q (w 0x3be619587a89def 0x285a777ceef0ed5 0x14942918a0b1de6 0x3bee3b5876d0a32) (w 0x283a771c4951dc5 0x3bbc5098efb1712 0x3bee1ca84e69ddf 0x289a77ec5db1d95))) (q (q (w 0x1f2a77fc7e31d8a 0xf1c1ff4f018bba 0x1bd42f587ca9e07 0x1d7c2ce87ac9e0b) (w 0x388e7108e229e0f 0x3aac24d85350d92 0x3c2619487a69d57 0x3c2e368875d0f06)) (q (w 0x24924e1c9c31185 0x31b44774f0d8ebe 0x66c017814498db 0x122c30e402f820a) (w 0x3c4640088ee9e1f 0x3c4e288845d0a25 0xb825d4c1db1751 0x3c5e48c8f1590a6)))) (q (q (q (w 0xdb407b8c4d05c1 0x20e41264c4d86d2 0x3bbe7778a2a9e33 0x3c6e272843309cd) (w 0x1eba6e0cdc109c9 0x19cc77b4f1d879a 0x3c8632f8e209e3f 0x1f22771ca231dc5)) (q (w 0x186a186c30d0612 0x16342714f2383e2 0x3c9e40082e29e4b 0x3ca628680630a21) (w 0x1b52795cc5d02d5 0xf3c2874f2d886a 0x64797c12b079f 0x542cb859302ce))) (q (q (w 0x3cce41388669e63 0x145a79ac4570031 0x1b0c31e4f378256 0x3cee03085129e73) (w 0x3b4c79ec1230385 0x3cfe0588309002a 0x38a63e28e290f91 0x1db27a0c3950c75)) (q (w 0x1d8477d4f438a46 0x3d162f380189df7 0x14c46afc75f1abd 0x15740b44f478976) (w 0x41c62a455d8f0e 0x12ec2998c558ebe 0x15647a281669e93 0x541e48f470a1e)))))) (q (q (q (q (q (w 0x3d2e1b181449e8b 0x12ec0938c551e89 0x254c18d82e09e8b 0x2464077810710a6) (w 0x3d3e7608a0e9e9b 0x270447986711ded 0xb245198777114e 0x2cd44ef8765143e)) (q (w 0x3d1425d8a2f0a26 0x14a45058a0f0792 0x288c3b685190a5a 0x3bde093836f06da) (w 0x3bba5b6c75516d9 0x3bde4fc8a2b1dee 0xd927a2cf431425 0x154c2724f518e3e))) (q (q (w 0x1a1c3b74f538ab6 0x28ac77b8f449eab 0x3d5e37a87ca9def 0x3cf27acc3cb07fd) (w 0xd0c057855903ca 0xc1c684816902ca 0x163c3af87e10f52 0x3bdc50b8a231316)) (q (w 0x59677780150aba 0x289c732c75d1cc9 0x392c33d86811436 0x186423585411416) (w 0x392e0fb87e10c36 0x164c0b48f3f0031 0x2be44b48e4b0aa6 0x22cc2d68ac91132)))) (q (q (q (w 0xdac2698b17115a 0x15741b4836d1446 0x277a2aec51f002a 0x283c4a9855d01ee) (w 0x27e45158eef02ca 0x28aa0b2cef7142e 0x10d479a455d9712 0x1f843d2861f0c32)) (q (w 0x3d4c2728e630eaa 0x283c3af853d020e 0x3bbc51181eb0aba 0x3bdc50b81650b2e) (w 0x15763aa87a882cb 0x59e2ac85d702cd 0x6a60d48f3305dd 0x1f8457cccd30f55))) (q (q (w 0x5ac00c8597060e 0x175c2e981671da6 0x14dc00a8a230ab2 0x3cc43f08618860f) (w 0x14dc00a8a231da6 0x1f840fb8618962f 0xc1c58b855319a7 0x3bbc0b28a130a6e)) (q (w 0x229a0b2cef7142e 0xb2417043078592 0x41c2c884e4962f 0x143c28981670e82) (w 0x23dc78f41678976 0x287c4e087770e7e 0x277c1e98a330592 0x49c25d816719e6))))) (q (q (q (q (w 0x14942958a13141e 0x541b7836d0a32 0x3bcc3b541679db6 0x1cfe0b38a0b0a82) (w 0x625aac55916a9 0xf2428a8b6919b6 0x1dac509865f024e 0x1e4511876d0a3e)) (q (w 0x283c0b38a0b0a82 0x4340a241678e7e 0x392e24786168e7f 0x3b4e247839107f5) (w 0x285c0b28167145d 0x27e47778a2b1dee 0x282c28c8eda82cb 0x6477141678a82))) (q (q (w 0x3b8e1ca84e29db7 0x2e2e28a8b8b0031 0x1392777c67d0edd 0x647704ef3897e) (w 0x37d63618df49dc3 0x10b42448a231db5 0x3b865118ee09db7 0xf3a14cc2990e59)) (q (w 0x1fc4db43cf824e 0xf247698b8a936f 0x1b5a5c5c079024e 0x12fc77d4ed384fa) (w 0x3c7e2ed86169def 0x331a798c0690289 0x3ae42694cc78eba 0x17342e98ee09e67)))) (q (q (q (w 0x3a7e3af8e9e9e6b 0x3cf62e787890abd 0x1f2a79fc1f70c39 0x397a7adc45708b2) (w 0x51402a845b018a 0x19c44e040c5837a 0x27027aec3c3143e 0xfe41ca8a1b0cfa)) (q (w 0x16342c08ee11eba 0x174c6c149c18cbe 0x287c50983cd0976 0x2704505866f0a4a) (w 0x1dac2c685811dc2 0x313618d8c4c9383 0x164c2ca8a2f12a6 0xe646b84d838ac2))) (q (q (w 0x1fc513865f07f6 0xd9c3f18ee51c42 0xf0409381210c3a 0x16147708ee90ba6) (w 0x282c5178c4d12a6 0x7dc28f8a130a56 0x27045078d830ac2 0x1f8430e4d718592)) (q (w 0x35c42c18ee10ba6 0x147c50981f71b06 0x270616489c1141e 0x3b8429584831415) (w 0x10b42c78583141e 0x120c2c28ee09ae3 0x14ac6268a0b12a6 0x35c4517842d0ac2))))))))) (q (q (q (q (q (q (q (q (w 0x282c340876a92a7 0x3b8476d8483144e 0x10b44a98a0f0b02 0xd9a4a9c2c91382) (w 0x49c09087411d6e 0x284c25d850f0a1a 0x120c22a8a0b0a4a 0x7dc30b49c188ae)) (q (w 0x277c4a989c1189b 0x4645da8a249383 0x25a45198a13144b 0x16b42ed85d90ba6) (w 0x277c1b6836b1382 0xdb41b58a249383 0x17c1a981ba944b 0xd9c03c812307f6))) (q (q (w 0xe3c08481010c3e 0x17447708ed9091e 0x277c4a9816503be 0x282c4fc81671382) (w 0x32aa5dac76d0a4a 0x173c77087db03ee 0x2ed44b48a251466 0x277c4a985251416)) (q (w 0x27e40b3876d1382 0x398455b4a258b5a 0x2ed61b7836d0eee 0xe6c50d867b0ed5) (w 0x3d1c3af8a0b09c2 0x28cc7708bb5145e 0x175c2ea85cd12d2 0x16b45128a130976)))) (q (q (q (w 0x27044ef89530592 0x28964fc81670eda 0x10bc27087550f49 0x13926b8c75f0856) (w 0x157c3a187751e9a 0x360e1b7836d097a 0xe6c30a8eff1435 0x1852730c4e10856)) (q (w 0x3b1451384951dfe 0x1e4676876a9db3 0xdd4505848f19db 0x12fc50981090a4a) (w 0xe6c73084e30976 0x3b8476c8a1b0ec2 0x2704512898b1b06 0x277c164876d12a6))) (q (q (w 0x262e0b289f902ce 0x262c517895319a5 0x59c4ef876d144a 0xcec177498b93f2) (w 0x229c4b4810f10c2 0x1d2c3ba8b390a22 0x130479e855f1466 0xb240b2836f06da)) (q (w 0x27e40b389df12a6 0x262c507851f1426 0x7dc76a49c18eda 0x277c4a989c11dc2) (w 0x14ac50589f902ce 0x262c507851f1426 0x147c5098f350eda 0x27063b6898b141e))))) (q (q (q (q (w 0x187a512c07f07f5 0x2ed451781f70fc2 0xb242d685d712d2 0x147c50985d51466) (w 0x14ac50589c1091e 0x1db44a9898b141e 0x31340b389f913be 0x14ac50589c1091e)) (q (w 0x1db44a9898b141e 0x59e4fc816713be 0x185a4a9c1df0bed 0x3ca24b4c59503b2) (w 0x59c515498b8982 0x27062618b3482cf 0xbba4efcb150f81 0x24c06949f9821e))) (q (q (w 0x1cba519c499145f 0xe541fc4b15890a 0x2ed61e084850d1e 0xfea626c3c30801) (w 0x49c287807908ae 0x49c09083669b07 0x2cd42d58a1e9cc3 0x139c50d83971cc2)) (q (w 0x14b450585191df6 0x285c2918a130976 0xffa76cca2b02ce 0x1e41e4876b0cbe) (w 0x40426f83671db7 0x14b450585190212 0x59c50b85231426 0xf241b34ee19456)))) (q (q (q (w 0x594730851301da 0x3b962d58a2a82cb 0x3b9450f868d1e05 0x3b14513816500fe) (w 0x286c3a0874909ba 0x12ec7708efb1db2 0x14b42918a0b1426 0x28ac0b38a170a32)) (q (w 0x284e0848bac89bb 0x137651584dd0ed9 0x3d3a513c0790289 0x28ac0b38a1709ba) (w 0xe5c3a4816489bb 0x12ec26e84e309ca 0x2eb616280d282cb 0x28ac762c5190ed9))) (q (q (w 0x3b86296876c9db3 0x3ba65158167142e 0x4047308b7f06cd 0x282c76c81650212) (w 0x3b0450784bb1dd2 0x5965158167142e 0x287c1ca8ee51435 0x5943a0876709c2)) (q (w 0x3b0450784dd0976 0x3b645158167142e 0x285c7a28ee91416 0x1da20b2ca2b02ce) (w 0xe5475041678cf6 0x1376260851086cf 0x282e3208ef10c75 0x100a507c7470eae)))))) (q (q (q (q (q (w 0x40477b4a178936 0x287e355871a9437 0x1d7c2704b7f8f5a 0x10342f94e618b1e) (w 0x3b662d6861a9d43 0xc3a13ac2750439 0x1f41fd415f82be 0x388421a83a89dcb)) (q (w 0x2b941784ee987f2 0x4c00e88c89de3 0x38ca77bca550032 0x1d9c287851107a6) (w 0x165404981929c67 0x3c0e14e87069dff 0x3cd601f84df0751 0x15cc5f981cb17f9))) (q (q (w 0x3cf63b1865297fb 0x195432b876707a9 0x109c2a384069e8b 0x36de3b38db68a8f) (w 0x3d3637787630cb5 0x3d3e199833916b5 0x2b5e2b8877715ad 0x38d27aec0410439)) (q (w 0x1eaa7afc5710eee 0x376a7b0c32b0fbe 0x1fd26edc25b064a 0x22ba7b1c0f301f2) (w 0xc240b44f658ae2 0x120c24780188613 0xc0e181825a9ecf 0x3da63d487a504f6)))) (q (q (q (w 0x382e54c80131c15 0x1e5401487f50a8d 0xa616f879705c2 0xd9a2a3c93b05c1) (w 0x130472743678ec2 0x48c5b2493b8eca 0x393e18481bc96cb 0x2e963bb831b1749)) (q (w 0x322a7b5c3190f2d 0x33943388a8f078e 0x1e9a645c65f1a36 0x3db63a287530656) (w 0x8625a0c58d1681 0x1fcc41a811b1ac6 0x1e6a10cc84b108e 0x119c382426784ce))) (q (q (w 0x99c16f48358552 0x99e5688b6b0632 0x34127b7c4430779 0x2bac08c88671182) (w 0x3dce1c086329ee3 0x30627bac49b0e55 0x2cec27e4c198ac2 0x6400e82089677)) (q (w 0x1a1c4bf4f778026 0x12ec2988efa9ef3 0x1bbc3b18c369ef7 0x36ae3138daa9efb) (w 0x1ef2605c1cf1815 0x1d5428b4f7f9792 0x1d542884f818f9e 0x3e165c8864c9f07))))) (q (q (q (q (w 0x3e1e3bb85b70f75 0x3d127c4c4630031 0x2d3a7c5c65708aa 0x253a7c6c7d90dde) (w 0x3bc08382e50636 0xb964c181fd0402 0x18cc31886b90711 0x253e10181fd000a)) (q (w 0x253c4bf867d1361 0xb8c07e88151106 0x2400282010636 0x2dac562898303fa) (w 0x14fc77d899f05be 0x260c0fe8201131e 0x164c98b6b05ca 0x25fc004c5251ea9))) (q (q (w 0x229c25680051362 0x2c52002c2010406 0x1f646e742038dea 0xe54313863b0d8e) (w 0x26b43b186ef0ec2 0x19f434189a3133e 0x7ec4bf89b10ce2 0x1ddc4dc8775134e)) (q (w 0x3de44d841fb8cbe 0x20da0fdc1fb131e 0x1dac4d842e59006 0x264c00281fb102b) (w 0x26b433a899e800b 0x1a0c3b541fb872a 0x42401981448ceb 0x2edc31d86c7043a)))) (q (q (q (w 0x14fc3138761072a 0x19f44c789a3133e 0x1dac32f86870ce2 0x25fc4d88675135a) (w 0x464087896103ba 0x8040ff898705e2 0x2e2400288611326 0x2e244d840059362)) (q (w 0x253e2a08b509107 0x1b524d6c311170d 0x30324dcc43d04fa 0x165c3d44b1596f2) (w 0x2de63aa84e896a3 0x23ea5c3c0ef18d5 0x17447bb4c6b9002 0x187c30c8d710bb6))) (q (q (w 0x373e4d3853d0b1e 0x266a7bbc6f71a11 0x7746e78f799e86 0x7fc178811912c2) (w 0x26d444189930402 0x3de20ffc9b1000a 0x26c400289b50fc2 0x7ec73141ff83fe)) (q (w 0x14944cd898f0fba 0x1db43b585190a46 0x220c4c98005136a 0x157449241fb9362) (w 0x3de43af853d0b1e 0xb7c077831103f6 0x7fc4308b6b16a6 0x220c4c981fd0402))))))) (q (q (q (q (q (q (w 0x260c4d88005136a 0x7ee22b861e800b 0x1342002c005130d 0xeac1ff41fd96e2) (w 0xe6403f83fe83ff 0x157609089c08403 0x143c5b484c11f11 0x8240938cc9166a)) (q (w 0xf1c32982010aba 0x265c4d387670c4e 0x19a43b54005800a 0x82629687728403) (w 0x1ca439884590e11 0x267c002898e8ee7 0x20544d8867d0d0e 0x19c43b5400592fe))) (q (q (w 0x144d1897f1107 0x12ec57d40059362 0x258602083a2924b 0x164d88ec50009) (w 0xf344bfc6ff0ca5 0x1b2424a87309307 0x263e29c8b34930f 0x16002865f1029)) (q (w 0x2be240ac65f0ed5 0x128430e49938b26 0xcac5b7499783ea 0x138c3b08d769337) (w 0x37024cfc4e50336 0xdbc31249a38212 0x22361b7888c8c4b 0x3b4a450c36f1141)))) (q (q (q (w 0x10cc79a49a7887a 0x26d63ea8f0a9363 0xd9a4e0c7d11ef9 0x14fc50d43678a62) (w 0x157629c855c9437 0x26324cdc7df1335 0x1504493498d8a76 0x2be63318cf8924f)) (q (w 0x3a925a9c2c51b39 0x10b46b84b6f8ec2 0x33e629a8ed496e3 0x26da6b8c75d1be9) (w 0x7bc77f49b78a82 0x2ed62988bb49b3b 0x33ea48ac5871229 0x14ec4944cfb81e2))) (q (q (w 0x34d63368d349253 0x322a5c5c5391715 0x149c55f4c8b8d06 0x35763af8d5c957f) (w 0x37aa6a1c69b1a85 0x14c46ea4dcf8ec6 0x34963a58d249bab 0x2f7a616c6671859)) (q (w 0x170c228425f84be 0x2f7e3ee8eaa88a3 0x12a625584090951 0x12ae2f884130be9) (w 0x17c632b874d0cb5 0x373a2fac6671a75 0x11bc2284657881e 0xffc01f8e1488a3))))) (q (q (q (q (w 0x19c433e8a7c8cb7 0x158c2b784069a77 0x188c10986329b9f 0x37d600e8df89bd7) (w 0x66a6fcccc31d11 0x38563d589b99372 0xbdc06b8da1179d 0x91c17182df050a)) (q (w 0x21044008be905e2 0x1411482c910d2 0x91c13082de979f 0xb244208801179e) (w 0x1fbc1234bcf8452 0x8a43338cef0522 0x35c3f947ef8bea 0x18cc178802b1b42))) (q (q (w 0x2dac5628acd05c6 0x5941648839106e 0x8a433382130c46 0x8c1714cef800a) (w 0x5941648801179e 0x1de425988a8979f 0x1c3c35f87f30712 0x28d401383e1084a)) (q (w 0x2f3c47786330c62 0x33bc12482470096 0x212c406888511fa 0x199c3278de902ca) (w 0xb243f786230452 0x142fa869d0426 0x1e0425c88a88fdf 0xe245e688a88973)))) (q (q (q (w 0x228c6c688810ef6 0x34a21c4c005084a 0x12e445487e70962 0x98c3f783890f02) (w 0x18c41f084250e1e 0x5945e788ef0c66 0x91c2fa869d1bd2 0x199c32782490096)) (q (w 0xe2600286230452 0xbdc4238c9f1119 0x2ad43dd82690522 0x21b44a18d790f26) (w 0x22ec4608ad1114e 0xb4408a80d91572 0x36600284af02ca 0x9a414882f7108d))) (q (q (w 0x35e43c98ab50f76 0x22ec4608ad11286 0x1f9c1d9811b09fe 0x140b288111026) (w 0x9a417b8dec8973 0x250c6bc8793156a 0x1445d88c115a2 0x1e4c13488468beb)) (q (w 0x246449e892b1b4e 0xba417b8339114e 0x5c444f4781800a 0x35e416b840701f6) (w 0x24f44a18ad1114e 0xec445087810f7e 0x1fd42fa84fb075a 0x59408d87ed0fe6)))))) (q (q (q (q (q (w 0x53a16bc0050972 0x1b8c435854b02e2 0xce440688fd0d7a 0x2ad43dd826905ee) (w 0x250c40e8d790f26 0x230445e85f515a2 0x36416b8ab91176 0x14745df84af02ca)) (q (w 0x141bd83830702 0x53e450891881b3 0xec408a82e90fea 0x13ec27e8ab50766) (w 0x140b28ac915ea 0x1e5c06c84d085af 0xe0c16b892b115a 0x366257851d0702))) (q (q (w 0x242c45086ad0dd5 0xce413488ab109a 0xeb41d882e905ee 0x1eec6d387930f2e) (w 0x24d427d84fd156a 0x22b45c18ac915ea 0x12bc28e80d9099e 0x85c17140d9800a)) (q (w 0xba664884ce85af 0x12e6257851d0702 0x2f1a1c5c0050715 0x10d43d5454b8fa6) (w 0x2b345648ef08beb 0x204e21989608f03 0x30342698f631b9d 0x3c44319481d800a)))) (q (q (q (w 0x303c641488185c6 0x221639b873d0f2e 0x227e17b82f905d9 0xa1451acc1d0c99) (w 0x1ab45fc4bbf850e 0xec43254bcf88f6 0x126c29d8614983b 0xcac2cb8e149907)) (q (w 0x16440f8861e9923 0x327e3f1849b0a76 0x432677c67d13b5 0x18ba086c015001a) (w 0x18be39c837d0d5e 0x133a694c4c10a2d 0x1fd41c584070ad2 0xb441784d8d800a))) (q (q (w 0x304c2674de9822a 0x304e5688b290af6 0x143f3881101f5 0x37b637e87ce81f7) (w 0x1d8c32e86a5191d 0x7ee0fd8618991f 0x146c2ff88b91571 0x175428b4e898ae2)) (q (w 0x165430d4ea58eca 0x1cd43014eab892a 0x3b4e2978e608c07 0x247a64cc3471931) (w 0x98c6a14ed5958a 0xc0a6a1c7130e32 0x64c0ca82a504f2 0x472152c1bf169a))))) (q (q (q (q (w 0xc0e17782ed009e 0x16e02b805b0a1d 0x2d6a5a6cc850f81 0x18cc31884250d62) (w 0xf1c64a4c85800a 0xe5c7724ef18ece 0x3403b8e369dcb 0x1df42e087ba9dff)) (q (w 0x3cd60f181bc9e17 0x2d6a7bcc8910779 0x3df600285c10b86 0x3e2624b848b0025) (w 0x53204fc005013d 0x1466a414d800a 0x32960028ca499ab 0x1ffa4c4c0051311))) (q (q (w 0x143f347ff800a 0x2e002800a8fcf 0x2f323f5c0050fd5 0x143fa4bcd800a) (w 0x1fb600287ec8feb 0x212a3f9c0050fe5 0x14426484b800a 0x211e0028846909b)) (q (w 0x203a406c0051019 0x14127480f800a 0x28f60028a3c849f 0xae25adc00516b5) (w 0x1444342b9800a 0x21e60028878910f 0x151a7a7c0051e9d 0x140144547800a)))) (q (q (q (w 0x3d8e0028f628053 0x17ba002c0050431 0x14cc53442198a9a 0x3fc0828a2c9f1f) (w 0x213e42788ca9f23 0x36aa465c54d0be5 0x1fcc4254dab8d16 0x3e561da864e9f27)) (q (w 0x1caa7cbcf63080d 0x20127ccc27704da 0x170c3e048058fce 0x2d3623d8b4c9f37) (w 0x241a7cec47b0e31 0x29cc00e80130032 0x3e863fa84069f3f 0x3e8e23683ad07c5))) (q (q (w 0x1ba419c8f7f17d1 0x6b40cd4f7f845a 0x10cc2fa41ad8332 0x1eac3c285a28beb) (w 0x84c1714fa58f4e 0x3dde7bb8e7a9f4f 0x3ea60fb85370c3d 0x1cde63b873718b1)) (q (w 0x31de13e827b0335 0x3ae075855b02d1 0x156e093805b0289 0x1ec699808f0191) (w 0x9ec13883649f57 0xecc7b188a084f7 0x35c07d4fad8762 0x16d42d788a281f7)))))))) (q (q (q (q (q (q (q (w 0x15f407b8c469f5f 0x185a623cad116d6 0x29327d8c439085e 0x28c65188a390a56) (w 0x138a7d9c37b1f41 0xe5c0848fb58a7e 0x138c01883fa9f6f 0x84c55f4fb9872e)) (q (w 0x3eee3ac830e957f 0x8846294fbd8ea6 0x3efe119865c98a7 0x3b5a7e0c67d13a5) (w 0x147c5218dd10d16 0x105420786a50a56 0x18f220ac6a70832 0x3d0220cc63b12c2))) (q (q (w 0x1a9c35187610d16 0x18f47ae863a92c3 0x1a8c12a87611e83 0x3f04540865f0d4e) (w 0x3f0e34486549f83 0xef27e2c2130499 0x3cda1dec8a31112 0x16dc06c488987a6)) (q (w 0x217c1254f378eee 0x8a45f44fc797d2 0x3f2e33889d29f93 0x18ea56cc77715b1) (w 0x1a9c35183950ec2 0x3f3e3b58a9c9f9b 0x2d6a7e5ca9d1f96 0x8a41254fd18d6a)))) (q (q (q (w 0xccc13487ee9fa7 0x2dac1648fc905be 0x18c441b8b91159a 0x188c1098839158a) (w 0x31b43184fd58cce 0x3f5e7ea824698db 0x185430e81f10b51 0x7e60fc861e9fb3)) (q (w 0x2ebe1268baf05bd 0x1f1a7edc2130592 0x1a341634fdd8ec6 0x3de63fa8f789fbf) (w 0x2a727f0c0350749 0x3b5c5214fe38eda 0x3f9e08a84fc9fcb 0x2ce273dc7631cf5))) (q (q (w 0x14b452a8a730976 0xf1c3b38a430a56 0x3f067e0876a9673 0x2ce4532851f14aa) (w 0x3f2c5468fe3153a 0x2a845068a9e9673 0xd5c7ee8ea9140a 0x1a8c35286a906c2)) (q (w 0x27bc7e58a8d069e 0x1aa65328b3912f2 0x1aa453985231539 0x147c54e46a994ca) (w 0x3f8c53286a914aa 0x25e62d486188d53 0x2a744f7c6870ed5 0x1aa41e38a4313a6))))) (q (q (q (q (w 0x2a72354cfcb151a 0x1841194a059f82 0x2a7428f8a649673 0x3bfc1194ea98ece) (w 0x290c5398fdf093a 0x2a742958529082a 0x1464754865d0ca6 0x1aa45028a551fc6)) (q (w 0x1a9412a8fcb151a 0x956353840f04b2 0xfe01f80e106e5 0x51408280ff06e5) (w 0x164430d425983ce 0x10565648bfe881f 0x3ada354c4bb1da5 0x28162c7875f0976))) (q (q (w 0x3aa613282690c61 0x19bc5408fcd1485 0x84c7eb4ed38cc6 0x18f277fc6670452) (w 0x1fd44484fc18ec2 0x3f361c08dea9f97 0x1ca650c3b11941 0x4643fe4073900a)) (q (w 0x36666cc82ec900b 0x143a7ebc8691722 0x39ac0a24fdf824a 0x19479d4fe38a26) (w 0x2b245c88ca09e77 0x3fae426890a9fd3 0x1fba7f6c6e116b5 0xc541098eaf1726)))) (q (q (q (w 0x2e4e35688e90632 0x1484757c5b70bfd 0x8341264fef88f6 0x278657289e09fe3) (w 0x303c6064ff395c6 0x2f046404ff58f26 0x1ce447a8c1c9783 0x1b746408bc1127e)) (q (w 0x2c9416f4c1d8762 0x3fe610982de9fef 0x66a7fdc05f07ad 0xb2c16f4ffd86b2) (w 0x16ec37387ba9fff 0xe042b48dd6a003 0x400e40688fc9baf 0x401610a83870c65))) (q (q (w 0x31a26bdc75f1af5 0x180c27d4c698a6a 0x258454050078886 0x211c11387ec92c3) (w 0x40263bf8b5a9503 0x3202805c6e5108d 0x98c389500d8eee 0x258452142638e32)) (q (w 0x304e2578c1292c3 0x3bd2807c03509c5 0x66a808c7e10b2e 0x3dd452150138076) (w 0x1a9434186871532 0x29cc54e82550d46 0x290e4e98fcf0cbe 0x3204539c7330c99)))))) (q (q (q (q (q (w 0x8a47f44f758dba 0x405e2918770a02b 0x1fb280cc08101a1 0x37a43c0901b8236) (w 0x407e2408072a03b 0x4086181800b102d 0x1dba811c2690e35 0xe0459350258a52)) (q (w 0x409e02f81bc964f 0x1fb2814c75d0c79 0x112c6c6502b81f2 0x3e1c06b802b00a2) (w 0x2bd426784d117c2 0x23445948c131592 0x16dc2ff8e8911a6 0x2a7c55087770ae2))) (q (q (w 0x1ca423587df0fb2 0x19f43438a990e56 0x1a8c34c86a50d06 0x3f3c32f82551446) (w 0x12bc54e8a430a52 0x2a3212aca6513a6 0x1a9433886871fca 0x3f3c32f8a9d0d4e)) (q (w 0x258212ac25513a6 0x3b4c546867d0d0e 0x197c54e825514aa 0x1c6212ac9d31f9e) (w 0x1fd2222c44f088a 0x112c71c444f8236 0x92234cc5c309f6 0x21dc19e46a380a6)))) (q (q (q (w 0x1a961108658867b 0x21ca353c1550375 0x345a127c31f049e 0x101a439cdc9064e) (w 0x126c1fc4877875a 0x1a3c39849618d1a 0xeb47d049d38d86 0x1f7c5ab4a238706)) (q (w 0x295617e89189487 0x19a532c0231b61 0x2462546c0a500ea 0x3d32350c6a10d3e) (w 0x112c3894a998d1a 0xabc42344438886 0xcd63bf8334953b 0x1efc225877d080d))) (q (q (w 0x9a418f4a9f8f82 0x9a656286351246 0x288c7d6877d1231 0x3cc257838106f6) (w 0x345e1998e8e9543 0x84c164820f0c89 0x36363be88a28c8b 0x1efa6d8c0a500cd)) (q (w 0x91a6e4c77f05ee 0x3a26175831f04c2 0x1a2437786271e79 0x3b4e43586249d1f) (w 0x24627a6c3ad0762 0x7ac4a74fad8c4a 0xad415888469f9f 0x15ec2b488a29fcb))))) (q (q (q (q (w 0x2a761598a9ca05b 0xe2a7ffc3151ffd 0x40be26884d30846 0xbfe17682ff1231) (w 0x288a202c4050715 0x3ac2818c37b0766 0x165c7e74eb18a82 0x1a8e02586a2a067)) (q (w 0x13c81ac0470491 0x9d2351c6a309fe 0x40de32182758072 0x40e6107831705cd) (w 0x194281dc1151015 0x40f61148fc90f72 0xbbc11487b7029d 0x1bbc7ee414f85e2))) (q (q (w 0x189c3778fc28f6f 0x8a43284fc38ec6 0x524089880aa07f 0x1ecc36e8fac8227) (w 0x202e3a9863a8f67 0x35127d6c6890c75 0x1b4410e4d45822a 0x3eb63138faca083)) (q (w 0x96a1a0c2550681 0x9545cf425b84aa 0x2c0e12a8b02973f 0xc925a7c255169d) (w 0x9545e8432584aa 0x325e12a8c9697a3 0x3422603c255180d 0x9546904d0984aa)))) (q (q (q (w 0x4e12a80129a43 0x34ca5b1c25516c5 0x95400c4d3384aa 0x7612a801c8033) (w 0x37ba50ac2551429 0x9546fd4def84aa 0x377e12a8dde9bf7 0x33f2703c2551c0d)) (q (w 0x9546e34cfd84aa 0x2e2e12a8b8a9b8f 0x3d9a7b4c2551ed1 0x9546ed4f6784aa) (w 0x3e2612a8f889bb7 0x37d2152c2550549 0x9547c64df584aa 0x3eae12a8faa9f1b))) (q (q (w 0x2a7212ac2551eed 0x1fb4039824110a2 0xb3c17f424182ca 0x21460e7860885ff) (w 0x269252ac2cf14a9 0x26844dd89af1f86 0xac438d4f77840e 0x91a821c7130dda)) (q (w 0x256a822c20d055a 0x7a823c1e903ee 0xcac70a50498026 0x7400c88e2a097) (w 0x1f6453a504d8026 0x64824504f8fb6 0x11c1f55051803a 0x4c00e88a4a0a7))))))) (q (q (q (q (q (q (w 0x25360ee894ca0ab 0x18c275dc34b1d75 0xd2c12d50578c46 0x2c472781c2a0b3) (w 0x2340214e4f8246 0x41763778c06a0b7 0x13fa82fc84d1141 0x20d40e150618766)) (q (w 0x96c3b183490f96 0xd2c75e50639a42 0x1d8c1a58dec9d7b 0x418e75e90629bdb) (w 0x2292830c11b20c1 0x1ab431a506580fe 0x41a605580c8a0cf 0x41ae07f8105120d))) (q (q (w 0x654048815504b5 0x17fa836c3250336 0x1d2465e506f8902 0x117422f87c4a0e3) (w 0x12040e8507387b2 0x41de0a982a4a0eb 0x415283cc77910d9 0x1b8438c50558032)) (q (w 0xf761ee8d42a0f7 0x289a83bc11f20ed 0x165c83b4a278a82 0xe0c7d9507d83be) (w 0x41fe37287bc9f67 0x186a83bc01b20ed 0x1c22840c7dd0912 0x381c1b25083890a)))) (q (q (q (w 0x421e1858654a10b 0x34ba844cc230e31 0xe4c1fd508b8056 0x20d40e0508d891e) (w 0x47c0918a2ca11f 0x424e2c289aaa123 0x425624584971355 0x17642e785951355)) (q (w 0x4642dc8ab8a12f 0x1f74250861ea133 0x42762ed89aaa137 0x1cb284fc5db2101) (w 0x178c4d550a18df2 0x4642e38d00a147 0x11441d68ea6a14b 0x42a6368825aa14f))) (q (q (w 0x185279bc5711e6d 0x1034217861f12a6 0x254e50e87a50812 0x1952723ce470c65) (w 0x2cac7f750ab8db6 0x22e45f050ad981a 0x8b432648b99fde 0x1acc7e850af8dc2)) (q (w 0x16142ca801c9fa3 0x21be43784cea163 0x3e8a859c7331909 0x409a7d1c4511126) (w 0xa343de502780c6 0x42de0ab89aaa16b 0x2a4285cc0950085 0x9c26950bb8be2))))) (q (q (q (q (w 0x23dc4a18c7ca17b 0x1b9c27d88bf1182 0x152a373c3b70b86 0x424a2a5c6fb0ec6) (w 0xe4431f49438b2a 0x17644d54c7d8d8a 0x17ac85150938b9e 0x42fe2a685a2a147)) (q (w 0x2d3a437c38110dd 0x430664b83270dee 0x430e2c1859320a1 0x3c0a862c6db0be1) (w 0x20d43e74f038786 0x54c51650c78386 0x432e24789aaa193 0x30a27d0c3b31f41))) (q (q (w 0x1b8c5ad4c29912a 0x433e23083faa19b 0x43462bd856916b5 0xbc4144c28910f1) (w 0x400e80186bca1a7 0x318e23d8c63155d 0x1ddc7c3870d183d 0x234c2ff8571095e)) (q (w 0x13444568b2915ea 0x2c8a386c571095e 0xec45578b238e66 0x2abe36e85b7183a) (w 0x34bc303806d03a1 0x22cc594889911a6 0x20c47b187f509a6 0x15bc2b18dcf1446)))) (q (q (q (w 0x11ec0b284af0ae6 0x16dc386406d875a 0x20c61a48c108e1b 0x252c5f9847d167d) (w 0x71c0f481f312be 0x2cfe3b1908e9447 0x2cae2688b2b0bfd 0x1cc2847c4950c3d)) (q (w 0x2cfc64c50d58922 0x3d6c4d5878916aa 0x79430c861d085a 0x2cfe1a385dd0f96) (w 0x64a64cc5cf1355 0xeac86250d782ae 0x12602483eaa18b 0xb8c817802d09a5))) (q (q (w 0x2f72016cb6b1652 0x134c26880030ade 0x34286ccb29005a 0x226402450db815a) (w 0x41841d988bf1866 0x43762b190308093 0x29da4e1c9c31571 0x1e3459087e10b6e)) (q (w 0x438685b81bea1bf 0x26aa871c93d0f7d 0x26aa872c5830b26 0x18742c190e788b2) (w 0x291c5838cad0c32 0x160c4d550e994ee 0x2c1c65686191cba 0xeec61950eb948e)))))) (q (q (q (q (q (w 0x1bec6ec422f845e 0x43b61ea865c8777 0x29dc5238b071959 0x39742e889aaa1df) (w 0x43ce37d8bc6a1e3 0x43ae53b81df21d5 0x2c1c87590ef21e1 0x43ae53b81df148e)) (q (w 0x1e92756c1791d59 0x1d7436783911016 0x43c6132824e9017 0xecc1f150f585ee) (w 0x2a8655088d0a1ef 0x373c7f788b905d2 0x3fba87cc069214e 0x2b244698bff00da))) (q (q (w 0x13ea036c8ad1652 0x1b741d88bc11646 0x226487b881c9647 0x12bc45d88bf1652) (w 0x1fd44504bc18702 0x3c5c1c1838121ef 0x308c30350fb9e66 0x2e441c44c238e26)) (q (w 0x2204429838721fb 0x84c3118fd505c6 0x84432250ff8592 0x2fae5f584fc8c8b) (w 0x9241c48dff0481 0xb241098eff1faa 0x46c11751018452 0x2e4481e84fa845f)))) (q (q (q (w 0x2dd281ecacd1592 0x1342881c2130702 0x2b245c184fd1a0e 0x341e257885310b6) (w 0x1df4564903117c1 0xb8479990fb10a6 0x437426950fb895e 0x2b245c18be109a2)) (q (w 0x4376257885310b6 0x22b44348a550c89 0x230427d4a55916e 0x158c3bf90311156) (w 0x2fcc26884d3063e 0x1f9c450887114aa 0xb8c13282110fea 0x45408d90fb21ba))) (q (q (w 0x12bc16491030b6e 0xb8487882e284cb 0xccc19c88c31002 0x2c2c4e18ab90ae6) (w 0x9962db82c904ca 0xb8c10890f714a9 0xb2445b880105c2 0x295641d824c9157)) (q (w 0x30ca86ec3c30cb1 0x213287bc2270766 0xb8481c82fb0672 0x200406e82ef029e) (w 0x2c2c45b88ad10d2 0x37616484af09a2 0x194c11083ab1865 0x3a2416f414f8caa))))) (q (q (q (q (w 0x20047e483330c8a 0xbee16488691082 0x216c1208b832179 0x191417182470492) (w 0x218441c8fc90666 0x8a41648165005a 0x21c41344241a1fe 0x2ae43f383331176)) (q (w 0xb2425790f71386 0x84c07980f901ee 0x17c1ea42698702 0x373c4698fee9d13) (w 0xecc40e8f631652 0x11ec7d18bc117c2 0x333a5e0c381095e 0x11f46714ccf80e2))) (q (q (w 0x239442090fc9f47 0x188c109863111de 0x26d41a050bd8592 0x2c2287ec7c921f7) (w 0x2c5449051058656 0x2d0c58486ab0ac2 0x1c460a4b158702 0x442656682fea20f)) (q (w 0x1e0c3e384631a61 0x42b625790aca217 0x2dce07b8b7317e5 0x2dea852c33b2149) (w 0xe04881910d8e76 0xda47d951038426 0x171c19d89c2a21f 0x2004475891ea223)))) (q (q (q (w 0x247a889c8b71166 0x1eac4008ac50d56 0x13f42b088c31176 0x17c248fc4af1616) (w 0xea41fe51158de2 0x446632282e2a22f 0x259288dc6cb0681 0x9cc10e511d83ca)) (q (w 0x1e9c38f814ea23f 0x212c75487870c42 0xd943f982df1c0e 0x3e40798801158a) (w 0xcbc1998339044e 0x2fac48f88c31176 0x12bc2db8ab91386 0x2d0a38fc2130592))) (q (q (w 0x1cba754c9c12236 0x37cc70391218de2 0x26cc3c287871356 0x194c0aa8fbaa247) (w 0xd941e186f11c0e 0x1b2c2c58b031356 0x25f489187a70f52 0x3aa4555871f0232)) (q (w 0x257c19581e91336 0xb244d984af16e6 0x275c4f982131412 0x16b474a4fbb9976) (w 0x18744be895f0ac2 0x40cc0fb894f0936 0x3eec53b8b0721d6 0x27cc5048165148e)))))))))) (q (q (q (q (q (q (q (w 0x2b2c5ff4e959976 0x1bc43294acb87d2 0x162c72389ab0c42 0xeac1d68def1b9e) (w 0x5147b180691596 0x1c7c2a1810f0236 0x282426385f90b6e 0xe041ed821309da)) (q (w 0x2aac4cd81e901de 0x3dc4af832b1d52 0x27cc25789d72206 0x420238fccbb1366) (w 0x37bc3c289ab08ba 0x1c7c53b85970f52 0x257c19581e91336 0x12bc74a910301ee))) (q (q (w 0x27cc4eb89b302ca 0xcbc7a8471f9976 0x16dc2c589c31ec2 0x1bbc3788aab1356) (w 0x266c19584af029e 0x37cc37887269bdf 0x1e862c587a11356 0xd9474accbd1c0d)) (q (w 0x3d843658b031ea3 0x37bc08c897d0f42 0x257c19581e91336 0xb244d984af16e6) (w 0x1d143a18a0913e6 0x117470c47a18e92 0x160c4938eb11356 0x29dc0fb894f0b26)))) (q (q (q (w 0x20723d0c7450f42 0xeac22083e917c6 0x1a46648e1907aa 0x150c087811b028a) (w 0x13b426385f91bde 0x3bc1c08a090592 0x440c07b895f03d2 0x27cc25789d7148e)) (q (w 0x1c7476c4def9976 0x42da76cc14f09fa 0x3b6408c897d213e 0x1aac49088e51592) (w 0x29dc2cb9011032a 0xcac0f4899b1bde 0xe0407780f712be 0x1d143d08a472206))) (q (q (w 0xb240b284af0e3e 0x275c4f982131412 0x1afc490471f9976 0x11cc42088eb049a) (w 0x207425c88b71166 0x240456583ad1b9e 0x46c0a28f6300d2 0x16dc2a18269021e)) (q (w 0x84c27684c70bf2 0x291c88180ef0702 0x9a62578cbb13ae 0x1afe2d68f7112f9) (w 0xd9430d832f1606 0x404439286cb0e46 0x1c8e19589b30b2e 0x3b3419783470d7d))))) (q (q (q (q (w 0x9a455587831382 0x257c0f4872314ee 0x1a34523910301ee 0x1e34257870b0e3e) (w 0x28244f989d702ca 0x3c0c32c46bf9976 0x2fac197822106ca 0x53c3d885b71386)) (q (w 0xeec584471f895e 0x12bc0a7871f1556 0x1e488b43bb8656 0x194c70c8459001a) (w 0x162c2cf89ab0786 0x196c1e58a2c8e3f 0x4f4082813f01fe 0xbf41118f928cb7))) (q (q (w 0x35145f482df0d46 0x21044008ac91232 0x23bc472832f10d2 0xe1c318825d04f6) (w 0x3db472386ab0daa 0x15842cf871f0c42 0x12bc263865b1c2a 0x84c3148a090592)) (q (w 0xcac65d89d713e6 0x43c0a742fd83d2 0x26ac03486fb028a 0x162c2cf87450972) (w 0x2aac70a8b150ac2 0x440c23d8bc101de 0x7a417e8a470a86 0x17e45b9895f0656)))) (q (q (q (w 0xb2425784ed098e 0x27cc10986291412 0x12e665d8aa313ae 0x3dc318cd0705c5) (w 0xbf44be895f0232 0xb245238b0721d6 0x275c4f982131412 0x59425c8a7703ee)) (q (w 0x32444af42fd9976 0x440c32dc0ef01ee 0x12e453b81f705fa 0x27cc4eb8165095e) (w 0x270a17ec6291976 0x442c5e3832f0b5a 0x41ba25ccaab0df6 0x20ac56481d111a2))) (q (q (w 0x3de43f58bff165a 0x1a8e2db8165095e 0x7f607c81fd05ad 0x1c8e07982270d45) (w 0x16dc48f8beb214a 0x26ac220856103fa 0x2dcc4af858b0b3e 0x32ec25782130592)) (q (w 0x167c4d58a910972 0xb245b9895f0b16 0x12e665d84af0426 0x1a8c55583472215) (w 0x46408d811512fa 0x7f44d584410972 0xcac2b0858b0b3e 0x28241648b7312be)))))) (q (q (q (q (q (w 0x32ec25789f30426 0x25f40da80668973 0xcbc5f48aeb0442 0x1b5413e827b032e) (w 0x2b341bc83fb085e 0x444c42983cb09a6 0x3fc35582e3145a 0x4f4082813f0266)) (q (w 0x12e470a87ab01de 0x2dcc4af832b03d2 0x28241648a91095e 0x2a8c4f982130c52) (w 0x18c20dac3db1976 0x7dc4be81190cb6 0x6d453b8b0721d6 0x1afc17e869707b6))) (q (q (w 0x18a450482c91522 0x32ec4eb89f30426 0x2fac3918b0a836b 0x1a8a17ec2c9095e) (w 0xbf617e811b022a 0x167c0fe89ab0882 0x2dcc4af85610b16 0x7f625782130592)) (q (w 0x1ac438d901f0499 0x1fcc3f6884b1fca 0x244c17180f901e6 0x22fc11388411002) (w 0x2fac19983391186 0x5942578d0109fa 0xbf225cc2130592 0x3e47b181651b9e)))) (q (q (q (w 0xe1c7bc463182ca 0x2b245c18be109a6 0x18c4171885310b6 0x84c1648b7302ca) (w 0x2bc12d465b895e 0x25c2058ea30d47 0x55c4d585ed0132 0x6540cd815502a6)) (q (w 0x407442346bf9366 0xccc19c82b5070e 0x3e6c38c84d305d6 0x2b3457a89131706) (w 0xb8c429885910b6 0x1b8c23886bf01de 0x46c08a865b0882 0x13b40fe84b9021e))) (q (q (w 0x257c852897d02ca 0x84c1648a7716e6 0x12e665d84af13ae 0x12e625c8bc12205) (w 0xd6486f8aa314ee 0x2c843ea835306c6 0x12bc0da87df0fc2 0x27cc4eb81650f1a)) (q (w 0x3c220daccbb1412 0x18f41c88f5d2246 0x189c3ae86c30c76 0x22ac268465b8d16) (w 0x167c4d584410c62 0x59425785610b16 0x257c85285b713ae 0xa5c86e47239976))))) (q (q (q (q (w 0x2c0c12d89ab06ca 0x1ea436887850f0e 0x454391880b0f56 0x257c19583bb0236) (w 0x1d744f982c91366 0x25f40ee868b0c4e 0x196c5518a09214a 0x2a440da8a85148e)) (q (w 0x45445543bb9976 0x15cc42b8b0b00a2 0xeec40ec0f717e6 0x275c0b284af0b6e) (w 0x6d465d89f31412 0x10e42a689aa8777 0x1bf46848b431612 0xd046988e7b2216))) (q (q (w 0x215e3ae89b3136a 0x1b0c344899b0831 0x3e7220cc6270eba 0x3f9448983070f6a) (w 0xccc45d88bf1142 0x340427e8f630fda 0x16dc16484af0092 0x12623d80f301f2)) (q (w 0x46c0a28f6321f1 0x2a8c23d8049021e 0x3dc4af81e90832 0xf6c132854301de) (w 0x131c42b8aab0776 0x2a440b2878d095e 0x27cc16484ed13ae 0x32ec0da8a851412)))) (q (q (q (w 0x1e7c0cd43bb8bf2 0x1066320863b0072 0x1d7484881330732 0xc2c1548bb28f6b) (w 0x2fac0a782210cb2 0x110435f414f89da 0xc2e27680ef0c62 0x257c4be85f913ae)) (q (w 0x1a9412446bf9976 0x2f8410880270756 0x20e445d902f09a6 0x1c8c35f802d1156) (w 0x1ed40a7811b022a 0x275c0b284af12be 0x437c2fc86270592 0x2c84852897d1546))) (q (q (w 0x2a14523868b0f1a 0x20720a7ccbb1522 0x2a8426746a5895e 0x429c6e788b91fde) (w 0x1b47b1881d80d2 0x124087811b1e96 0x11ec2a180ef01e6 0x1a940a783db04ca)) (q (w 0xd6486f90a51546 0x2c843ea835306c6 0x131c2fc83bb0fbe 0x275c0b2878d095e) (w 0x28244f982c909da 0x44420a7c1b51976 0xca42fa43638232 0x18f40208f5d0746))))))) (q (q (q (q (w 0x1d7436186890c76 0x41f475143bb8c4e 0x7ec2ed8139027e 0x96c4d583650536) (w 0x1b443c287871606 0x165c80887a90d9e 0x1f843ae89b30656 0x223418348b983ee)) (q (w 0x1ea481c8775108e 0xccc19c85611002 0x270c58588c31176 0x3dc16484af09fa) (w 0x2bbc06e88aa9233 0x12bc16490f701ee 0x70c14d836481bb 0x1e1c09c8b0304b6))) (q (q (w 0x1eac3d48cd30da2 0x24642d680dd0ac2 0x3760fb87e10eba 0x1ea422086cf1bc5) (w 0x15842b58fb30f56 0x45445584d109a6 0x26cc25780dd0236 0x257c07b87e10eba)) (q (w 0xb241b1897d1172 0x3764f98a851412 0x13fc3dc85c307b9 0xdec25782ef1572) (w 0x3ecc2e18bfe87bb 0x15ac1ee81152062 0x244c5c1906109a2 0x216442d8acd1592)))) (q (q (q (w 0xc4479982e110a6 0x22e44af80f701ba 0x43ac1ed83bb1546 0x2aac1b1897d01bb) (w 0x53c53b87e110ae 0x12bc26381b5150a 0x275c54881650f1a 0x32ec50489f30592)) (q (w 0x2c0c74a872e829f 0x1a343658df30de2 0x26cc52381fd1546 0x16dc1b1897d1522) (w 0x167c2c589ab0656 0x84c1648b7312be 0x42b413441b5895e 0x1ea42b081b507b6))) (q (w 0x2dcc4af832b0f4e 0x1d040b2878d095e 0x25f40ee87510e96 0x53c3b18aab06c6) (w 0x84c50482c91522 0x7f665d89d713e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,28317776298909169624835092882556359134184931999748),(3,262470492037476321796196261893),(4,66526292549673),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496820),(20,34714098371530974360876913147404806476809793323014),(22,4649841501463635461889897146382433668370153478),(23,66498889919009148548333701),(31,7342691439533838475398),(36,52250444844773022082340358250976380348778473332257654596559880213),(45,999917878961578119),(46,113260906021007),(54,2090418960746575602150746039599309187337123493768333508614),(57,21763099804354644795244548),(79,389300641935207681905832873525591345864708),(81,10805313566),(91,4503205020737253030085446568378502),(98,549710667148427718203127546004),(108,2576175541549289389421073097367607),(109,10404368998033204142103),(110,260772064171851717592112017659332162117591014099683762040031788564264673705112989742332788777),(116,1466523),(117,116010960257179),(125,19949194611138482535448580),(134,116558702747783),(137,1062178850868924119162109984787),(150,117658348609669),(166,2150128559605231334346751075393563),(167,626472012727486892861872070741),(168,9261373529272213880982),(173,9224371956933029240979),(175,75564874335441879278280851),(178,67),(179,66527232196681),(199,66800826099900788803485832),(212,232751467765222564116929134614),(214,67405731857672160349945996),(215,62870636590030026458628232),(218,862822384067727481645707064137033381443592054746333858345770258178089),(252,9445746396616225063057),(253,9445746396616225054880),(254,42540427577221755968940391152036274261),(255,8560262138234817019975),(256,8121098343),(257,77380661380308926490812592),(260,66527433597001),(268,8265145769249180598430),(270,11544076420),(271,15302172804),(279,31133086873891925379137543),(281,11678310534),(282,15436464295),(283,15436406918),(284,126455515504774),(288,95042366073930909867105493475678723824992282717863942),(295,37480611392548597035008028),(298,77078356160951919157158050),(300,534850247008262334054359171206),(301,102266259734690),(303,114861087508177387602190381),(305,13577312605488242360365),(306,95044010285572292697393766878968772354554255949242388),(307,15385147558008279416877),(314,1351821),(317,1153051809486839968),(324,38085074311364760010285086),(325,1396146124410445839),(327,8117540287063462060180),(330,128452426897000134244352014),(332,77380144857966262831538351),(338,4503239674595355770091976782954644),(348,33853833920188962826453008),(351,72845455265533977341075596),(362,66497856775238581375606917),(363,11363649242107861958661),(366,1866112920293351043608965686657036),(370,1337599329254555670),(372,2109598406346506581414622848909320),(381,2654518747654678580934955501152040213920239140843053793286),(382,52250444820247854675777908664607001078116042348555976260150591492),(383,124833028297934009629335590),(384,126035017979635242799349786),(385,767606847874518221259964399634),(387,15385134050509878386741),(388,981889732597473426),(389,142239103719171449242772812553943378553788858499574605390890728740456154669128808100882669148042158055430),(390,9445881518899099820187),(402,1139514621251829917),(406,314473645795076575262272897056),(410,1720444882952609823),(414,14462814841979846115358),(416,140200551743650),(433,38386641791581349694816287),(435,1031445275377049801),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(452,59488956659663841706005026728650768388),(453,247610980104290664207699984388),(454,11953940565911115702276),(465,954875284611965060),(466,1026932878649892996),(467,1026937276696404100),(468,1026937276964839556),(477,77380587593332083373277384),(478,2150187984958800258232302042628102),(479,12027736550504854511622),(487,999917878962151559),(490,963883583378350214),(491,1035941177416278150),(492,1035945575865442438),(514,247611886798655375179581014020),(515,15053020595190753755202),(517,923326993851793540),(519,77379554490085665703985309),(520,932334193106534532),(522,15237433991633413251142),(523,986377388634980484),(524,2865990164312669020925195577725340551524548741),(525,119860593524899),(545,13577312604388730724423),(546,13577312602189103489072),(551,123615875086332472095555588),(552,124826276857160326758129737),(553,124825649582289029129879566),(596,1080987069898621072),(597,1144037465621446814),(604,3855452360051948783238851401552005736593656807604504508216963855244143649937443692585),(610,1148541610709139598),(622,9076798003793396162710),(625,990910679573102740),(629,9261364524272049627284),(647,999917878962077846),(650,1013428127551529110),(675,51177427936563469212387987540404125700),(676,12544213862120780636180),(677,9408979015306290381007),(685,8191327264454791561351),(686,127008023060627),(722,1135030266232471708),(725,8121016421),(741,2555846082063747991168796903096350),(760,1071984270166769830),(762,1153060606586691772),(769,14093884491595489370191),(786,222108194734179),(791,107598567378292547061915721),(792,428035644168368333192212932645306226540750314074618560097415799676934),(799,1062977070777794724),(802,421971238626495623837783361260723659489286),(811,9408924972109419585698),(813,77380587593332083373187192),(818,13208332683068834390054),(826,8121098281),(844,945889557857643573877366472783),(848,227056332455986),(849,6862963503626974257287),(850,95042366051626082775735870876859717218970282790035485),(851,57430876234641815261855886),(852,1139534415213011140),(862,13429734148748914294828),(863,31583364826230437855538689907053106394384715374572784312335145111129748616855831097548806),(864,13429788191944442740780),(874,1080994217999302828),(875,1135039063399170220),(876,1135037413527748780),(883,314468205850222213968555532350),(885,13503521126143398363182),(886,13503584176538181550126),(897,1144046262788341966),(898,1080995317645164718),(899,1144046262788145326),(900,1144045712428351662),(902,314474553079750605192651513876),(911,344406633790951136450474920598077791510648),(913,852699233853659110605630211335020376727815167813632149915115402182662),(923,37782178881774036315447325),(927,534854175943384601704778498180),(953,633902075796053850299794063534),(960,124825059259460919339827222),(965,1148555905367113890),(976,23386847576440622361295911169553514097952900685860),(981,1153060608667254972),(983,9408812373322977894598),(985,8377635460247446709232008524611634),(986,2865990162318766172583814495999478518938525816),(987,9445881521099398504638),(997,1153061708313116862),(998,131401304367238),(1011,1751936540138848260),(1012,67102393472023290916814995),(1013,1769950938648330244),(1014,1787965337157812228),(1015,886396201694690895436865437737),(1016,124824616366432827151122451),(1017,1823994134176776196),(1018,1842008532686258180),(1019,8458074323888559693652228924153924),(1020,15385147558008749203476),(1021,37782326460230224746815508),(1022,255044061096568090691153240086),(1023,2150190453584585897409895756611588),(1024,3547445),(1025,1860016886029533206),(1026,255044061096568090691153240095),(1027,119303454752808),(1028,3514641),(1029,77380587552798586611278025),(1030,1751958533056086060),(1031,1769972931565568044),(1033,995412079304810661),(1034,1908857),(1036,3350807),(1038,11264795892060463319666567315926390865344618239817073593606607933676888070),(1039,3350811),(1040,2531613),(1041,3514653),(1042,3547421),(1043,3514655),(1047,3318049),(1048,77077212197062438848536726),(1049,108313439240333),(1050,131957436235919),(1053,2892073),(1054,3481897),(1056,3547433),(1057,124826092160020613624643610),(1058,14352044320389790793794),(1059,1783483730447679532),(1060,14499618272979467206722),(1061,1819512527466643500),(1062,1842030525603495980),(1063,12876304794493026664514),(1064,106389051208817216625811473),(1066,240188780625143531241661005846),(1067,77380661434359820211495032),(1070,115154169283443240294711316),(1071,2548009),(1073,93998483759847569669636122),(1076,3547447),(1077,14942340130748496445506),(1078,126035018123768025208995866),(1079,2190757759251544686370865824809033),(1081,5192928282312693409317498884710557),(1082,3350845),(1083,1010191111911895880212456988738),(1084,38085074311364760144543774),(1085,80273342496875),(1086,3187015),(1088,257522057164172478927826354196),(1089,8121016361),(1090,309512818362206001125778497556),(1091,25390246441303524251942918),(1092,74357461301979076927676551),(1094,218259904036963),(1095,3318087),(1099,2576145825245727513670405222178824),(1100,3481929),(1101,3514697),(1103,1396149423549374502),(1104,224307217989731),(1105,14610298737421724516418),(1106,80273342496808),(1107,1878068121400131634),(1108,1945622115810689074),(1109,31149669887231648398653689182141701081080587763718),(1111,126035128795223068785541180),(1112,1153024870445277344),(1114,2190757759251323307425933331865636),(1116,9335083949317430681720),(1118,3449175),(1120,3514711),(1122,1026900988382969956),(1123,900800198816596040),(1124,954843394345042004),(1125,9371954918371362455710),(1126,936835043887792261),(1127,1134987379439861884),(1132,3514721),(1133,1143994578694602878),(1135,1080944183911415920),(1136,963850593599782998),(1137,1035908187637710950),(1139,314474552489432276835339001887),(1140,4612194980714644938793),(1141,3481957),(1144,2941225),(1146,3449191),(1147,3481959),(1151,277331515718200808123054522372),(1155,1008886589873487968),(1161,3481969),(1162,77380587593325485431103688),(1165,34156139297190099395354641),(1166,309519165997544756919897989124),(1168,107598382910851808959569961),(1169,126034354072493372836585513),(1170,73752444958323253546483845),(1171,1085494518890438791),(1172,76472860084835697019748486),(1174,8449599696438547349637),(1175,1026930674324283433),(1180,14130714927699797540944),(1181,1148538315999994054),(1185,1013431426018943096),(1190,10804772892),(1191,9445818456959310438560),(1193,348491351847975831162306061872583793115350),(1200,72846304040972138493558980),(1201,711649014467035166),(1204,68010268680583500598075549),(1205,703187724824897537175839735820),(1212,42540407589477549259031706478897791132),(1215,74357498236005668106059951),(1217,74357498236005668643004591),(1219,77380587593332632860598448),(1220,51177427936563469212387987541813526534),(1221,9076798003793396162695),(1222,8892362091552025682056),(1223,1040449725517078678),(1225,77380587521266241387331744),(1227,9445818456959444779153),(1229,139104395829405),(1231,4462664967283387205360403575185556),(1233,5111771402567281864138860839272581),(1235,138554573168781),(1237,119860593524856),(1238,1153060607592603709),(1240,125359158239381),(1242,140204712960173),(1243,1085493419378811013),(1244,594282856124500891624589729940),(1248,1148557009375518910),(1257,77380587593330982452273328),(1263,314470019017617729175188652064),(1264,948365436718562591824687849494),(1271,8120770601),(1276,1396198901773951026),(1282,9335065929974877429893),(1285,9003056068993060733060),(1286,4686035992508094652447),(1287,1044961021792911492),(1288,77380144857964065217847501),(1289,9003042551046480740485),(1290,1148541615004549255),(1291,72846340934460285912645768),(1292,77380587633871627382128813),(1293,125908377215123),(1294,633901773896676373164203933900),(1295,13577871053491303743536),(1296,633901773527669425848832401556),(1297,26753147544512650915361980938845757493),(1298,7969930299079227113605),(1299,8301940144665397461127),(1300,117107988676648),(1302,80273342496888),(1303,62871706577752443885592712),(1304,963886881912594521),(1305,72845344589573134576918664),(1306,886458763938104537795170590758),(1310,8052963392049588138169152433209348),(1313,1139543212245614780),(1322,13023869716791220797448),(1330,10920940888539839766533),(1337,13208422760010325221414),(1344,17613609726801645310645872814238875652),(1350,7305658338148367868039),(1356,9408924972109151125670),(1358,14610298719827592028177),(1359,8276168942867201469388755357417534),(1366,954873080286290009),(1367,2576145825548512415940519031095369),(1368,1008923978503233625),(1369,15975348768584749072392),(1370,1720444885033271358),(1371,14093884498192558907423),(1372,12617996333166656921622),(1373,6383316631413488566420),(1374,940937193163728710173769506884),(1375,309519165702428380786294431785),(1376,1720444882952806462),(1377,9408852908468805959840),(1378,3416421),(1379,113260906135695),(1380,3383639),(1382,3383607),(1383,14093884498192760234015),(1384,3416445),(1385,3121505),(1386,309521886043776935682948923472),(1387,314474552895283167754157989920),(1388,14093884498193834369086),(1389,1153061708313116883),(1390,9372026978707803414633),(1391,544759509646406076895413289100),(1392,115463853326531619990200342),(1393,12655038443398636167190),(1394,12617996333166656643094),(1395,77380587570808037050065044),(1396,1396149973036736534),(1397,11437373172956055117855),(1398,9445881522748330311893),(1399,12544200349122673844244),(1400,9408839395470833500310),(1401,1148536666665402527),(1402,3383679),(1403,3137917),(1404,13208413748962578186278),(1405,73752444949314405024301189),(1406,3121521),(1407,314474553079800153585719410768),(1408,9445872512251077689564),(1409,105014904504479),(1410,119305065365576),(1411,119305065463880),(1412,1148557009576755388),(1413,28413151358217949831938068),(1414,88518739886110),(1415,12819161239),(1416,2892087),(1417,3137889),(1419,1387141674270367764),(1420,9408852909568586088608),(1421,119303454752840),(1422,3121461),(1423,64987179143083960426365063),(1424,141295700902008),(1425,2576145825548512402429720148983881),(1426,2548021),(1427,107598235323379625314820132),(1428,3416405),(1429,240188780772721990180549558292),(1431,74357498236005668642955430),(1432,15827743316089871400992),(1433,15348127970173423058976),(1434,8523368657784919367830),(1435,3449173),(1436,11678310551),(1437,945889557857576023181557948438),(1438,7933005284632488460420),(1439,77380661375801479176380536),(1440,73752777004220180550230217),(1441,9445881522748867313852),(1442,8191327264457543041159),(1443,8412724170455587283040),(1444,7010478906672380297358),(1445,954868135906754644),(1446,2576145827361938038853907807453232),(1447,633901471333153050184327233708),(1448,77380587633871626576560285),(1449,1148550408748392593),(1450,9445746396066468855963),(1451,9445872508951536042172),(1452,139104663568468),(1453,262470492037476332793191841836),(1454,9445872513898734330044),(1455,945889557857503962288917823510),(1456,13134550210372348305444),(1457,633901773675207329297907171490),(1458,7969709598504874213511),(1459,9335025395928627650708),(1460,8560262140434176327816),(1461,3416373),(1462,1153060607593439420),(1463,8449622216635707965641),(1464,9445872495206566863053),(1465,240186967125711112012755664925),(1466,217903139613466041255649902612),(1467,119305065381960),(1468,9261364524271848161428),(1469,2109620692289638961272484285153300),(1470,240188176162224716727684694036),(1471,61149619874779626261293144548225712176),(1472,128150748948012475185659933),(1473,3514709),(1474,10805313588),(1475,990910679572062229),(1476,8120885333),(1477,1031448024156020871),(1478,8302007697010540576904),(1479,8302007728899599098006),(1480,3383655),(1481,37783101291044110716018729),(1482,1720444882952871998),(1483,13171443699621292458022),(1484,7305586271207541497895),(1485,7969714102104635891848),(1486,9445881507353825247391),(1487,77379554463061318557016224),(1488,3121509),(1489,1391681012522254396),(1490,14020097521897922011165),(1491,7969952819276588228756),(1492,7969898750788869718161),(1493,106389051217826614903808017),(1494,8892267480221159096456),(1495,257509664014233394802250252296),(1496,9371954918370892693659),(1497,5152286701149998147341654684778638),(1498,8892362086054467592393),(1499,8560320698775009566884),(1500,37783433305389451108974621),(1501,1387154318989631508),(1502,2271904730338006202848682145497134),(1503,886458763716739078921877053478),(1505,3449161),(1506,2109610787560546446077945300156424),(1507,9445881522749001547998),(1508,3137847),(1509,38387896201690914952200230),(1510,262468981064678267941168398340),(1511,2535581005434293326934769056317472),(1512,623995533130310267332200071364),(1513,13614165527149926465544),(1514,13614165527149926465572),(1515,1878069772278267964),(1516,1589839396126556220),(1517,1387141674270367780),(1518,2150183033198643116711202311913476),(1519,42041724001885539835292774635983650992),(1520,103367843486943064869191750),(1521,2793801),(1522,1139531116677685405),(1523,76473561146694288360972484),(1524,1396149973036736550),(1525,232759326963785807757710770198),(1526,89464348029142593159110694),(1527,1711437685778645084),(1528,76473634987712128990462130),(1529,102762273731957281459183645),(1530,38387896201687066325860383),(1531,38388006895662307465281567),(1532,309517654397557393561750044704),(1533,107598124629397786098835497),(1534,240188780625134525140777033757),(1535,12617996333166656921670),(1536,309521885637935054162676383776),(1537,9445818464106941382829),(1538,314466089824209518745889587232),(1539,633901471333153050184327495884),(1540,2695465),(1541,106389641527148872540069905),(1542,102762421323925919114084425),(1543,3121493),(1544,67102393593621030745907350),(1545,126035128930331057741013069),(1546,812122821504678280811744927752),(1547,66497856896837421320347788),(1548,1711498165360763002),(1549,812122821762973238486863757380),(1550,2576168111189339567431426643779657),(1551,309521886043754414385807376404),(1552,1711436584052219964),(1553,2292184664666116030829683314130976),(1554,13023910282177444184112),(1555,2292179711696774792755625400336416),(1556,1030000268566479168381408321606),(1557,9408830389920510238877),(1558,31133566403654604560826376),(1559,1720444882952634419),(1560,102762273731957281459380292),(1561,217903744076384856869003640854),(1562,9408947493956786569375),(1563,9445881522749001547966),(1564,1396146124611698710),(1565,8560320698775009263749),(1566,89464237222577360865640456),(1567,9076770979996205498463),(1568,66497856775239681491239059),(1569,62870636653085369849487502),(1570,1711436584052031539),(1571,15385147554160458506269),(1572,15790975927630359339028),(1573,4868332964281059952613237246247048),(1574,70126220906302428560302216),(1575,7674566190327676371077),(1576,4868332964281059952614886513688712),(1577,9076870067985173766183),(1578,1139529467276443805),(1579,66499000599473590939918484),(1580,4612082381927397867549),(1581,14020088513050473963612),(1582,9076897086833086128283),(1583,14020088513050473570349),(1584,106389051217826615441072201),(1585,2292167330180651074162833566089289),(1586,314473646385435442613234032681),(1587,26296424243129542303277076),(1588,68010194889103605864071327),(1589,2941237),(1590,267426484283635801780595769380),(1591,9002984003701568995476),(1592,13134568226422339821604),(1593,9371972920119112179817),(1594,1020100375804530819952653279273),(1595,8744747577974843482260),(1596,9445818464106941358256),(1597,77380587570812985120686244),(1598,8892375604549394178212),(1599,1022571721747150195846537592854),(1600,14093884496544566927454),(1601,77380144799411771899814089),(1602,3969686470582679748221268326546125840978395172),(1603,569521335144996177919946031240),(1604,314474553079809160784370073648),(1605,74357793311820262300000297),(1606,66497856833787026402869393),(1607,631419243840446821342454792354),(1609,74357239914028594649227462),(1610,9076811514592278274246),(1611,103915527094429),(1612,9408852910117402280056),(1613,1080990362527146085),(1614,66497856833789775383339156),(1615,1085491219550249117),(1616,7261949420530040988041536411869222),(1617,348491185633614272747359012979740235178194),(1618,172884213875445638383925584918761343156265),(1619,15200626083974682902576),(1620,14093884498192089145375),(1621,77379554481080115515695264),(1622,77380587521266241387438240),(1623,77380144799411771631329440),(1624,77379554463065167451390111),(1625,77380144799408473029337248),(1626,77379554463061318959366301),(1627,77379554476576516559077533),(1628,9076838540034976899143),(1629,66527433515093),(1630,75564874335441879278280861),(1631,7969930299079226622021),(1632,66497856896837421320347796),(1633,1035937873579024425),(1634,1026930674324283444),(1635,9445872513900143747260),(1636,9076843046387410083975),(1637,309521886228293921513503588400),(1638,77380661366797577248817318),(1639,812122821762932697843544432657),(1640,8781690634858913120422),(1641,1139534415682830552),(1642,3166850113202627131669033295454382120826470417),(1643,9408911461862038323366),(1644,391227440421179429561553199159),(1645,8302021240249378193558),(1646,314474553079800153584981114928),(1647,8892371100950437871782),(1648,73752924623199418436657316),(1649,812120101089506725772176728081),(1650,1080989263015518249),(1651,648584324622721065),(1652,515043811359123902082040602744),(1653,14020088513048594579485),(1654,7969930299079092396153),(1655,1143983582705688677),(1656,70126220906302428157116551),(1657,9408852906269715611798),(1658,111225861386506744800010288),(1659,9408965512753543889007),(1660,8302025743298712903840),(1661,124824616379946375282081811),(1662,1148550411634221218),(1663,8855391997672062066729),(1665,6494006103054195196039),(1666,12617996332616766791702),(1668,139100905914530),(1669,102763306749625409194074141),(1670,9076870068535266418886),(1671,127008827703396),(1672,73752444949314401467441285),(1673,103366958029716727928602697),(1674,1720444885033402430),(1675,1720444882952609847),(1676,11400641839687277518884),(1677,1080973869852729385),(1678,9261364533069014925476),(1679,6973432271944817221673),(1680,633902378211913112409670434975),(1681,61964864639088881522802824),(1682,115461677079162465094197310),(1683,6493974569610130817105),(1684,9076798003793328914582),(1685,126035128867289459990429732),(1686,115461787282202461265649695),(1687,812122821762973238486863740936),(1689,102266460979345),(1690,108203546837467422882455593),(1691,1720444883154198590),(1692,123314603042287727034376258),(1693,1035953266741813289),(1694,8043721781722672668792),(1695,7932901679850289528979),(1696,102266460635152),(1697,500916249433740747871160036878566971506754),(1699,125351909728297),(1700,140204712845471),(1701,1080994217999442092),(1702,9408843898520101027960),(1703,67102393472023290447011975),(1704,7527068804979180544132),(1705,108202698242201285109932073),(1706,14093884489946423025695),(1707,65289669037080275546341511),(1708,77380587633871627382005948),(1709,9408812373322977894601),(1710,77380661434341676591579256),(1711,9335025395928628043977),(1712,1004420928095117432),(1713,11437229051169969717255),(1714,62871559003799854209179781),(1715,1148557009710989502),(1716,9408924948467973095583),(1717,53199119357155448965939336),(1718,8191327264457543114887),(1719,13023973324872827199510),(1720,9445872508951535780027),(1721,1032479775865302696979031826468),(1722,9003002018649834405909),(1723,125357748953229),(1724,208915598762076),(1725,9335043411426850447508),(1726,7969961827575153287318),(1727,1711436584052031547),(1728,9408965508355497582782),(1729,65289927291497307614773383),(1730,8154442782410202652792),(1731,65289927277984856847450232),(1732,1148557009576886460),(1733,9445881487010175377565),(1734,119688342168844044039979074),(1735,99139259480963673854910472),(1736,1040453574143418569),(1737,9076798001594171465878),(1738,9408979023553701462238),(1739,1603340298196131876),(1740,886458763716739087169086742566),(1741,11437229051170506792998),(1742,8301958157414907936913),(1743,9408924948467973087389),(1744,13208337187768711176199),(1745,1396220891536703526),(1746,77380661380308928101482672),(1747,210015244607582),(1748,9445881516150925017278),(1749,9076870067985376272585),(1750,9408924972110828986569),(1751,13135104156977221902372),(1752,59847953106111429574983815),(1753,812120101421584151194838286344),(1754,108312969494662),(1755,1040449725718405270),(1756,15680200863405396246536),(1757,8043618174189278814354),(1758,14610325770565971460142),(1759,1720444884026376251),(1760,5111771402567281864138860839272596),(1761,72845418376549429549342860),(1762,8892371093253319286929),(1763,65894390187793823386845316),(1764,1720444882952626235),(1765,2271899778577775274351287710793772),(1766,15053047628335000698926),(1767,123314344747336099095494722),(1768,981902380337037398),(1769,9408947493957323702462),(1770,77077913299467169254400120),(1771,102763306808175503287689289),(1772,1139532215585316984),(1773,626471413061253001856599474333),(1774,129660762420795607546511374),(1775,9408947495606255190178),(1776,31133566412661804285370376),(1777,1139548708260118648),(1778,14056905430107817787460),(1779,9445818437715709124753),(1780,1396163716931960851),(1781,107598235332395619655786537),(1782,9408965504507206557855),(1784,72846304000439192561197192),(1785,1085487370991116408),(1786,981897982156251301),(1787,314474552489441286234153910304),(1788,126457259958377),(1789,4949472509843348838667799039115412),(1790,9261373541367982907558),(1791,2941239),(1792,122408425186410819356295234),(1793,119688342092277903713206338),(1794,111225787599528250737033264),(1795,132503634845858),(1796,9076798001593969721415),(1797,1080983771162443888),(1798,13614134027244725207072),(1799,2292179711696774801765023678332960),(1800,66195625320336024197562508),(1801,74356907868128919269482655),(1802,5192923328738667914020240177209492),(1803,74357498236005667501826182),(1804,9076843046387410583686),(1805,2576106208444387255837448571453462),(1806,13023815695588877959188),(1807,4868352776762445137906007257776264),(1808,8560262142083443769477),(1809,574473094970082798742581878982),(1810,13023869716791220813832),(1811,240188780772721990180549165076),(1812,633902378359595187678180262094),(1813,65289669010057028514799751),(1814,65289558329592586257440904),(1815,7969916788280344584325),(1816,911158025127214137753154674725),(1817,69823657410009289765077124),(1818,314473646274705433077383626784),(1819,4624924243810295344893577338617988),(1820,1720444885033402462),(1821,66498484090639526938181777),(1822,77380661420849022000152751),(1823,9445881522748665798861),(1824,1589840495839526974),(1825,107599010100150317097787465),(1826,1067478469435760772),(1828,11437445226701466550279),(1829,68010268698602297154412704),(1830,981899631557910648),(1831,549711271537550549223010877575),(1832,77078097884011393944461510),(1833,981886983952621719),(1834,106389641527148872808988745),(1835,106389051217824415410814993),(1836,515044718053547161499015979150),(1837,77379554490087314904653984),(1838,77379554463060768935116959),(1839,549707643026093256057979797638),(1840,9335065929974743187652),(1841,9335065929974743072916),(1842,9445872513900143747292),(1843,15827720793143261036564),(1844,66527433498697),(1845,1035941177416278153),(1846,77380144830940816776732848),(1847,14056855885013754445856),(1848,968356942006222888),(1849,12618126940854452674582),(1850,240188780772721991280060792854),(1851,1080989263015518248),(1852,38388006895683748747452445),(1853,1148557009174192318),(1854,57430433512784046031290513),(1855,111225344855152483302244369),(1856,7785431311700773118084),(1857,4990042280206309504225034221305990),(1858,14093884491596093440062),(1859,2292184663456931934276724996833312),(1860,963883583378350223),(1861,12027736545556649533446),(1862,76473782561666368001245357),(1863,1148550411634647238),(1864,1080930438069428264),(1865,53199193144132843315724369),(1867,9003074085041173471396),(1868,9076770979996407218326),(1869,9445818464107209556049),(1870,103366958029716727928528918),(1871,140204712829085),(1872,9371954918370355814558),(1873,549711270910478344306795102350),(1874,9408852905719624155286),(1875,124523196739434889154707464),(1876,633902378470266645471005474978),(1877,77380144799411770892746909),(1878,708130115659372115451963482134),(1879,106390158035981836896362576),(1880,9445818456959444656288),(1881,77380144799411771564171424),(1882,75566940623003906559590578),(1883,9003002018649834406021),(1884,1535760461839351828),(1885,9445881516150320652447),(1886,77380661294709194334920854),(1887,106389641527148872540086289),(1888,8120967253),(1889,8117540287063193264261),(1890,1777785),(1891,74357719601440902302261449),(1892,9408884439714182586569),(1893,67103020796438582157107350),(1894,9445881521099398504670),(1895,140202162692255),(1896,4462669916623847844076646281920645),(1897,262474119626695511910847709250),(1898,1032535084037082625523725967380),(1899,8781695141208057897161),(1901,7969961824276483989625),(1902,9445881514501254799550),(1903,9445881516150522241214),(1904,8120967241),(1905,8449599696438547783828),(1906,65289853509024612403519621),(1907,67103094659984316997820566),(1908,586853704731496090487578239174),(1909,11363577188362316300317),(1910,8523368657784919343254),(1911,66527232196649),(1912,8523409192380991725769),(1913,9003002018649833898131),(1914,1153060608667254941),(1915,981901280825409620),(1916,9445872513900345000093),(1917,8449581680390569533588),(1918,68009715161149554038136982),(1919,38387195256937462955900969),(1920,9445881514501254660255),(1922,9445881516149314142367),(1923,9335178530960543547549),(1925,1720444884026613847),(1926,9335065929974743187604),(1927,77379554490087314904318097),(1928,2924853),(1929,9076770979996205965462),(1930,1855516035382657044),(1931,36875853429412795251048468),(1932,15348159470078624301064),(1933,9002984002601856114836),(1934,9408879927867479834831),(1935,68010194893607205894095007),(1936,7969930299079226597481),(1937,9445746397716005126301),(1938,8302007727800557535380),(1939,1950087779065298964),(1940,9076798002144061571207),(1941,609140252142313809124835680402),(1942,1080994217999245484),(1943,8191327264457945768071),(1944,972865490509791241),(1946,68010268423848631332905102),(1947,38388006895679902000422967),(1948,76473561187228334476247204),(1949,9076770979996205637767),(1950,9408911461862038323398),(1951,1153045214564909264),(1952,9003074085041039229100),(1953,8120967255),(1954,589329584920792348176835461254),(1955,1139528917520589001),(1956,139102651064477),(1957,1157543861557559432),(1958,2150183035919168982243682177048642),(1959,2576128490155799620174094440783916),(1960,42540367064262750699290301648612876445),(1961,9002997515050206584980),(1962,66526359658537),(1963,9445881516150320914622),(1964,70126220906298579530875015),(1965,1153061706366836926),(1967,314474552969070144048996196384),(1968,1139543212715376797),(1969,15089819494550180372486),(1970,126035128817741066922393660),(1971,1013429776953188487),(1972,633901773896676362166604251298),(1973,14020088513049064284205),(1975,12027736547755672788998),(1976,232759024658503399257558917151),(1977,107598235323386772274618404),(1978,945894393560867997995703713830),(1979,734156016010969188),(1981,1031442526463664276),(1982,2576128491667288936085707345477676),(1983,4686022490505305563183),(1984,631423777755100336306609701014),(1985,9261373532570816012438),(1986,15237506058024618049574),(1987,14093884498193632993367),(1988,1013429776952729733),(1989,589329584920792349826102902918),(1990,631425591254555267487008948396),(1991,119311306784854),(1992,86321663099000),(1993,262463237744553761983627837444),(1994,108202698242201285311119367),(1995,2150158272886700134584118252052486),(1996,8892402627796626940069),(1998,111225344864159682557190192),(1999,1008926177124515936),(2000,17614096576439607659686152916426702852),(2001,812120101421584147895967621137),(2002,5192923329947888899567644306800796),(2003,11363649242107862130708),(2004,1153045214430683344),(2005,56221433915200870424887429),(2006,9003096605238333579460),(2007,119687567288493311217205314),(2008,8744770122914773704864),(2010,990909029500354708),(2011,120960574890117),(2012,66498890031625530464845957),(2014,1022421581635739802),(2015,74357719596934552016502918),(2016,8707908163813708046500),(2017,1148550411634647206),(2018,89464348029142593159110664),(2019,257510268550943689210557939720),(2020,11437445230550093045801),(2021,1472713363241877508),(2022,881444743842984925567394422825),(2023,9445818456959310438557),(2024,2535581007852476998544656895000622),(2025,89464348038150891925479432),(2026,89767428043307229095829545),(2027,1072180899449401205105204060198),(2028,5192920848324896149784143857320140),(2029,257522055762161382530610438152),(2030,9445881521099197178046),(2031,999917878962077855),(2032,1026932878649893001),(2033,40878426359450087458638502489129926804),(2034,14610330271413866733609),(2035,103366625961301253300871187),(2036,1022569908321500267456127115302),(2037,1652879341253935148),(2038,18777597050402363529304283675741339692),(2039,106390158108042179981795401),(2040,10921215642752396894216),(2041,948300456955758305506547392534),(2042,2535603290470768222057908778188873),(2043,1400652473018236964),(2044,11363649245956354228265),(2045,1035941177416278159),(2046,9482617333776198566028),(2047,1387177408666705956),(2048,14093884496543895789647),(2049,277331515939669825596911108140),(2050,107598235323386772274356229),(2051,7748727257969373462367764971397199),(2052,2576170584953281332432423753203756),(2053,119688342123810798424244268),(2054,14093884498193834369118),(2055,8117540287059636330629),(2057,66498188942734347585355909),(2058,8376892688969730191000593328693289),(2059,66527433597015),(2060,7674750854956036792462),(2061,119989097627488584571437060),(2064,51509329287318229683920250671667920900),(2065,111225344837124888237309997),(2066,66527433597013),(2067,8191250673024489439367),(2068,9335115478367811158180),(2069,119989023840511190087385094),(2070,119688268305299409180672066),(2072,2150158273491421285300415744196626),(2073,9445872508951267451037),(2074,89464347758918368374218759),(2075,9003074083391570215053),(2076,11363433064927097757716),(2077,1062178850868946647605405974547),(2078,562167573757449068208421846165829737422889),(2079,108202919607636518030991401),(2080,1139541013221908612),(2081,61151911480016112704235382378603331625),(2082,10921269719486788083750),(2083,10805313564),(2084,8043708269820587851828),(2085,633901773527669423096294776980),(2086,1035947774888738918),(2087,141304357847136),(2088,119860593524788),(2089,812120101089506725772310798343),(2090,119860593524776),(2091,13134568226422474448932),(2092,9408699767386824523935),(2093,59243416400319521383055493),(2094,5192928284126082183797983338430668),(2095,32040297805993102333558828),(2097,5192928280498603478425379494158486),(2098,905303798645309480),(2099,107599010140684363212816420),(2100,53199193144132843315757192),(2101,1008892638194090080),(2102,5131994375935408803559223275454609),(2104,75566903486297736943493277),(2105,633902378359595182179548192902),(2106,87046828413307655228211228),(2107,67103500276667713489895571),(2108,126035128804232467466305562),(2109,111225344837137533896097839),(2111,14093884496544566591535),(2113,76775681952659249403863214),(2114,77380144641767090962055328),(2115,5152341178370962201361576002699430),(2116,13023910283276955811888),(2117,6652910155882276769684384611631109),(2118,68010047270111171421732997),(2119,77380144799410672119685280),(2120,87421308928120),(2121,1148541615004549240),(2122,1013429776952729720),(2123,9408852910118408527992),(2124,103366736641765695759507487),(2125,76473450434699700238286993),(2126,8302039255746660786296),(2128,77380144848943670346776751),(2129,1148540514217484408),(2131,2576145825547958968577912887386120),(2132,9335119980315284979874),(2133,9076843046387410321519),(2135,108203030288100962167349295),(2136,1013431426018943123),(2137,3969700083040471654319362483739094805230501924),(2138,14093884496541143916583),(2140,59243748473242993550229637),(2141,8781695123062088728678),(2142,267426484357436292723412115460),(2143,8265145769249046364316),(2144,42540468503560865249659547266917351581),(2145,1139534415615606836),(2146,1044962118283944007),(2147,42374213577184149730500987348122329238),(2148,5866771765802279403640),(2149,8302016732800856170616),(2150,21103786620225480697436294949256937516),(2151,65289669037080275546398856),(2152,2535563671855448907461402672087084),(2153,51510140682737881346405992090455752726),(2154,77380144848956864352297136),(2155,66499000473372251483439244),(2156,2556281889916630780481446889364694558162791793254197264390),(2157,62871780364728738858016904),(2159,1157564200508973143),(2160,4503205024969083694547007855313016),(2161,1873567272162541630),(2162,1139534415615606904),(2163,1076480171736399992),(2164,633901773490748880363077763144),(2165,9445872463864243421256),(2166,4990062091780815740251610734182534),(2167,77380587431163456809336904),(2168,37480611392548597034950684),(2169,77380661434359820211437775),(2170,37480611401557445557133340),(2171,1785067471473855427935320284512263),(2173,1148557008569884834),(2174,633902378470293669817414828194),(2175,2576123542325499983154278962634772),(2176,1416241617112322330874759680730320660143849476),(2177,2109620689267213718255721400049684),(2178,1148557009576755357),(2179,812122821504678280811744927761),(2180,15237452002731508555814),(2181,9445881522749001294014),(2182,2109620689267213718252972486721556),(2183,262470492295739760873408970758),(2186,8892375605649039999142),(2188,28320028710927873761723731219455199240286527176710),(2189,9408979020804653572258),(2190,123705862979614),(2191,12684927108),(2192,77380144830941916288377008),(2193,5192923332063693587373224837587064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3dc4af832b16a1 0x7f453b90eb2206 0x1d2c3a089d7095e 0x1d8c555836312fa) (w 0x27cc1648a91029e 0x1c8a0feccbb1412 0xd8c17e80030002 0x275c2db86a50592)) (q (w 0x62b081651976 0x11ec001cc251fdd 0xd9422082ad0002 0x15842c58b031356) (w 0x2a8c35586cf0da2 0xcac66387a70f52 0x5942db86a512be 0x1d2c3a089d71366))) (q (q (w 0x2aac1b1897d03ba 0xb24548814f0ec6 0x7f45428a0913e6 0x37453b42699976) (w 0x131c0fe8a8504d2 0x275c0b2878d095e 0x1d8c555836312fa 0x27cc1648a91029e)) (q (w 0x12e206eccbb1412 0x2aac4eb8165095e 0x26aa0feccbb14ee 0x167c2c580010882) (w 0x89c5f540019976 0x1b8c71842698236 0x200448990d905c6 0x230c45d88bf0ac6)))) (q (q (q (w 0x9a455c8beb1616 0xef217ec4af0592 0x2f842b785630886 0x22ac45d890f09a2) (w 0x1afc17e8115005a 0x1ed400087ad0d56 0x25f45488a470d16 0x1a944af8a8506c6)) (q (w 0x437c13481651556 0x12bc65d89d70592 0x43c40e8f4a8003 0x3cc0248f6300da) (w 0x99423d854301de 0x7f4134800107b6 0xd6486f8aa314ee 0x3743ef87e106a6))) (q (q (w 0x2aac1b1897d03ba 0x1d043a5874d0ec6 0x27cc50482c9029e 0x1e3425784ed098e) (w 0x32ec4eb8a9102ca 0x7a42b9895e8003 0x1d8c42b40499446 0x376164836280db)) (q (w 0x1efc37286e32165 0x10620a7c3350f82 0x7f63ae8399020a 0x6d43a887590e3d) (w 0xcac26387a70f52 0x2dcc4af899b2246 0x275c32d8a850426 0x291c2578a090592))))) (q (q (q (q (w 0x1d043d041b59522 0x196c5428213036a 0x6d64eb8a471522 0x18c446884710bfd) (w 0x37455c8b0b1592 0x12bc2db82c904d2 0x3e4202863084cb 0x374594802d099e)) (q (w 0x45425782c904d2 0x5942db86a504ca 0x1c4478583bc805b 0x2f842ff8477200e) (w 0xb445d88d3127a 0x16dc164826902ca 0x25fa016c679095e 0x1e1c4d5825b0786))) (q (q (w 0x1ea4368874b0f0a 0xb42b0880b0f56 0x189c352895f0656 0x2a8c6a386790eba) (w 0x432f8165036a 0x16dc5238a911366 0xc2a0daca0913ae 0xb2413485f90f62)) (q (w 0x3744be84af0b6e 0x8fc793426592be 0x12bc55c8beb1186 0x4104320423f8592) (w 0x134c1bc82fd8c76 0x99411f81151156 0x15844af87b503fa 0xb43ae86270d4a)))) (q (q (q (w 0xd645518d470cf2 0x7740da87df06a6 0xb2406e826912fa 0x59425789d71412) (w 0x291c54880010cbe 0x1d7417e402d8b6e 0x37606e8a08836b 0x29dc3f090eb12fa)) (q (w 0x446c394402d805a 0x7f667e86ef1382 0x7f45518d4713ad 0xb45908aab00da) (w 0x26cc000865f0f1a 0xeec551402d9522 0x275c33f8685150a 0x19fc542406d87b6))) (q (q (w 0x1b6263806c83fb 0x1f7c551868513ad 0x2a44000802d00da 0xb603c8a2c8003) (w 0x27ca036c0610cb1 0x121439840018002 0x1e1470383911bea 0x211fc63d0c76)) (q (w 0x19f453740018eda 0x1d7479c42659396 0xc2e6728e7685fb 0x8fa1eecd1b1389) (w 0x1d746638d710ea6 0x33bc544423f8d86 0x276c3418aa6880b 0x110e37e8e7a8833)))))) (q (q (q (q (q (w 0x12e64de867d13d5 0x134e4f886831379 0x15ae70386f30e51 0x18c64e78683151d) (w 0x2a5a31ec8d30bfd 0x19f43418a7f047e 0x32ec4e8865f1352 0x196e0008a411536)) (q (w 0x1f7c54b868313a1 0x454d8cbb0cb6 0x1b0c3ef856a8cb7 0x19f43418a7f152e) (w 0x196c1918d0913a2 0x32ec32f8a8b1352 0x27422b5c0011536 0x2a6c65d856b0d0e))) (q (q (w 0x3cc88040018002 0x8a487f822f14ca 0x27cc5048fd50592 0x15ae54d89d7095e) (w 0x291c4d9823f150a 0x428c4188e068cb7 0x43c08c897d1ad2 0x40141c446a59366)) (q (w 0x2194562883d11ee 0xb24109862310c2 0x257c4cd86a48d7f 0x25f40ee90eb16e6) (w 0x8a435f82f10232 0x27cc50482130592 0x8fc54289d7095e 0x196c5558a471366)))) (q (q (q (w 0x2d0c3a087c68cb7 0x7746b487250e42 0xbc4197811912fa 0x1afc11487831f92) (w 0x27cc5048aab0592 0x1a3c54289d70ad6 0x3dd22b5ca470cb6 0xbec47d865b928a)) (q (w 0x3dc07c87e710e2 0x9065f581150482 0x3744be90eb0b6e 0x275c11481650f1a) (w 0x27cc164822f1536 0x1fba17dc4af1412 0x20dc3588b9105fe 0xd941568bed18da))) (q (q (w 0xcbc08c897d03ba 0x84c35f8fc905e2 0x27cc16484af0c46 0x7fa17fca090452) (w 0x4e48488c330732 0x428c831810f026e 0x27cc16489b303ba 0x7dc87441ff9412)) (q (w 0x16b42dc87cb14ee 0xfea352c11917d6 0xb1c38280c708be 0x4cc09c90910086) (w 0x18e431b829d026e 0x7fc1b290630f96 0x1a944be81dd2146 0x26d487d8b430d9e))))) (q (q (q (q (w 0x2aac17f8a850eba 0x2824164822905f6 0x26cc32384af13e6 0x15ac55189d7148e) (w 0x2a8c11f8a84818f 0x197c4d9866d0cce 0x291c00080c713ae 0xb241348240818f)) (q (w 0x12bc4f98a090452 0x7fe54d89d702ca 0x9065c88af51ee9 0x1f7c551878d03fd) (w 0x7fc33689d683ff 0x1f7c59090df1546 0x31e000878d018e 0x26044ea823f1399))) (q (q (w 0x7fe65d865f138a 0x198c0ff87df13a9 0x31c65d86710cd2 0x43ac4be40c78002) (w 0x2e0c1788bf30232 0xb84429885b159a 0x12bc50482290592 0xc4400089d701ee)) (q (w 0x31c4f9832b12be 0x17fc0408e9283ff 0x2ca40e788d31296 0x15cc5f9897d1c4e) (w 0xd741af8a7717fa 0x3dc0ff87e121be 0x291c4af89f31a12 0x31c19584af1366)))) (q (q (q (w 0x22c66a40c78eda 0xccc88c408b8306 0x21a44af8fc901ee 0x194453b88fb1172) (w 0x25f454d86dd155e 0x30cc08a822f01ba 0x2a1442982c90452 0x282481e88e51f9a)) (q (w 0x7fe33984af0762 0x2aec2e0814710d9 0x257c321840710c2 0xde41bd86e717d2) (w 0x2c0c07780f71ec6 0xd9457784cf065e 0x381c2b087530eea 0x1b0c6b88b57198e))) (q (q (w 0x2a143ae81ff1546 0x8bc45688e51f9a 0x8a4164903d03ba 0x12bc06e8a0912fa) (w 0x19cc4d98a9b0762 0x252c0388de081bb 0x1e0c6638b53150a 0x418c21c90a283ff)) (q (w 0x1d744da8b431612 0x7fc55182ff150a 0x7741a38365055a 0x30cc087811912fa) (w 0x12bc50482290592 0x7fe33989b30762 0x29dc4be85b90091 0x12625781f703ba))))))) (q (q (q (q (q (q (w 0x275c06e81ff1555 0x27cc063800102ca 0x2aac2d68ebc81bb 0x25f4564903d09f6) (w 0xb84087811910a6 0x282411482c91866 0x3dc1d884af0ce6 0x257c4eb89f30092)) (q (w 0x374188832b1a12 0x1264d980c70002 0x2a8c53b866b155d 0x1243ef87e11642) (w 0x31c000878d095e 0x1243378cba8093 0x1962000c001018e 0xd042214049a10e))) (q (q (w 0x2a12063cd090652 0x1a3c11f40dd8eba 0x8be03483fa83ff 0x29ba11fc49b13a5) (w 0xb1e53a8a3b03fe 0x231a17dcb032109 0xbfe00e80130032 0xd76541866914f9)) (q (w 0xd7e39486f31a11 0x4452221cd711c0d 0xe445f3456b8786 0x18e624291208c6f) (w 0x96a352c58b0f51 0x1a3452346e78d96 0x55c04c89aa8e23 0xb204cc1950336)))) (q (q (q (w 0x1bc4763402d80fe 0x1c8661782e28e3f 0x415a391c6bf1f91 0x162c3d647a18cce) (w 0x88486247b58f0a 0x207610988b48f83 0x3a5a1a4c34920b1 0x199c87f48578d12)) (q (w 0x21c6487871490db 0x42a2455c6e52199 0x167c3d248b58f0e 0x1d4c7a048b98d9e) (w 0x2f2474249198f4a 0x10bc50e491f9f92 0x1ea445a87aa92ff 0x25fc3d248b5864a))) (q (q (w 0x26a60358c1492ff 0x11bc22886e3194d 0x270e6048d2e9383 0x18624e8c6df1fd9) (w 0x83c16f49d39932 0x288e13e819693d7 0x190216ac10505a9 0x1fc1cc8145007a)) (q (w 0x1ea40fd8de29483 0x7ac2cb8b0721de 0x15640b54a7f94ee 0x2a5e03a8a2c9517) (w 0x43b2550c11b21ed 0x2abe05a80af0552 0x36aa55dc5351de1 0x14bc5024acb8ece))))) (q (q (q (q (w 0x25360b6894c940b 0x15aa577c68f18f9 0x199c6f5456b8d1a 0x18be33b862e962b) (w 0x40ca4c3c7dd130d 0x1f7411f4b2d8fba 0x1c7e346871e847f 0x2f3245cc75d1171)) (q (w 0xda41c54b5186da 0x2dce3388fd28717 0x1ca5e0c67f1f99 0x59407d407382ca) (w 0x2f36168903a81f7 0x333a089c4b70225 0x16fc75f4be78d0a 0x22d63ae88b497fb))) (q (q (w 0x3eaa442c57d1109 0x147439b4c098022 0xda61b48bdc8e6f 0x40c21dec36b0779) (w 0xdbc7a64bdd86d6 0x309600a8e4e86df 0x2cfa617c69b1fa1 0x1a744e84b3f8fb6)) (q (w 0xa861508aae93a3 0x362557c23f17bd 0x74c15240d98eee 0x2efe1168bbe854b) (w 0x3072439c34710e5 0x199c85e4bdf8cd6 0x318e2908c62983b 0x429a591c66b1645)))) (q (q (q (w 0x84c1c44c6d88de 0x2a7e1b58a9e8713 0x321263ec7d92181 0x12dc5e64c859b2e) (w 0x30260f98c08979b 0xdba623c31b188d 0x104c612436f8d3e 0x309607f90768d3f)) (q (w 0x21ca35fc6670d7d 0x369c54f48738fb2 0x31f61958c7c953f 0x2a3a648c1df1cb9) (w 0x1b9a64cc6850ce6 0x1b9e3d487ab0f0e 0x160c4a94325864a 0x20f41c44ca78f0a))) (q (q (w 0x2f245754ccf9722 0x33be2e8909c99ab 0x4a680c0790801 0x22b2683c48f0906) (w 0x193a698c8b71fae 0xf841254d459bfe 0x2d0e6ac8b429ae3 0xc3a1a5c34b1d45)) (q (w 0x1d8c879430f82c6 0x1bb67f586ec9ab3 0x1c826d5c157037d 0xa5c119472196d6) (w 0x3786346856b0c72 0x32fa390caf50e41 0x252c26a8081093a 0x20e43908836997f)))))) (q (q (q (q (q (w 0x3ab404f8cbe8e43 0x2a143ae8a7f12be 0x84c10782110756 0x209c46082e30a06) (w 0x21844338b6b1652 0x4646338aeb0622 0x12bc50482c90676 0x291c28c8a2b1536)) (q (w 0x43ac4be85c713ae 0x147428d8a770fc2 0x32fe4f98aab0002 0x396a4e9c1fb13a5) (w 0x274c8728de38bb2 0x29dc3e98a4721de 0x146465f81f70fa7 0x428e851b14ee))) (q (q (w 0xbc442f824693a7 0x29dc28d800090bf 0x270e4e1824c997f 0x40fa6f5c07b0289) (w 0x278a6f7c3b10dba 0x8ba6fac95501ee 0x126c825422f8756 0x7ac52385970c3e)) (q (w 0x428c851d0fc2 0x3bc4f980f712be 0x33ba718ccbf13a6 0x391e30f8619092a) (w 0x186e0ec8cef0c35 0x22fc43488f71b31 0xcac53f4d999186 0x3dc4af80010a3a)))) (q (q (q (w 0x32fc2fc89d313e6 0x21924e9ce310eba 0x1f844e94a7f9226 0x7482449d3997e) (w 0x32fe2ec85cf142a 0x273a718c92f1389 0x198e69d89cd0cc6 0x393e4e5867114e1)) (q (w 0x39de334867113a9 0x39ee4e5868314e9 0x24bc718867b1399 0x276c3388a949c63) (w 0x346c74883dc9d0b 0xfbc21583a287bb 0x3a4e2418f1e9d23 0x64e9851f0001))) (q (q (w 0x189c42b82731e81 0x2d1e5a38a709d2b 0x82c4dd86ef19ad 0x326c1ae49bb840e) (w 0x1d4c3a287a886bb 0x27c433489ec9937 0x335e2e78e0a8cd3 0x3b5274bcf0b16b5)) (q (w 0x19e44388ead96d6 0x28763c28a1c90e3 0x14ec0da803d1cc5 0x189c3458395176e) (w 0x161c2cc90549cc7 0x3b5684486069d8f 0x3b6608184bf16cd 0x2c22778c59d1de9))))) (q (q (q (q (w 0x33bc30c4ef5818e 0x1f84586897d195a 0xaec5b14b0d94ee 0x28645764b6386ca) (w 0xd9250cc75f0f06 0xcac1928f03857a 0xe36211838c9e13 0x3c2e046810b0335)) (q (w 0x55c0d88f890195 0x3c9e05681c29e3f 0x164c77b4f338bb6 0x1a2c5db4f398b06) (w 0x115c0684f4d8c4e 0x3db605681c31ebb 0x3dd62c385991355 0x1d543c28d5f1355))) (q (q (w 0x3de621a84e09abf 0x3c7e04681d91e3d 0x3e6e18983171095 0x85c16b838516c1) (w 0x12d431788a296c3 0x16dc22884fd147a 0x10ac1d2462f9592 0x3ece16582e09f57)) (q (w 0x31023e0c7c11675 0x40c5164c418206 0x3f368858f749f77 0x3b8a7e8c7631dea) (w 0x741b84ee38a76 0xe841cd841b0032 0xfac1be8fa09fa7 0x112c6de437d87da)))) (q (q (q (w 0x36f62808b3b147a 0x2cec27e82911581 0x83c0024dbd9b7a 0x2bd46de40058426) (w 0x310c5814dbd9592 0x12621c1ed069e 0x17ba002c1650592 0x41427d0c409081a)) (q (w 0x13f27ebc5870b32 0x3fb62e08feb896a 0x5943f3881101f9 0x1c6435b900a81fb) (w 0x228c7f284750e36 0x1ade25b8fe688eb 0x2fa2408c1d520d9 0x19a7f3c3390446))) (q (q (w 0x40161e8865d08ce 0x401e0808109120d 0x402e15b80710495 0x322808c0a50195) (w 0x46c6b140a7814e 0x1efc27a87b29ac7 0xccc3bf8dbf05de 0x358c57a86450fe6)) (q (w 0x1db453b44f58592 0xdd41b88e608f67 0x64009801d0836 0x187c0fd8915092a) (w 0x1f7429e858f129e 0x3fe280ec1f70fbb 0xb9a638c21318e2 0x37325c3c923170e)))))))) (q (q (q (q (q (q (q (w 0x1b2c17d4dcd909a 0xbee3d487ab0f0e 0x407e07880f50fe5 0x3e6a730c3a51cc1) (w 0x1d7442b501fa03e 0x40c61648ff8a05f 0x21840b88b6b1f4d 0xb2457590338352)) (q (w 0x8c42f8503b8232 0x410680f8fa6a07b 0x3fda824c8691f91 0x25f40e58aeb2076) (w 0xcbc1a382c90b5a 0x1bec8858a09178e 0x26cc3b180c71aba 0x3fde1098e9f12be))) (q (q (w 0x221e17382cd110d 0x1d7c2c384bd09c1 0x3dd43678aeca077 0x237a825c5eb2146) (w 0x3d41c450578202 0x2dac41e88f71f4e 0x4166164886110ca 0x1cb2754c0c71d51)) (q (w 0x19c43b7506188ae 0x1e8c74d8600a0db 0x35d46334e9b8ac2 0x219c46084fd095a) (w 0x70a6bac11915d6 0x1be405a872d08ae 0x5a2837cf750f46 0x2bc0e181bb0ab2)))) (q (q (q (w 0x3adc272810106e2 0x3bfc542507789c2 0x41f64d982ad0886 0x2cc1e28df308d1) (w 0x26ac1b88e450df2 0x1d543c284e11d6e 0x3b6419287a916ae 0x1d7c2ce899b1ec2)) (q (w 0x236474d40b39366 0xcec5758d7510ce 0x282418885b70ebe 0x257c555897d0396) (w 0x1bcc1918e070656 0x702192c9b31a12 0x1cb408f845702d2 0x3dd43d1906f016a))) (q (q (w 0x12f483b41698b0e 0x3edc39790911be6 0x1e8e37989b30d1a 0x35d636186891d29) (w 0xe141d6856706f9 0x11f47d183eb0c02 0x6ea1bec67f00e2 0xbc4087907701d6)) (q (w 0xdf274ac2ab0442 0x2ac1bec94b039e 0x226446c86b71d2a 0x216442d8acd1592) (w 0x35d45428ff910a6 0xb240b487a3148e 0x2c0c4eb81dd1412 0x257c70386f3064a))))) (q (q (q (q (w 0xcac19483231a12 0x2a6c515875f0622 0x5a655585b71366 0x1fac40780f52071) (w 0x1f0c14986eb1206 0x13f4226804d0e6a 0x23044a281ab0a02 0x5240a58b6b104e)) (q (w 0x6a4430886710d2 0xb2419d811915d6 0x72c4eb8a09009b 0x25f405981ab92be) (w 0x1c2c2fc84ed0956 0x2aac2db8a9b1456 0xbea059c1690c8e 0xa4e3af859d03ae))) (q (q (w 0x115c22a869f1f7d 0x1e9c396874b0ea6 0xd9458183430d96 0x1802192c6f103ba) (w 0x2822226c24d1076 0x1d7c7e847a3900a 0x1e8c58248059366 0x25f42db89d70002)) (q (w 0x1c2c19581aa8f47 0x6ae2db8a9b1456 0x1362db81cb0099 0x13a40cd803b1c89) (w 0x3d8408381e916ae 0x12b4026895f0b3a 0x2bac43388c109fa 0x1c2c3af833b0232)))) (q (q (q (w 0x28242db8a9b1456 0x25f43d181ab0a7e 0x252a026caab13ae 0xde47e98fa31eda) (w 0x39943aa878509d2 0x214c4498ff9150a 0x1d7c33982291fd2 0x2ec40e141ab8592)) (q (w 0x1e8e0558f6d0376 0x226446c86b706fa 0x214c42c885b1592 0x2a446ba8a851ff2) (w 0x50c09f906f0356 0x257c5818e070272 0xcac19483231a12 0x17e43af84ed0622))) (q (q (w 0x2aac2db8a9b1456 0x275c0008b0503ba 0x26cc0268a090592 0x219447b8ca08357) (w 0xd941978fc91b32 0xec4339907d0452 0x19fc226437d8b6e 0x73c23e80710426)) (q (w 0xb14221894b150a 0xdf45488325055a 0xbec4af85611eea 0x275c50481ab0526) (w 0x1d7c00081dd160a 0x13455585b71366 0xca41a08254809b 0x95625e875a8357)))))) (q (q (q (q (q (w 0x3e9a1bed0591f91 0x23bc420880114ca 0x199c1098c1d0f42 0x2f82226c2290592) (w 0xa0c15c47a18e7a 0x19944788c3c8507 0x1d7c2ce8ef88573 0xbc439c8d449077)) (q (w 0x10d427148f19866 0x30761bc89209763 0x28ea619cd63203d 0x5c47d34ca18a4a) (w 0x3516292876e82e3 0x24643478e459476 0x35d472783290d86 0x121472249198ebe))) (q (q (w 0x16647cf86f90e5a 0x342472789190b0e 0x1b0c3af8d7506ae 0x2416346f9933a) (w 0x2674314870b0df2 0x1cb2004ca771396 0x381c85042c788c6 0x3b3237cc3231a12)) (q (w 0x8a433249198b9e 0x8541c286328ccb 0x342437342158cfe 0x1b9e1a38f048c67) (w 0x35d62c385991f3d 0x3982722c3451db9 0x39862c7875f1d6e 0x14f474ac1f71585)))) (q (q (q (w 0x1d7c3c1897f1d37 0xdc42704ed98b1e 0x4045b8841b0032 0x187c65387550212) (w 0x14f40fb89531442 0x29a4a9c58f0ebe 0x7ea053c41700ea 0x3912510c53d03ee)) (q (w 0x163c51047018e02 0x8c41e8865c994f 0x120c30a43d18dfe 0x1bfe3a784e88c2b) (w 0x254e2c78a2112a5 0x39820cccdbb0331 0x1d7c4bf8b710eaa 0x106c1ba497f8b1e))) (q (q (w 0x29143368a3e9b77 0x19ac4e74a3f9932 0x28fe51f89d5138a 0x326624485db0c39) (w 0x38522a5c5d90a95 0x37e43b54e4581de 0x32862918ca09cc3 0x3be6239846d080d)) (q (w 0x3a02149c32b0525 0x3edc2728145097e 0x47c1b84f058a7e 0x14fc78284e30246) (w 0x27845af4f059f6e 0x278619d811915c6 0x34027e8c2650ed5 0x16747824d018a7e))))) (q (q (q (q (w 0x1a3431c4fe9820e 0x1db42918fd08c73 0x1d4c1948f40a0df 0x3d063618e6516ae) (w 0x267a1800920dd 0x138213dc27b0da9 0xdb427d46d58a7e 0x2041fd436b86d6)) (q (w 0x2f7c39a8b22a0ef 0x1b561ca86d49647 0x18ea5efc6830ee1 0x8a4120507d8d56) (w 0x421e29f8efaa103 0x3d0c73dce7b0ed5 0x3d0c4f450898012 0x1c3c1658e96a13b))) (q (q (w 0xac46388ff90d5e 0x14fc6bb470f856a 0x3c1c3aa8c5509d2 0x41c0f489b90336) (w 0x3156195859d0ebe 0xb9a2bfc84f0afd 0x248a427c17902ee 0x221e1098ff9110e)) (q (w 0x31c603783851a5d 0x18bc1b586b7089d 0x31c42bb8567080e 0x2b241b58fef08a2) (w 0x6d2227caf51b4e 0x1baa638c3951f6e 0xef26bbc7bb0522 0xef627d84fd00a2)))) (q (q (q (w 0x138a6d3c68b0805 0xad47a74e97820e 0x18fc3138694a13f 0xde4355820d0c86) (w 0x1c4671871b049a 0x190a850c3db056e 0xe547da50a58eae 0x2d8607a8b609f6b)) (q (w 0x3fa282bc10920ad 0x45480d4fe98ebe 0x3fa60e98fe8a037 0x278a853c01306e9) (w 0x22854c9ed0cde 0x3a5a004c7df203a 0x3d544e54e978a7e 0x254a856ca3b1942))) (q (q (w 0xf743b549539db2 0x283a859c0091db3 0x39dc3b550b78212 0x30aa860c009217b) (w 0x1f844a94c2b897a 0x1daa862c4ed12a7 0x2686080090c62 0x430624284910025)) (q (w 0x2e4463f82eb0ca1 0x31fe2ec8cd68ca3 0x254e276901d12a5 0x19ec4c84cd7a0de) (w 0x1e7c844467b9342 0xe5431d8e6318e2 0x2434586270ebe 0x27ca004d0b319ae))))))) (q (q (q (q (q (q (w 0x275c5428a91089a 0xa1480f479f8012 0x3f245f68fa71ff2 0x21a4420880100d6) (w 0x3bc447d82b912be 0x199c33282290592 0x2a144eb8a9113e6 0x5940048a470012)) (q (w 0x2a8c86f8b228573 0x1e345908a471522 0x148452349a18fbe 0x26864d08c7194ee) (w 0x1e7c34d86ab0571 0x3fe215cc0091342 0x28223cfcfa7203e 0xfa215cc0090572))) (q (q (w 0x254c15c49a19126 0x1c452a86068573 0xb144a5847d039e 0x257c7ba8325055a) (w 0x16dc0ee829305f6 0x13455580b302d2 0x19fc4d9875f1fee 0x244eb89f30426)) (q (w 0x2454282b9148e 0x3fbc4278606809b 0x2f82059c5b708f6 0x23445648af51582) (w 0x8842f883ab0166 0x84c420880117da 0x19fc2db8b4d0db6 0x1ccc3bf8c8482d3)))) (q (q (q (w 0x23bc4a287bf1a6e 0x16dc5a686e502d2 0x5a6109867f1382 0x214c17dc44f1411) (w 0x227446e88ef0166 0x84c2db867f0012 0x2824175862e864b 0x1bc46988d1158a)) (q (w 0x20045f6824d0166 0x84c0b483251082 0x2454d8a2b13e6 0x406c50441698cfe) (w 0x18bc38783131fca 0x2b1457a845116c2 0x237446988d11002 0xc9633f8a9b1456))) (q (q (w 0x216444c88eb05f5 0x84c19280b310a6 0x19fc2db89f302d2 0x31544af8aa3150a) (w 0x27ca0b4c00913ae 0x1a5c0b48aab1fee 0x291c53b82b9009a 0x2463889d7150a)) (q (w 0x23ac46c844e809b 0x214c42c885b1132 0x30ca0b4c5b70cfe 0x3e9c46e88691fce) (w 0xb240b480b31ff2 0x29dc62a895f1412 0x84c5518a9b1456 0x2c840048a8513e6))))) (q (q (q (q (w 0x291c4eb8c710f1a 0x1343ef804d0012 0x2ce5ca814e809b 0x27820a7d0c50099) (w 0x40740a741698b8e 0xe043fb404d809a 0x154c2d0414f8cee 0x64421686130573)) (q (w 0x2dea17dc0d30336 0x19fc1c088810e7a 0x1bc468643258426 0x18be3a3850c889f) (w 0xdc2387d01309c5 0x2eec26847f79c42 0x254e18d8c00909f 0x102424887091f31))) (q (q (w 0x16f430249e184a2 0x2a061118a8094ab 0x21a4400800505bd 0x160430b4b618592) (w 0x42dc2704b7b8ba2 0x3b9c30b4b9589c6 0x1a147ce4be18bb6 0x30ce21286bc9803)) (q (w 0x315635686790e29 0x8ca642c74320e1 0x335e32a865300ca 0x32f63a587511979) (w 0x15f41708b1d0f31 0x28223ccc31b01ee 0x33664e98aa919b2 0x342e07b8eb91a15)))) (q (q (q (w 0x398e108838316e9 0x334a75cc6790c69 0xca43d54cd38b06 0x44f343298d96) (w 0x274c5ac46cb93ca 0xf0428649d394d2 0x18562e986149dcf 0x3b9a778c45f0e59)) (q (w 0x22a773c5d30a6a 0x3e661888d090502 0x2abc1adc35b0f55 0xf1c29a861f1dd2) (w 0x2a8c5488a471be6 0x2a146a386670cfe 0x26aa557c65f0fc2 0x291c29a880b0c2a))) (q (q (w 0x1d747a08aa30d0a 0x197c4eb87e1155e 0xf741dd8df88c2b 0x174c72d43bb8fc2) (w 0x371c4b04aaf8a6a 0x4c705904d06e2 0x3ba629a8019003a 0x2a0c364835b130d)) (q (w 0x3ba42c98cad1016 0x1f8434186710cfa 0x29821adc65f0a6a 0x1b264e48a690cfa) (w 0x202e6e880011ded 0x1d9c28687570cb9 0x3e7651f876a930f 0xf5a7fbc7570a19)))))) (q (q (q (q (q (w 0x3d52809c4550032 0xbfc82a904d8a56 0x160c2c9906fa1ca 0x2a8c805894aa0e3) (w 0x291a51fca3f1f3a 0x219441e8a3f1f3a 0x28fe164822905e2 0x28fe51f8f9d1521)) (q (w 0x28fe51f8f9d13ad 0x28fe51f8f9d1411 0x32cc51f8f9d13e5 0x404c287810f20e2) (w 0x160c0fb87e10c3a 0x2dca51fc5370b26 0x8a41648cff05ca 0x294c4fe8cb300e2))) (q (q (w 0x28dc4e3894713ca 0x43c51f8a591e72 0x1f8430e90130a1e 0x160c2c9853703ee) (w 0x2dce8388f3885cb 0x37d2172c2e50ba6 0x2dac58b876f0a56 0x37d616482f110c2)) (q (w 0x72417088211f31 0x257c4a5897d01ee 0xc441648df51536 0x282473489fa9043) (w 0x27cc73489e29beb 0x20860b28df51042 0x33fc19d80711f8d 0x251c4f289fd12de)))) (q (q (q (w 0x208452e8a37138e 0x88459c865f1162 0x49409389871c32 0x143c22c8757021e) (w 0xf342a5861d0a1a 0x2dcc2208cb30ba6 0x15842cb82e50ece 0xb9629b81f70fc2)) (q (w 0x294463d820d175d 0x295c67f86851fb6 0x10ac03882c90622 0x27f44c98495085e) (w 0x3bdc4e3894713ca 0x17340fd8fa9146e 0x1f840fb85370c32 0x1dac1dd8e308a97))) (q (q (w 0x18642e686148777 0x165e3f081f70a6e 0x216463d883d1fe1 0x3dc7ed82e1150a) (w 0xcac551895f056e 0x10bc21580710622 0x252c5238993092a 0xeec2cb89d71356)) (q (w 0x17340fd8fa90592 0x1f840fb85370c32 0x41344df43bb8a96 0x152c1dd8a0913f6) (w 0x27cc82689e28777 0xb942a583bb137a 0x2614828849705cb 0x18642e681fb1f52))))) (q (q (q (q (w 0x165e3f081f70a6e 0xeec84d8ed92129 0x3ea430c85cd0b2e 0x131c3f0853703ee) (w 0x165e24590708777 0x7dc30e85d320dd 0x160c2c987e10a6e 0x11644c38a3e8c2b)) (q (w 0xb94103841b08aa 0x131c29b860d0b2e 0x18541dd85830b26 0x3c3c17243bb8776) (w 0x163c79c89950ba6 0xeec29b81f70fc2 0x106c1b886a885cb 0x3e2477b8019003a))) (q (q (w 0x2dc42524597892e 0x17342cb854b0fba 0xb947d4861903f6 0x14dc0fb87e10776) (w 0xeee2e98f0e85cb 0x334a2a5c7411601 0x1d0431745978b9a 0x41541ad876a8c1b)) (q (w 0x165c656841b1356 0x7dc1728aaf0a6e 0x1d2c0a842e58fc2 0x144c2aa85f282a3) (w 0x1624615435b8a1e 0x1bec1e68f3c8c2b 0x1aa623280b88c5f 0x57e3c3832302bd)))) (q (q (q (w 0x208674780651f85 0xbfc7e9858d09c1 0xc644f542ff8ec2 0x2d542c88308928f) (w 0xdd428643098c32 0xe44185498586e6 0x11fc85049eb87ba 0x213448086c0947f)) (q (w 0x2c062db8b228d83 0x30ba5aac31b11d1 0x2c025b9c77b0ef2 0x27443894b018a42) (w 0x12d42e08d12975f 0x81c10586588b83 0x30ae4cc8767078e 0x14e41fc8f3b0fed))) (q (q (w 0x1fde1e387670aba 0x1b2e4f380090d95 0x31ee105820719a1 0xec423d852110a9) (w 0x33fe361902e99a3 0x25a2689c5370c39 0x8147e04969892e 0x1f446634df58416)) (q (w 0x16547254e698f06 0x3cc07c90209c97 0x119c7c04f0f8592 0x3cf60e1876508c2) (w 0x6f27c0c0f32055 0x3e262878e5f08c2 0x82c102868f176d 0x395e0e78e56976f))))))))) (q (q (q (q (q (q (q (q (w 0x26027ccc86905e1 0xf5a7cec76b0ce2 0x120c20d4fc188aa 0x186430e85810b1a) (w 0x32ae2c68caa9f8f 0x3f1c2ec85cf0836 0x3e744d94fc78fb6 0x16f62de85fe9f3b)) (q (w 0x344a7e3c1f71f8d 0x238a689c7db0baa 0x53c31e500b9f3a 0x17fa31ec47b0ae2) (w 0x14cc2864e1d9c3a 0x4400d900aa043 0xccc6df500b802e 0xdec3598abc9b7f))) (q (q (w 0x214c6678858957b 0x3f541244ccf8592 0x40be2c884e2a057 0x186248fc33b123d) (w 0x160430c504d885a 0x106a838c5cd20df 0x2292844c58d0b02 0x4484dca2d0cea)) (q (w 0x1862850c0170036 0x4945c750b38a6e 0x15a43cb4b8f8a6e 0x18f6293863ca16f) (w 0x420255ec57b1579 0x23dc32d50818cda 0x17fa32dc86510d2 0x4e428650c58ae2)))) (q (q (q (w 0x9cc64e50cd8a2e 0x30a2139cc770c86 0x33820a7c47b029e 0x14f48174c2984da) (w 0x176c0ef869e993b 0x40be2e98f2899c3 0x2c6286cc5cd1e51 0x1e2412a4b1983ee)) (q (w 0x43763428aa284ab 0x10bc10e803307f9 0xff65e8863b04ee 0x7e63f184a103f1) (w 0x21be39a873310dd 0xdda86fc10909cd 0x144479481211426 0x1d5c3a2874d0a66))) (q (q (w 0x1de03b90109427 0x2dac5688c451ff1 0x40463998796988b 0x133a685c31b1a15) (w 0x2c9e5948ac5164e 0x30e2874c3cd089d 0x1ab469550eb8452 0x34c22d80c8a1db)) (q (w 0x1372879c1ed21df 0x1dd45dc50f78bc2 0x8a41d888f0a1f3 0x16d42368854a1ff) (w 0x31cc50b8adca203 0x2b7629e876b0cbe 0x2a9c29289b71495 0x12ec53686750eda))))) (q (q (q (q (w 0x2b743b084e713b6 0x14f40198041007a 0x286c76d88da8083 0x3dec01e83950a62) (w 0x292c34389da807b 0x2aac52e876b007a 0x153422e8fd2807b 0x1d9c25d8e330a26)) (q (w 0x117c231850e95bb 0x1b60368e1898e7 0x166c2c490f30025 0x166c2c480129db7) (w 0x4446202876aa207 0x324e3b383cd1925 0xf6555803d2221 0x423a888c6231101))) (q (q (w 0x154c0b5508f8b1a 0x445618a8a80a227 0xc7618e86b50f35 0x106452583951f59) (w 0x10143b08e850d0e 0x1e446d440593b6 0x106650d89b7131a 0xbba4c6c1d31849)) (q (w 0x3d0c5554c25a1a6 0x29ee53d803d14da 0x2a9c29284191495 0x9dc20286750ede) (w 0x1044ed821f043a 0x2aac01e8a7b14da 0x84c888403d94ba 0x87e2e684dc8083)))) (q (q (q (w 0x258213bc5e11fa5 0xe5c86f4405878e 0x1dbe2c484e48833 0x188c58a8229172d) (w 0xe1466749618cce 0x25861648ff912c2 0x36c253dc1071939 0x2945d987a3052e)) (q (w 0x1fc6d383d8972f 0x1f5c6d24c9d801a 0x3a1636690d49b4f 0x169a869c1210a25) (w 0x37da86ac4090826 0x115c2534df78b6e 0x371c1e08012a1bf 0x115c21690509b8f))) (q (q (w 0xe6c79251118a9a 0x10342ca8ed09e4b 0x445e08281449da3 0x3fd288dc2a90175) (w 0x2bdc62d486f90de 0x434257bc777156e 0x48400f4ff58dc6 0x35bc3025121824e)) (q (w 0x121c86788cca247 0x43ec88550cf80fe 0x4ac0948984a24b 0x12b461f49859c66) (w 0x21a447a8a34987f 0x122424a9050946b 0x186430f85cd224f 0x27b444189bca253)))))) (q (q (q (q (q (w 0x27c433a89bca257 0x40fc1d58b8ea25b 0x44b689689f2a25f 0x44c639382bd0e11) (w 0x44ce2db851b1615 0x344065838f1aa1 0x15c42578e269aa3 0x44de5ec85fea26b)) (q (w 0x325c1b251398ae2 0x44f61678a80a277 0x1cc289fc5e910e5 0xeac81f5131a262) (w 0x251451a893ea283 0x1bcc5a747bd8f7a 0x2ad251acc97064e 0x55c0e04b4f9fe6))) (q (q (w 0x1a1415a871a9fe7 0x379639c8de4a287 0x39b28a2cb8913e5 0x34242214e6d8922) (w 0x5540c84443857a 0x452616980eca28f 0x38c28885570eb5 0x39c3ad40e381be)) (q (w 0x1394273855115ba 0x1d9c3b084bb01c6 0x1d9c87440e38c4e 0x3f4c3628fac81cf) (w 0x278c34389bc8aaf 0xf1c88883f895bb 0x19c44de50e99b22 0xd9c874914b93da)))) (q (q (q (w 0x12e432f8add072a 0x3c07150e98a66 0x45363ef891481c7 0x453e49d898b07ad) (w 0x27c288dc4672235 0xe924f8c9e30d02 0x10ac1fa91518ec2 0x40821fac4e309ca)) (q (w 0x12ec20c50218976 0x143c30689e52242 0x134c3b485190a52 0x4444241848513d2) (w 0x44828a9c4550d96 0x143c4f489e5140a 0x1b2c28c852d0a56 0x33143b38d0c940b))) (q (q (w 0x1da2662c65f2152 0x454c66289e3140a 0x4444365845908aa 0x3f5c76089e48d97) (w 0x1b2e36590c313d2 0x2ae4015805101f5 0x2b2426884cf09f6 0x17fc46988d11652)) (q (w 0x19a207dc4af0b6e 0x35b44c78f89093e 0x4940e98add0a72 0x3ec47389e712ce) (w 0x27d4888856108d6 0x5b42a989e90a52 0x10b42d0854f13ba 0x3ee4f286cb0b4a))))) (q (q (q (q (w 0x14e449d83c72295 0x259e3ec8ecc8cd3 0x444433484a32152 0x10b42d084130aa2) (w 0x3ee07d89f70d96 0x1546747882107a9 0x279407d914513cd 0x2b7424d84d281f7)) (q (w 0x2aec82840fb81f6 0x120c4f844d38906 0x10b42c09051224e 0x189c5e8466981f6) (w 0x42724eec3950ec2 0x3ec87489e70cd2 0x19a680b89e881f7 0x3ec21690510906))) (q (q (w 0x27c68888d9113ce 0x279c4f885810cd1 0x19a607d91111b22 0x16842a785390a19) (w 0x279c3b384d3078e 0x444433489e51976 0x134e07d86cb085a 0x1cf42598a8105e1)) (q (w 0x3ee07d87688cd3 0x4142365c7672041 0x279425d85811926 0x14b429589e713d2) (w 0x278c07d85190a4a 0x3ee895842d09a6 0x1eba269c0a50379 0x116422a89f195b6)))) (q (q (q (w 0x27de0ea81c093eb 0x1daa07dc0fb13e5 0x12045d54a05a1d2 0x281650289f295bb) (w 0x110a5d5cda11c91 0xac1b444438fbe 0x34363b29124998b 0x36863ea876521f9)) (q (w 0x2ea2686c7d51a19 0x371c2874e49824a 0x1a2c15186589f13 0x1c1c3b383c70c4e) (w 0x1e41fd42a38e06 0x3a0603f8e808e07 0x3a827ebc5b11e9d 0x1d946ca4ea18812))) (q (q (w 0x30c26cac6f50bca 0x1a240734c3186f6 0x1efe6bb87be81cf 0xf8c1f6804b077d) (w 0x16ec23685fe877f 0x9e613c809c9aef 0x427630e80fb0c31 0x3bb2854c7651bbd)) (q (w 0x4246884eed87a6 0x430e1a981c29a23 0x2eb2807c109201d 0x41c5c64bad83e6) (w 0x43a63f1908e971b 0xfe270803f0abd 0x41462e685d320a1 0x305a86bc58921ad))))))) (q (q (q (q (q (q (w 0x305e15d8d33192e 0x36a2714c7891c51 0x1f4471f4da98fb2 0x3da41538bc69c7f) (w 0x1f4487ec7830f92 0x15e44a947d18ebe 0x2eec5f949538eee 0x2ca446e880101ee)) (q (w 0x3e3c2724bbb91a6 0x3c0828ed0a223 0x10dc1d1512183d6 0x3940c943a38076) (w 0x144c1f98e6aa24b 0x124c03b43f39e26 0x34cc19f86a680ef 0x88485546a783aa))) (q (q (w 0x10fe81b843ea157 0x26ba81bc7391101 0x449e10290a119fe 0x26ba46fd09b11bd) (w 0x13045f8512ba142 0x45162cc87ac97e3 0x95637d82550031 0x221662c80f71109)) (q (w 0x342a8a5cfd30c75 0x43745234d0b895e 0x257a1eec3dd13ae 0x29644f98aa918b2) (w 0x43763b0914a98b3 0x452e52c800114d1 0x10f421b8431087d 0x15a483c51538876)))) (q (q (q (w 0x42420850798962 0x163482a51558202 0x1a341ff51578b02 0x45661b9837111be) (w 0x33fa8adc4910805 0x204e3618fad1026 0x26742ea90891631 0x36b41e689910a5a)) (q (w 0x3e744d286ef18f6 0x146485089af0416 0x231c6d689a498f7 0x31ec4ca852b1f3a) (w 0x82c00b80110036 0x260263dd0a1135e 0x1ec47ce8f771dde 0x26726d6c3412142))) (q (q (w 0x148c5a588c71f8e 0x31ec4cc851f0a4a 0x4400b8dad0a32 0x147e3d883410036) (w 0x814361868f2051 0x82e85089af0416 0x144a4d7c7611d69 0xe141f14b4b87ae)) (q (w 0x21ac22884470d7a 0x414c3f643858d3a 0x12dc5ad8385088e 0x38e428084fb096a) (w 0x21344238f7d1202 0xe1657a8ac91096 0x111e55a82911c71 0x24062c0858d1355))))) (q (q (q (q (w 0x2fd20e0c1550381 0x305c0694bf58592 0x26ee4dd912a98f7 0x18c25dbcbb72255) (w 0x1f6437346319cee 0x36b62c78f388dcf 0x1c026bac58f1ae9 0x328463847018fb6)) (q (w 0x334e2e78cd298e3 0xb52604c2531811 0x150464842d583ce 0x18de3ae86369923) (w 0x1b520f1c1e31e65 0x14ec5a046d58ec2 0x344e0fb8d129683 0x113a0afc33f02bd))) (q (q (w 0x130486c433f8d12 0x39b63478e6c889f 0x101273bc4c321a5 0x17944fa44058a6a) (w 0x2e3629e8b8c93eb 0x3aa275ac75f2289 0x1f7c0ff4ea98faa 0x18ce3ef863283ff)) (q (w 0x3cf2149c7df0525 0x1a6c3604eef8bd6 0x3b460078ed08d83 0x26120a7c527029d) (w 0x17944f849858ece 0x30c62938c3093e3 0x3732442c31b1109 0xb241c44dcd8d3a)))) (q (q (q (w 0x3cce89590628713 0x1be23e9cb070fa5 0x1f7c7a046f98fbe 0x3ba620d8ee8960f) (w 0x44d23fbc2070fed 0xeb48804f398a36 0x2c9e1c08b269e7b 0x305a020c6670081)) (q (w 0xdac51e4c1783da 0x28f63ef8f0886d7 0x43fa5cac7611729 0x3c4c7f14f098ce6) (w 0x398e07c8e629e83 0x221a045c1c90115 0x1a1423a488796d6 0x3c3e0b28f0e88eb))) (q (q (w 0x2ca334c36d0cd1 0xa6c05d40b39b2e 0x369a6cbc0d30196 0x7dc7584f778936) (w 0x35e46624f7d8fc6 0x2462662c4cf09a2 0x253a48cc7d70f12 0x35e60fb8f7d0a9a)) (q (w 0x31f41b24fc78fc6 0x3f8e67e8da698fb 0x1d4c3c582970ca9 0x1f6c79142978ec6) (w 0x40a600988de9e47 0x229a829c15702a6 0x271a350c6a11da6 0x2e72769ca530ce2)))))) (q (q (q (q (q (w 0x2c545384b9d8fae 0x4528506394de 0x434e3bb8c5aa143 0x22126cdcd9b048d) (w 0x49c48350d98a56 0xbdc17750ff8242 0x1a2c59742f985f2 0x1da597c7670c4e)) (q (w 0x2440cb51018126 0x9c0118880832f 0x3f545ed8249199e 0x84c31182c90452) (w 0x3bce0818ef2a26b 0x32c62eb904d1961 0x4136000800914a5 0x271a8a2c6c10e25))) (q (q (w 0x36aa8aec9d90012 0x45862f1915f83a6 0x1872837c5d120dd 0x3f6a8b1c619085a) (w 0x19fc7e251658cfe 0x399e39c8e669f8b 0x2dd288bc07f222d 0x19b467a510da21a)) (q (w 0x55c2c2855e99eb 0x12f42c08b6ea2cf 0x392629c8e48a2d3 0x38628b5cb891551) (w 0xe1c66743d587aa 0x91c15b80729c33 0x178c3e440738492 0x1b6c5a6516d8f12)))) (q (q (q (w 0x45c634683d8a2df 0xff26d2c7d91b49 0x1d843138f4d072a 0x12c4259910e87fb) (w 0x2b828b9c4d709a2 0x130c6794ae18676 0x3032679c5370242 0x390c2bd8c0d8e72)) (q (w 0x3d3c40c83029c87 0x1cf425884b3080e 0x1cf624d8b9c8607 0x1b6613e843d0db1) (w 0x279a40cc5b7088d 0x14a429189e5140a 0x12040e68608973b 0x423c65f909ca2eb))) (q (q (w 0x8943264cbf8fae 0x1ce410a42258dc2 0x19361d68db2842b 0x32d26d9c39d09c5) (w 0x1d0c3e241d983b2 0xf240408258996b 0x2f5a8bbc50f04b3 0x1d8442b51798e6a)) (q (w 0x3a363ae8e8c90af 0x30028bdc5590f9d 0x14ac4f1517d8db6 0x27864f0821ca2ff) (w 0x46063478aef136e 0x37aa8bbc53922ed 0x10843c95183820a 0x4212210c5750bfe))))) (q (q (q (q (w 0x2e743b650858fbe 0x7424f4c9f313d2 0x450a5cec8451052 0x1a2c1fe46b58d6a) (w 0x4941a38eee87fb 0x27a429e8cbe9ddf 0x175429b909c997f 0x32fc4f28b8913ce)) (q (w 0x32fe4f487d713e6 0x14dc4f28b8913cd 0x450e4f489f30a7a 0x286c4db8927003d) (w 0x19c425c89e313da 0x27a43b6876b0a4a 0x28144f389f3137a 0x1db4202917e803f))) (q (q (w 0x10cc3b5865f2262 0x32cc82880fb0872 0x27945c489e72252 0x1f8c8a1909d003e) (w 0x17e45c28cbf13e6 0x10ac271401f93d2 0x12e62098e2881f7 0x430a00fc01f2259)) (q (w 0x11847fd49e3814a 0x128c22b869e93cb 0x1d406880c90862 0x1ddc5dc40c9814a) (w 0x21a44208d9a93cf 0x1be43d349e98446 0x27b6221823e8df3 0x202e6698de31015)))) (q (q (q (w 0x3dc4f9c31b162d 0x2bbc8228e6c940b 0x189c3448cd6970b 0x2c6265fc7630dde) (w 0x1a347f14cd38b9e 0x164c6e84d9b8936 0x17646e845938b06 0x30643934de38b9e)) (q (w 0x1c9e24481fb08c6 0x6260cc57519b9 0x41c2227c44f205e 0x1e243e44cdd8a5e) (w 0xccc1804e298ec6 0x4282167c77f059e 0x305c83443018012 0x162462b477f992e))) (q (q (w 0x62c73e8c9698af 0xd0c64b418b83aa 0x2b043018f4e9cfb 0xb0458181c08c07) (w 0x17946a641c19a66 0x3f8e08088de9a9b 0x3bb27fdc58d1b65 0xb4489e502f824e)) (q (w 0x16dc34c83bc85a3 0x29ac8b58a5a877b 0x31fc72d8e0a8d33 0x396e2ef84b894b7) (w 0xb247d38e190081 0x41162b884d09c33 0x1802828c10b15f5 0x1d0c7a850699776)))))))) (q (q (q (q (q (q (q (w 0x21743c94f518e92 0x1cc41539082a0e3 0x1dca84ec34f0e52 0xd3c58183430d8e) (w 0x28d61ab8a348ee7 0x3dae4a38b1d1ed5 0x21e43c789e91151 0xbc466781191ff2)) (q (w 0x1afc39186bb01f2 0x188c333844d1c32 0xb2425782130452 0x428614f82389153) (w 0x1ca279cc5b71e71 0x3e4a841c7312106 0xc6418a829100a2 0x39d407980f9065a))) (q (q (w 0x30143bb8df71ebe 0x15c425785b71e72 0xa462e8916680a3 0x54c6c987511a7d) (w 0x440a196c1290206 0x414476187411c26 0x12ec6b6832d11be 0x2efc14a432d8a62)) (q (w 0xce414586e9045a 0x240008a56845b 0x177c0ad8b3c8517 0x164430c415b8f12) (w 0x44d4541429583e2 0x2a3c7bd89d50c62 0x42f454746e99b6e 0x30160928db7177f)))) (q (q (q (w 0x41c574810f0dd1 0x39e44a2895d10d2 0x25ec19d85bf159e 0x295c7a18a67180a) (w 0x1daa374caa51d82 0x415c7bd8c058616 0xd743b54d93824e 0x415c709cf7b1bef)) (q (w 0x364c6db85130792 0x364e25d87650a72 0x299a47fc42511fd 0x295c6c98e759e86) (w 0x29143748aa71d82 0x307427146e99546 0x39d260ec5610f22 0x29140838c051ef6))) (q (q (w 0x1ba418d895d1546 0x3b0452b46e9954a 0x237a374caa30dd2 0x14e42ae83c70e06) (w 0x51403c88de9b27 0x249446f4e75a22e 0x14e4093812120ae 0x24946db8e12924b)) (q (w 0xe542d58a829c27 0x115c70545ab951e 0x143c2d5903b07f6 0x384c82b80790792) (w 0x1d7c7a389251b6e 0x299c29c8ec114ae 0x177c26e45ab8516 0x16ac3744e138eca))))) (q (q (q (q (w 0x2e8a2d5ca451546 0x295c4ae8a050636 0x1ba62b085810b0a 0x3ce618d857d1745) (w 0x18c43b54f5f940a 0xd7281dc3c71f27 0x138c82b876b0796 0x1ba48b48b7b07de)) (q (w 0xf0c5df435d8a82 0x138c676905687df 0x382c247858d071e 0x28344bd835d07de) (w 0x15040fb8aa70eee 0xa2c5528b8914ae 0xfbe2c08b1886bb 0x413c6558c7f14b6))) (q (q (w 0x299c5c48a5706ba 0x29d42a081f72076 0x1ba6306892486bb 0x2a92492d1691809) (w 0x2aec7c94bbf941a 0x249452b8b8914ce 0x120c790876a924b 0x48446f91210026)) (q (w 0x31fe5c78541024e 0x1dac32f89eb07f1 0x31fc28a8e0b091e 0x2a9c3bb8f5f12ba) (w 0x296a4f5caa50a82 0x27ac8278d13091e 0x7dc5c48a6705ca 0x29d41ae89250a82)))) (q (q (q (w 0x413c6558a5a93d7 0x163c5df4a5b94ea 0x32440fd8a6712f6 0x18c25dfc541155e) (w 0x3fe43b58a8307fa 0x1e5c49b89d51002 0x15842c8895d0636 0x2a942a081f71d26)) (q (w 0x174c374851492bb 0x25744bd8a0d14ce 0x2efc3f08aa50eee 0x1ba62a081f70592) (w 0xfec271807920ad 0x382c247858d071e 0x295c52d8aa70dd2 0x15041ae892513d6))) (q (q (w 0x2a8c2d58a7503ee 0x1634147435d948a 0xd761ae801e851f 0x6ea2d5ce131b81) (w 0xfea374c1bf08ca 0x281a02cc06500b2 0xf1c710406586ba 0xb0c742435d8d1a)) (q (w 0x285c8b8908c924b 0x1024006854100fe 0x153430f495d8726 0x2e2452e497b8c3a) (w 0x2e244ab49eb94da 0x2e2477b495792b2 0x25ec20d49599ba2 0x285e3468c2a940f)))))) (q (q (q (q (q (w 0x294a147c53b051d 0x1cc2522ca631712 0x1f7c34486c30886 0x381c64b8cc094b7) (w 0x104252ec1d7057a 0x413453140318062 0xc061808a6094db 0x2a0e1e9806d1dd9)) (q (w 0xb7a552c0630385 0x24fc40088bd0f42 0x36aa3d0cf87128a 0xe7c00945e38bc6) (w 0x22f62e78e28873f 0x2a9e7858c412135 0x21be356867710dd 0xeac2d684ad0a19))) (q (q (w 0x3ab40778c1c977f 0x30761098ac51a56 0x27c2615cc6516b5 0x187a4f8c6fb079a) (w 0x15c44374c7f892e 0x53e31e814f177e 0x3e1a095c12b1dd9 0x2dac5c3463d9272)) (q (w 0x158462249398426 0x30347b94b879272 0x216447585710a4e 0x17c25dfc85b1706) (w 0x7cc6274c0d88c6 0xc9439c910c989f 0x254e0e78952864b 0x22ea660d1130321)))) (q (q (q (w 0x399c5fd4bd797ae 0x2e0417388eb10b6 0x15f4109831b01ee 0x19fc10983249703) (w 0xf342f843258702 0x146c8224bfb8de2 0x33b6000916b095e 0x220215cc2b90321)) (q (w 0xdd2695c2c90426 0x36ae0a2918300ea 0x419a705c5af1fd5 0x84c7d38e679e22) (w 0x4c8818db29d0b 0x46c1d985009b67 0x15943bc91369d27 0x3bde2f489849d5b))) (q (q (w 0xbbc176804f1e1d 0x49c46f404f8592 0x1ac7c08fe49e1f 0x3ffc5408c3d17da) (w 0x23bc4208801128e 0x3a1475c80f301f2 0xe0416481650d5a 0x45ca75cc67f0426)) (q (w 0x22844468f63205a 0x3c460b28b29060e 0x59417782d105e5 0x3c8644c8be685a3) (w 0x187a76ec6fb1db9 0x38ca4bfc58f12fe 0x358c3cf4f739e1e 0x594434880113d2))))) (q (q (q (q (w 0x44523cfc2130592 0xb7c7c3c1650632 0x53e293814e9fd7 0x3dce7b981211c65) (w 0x40ee7d18b271129 0x66a6bec1251af9 0x3e47c341998332 0x89c8b9504d81e6)) (q (w 0x1dbe25e876ea0a3 0x2942678ccc919e1 0x35ba82bc001009a 0x341c710508d821e) (w 0x120c7b390a69a0f 0x33241ff509b891e 0x4c6dd4cc98796 0x32c137809c9b77))) (q (q (w 0x64814409d81a2 0x1654858858504df 0x9be00e826e8b0b 0x9ba63fc1ef18fd) (w 0x7bc63f8cb70776 0x434c6f2886e8777 0x1b4287486f8d5a 0x277e37189de9bcb)) (q (w 0x2f1a6f2cff71bc9 0x33327fbc6fb0bca 0x19dc4374ccd8756 0x36ea33bc5710702) (w 0x1b8c617486f8032 0x189c00683d49b77 0x162c2cf826e87ab 0x2dd681b8b748b3f)))) (q (q (q (w 0x40a62c3859904dd 0x40de89589f11dea 0x434a0f2c1e51961 0x19e4742485d90ba) (w 0x157c07083709963 0x9ba742c4e11d6e 0x107c38d50a7891e 0x3fac178441f9242)) (q (w 0x248616488691002 0x38427f5c6e31e9d 0x3bcc46f4e1183ae 0x7ec2e7826e9de7) (w 0x3f62858cc7f0c32 0x426a7ecc4130812 0x45a45b78403097e 0x15c42674b6f872a))) (q (q (w 0x31fa85ec4af0a36 0x1d9425c4c7f8b2a 0x1d7c01f84e4a187 0x2d7201fc7850b0e) (w 0x326482a4b5d9d8e 0x259488e906f21d2 0x44367e984e09933 0x2872813d02707b1)) (q (w 0x27d42c24a1d881a 0xe1c10b8880a227 0xe1e2c38a1c842f 0x2f1a440c7351c69) (w 0x1d942f287af08be 0x177c7e98f2c8f5f 0x43f450c84e10356 0x1ebc7638b5d15da))))))) (q (q (q (q (q (q (w 0x1d7c4e487650976 0x26043ea87830012 0xf243814a1993ae 0x37042708a29085a) (w 0x4192381c38f0976 0x3a6473b83fb024e 0x2d76331876a943b 0x1db429689c5078e)) (q (w 0x22942168fb69e5b 0x3a6473b8a1d024e 0xe3c38187611e5a 0x41543b6852d138a) (w 0x1d940b685f90bbe 0x3dec5ae470393b6 0x12ec3b28f291452 0x2f3c4ea4a1d9b22))) (q (q (w 0x1d842968ecd139a 0x27141eb81cb0e86 0x28a450e896518de 0x15e400f831b1d9e) (w 0x12ec2868f2913b2 0x3b844e24f2d8eca 0x484452839720cb 0x1d9425d85111e52)) (q (w 0x3cb650c89d71e5a 0x72c2968bcf1399 0x259463789c50742 0x3b3c51483c71ee6) (w 0x7c18d8201139e 0x27642bc89d71302 0x12ec2868f291432 0x3cb43ec89d50eca)))) (q (q (q (w 0x2f3c3b08c04979f 0x275c3818f2d0fb2 0x3982381c9db1432 0x12ec3818f1d1ab6) (w 0x17fa381c9d713b6 0x272250cc4710b6a 0x275c3818bcf9e86 0x398676089c68e07)) (q (w 0x275a381c9d70e06 0x1db44eb4ec59d8a 0x1c0e76287029e5b 0x37e43318367138d) (w 0x3b163b6876b0a52 0x275a229c3af08a5 0x28744e35065a0ca 0x41943b685190a52))) (q (q (w 0x3e5c8b94a1d93ae 0x41960838ba69f2f 0x14b429489c5138e 0x275c3b690fd8a32) (w 0xb145175115a0aa 0x177c88a4a2f83da 0x28764a88a1d0bca 0xd1c2f481290fd1)) (q (w 0x28744ed412983ae 0x18b466247038e06 0x2b445948c130f26 0x1c0c5e7462d895e) (w 0x381c6cf470393ae 0x17ae2f58f26943b 0x367e5c485371391 0x1f6c30e840f138e))))) (q (q (q (q (w 0x1c0c4e581f113b6 0x2e24403440f93ae 0x17542c289c91586 0x1c2c4ed840f0bb2) (w 0x275c38189cb03e2 0x2e2453d89c6881f 0x175482a89c90856 0x272c4ed85cf0bb2)) (q (w 0xa5288ac9d70e06 0x276c3ed84c7100e 0x103c88a87031396 0x1c0c6cf89caa23b) (w 0x444c30c4d9f93ae 0x271c5c489c91b3e 0x275c2079115223a 0x7c438589db0fb6))) (q (q (w 0x272a207c7031396 0x367e4ed87031a26 0x187430f85d922ad 0x2e244e3853d2227) (w 0x1f6c4eb8d9f1392 0x367e4ed87031396 0x2aec4e290d9003d 0x41542c18e5b13b2)) (q (w 0x1f6c309842d13ea 0x367c20789510e16 0x272c5c489c90eca 0x42cc4ed89d70e06) (w 0x275c5c489c90baa 0x276c38189cb0fb6 0x160e3818806881f 0x45a482a4807881e)))) (q (q (q (w 0xf74185848f0906 0x455c66950b393ae 0x276c247848320aa 0x186286cc7031396) (w 0x44562ea89f522ae 0x272288ec9f3137d 0x43644e291151a8a 0x103c4e388072166)) (q (w 0x272c3ed89d71b3e 0x7dc38589db0e06 0x2de2207c7031396 0x131c2c148078e86) (w 0x41542e786188b07 0x423c889848922ae 0x1f6c2c181f716f3 0x27544ed87031396))) (q (q (w 0x3f0449d4583881e 0x125482a89191316 0x14dc0fb8d131966 0x2e244e485d50eca) (w 0x1f6c4eb8583138e 0x27544ed87031396 0x2e244e34583881e 0x15046898b791392)) (q (w 0x276c3ed89d703ee 0x103c4ea85830936 0x17da207c7031396 0x7dc7be8d790e4e) (w 0x24f43b58ad10cbe 0x14ec64c819d1952 0x2e248ae89c70eee 0x1f8c20787b11392)))))) (q (q (q (q (q (w 0x44c22c1c9d7137e 0x10cc3b584050cbe 0x25ec30f90550872 0x1f8c24d85350f62) (w 0x7dc4eb840f0b06 0x1c0c0fb8cb28e07 0x160e3f185830a6a 0x148c381c169137d)) (q (w 0x1c9e20789d71392 0x275c2c18bcf1395 0x143c7108e709317 0x262c29c83c1079e) (w 0x39824c5c65f090a 0x22942ae8663176a 0x14e4710840100f2 0x12144eb85831396))) (q (q (w 0x2f3c4c5845d0cbe 0x10064eb85831396 0x10044c5c76b13ad 0x276e1e08d7c8803) (w 0x22925bcc965179e 0x36dc09381211f6e 0x272c2b088a59d8a 0x2ed64e389d70b06)) (q (w 0x271c2c188a51395 0x41f45f748a593ae 0x2b443b083951426 0x1dac49e865f0cc6) (w 0x232c6c889bf159e 0x2ed44528ec713b2 0x67420087b113ae 0x271c20785831396)))) (q (q (q (w 0x3b042c189cb0e4e 0x1c9e4eb85831396 0x275c2c18ec11395 0x284e3a480ec914b) (w 0x315c86b83270135 0x3a125dac40d03ae 0x41543c285e11ada 0x12ec2988f471af6)) (q (w 0x4574763875f1392 0x27664e3898113b2 0x27240928db71d89 0x1c9c4b28f2d0a46) (w 0x271c2c189cb13ae 0x3bc88e4bef914a 0x20043b586631ef6 0x7c2078ba5126e))) (q (q (w 0x148c4e481251b6e 0x1c9c4b289d91e5a 0x160c4e589d70802 0x4152331c8a5138e) (w 0x198c4a890fd0b12 0x22944e38f2d17de 0x275c2c189cb0802 0x12f477d8c048803)) (q (w 0x2e9c20089d720aa 0x3012331c53f020e 0x41c20089d71f6a 0x197c4ee86308e4f) (w 0x275c57b876b139a 0x1e3420089d5081e 0x16fc3938561137e 0x14fc0838ba7081e))))) (q (q (q (q (w 0x14fc4eb866316f2 0x36dc10089ce8cc7 0x275c20089d5024a 0x26f2393c9d7179e) (w 0x16fc4df833b1cf2 0x198c4a8872712ca 0x3b8c6024663881e 0x28a420089d722ae)) (q (w 0x3012393c6631396 0x8044e783c307fa 0x275c3c6840113aa 0xc2a393c7270403) (w 0x1dac29d865f16de 0x1c9c03c820122ae 0x272c4eb84011302 0x1b4c10e42018cc6))) (q (q (w 0x100c31d8bd10066 0x1d841ca8f4d0c4e 0x197c18586312166 0x360a331c53b13ae) (w 0x189c03646d38782 0x18c46db83c70ece 0x27244c5865f0616 0x275c263820122ba)) (q (w 0x14e46f2406d8802 0x118c3b383c70cbe 0xc2c3188acb0546 0x103c3d8840113ae) (w 0xc2e55d8d068403 0x2e52200c66307b9 0x3dda318c53f072a 0x28a427246638d1a)))) (q (q (q (w 0x189c3b091571506 0x37e471887671926 0x1dac29984bb0cbe 0xa643e3472793ae) (w 0x6140e142998dee 0x76c6f54185838a 0x104c2ef914e914b 0x25a4052905292a3)) (q (w 0x78e0f181bf0386 0x155a4b2c7431a39 0x4247fd45578ec2 0x1f7c19449698a7a) (w 0x260633e876a8653 0x2ac451889ed14a2 0x265427689c70eda 0x1f6c4fa498b8002))) (q (q (w 0x49c6db49959a26 0x26fe29b8950937b 0x29a45558cd9148d 0x273e1648eea939b) (w 0x298a4eac2111f0d 0xc046f089eb10da 0x32b44f685931016 0x1f8c4a785191332)) (q (w 0x27fc518858303ee 0x32fc5314583949a 0x27ac6cd8a629017 0x3d7c3b587770ce2) (w 0x27fc4e48a311332 0x38da4ecca4d003e 0x160c22e800d00f2 0x29ac65689ed0b26)))))))))) (q (q (q (q (q (w 0x14644cc80f713b2 0x253c7be849b003e 0x29340fb8a310fc6 0x8a42b58a628b07) (w 0x1ddc4b88bf50442 0x378c6e889eb1cba 0x255c59685950d32 0x253c6bc85ad0b06)) (q (w 0x28c428c8f7d0fc6 0x27fc4e4801f03ee 0x160c33a8a668b07 0x212a2c1c76d1392) (w 0x205c08e8331066e 0xfaa005c00b0fe6 0x416a08ec24b18a6 0x83c1734593820a))) (q (q (w 0x16242cd826e902f 0x2766199864492e3 0x1b14398842b0c7d 0x264c0fd826e93bb) (w 0x120c85349938fc2 0x3dc18d8c6693db 0x27b455d90c29453 0x2a0e2ea861d1d66)) (q (w 0x250c65b90cb0c3d 0x44325b7caaf0a6a 0x2de629784bb0ec2 0x364a5cac5b70481) (w 0x1eaa512c3c7144a 0x26cc5548b21018e 0x17a47ef4bcf8f62 0x261c58787ce97df)))) (q (q (q (w 0x14343aa850f0df6 0x23424c3c3c70ece 0x10b44d54b0fa102 0x39bc5d24c058a9a) (w 0x3b0c7dd4c538af2 0x12ec2988d5a9953 0x42488f864299b3 0x347627084e30eae)) (q (w 0x3ea2496c1091259 0x1f8c6414d458fc6 0x3ee464a89ec9907 0x1c2c1374c958a6a) (w 0x17346414d799dd2 0x2aec54883671bee 0x1d0409784e49907 0x14d428a8cf91dce))) (q (q (w 0xd9c5ae412f8976 0x4bc6418d7896bb 0x2d765ae8a90825f 0x37c1fd805711bd) (w 0x10146db83c7192a 0xa3c5a0874116ba 0x14d4097848f071e 0x38ac74c40578976)) (q (w 0x3e741b940df8792 0x102a097cfb70202 0x37c7db81011f3a 0xe3c1478b410e82) (w 0x15c25d8535091e 0x145466d801881bf 0x321a202c3c90a6a 0x4bc1b88e990262))))) (q (q (q (w 0xd9c25d8535089e 0x4047db80df0c8e 0x1012097c0571f3a 0x1d042708371024e) (w 0x3edc0808f9d025e 0x37c02b84bb0a6a 0x15c7ce8370825f 0x1d0422784e3072e)) (q (w 0x37c25d812f09ca 0x3942af40578a6a 0x15c00e85cd09ba 0x13943a087431dce) (w 0x12ec29a80df025e 0x74090851480af 0x37e02b858d0b02 0x137c1fd805b0061))) (q (w 0x139c1cb8f0e8063 0x14542e9860d0062 0x44ac13789ed1b8e 0x16342c084bb0a6a) (w 0x2dc0df00ae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,21103786612797236257140692157595197488),(2,421967749017621098016838501415330152333316),(3,262470492037476321796196261893),(4,139102516093015),(5,17614015394803177156301048845757890564),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,52),(20,34714098371530974360876913147404806476809793323014),(22,110510717608056),(23,66498889919009148548333701),(24,2475683562542774409995008545010213824350036114),(30,139649050722388),(31,5131999341297973902823682334802054),(32,31133566403653505653219348),(36,628947897750361596845895303334),(38,1139536064346128471),(39,767548819398283230912360726549),(40,21104029996758603967796020398598299680),(43,1013430876867567817),(44,7969930299079092658311),(45,1080987620057194697),(46,113260906021007),(50,16107044936),(54,14295834664),(57,49183728013840390285115098396371238916),(59,61964864567030737729060999),(69,386578382959305066761281567924922548912145),(76,4462640200925449885942090529144952),(78,515044717463179285298995593348),(79,389300641935207681905832873525591345864708),(81,10805313566),(83,4442283510990026350577335271522436),(89,520010609877152226476819235011253307211807),(91,4503205020737253030085446568378502),(98,549710667148427718203127546004),(99,1148557008704086178),(100,4868332962466785707419261637632135),(108,314474552378751811843661570103),(109,10404368998033204142103),(110,139104663568484),(111,1013428127954182291),(113,571997517233665424539738456211),(115,1085494519158989007),(116,1466523),(117,116010960257179),(125,8117540287063730528404),(126,3099179116718851145732),(134,116558702747783),(137,129660504112334830194294803),(142,29964084410450290624274734428778812914859222835208),(148,1148536113151058067),(149,8523368657784919023751),(150,117658348609669),(166,2150128559605231334346751075393563),(167,4990007617579657207836815506710601),(168,1130522268155822230),(173,5172559208745083154613084496306308),(175,1139513522008613011),(178,67),(179,66527232196681),(180,572005537026596895),(184,762601591827481013987880181787),(194,67102393467518591308046478),(197,470474342650882534234549002381),(199,66800826099900788803485832),(203,66497856833787026402918545),(204,544759510679549845812714553484),(212,232751467765222564116929134614),(213,9408979023553701060770),(214,67405731857672160349945996),(215,62870636590030026458628232),(218,9335097462319832662148),(224,549698878387692532640177594510),(236,77379554463061318959358109),(241,39881403965418964260411043342315602065),(242,9445746394417134674079),(252,1085491220020134033),(253,9445746396616225054880),(254,1026886692785168425),(255,9335137994714801209506),(256,118210989727784),(257,77380661380308926490812592),(260,66527433597001),(261,139103590490275),(266,13134536689678197006341),(267,257522057164249040121491521541),(268,8265145769249180598430),(270,11544076420),(271,9076811514592278274198),(274,108203030288100962167283753),(278,8620910540316525224013882622099503),(279,7969930299079091871753),(281,11678310534),(282,15436464295),(283,15436406918),(284,126455515504774),(287,9335137994716411928752),(288,124826276857169123925016614),(295,37480611392548597035008028),(298,42374132442593672772134381995492262023),(300,534855084150575988102627770513),(301,102266259734690),(303,114861087508177387602190381),(305,13577312605488242360365),(306,1026943868463816800),(307,15385147558008279416877),(308,232759326963785807757710794759),(311,131956026753228),(313,4949474988141426546028659145416852),(314,1351821),(315,69219231389185426411004063),(316,918838238302544004),(317,77380107959970117470109856),(321,33853833920188962692194320),(324,38085074311364760010285086),(325,1139542655241158743),(327,1013427027905683604),(328,9224385467181551575197),(329,9335137985916090704029),(330,9445746397715736731805),(331,631425288912419899384035377314),(332,633902378359595188228338614447),(336,609136323133382041685091147919),(337,76775645059170552631640265),(338,549711874340248885204465402004),(348,41875225674209645930340890209701494924),(351,72845455265533977341075596),(355,77380144848951916751347888),(359,15385156547615750807578),(360,767554863178799545422083964932),(362,990895282651799685),(363,11363649242107861958661),(366,1866112920293351043608965686657036),(370,16980386007),(372,2109598406346506581414622848909320),(380,1396149423549374486),(381,343040685466027991641699281211697637982344),(382,9335137996365948010660),(383,4645228938148338070026940875079752),(384,1139536064412590180),(385,3456788386828657865528419853499010030175092766),(387,15385134050509878386741),(388,5192853998655858991077697386668178),(389,574474001996506921287833665669),(390,9445881518899099820187),(391,75565944255605904046964895),(398,14020088508101261893661),(402,30528623955072463600427028),(404,139104395952301),(406,72543740499637508886487197),(410,1720444882952609823),(414,14462814841979846115358),(415,9076883578784258318534),(416,140200551743650),(420,1148522919883980959),(421,5172564160201938812958670295548046),(429,5152341173534668555024111376777366),(430,72846304000439192561197189),(431,5192923329041194570895913798467746),(433,38386641791581349694816287),(436,262473514794756239832910438404),(437,983027757818553239522601254916),(439,30226798351064124178899015),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(446,31133566376633007601950749),(450,20741554862911310952776803763145071690522204413890618173276204),(451,77380587606847829990662357),(452,886454532439467932373360123908),(453,30225949719762040749342724),(454,11953940570859454898180),(463,1031444175261311109),(465,116561655931021),(466,1026932878649892996),(467,1026937276696404100),(468,1026937276964839556),(477,633897843965317322347839201425),(478,34897165191588469642129043813697520991872775454792),(479,54504960150234700260387877024921362500),(487,999917878962151559),(488,9076838540037728886919),(490,609136625549371947772553003141),(491,1035941177416278150),(492,1035945575865442438),(494,16107765865),(503,9408852909568518979797),(505,609136927743874817037295599753),(506,544758907139085357161963921540),(510,76171182113334440891064518),(512,9298240000769536106536),(515,15053020595190753755202),(517,923326993851793540),(519,1032232),(520,932334193106534532),(522,15237433991633413251142),(523,986377388634980484),(524,9002984002601856082053),(525,119860593524899),(527,61151708623732123861249260337978802217),(528,940940819941250607205258559565),(543,604186074244249557507080036548),(545,1139543212245262498),(546,13577312602189103489072),(547,1720444885033271343),(550,3984960646211910934569),(552,124826276857160326758129737),(553,1022571721710216170903888797710),(570,539068416266718458408634578121970246172713),(596,1080987069898621072),(597,1144037465621446814),(604,77380661402831324217852123),(610,1148541610709139598),(617,67101286662872519467475079),(625,990910679573102740),(629,9261364524272049627284),(634,309071608233917839066560810585508399901809738808180740),(647,999917878962077846),(650,1013428127551529110),(655,140200551743609),(675,51177427936563469212387987540404125700),(676,12544213862120780636180),(677,1153060609405583580),(680,77077913371533560258347208),(683,72846304058987637320040653),(685,8191327264454791561351),(686,127008023060627),(693,1085494517682479270),(703,2515281262251981731506388558430236),(705,1013427578130604118),(706,1080987620459790493),(713,7231862353554427674757),(715,1139534415481471191),(719,1139542661952815261),(722,1135030266232471708),(725,347129889890687063301173321832936890351764),(734,106389051208817216626221087),(736,103367843513966311968006217),(741,2555846082063747991168796903096350),(753,77077101530108795473338518),(757,77076658808251026444042385),(760,1071984270166769830),(762,1153060606586691772),(769,519972560441801814625563555334750055358508),(774,1103503968993730758),(778,1148538315798208669),(781,633893310308972276954982228088),(786,222108194734179),(790,4649875535349952210778450740798588001574256709),(791,9408884439714182652111),(792,1044961022397030601),(793,9335151512112028041378),(795,9335097462319832735945),(796,9445818460256972906672),(798,2576175538829796663165456852115536),(799,1062977070777794724),(802,421971238626495623837783361260723659489286),(806,812120101421584155593287475208),(808,8376907544552654404374835960995895),(811,9408924972109419585698),(813,93998668456996079970009126),(817,9408924972110761762992),(818,108202661339699891323461673),(820,51509734982558371181429147004546760708),(826,8121098281),(827,314474553079768624539030429769),(829,1026930677142986857),(844,138552828133500),(847,8191286701821508419719),(848,567659611894114294978831787170373013356594),(849,6862963503626974257287),(850,77380587633871626173907101),(851,53500944979185885357678734),(852,1004398385019617423),(858,111225787599515054718165033),(859,12617996333166656675859),(862,13429734148748914294828),(863,93997782959226897801060393),(864,37480722248663321169739820),(868,125358687723606),(869,1040453574143418566),(873,7969961827575354916999),(874,1031445275242807497),(875,1135039063399170220),(876,138554371768461),(883,140203907473567),(884,7637807818416556556438),(885,13503521126143398363182),(886,311994441502579288907440308268),(892,5192923331761572853469155495108770),(895,9113790571682171748500),(896,140202833731759),(897,572005537026474015),(898,1080995317645164718),(899,1144046262788145326),(900,1144045712428351662),(902,314474553079750605192651513876),(903,544758907138986251032730960005),(904,1085495618804056136),(911,9076883578784056991945),(912,89767428002753391838396436),(913,257522661737839316826474324009),(915,1013428127954173992),(923,4612077878329112698909),(926,9408924968811622899871),(927,534854175943384601704778498180),(951,9002997515050206601364),(953,5192925804921125558695575288037535),(959,4462598103105616735667037930619016),(960,124825059259460919339827222),(965,1148555905367113890),(972,37783433354946639397535773),(975,8782545833105299738314094001070109),(976,21104030006662124282079054351051431972),(977,345764107516461582118808967110381446242440),(981,1153060608667254972),(983,77380661434343326463181007),(985,15033172056),(986,9335151509363181977757),(987,9445881521099398504638),(990,314473646274736963220564008998),(991,945896811412547764048678862926),(992,520008285858104772057803578965268927668246),(997,1153061708313116862),(998,131401304367238),(1000,631425893670518139329705582754),(1001,9408978976266580131912),(1006,1139543211977121952),(1011,1751936540138848260),(1012,67102393472023290916814995),(1013,1769950938648330244),(1014,1787965337157812228),(1015,886396201694690895436865437737),(1016,124824616366432827151122451),(1017,1823994134176776196),(1018,1842008532686258180),(1019,70126220901799928511668391),(1020,15385147558008749203476),(1021,37782326460230224746815508),(1022,255044061096568090691153240086),(1023,2150190453584585897409895756611588),(1024,3547445),(1025,1860016886029533206),(1026,77380661434351572666007672),(1027,1130524467044843668),(1028,3514641),(1029,77077913362518111981191254),(1030,1751958533056086060),(1031,1769972931565568044),(1032,626464157218677831915835392145),(1033,626471413245770012429454573768),(1034,1908857),(1035,11363464594522804396052),(1036,14093884498192760496175),(1038,17946687563786840534433245854643429417),(1039,3350811),(1040,1148550411634647175),(1041,3514653),(1042,3547421),(1043,3514655),(1047,3318049),(1048,77077212197062438848536726),(1049,108313439240333),(1050,131957436235919),(1053,1153060609606721693),(1054,3481897),(1056,3547433),(1057,124826092160020613624643610),(1058,14352044320389790793794),(1059,1783483730447679532),(1060,14499618272979467206722),(1061,1819512527466643500),(1062,1842030525603495980),(1063,841892317396766186440894095380),(1064,106389051208817216625811473),(1066,240188780625143531241661005846),(1067,8892393620049025999012),(1070,21104030014093089654154149078323462164),(1071,257508152746269401025777795094),(1073,93998483759847569669636122),(1076,3547447),(1077,14942340130748496445506),(1078,314467903544966805623409025044),(1079,981900731069595794),(1080,279807698323486957053413761044),(1081,77078097884006441846825117),(1082,3350845),(1083,1010191111911895880212456988738),(1084,38085074311364760144543774),(1085,80273342496875),(1086,3187015),(1088,314470019017617731374748950560),(1089,8121016361),(1090,562998337637621789),(1091,69288118900976797830923147639467089926),(1092,74357461301979076927676551),(1094,218259904036963),(1095,3318087),(1099,2576145825245727513670405222178824),(1100,3481929),(1101,3514697),(1103,1396149423549374502),(1104,224307217989731),(1105,14610298737421724516418),(1106,7969709594656583590021),(1107,1878068121400131634),(1108,20937876497287303352027812375535460393),(1109,2576145827664243249198766473297964),(1111,126035128795223068785541180),(1112,1153024870445277344),(1114,77380587539282836839481501),(1116,9445872513899338244253),(1118,9445881510652964200638),(1120,3514711),(1122,1026900988382969956),(1123,900800198816596040),(1124,954843394345042004),(1125,9371954918371362455710),(1126,936835043887792261),(1127,1134987379439861884),(1132,3514721),(1133,1143994578694602878),(1135,131951194325124),(1136,963850593599782998),(1137,1035908187637710950),(1139,314474552489432276835339001887),(1140,4612194980714644938793),(1141,3481957),(1144,2109625641027444592700024500305942),(1146,3449191),(1147,3481959),(1151,33853944789817235360546820),(1152,1013431426489106552),(1155,1008886589873487968),(1161,3481969),(1162,77380587593325485431103688),(1164,1148550411634614491),(1165,34156139297190099395354641),(1166,309519165997544756919897989124),(1167,314470925933343350887830331423),(1168,71947000835518941093781409164471451652),(1169,126034354072493372836585513),(1170,9445818460806594502829),(1171,1085494518890438791),(1172,76472860084835697019748486),(1174,1031445275444158597),(1175,1026930674324283433),(1180,8458309563629885174702225714749481),(1181,1148538315999994054),(1185,1013431426018943096),(1187,11363757328498919055401),(1190,10805813278),(1191,9445818456959310438560),(1192,77078097834465200302645448),(1193,314474552489441284032781590545),(1195,963886878959804444),(1196,8043744303019680432249),(1198,8892344071105665376389),(1200,255046176163273525740431646761),(1201,711649014467035166),(1202,1130533264211607716),(1203,1148555360108077278),(1204,123709353992325),(1205,703187724824897537175839735820),(1208,1080985420899664029),(1212,42540407589477549259031706478897791132),(1213,9445746396066469249184),(1215,5192923328738667936553635033972896),(1216,8120999977),(1217,74357498236005668643004591),(1218,69823657410009289765150852),(1219,77077544396112542662516937),(1220,51177427936563469212387987541813526534),(1221,1139543211103952983),(1222,999920074226901139),(1223,1040449725517078678),(1225,626470203729605041798023446688),(1226,1148541614534877391),(1227,9445818456959444779153),(1229,139104395829405),(1231,4462664967283387205360403575185556),(1232,124523196739431040662667272),(1233,5111771402567281864138860839272581),(1235,138554573168781),(1236,812122821504678280811744927751),(1237,119860593524856),(1238,1153060607592603709),(1239,75566940564456010818404530),(1240,125359158239381),(1242,140204712960173),(1243,1085493419378811013),(1244,594282856124500891624589729940),(1245,127558852305022),(1246,1040449725718405255),(1247,77078097834468499038855368),(1248,314470925970209835031416348720),(1249,18777455051247683161416566340153802760),(1254,9371909869726476468309),(1255,11363577188362450542621),(1256,279808000370424893023302664236),(1257,139104664338552),(1258,2535563662182935433296210846588946),(1260,421971238626495625348940635779010127872006),(1261,972895730905194655),(1262,77380144830940816575168676),(1263,2576145823432560149684795973550112),(1264,628946386297930151885490397316),(1265,77681674985272013136994439),(1266,126457260597391),(1267,38388006895661207953637405),(1268,130870057143776410199203876),(1269,1144031967324389497),(1270,1080987620258488521),(1271,8120770601),(1272,9445881510652360188111),(1273,11363757329598631878676),(1274,9445881502405955821775),(1275,67102393467518591576449166),(1276,1396198901773951026),(1282,11363757346091440709661),(1283,633893310161398325467837391008),(1285,9003056068993060733060),(1286,4686035992508094652447),(1287,1044961021792911492),(1288,77380144857964065217847501),(1289,9039850436711890976915),(1290,1148541615004549255),(1291,1085494517279514710),(1292,106389641527147773028917327),(1293,125908377215123),(1294,77077913177855133291372701),(1295,13577871053491303743536),(1296,1153045214430666959),(1297,71636972226331059244212378),(1298,72544072545535535267520708),(1299,8301940144665397461127),(1300,309511307094147432856978448413),(1302,80273342496888),(1303,8892267504960976068744),(1304,963886881912594521),(1305,72845344589573134576918664),(1306,5192920853160968421677525428879517),(1310,626471413245720451389116907677),(1311,4103783616181420275572248444264606231528022033),(1312,4949482416688578074037550645952645),(1313,1139543212245614780),(1314,1035945576267456614),(1322,106389051208812818512216095),(1325,9335137995816192049314),(1326,72845897996400045136781460),(1330,10920940888539839766533),(1334,1139537163924217958),(1337,13208422760010325221414),(1341,123709353918621),(1343,3023159),(1344,2150098843603716459575852614696964),(1345,77380661308242536896733344),(1349,1004404982089474194),(1350,7305658338148367868039),(1355,657605269384102008),(1356,9408924972109151125670),(1358,14610298719827592028177),(1359,123324527485173324740878398),(1360,217903744076398367667885776903),(1362,67102725648525156399825031),(1363,4462657532085520261415322724122737),(1366,954873080286290009),(1367,9445746393866841956512),(1368,1008923978503233625),(1369,15975348768584749072392),(1370,1720444885033271358),(1371,14093884498192558907423),(1372,12617996333166656921622),(1373,1040455223679312073),(1374,940937193163751225972681711689),(1375,309519165702428380786294431785),(1376,1720444882952806462),(1377,9408852908468805959840),(1378,3416421),(1379,113260906135695),(1380,3383639),(1381,1071983720276877513),(1382,3383607),(1383,14093884498192760234015),(1384,3416445),(1385,3121505),(1386,309521886043776935682948923472),(1387,314474552895283167754157989920),(1388,14093884498193834369086),(1389,1153061708313116883),(1390,106389641527148872808505361),(1391,544759509646406076895413289100),(1392,115463853326531619520241686),(1393,12655038443398636167190),(1394,12617996333166656643094),(1395,77380587570808037050065044),(1396,1396149973036736534),(1397,11437373172956055117855),(1398,9445881522748330311893),(1399,1085493418036633764),(1400,9408839395470833500310),(1401,1148536666665402527),(1402,3383679),(1403,314474553079768622890031177759),(1404,13208413748962578186278),(1405,73752444949314405024301189),(1406,3121521),(1407,314474553079800153585719410768),(1408,4685981958111478079561),(1409,105014904504479),(1410,119305065365576),(1411,9335151512112833798364),(1412,1148557009576755388),(1413,28413151358217949831938068),(1414,76472675630905755987345438),(1415,106692389562949135944310825),(1416,2892087),(1417,3137889),(1418,13134545706772720951337),(1419,1387141674270367764),(1420,1148541614937571544),(1421,119303454752840),(1422,3121461),(1423,64987179143083960426365063),(1424,141295700902008),(1425,38387564200847579227545673),(1426,2548021),(1427,1032473428561973812063675949092),(1428,3416405),(1429,240188780772721990180549558292),(1430,1139543211977023645),(1431,1040457422434017446),(1432,15827743316089871400992),(1433,15348127970173423058976),(1434,8523368657784919367830),(1435,3449173),(1436,11678310551),(1437,945889557857576023181557948438),(1438,7933005284632488460420),(1439,9408920465211995185272),(1441,77380661434362020106969276),(1442,8191327264457543041159),(1443,8486529217774857560160),(1444,7010478906672380297358),(1445,4990042280206309504228332823298182),(1446,2576145827361938038853907807453232),(1447,314474552378733797443608436758),(1448,32039670540121858879045636),(1449,1148550408748392593),(1450,4612194980714175078429),(1451,9445872508951536042172),(1452,139104663568468),(1453,262470492037476332793191841836),(1455,945889557857503962288917823510),(1456,589386673542727774707744133008072867201028),(1457,5192923329947298450621701312217233),(1458,7969709598504874213511),(1459,9335025395928627650708),(1460,8560262140434176327816),(1461,3416373),(1462,1153060607593439420),(1463,77379554458553868021375096),(1464,9445872495206566863053),(1465,37783470270965980770877486),(1466,2109620689267213655194331299217428),(1467,119305065381960),(1468,69219305198682468769243342),(1469,68010158000121807321170079),(1470,240188176162224716727684694036),(1471,61149619874779626261293144548225712176),(1472,309515538334565630801816657949),(1473,3514709),(1474,6004227140827238724104732992151590),(1475,8458299659199629899992081759641641),(1476,8120885333),(1477,1031448024156020871),(1478,1013427024684040328),(1479,123709488152735),(1480,3383655),(1481,37783101291044110716018729),(1482,1022576860013929463193937829926),(1483,345764107516461581816024105375965100703879),(1484,7305586271207541497895),(1485,7969714102104635891848),(1486,2150158270771006118228082599100432),(1487,77379554463061318557016224),(1488,3121509),(1489,1391681012522254396),(1490,14020097521897922011165),(1491,7969952819276588228756),(1492,7969898750788869718161),(1493,886458763716739102561779728391),(1494,1085481869137510536),(1495,500914421643819640010504582637496452988972),(1496,8744747601617900642452),(1497,5152286701149998147341654684778638),(1498,66196547653035009932132484),(1499,125908377215139),(1500,37783433305389451108974621),(1501,106691282645704824800583709),(1502,2271904730338006202848682145497134),(1503,765084727047605651275338293284),(1504,107598198429891477224464425),(1505,3449161),(1506,2109610787560546446077945300156424),(1507,9445881522749001547998),(1508,3137847),(1509,38387896201690914952200230),(1510,15827698258648691277843),(1511,9408902454112288735352),(1512,623995533130310267332200071364),(1513,13614165527149926465544),(1514,13614165527149926465572),(1515,1544803399852851260),(1516,1589839396126556220),(1517,1387141674270367780),(1518,262470492369558262365773406226),(1519,66528037503017),(1520,557139516568425717738950090902),(1521,2793801),(1522,1139531116677685405),(1523,99136086568917154631327761),(1524,1396149973036736550),(1525,232759326963785807757710770198),(1526,89464348029142593159110694),(1527,1148536666665304223),(1528,76473634987712128990503090),(1529,102762273731957281459183645),(1530,38387896201687066527186975),(1531,38388006895662307465281567),(1532,309517654397557393561750044704),(1533,8892375605649576943782),(1534,106390158108042179712901137),(1535,12617996333166656921670),(1536,111225344864155832655675433),(1537,9445818464106941382829),(1538,1004424226965930104),(1539,633901471333153050184327495884),(1540,95117487751301),(1541,106389641527148872540069905),(1542,8560329704324594188454),(1543,3121493),(1544,67102393593621030745907350),(1545,126035128930331057741013069),(1546,812122821504678280811744927752),(1547,66497450955877259135819916),(1548,2576175538829722858170914072797232),(1549,812122821762973238486863757380),(1550,69290390808163368288322619704068186153),(1551,309521886043754414385807376404),(1552,1711436584052219964),(1553,2292184664666116030829683314130976),(1554,6287858970060702717543058422087702),(1555,2292179711696774792755625400336416),(1556,9003042556542897758381),(1557,95043827675928402801898306081223493289915441576509481),(1558,31133566403654604560826376),(1559,309519165997544756919495245870),(1560,12544222866021097775177),(1561,13429734148748914237484),(1562,9408947493956786569375),(1563,9445881522749001547966),(1564,1396146124611698710),(1565,8560320698775009263749),(1566,89464237222577360865640456),(1567,9076770979992178516051),(1568,66498779238544706425299091),(1569,62871190005867435479146638),(1570,126035128835757662777286697),(1571,1878069769794920477),(1572,15790975927630359339028),(1573,4868332964281059952613237246247048),(1574,70126220906302428560302216),(1575,936828446616682629),(1576,4868332964281059952614886513688712),(1577,314474552489441279634735104029),(1578,111225787599531549271654441),(1579,66196547783641049131622548),(1580,9298113862040577310770),(1581,14020088513050473963612),(1582,9076897086833086128283),(1583,14020088513050473570349),(1584,106389051217826615441072201),(1585,279805582297442758076450619465),(1586,314473646385435442613234032681),(1587,26296424243129542303277076),(1588,68010194889103605864071327),(1589,2941237),(1590,314470925970209835031416348680),(1591,9002984003701568995476),(1592,123158724812887),(1593,1076479072627450006),(1594,1020100375804530819952653279273),(1595,8744747577974843482260),(1596,9445818464106941358256),(1597,4462645144827109580117484097339528),(1598,42540468476323464154541951780211916957),(1599,9445746394416463192209),(1600,14093884496544566927454),(1602,9039760383413524357277),(1604,314474553079809160784370073648),(1605,74357793311820262300000297),(1606,66497856833787026402869393),(1607,631419243840446821342454792354),(1608,1153045213558153375),(1609,8523409190731657134287),(1611,103915527094429),(1612,77380144799408472893751326),(1613,1153060608063275196),(1614,4645206654018409934132038499598469),(1615,1085491219550249117),(1616,1008916275814670423),(1617,348491185633614272747359012979740235178194),(1618,172884213875445638383925584918761343156265),(1619,1153060607929000143),(1620,544758907139044796178082349176),(1621,77379554463064067738771616),(1622,77380587521266241387438240),(1623,77380144799411771631329440),(1624,309519165702297758803371040788),(1625,77380144799408473029337248),(1626,9445881518900643741918),(1627,77379554476576516559077533),(1628,9076838540034976899143),(1629,66527433515093),(1630,9113547359708362563741),(1631,1148550411634647214),(1632,4482878044082744748514611005898892),(1633,1035937873579024425),(1634,4237604392511046776109943648894783697202020424),(1635,9445872513900143747260),(1636,609136625549358438072846942343),(1637,309521886228293921513503588400),(1638,77380661366797576711749703),(1639,93393320049403090404974596),(1640,279805582297442755326731616278),(1641,1148541614803345624),(1642,14130597807717649653791),(1643,9076870068535266394286),(1644,1148536116775346377),(1646,9445746396066402181280),(1647,8892371100950437871782),(1648,1013423726283423879),(1649,812120101089506725772176728081),(1650,1080989263015518249),(1651,648584324622721065),(1652,515043811359123902082040602744),(1653,14020088513048594579485),(1654,1531277205459083284),(1655,1013432525396369528),(1656,609136625549358438073316745351),(1657,140202833797267),(1658,111225861386506744732450857),(1659,9408965512753543889007),(1661,124824616379946375282081811),(1662,1148550411634221218),(1663,1139543212379906212),(1664,8560248631284561657991),(1665,6494006103054195196039),(1666,12617996332616766791702),(1667,70125999554385140944257157),(1668,139100905914530),(1669,37782178881774034973245469),(1670,9408979014206107541666),(1671,127008827703396),(1672,9002984002601855557765),(1673,140202833797328),(1674,1720444885033402430),(1675,1720444882952609847),(1676,11400641839687277518884),(1677,1080973869852729385),(1678,604186074244222533710628028605),(1679,6973432271944817221673),(1680,633902378211913112409670434975),(1681,61964864639088881522802824),(1682,115461677079162465094197310),(1683,6493974569610130817105),(1684,9076798003793328914582),(1685,257522057164172480027539349524),(1686,115461787282202461265649695),(1687,812122821762973238486863740936),(1688,103064763508823717417771046),(1689,102266460979345),(1690,108203546837467422882455593),(1691,1720444883154198590),(1692,123314603042287727034376258),(1693,1035953266741813289),(1694,8043721781722672668792),(1695,7932901679850289528979),(1696,102266460635152),(1697,500916249433740747871160036878566971506754),(1698,1085491220020125904),(1699,125351909728297),(1700,140204712845471),(1701,1080994217999442092),(1702,1148540514956050552),(1703,67102393472023290447011975),(1704,35394914626682385956511679857583784068),(1705,108202698242201285109932073),(1706,14093884489946423025695),(1707,65289669037080275546341511),(1708,9445881522747994783951),(1709,9408812373322977894601),(1710,77380661434341676591579256),(1711,76473819329044928821534840),(1712,1004420928095117432),(1713,11437373169107428777991),(1714,62871559003799854209179781),(1715,1148557009710989502),(1716,9408924948467973095583),(1717,53199119357155448965939336),(1718,8191327264457543114887),(1719,13023973324872827199510),(1720,732891938021799531370334461990),(1721,1032479775865302696979031826468),(1722,1139532216055480416),(1723,106390158035981836896297033),(1726,972895730905170079),(1727,1711436584052031547),(1728,9408965508355497582782),(1730,8154442782410202652792),(1731,65289927277984856847450232),(1732,1148557009576886460),(1733,9445881487010175377565),(1734,119688342168844044039979074),(1735,99139259480963673854910472),(1736,1040453574143418569),(1738,1148557009375387855),(1739,515045321926098099812703469702),(1740,103669226418631032005124134),(1741,9408924972110761762978),(1742,8301958157414907936913),(1744,77078356178959722744570018),(1745,1396220891536703526),(1746,9408924972660920287408),(1747,77077913376038260135559344),(1748,1148550411634589886),(1749,4381522934052738601692297142878353),(1750,1139534415615606868),(1751,13135104156977221902372),(1752,59847953106111429574983815),(1753,65894427121817113412665477),(1754,108312969494662),(1755,1040449725718405270),(1756,15680200863405396246536),(1757,2576175538829833561149505236582446),(1758,562167573919705870970982284226597272862724),(1759,1720444884026351671),(1760,5111771402567281864138860839272596),(1761,72845418376549429549342860),(1762,8892371093253319286929),(1763,8043748802220925706402),(1764,1720444882952626235),(1765,2271899778577775274351287710793772),(1766,33854018585804027250196524),(1767,123314344747336099095494722),(1768,981902380337037398),(1769,9408947493957323702462),(1770,77077913299467169254400120),(1771,102763306808175503287689289),(1772,1139532215585316984),(1773,626471413061253001856599474333),(1774,129660762420795607546511374),(1775,9408947495606255190178),(1776,9445818460256972906630),(1779,9445818437715709124753),(1780,1396163716931960851),(1782,9408965504507206557855),(1783,7261417109033268289162141384499241),(1784,72846304000439192561197192),(1785,1085487370991116408),(1786,1062977070777933987),(1789,4949472509843348838667799039115412),(1790,9261373541367982907558),(1791,2941239),(1792,122408425186410819356295234),(1793,119688342092277903713206338),(1794,111225787599528250737033264),(1795,132503634845858),(1796,9076798001593969721415),(1797,12618009845614873600022),(1798,13614134027244725207072),(1799,2292179711696774801765023678332960),(1800,8080520668436440973452),(1801,1148538315999994006),(1802,5192923328738667914020240177209492),(1803,74357498236005667501826182),(1804,31133566480215799031472148),(1805,2576106208444387255837448571453462),(1806,240188780772721990180415242260),(1807,4868352776762445137906007257776264),(1808,8560262142083443769477),(1809,574473094970082798742581878982),(1810,13023869716791220813832),(1811,240188780772721990180549165076),(1812,9445881510652762874046),(1814,65289558329592586257440904),(1815,7969916788280344584325),(1816,125357748330601),(1817,69823657410009289765077124),(1818,314473646274705433077383626784),(1820,1720444885033402462),(1821,66498484090639526938181777),(1822,77380661420849022000152751),(1823,1148557009375371469),(1824,1589840495839526974),(1825,7221379655909477970148592739524681),(1826,5192923328738667914020240177209365),(1827,633898146196772226001441906808),(1828,968384431474770065),(1829,68010268680581851062206621),(1830,981899631557910648),(1831,1035951067718557792),(1832,77078097884011393944461510),(1833,981886983952621719),(1834,106389641527148872808988745),(1835,106389051217824415410790417),(1836,515044718053547161499015979150),(1837,77380661402831324217827543),(1838,77379554463060768935116959),(1839,549707643026093256057979797638),(1841,217903139613488559253786796037),(1842,9445872513900143747292),(1843,93394131760212470410018852),(1844,1148557009375502524),(1845,1035941177416278153),(1846,9445818459157327061168),(1849,12618126940854452674582),(1850,594276508267553501820363112594),(1851,1108004270018969747),(1852,38388006895683748747452445),(1853,131956428709984),(1854,860291443549528221),(1855,111225344855152483302244369),(1856,950370033166598281),(1857,4990042280206309504225034221305990),(1859,2292184663456931934276724996833312),(1860,963883583378350223),(1861,12027736545556649533446),(1862,9335178527112722612397),(1863,1148550411634647238),(1864,954878033323925636),(1865,103366625961301252696891399),(1866,1148541614803321040),(1867,990909029500354717),(1868,9076770979996407218326),(1869,1148541614803296464),(1870,103366958029716727928528918),(1871,140204712829085),(1872,1144037465621373086),(1873,549711270910478344306795102350),(1874,9408852905719624155286),(1875,124523196739434889154707464),(1876,9408979022454189777058),(1877,77380144799411770892746909),(1878,37782510954695860020707388),(1879,106390158035981836896362576),(1880,9445818456959444656288),(1882,9335178530960543686844),(1883,9003002018649834406021),(1884,2535581006945598143872200264294441),(1885,9445881516150320652447),(1886,77380661294709194334920854),(1887,106389641527148872540086289),(1888,8120967253),(1889,8117540287063193264261),(1892,9408884439714182586569),(1893,67103020796438582157107350),(1894,9445881521099398504670),(1895,140202162692255),(1896,68009641239055924328562821),(1897,1035944470648791124),(1898,2292184663456931943283924251574304),(1899,8781695141208057897161),(1900,16107765881),(1901,547233879157993619320214716549),(1902,9445881510652964102334),(1903,9445881516150522241214),(1904,8120967241),(1906,65289853509024612403519621),(1910,8523368657784918950023),(1911,1148536116372308127),(1912,77380144848943670346965168),(1913,604187282837982738961495277700),(1914,9408979022453518598306),(1915,77077544369090391585316996),(1916,123314344747334449559576642),(1917,8449581680390569533588),(1918,68009715161149554038136982),(1919,38387195256937462955900969),(1920,9445881514501254660255),(1921,9445818437715709255840),(1922,604181237950562666751932489876),(1923,9335178530960543547549),(1924,255042247670882120309248696342),(1925,66498779238544706290983045),(1926,9335065929974743187604),(1928,312047864918728498110835887475382331331835396293566470),(1929,9076770979996205965462),(1930,1855516035382657044),(1931,36875853429412795251048468),(1932,15348159470078624301064),(1933,9002984002601856114836),(1934,9408879927867479834831),(1935,557121078272726585324201902213),(1936,128452537694571912117952529),(1937,9408852909568586023069),(1938,8449622214436684669076),(1939,67103020796430335752716433),(1940,9076798002144061571207),(1941,609140252142313809124835680402),(1943,8191327264457945768071),(1944,972865490509791241),(1945,633902377990552182424838856854),(1946,68010268423848631332905102),(1947,38388006895679902000422967),(1948,11400650854581838192669),(1949,9076770979996205637767),(1950,29319698144468333557448726),(1951,1153045214564909264),(1952,4990042280206309504225031604060308),(1953,8120967255),(1954,589329584920792348176835461254),(1955,1139528917520589001),(1956,139102651064477),(1957,1157543861557559432),(1959,2576128490155799620174094440783916),(1960,5192903521998868706160415431975069),(1961,9002997515050206584980),(1962,66526359658537),(1963,9445881516150320914622),(1964,70126220906298579530875015),(1965,1153061706366836926),(1966,67405252188283597323616392),(1967,4612235504314862706717),(1968,1139543212715376797),(1969,15089819494550180372486),(1970,126035128817741066922393660),(1971,1013429776953188487),(1972,633901773896676362166604251298),(1973,37783433282871452972195881),(1974,512564606734553706001419346056),(1975,12027736547755672788998),(1976,232759024658503399257558917151),(1977,72544072572557683257000068),(1978,1139532216055480440),(1980,73753219744093997557760205),(1982,132506252460233),(1983,4686022490505305563183),(1984,14647097636781151133702),(1985,9261373532570816012438),(1986,15237506058024618049574),(1987,2535563662182935433296210846433284),(1988,549711271869839665271319838870),(1989,589329584920792349826102902918),(1990,631425591254555267487008948396),(1991,119311306784854),(1992,86321663099000),(1993,16108011641),(1994,108202698242201285311119367),(1995,3791270978761727998263581231843837430760644614),(1996,1950088878576943126),(1997,14905446626656480772125),(1998,1335399),(1999,1008926177124515936),(2000,1008928926440464542),(2001,812120101421584147895967621137),(2002,5192923329947888899567644306800796),(2003,11363649242107862130708),(2004,1153045214430683344),(2005,1026935627428962436),(2006,9003096605238333579460),(2007,119687567288493311217205314),(2008,8744770122914773704864),(2009,1387141674538803220),(2010,1031445275242733716),(2011,120960574890117),(2014,1022421581635739802),(2015,74357719596934552016502918),(2016,1035942826683719814),(2017,1148550411634647206),(2018,89464237222577361335427080),(2019,132506252435657),(2020,11437445230550093045801),(2021,1472713363241877508),(2022,633902378470275641673935995000),(2023,9445818456959310438557),(2024,125359358943328),(2025,1031444175731146949),(2026,89767428043307229095829545),(2027,21103644608692609047026881622398394412),(2028,633901470742785173434417152207),(2029,257522055762161382530610438152),(2030,9445881521099197178046),(2032,1026932878649893001),(2033,1080981018557595780),(2034,14610330271413866733609),(2035,11437553313092724973609),(2036,9335011878529454563485),(2037,21103786620225480697436294949592555564),(2038,12618144953603694714902),(2039,106390158108042179981795401),(2040,10921215642752396894216),(2041,67103463518288104782012558),(2042,172884213875458018691234231915361341915180),(2043,77380661434359820211380431),(2044,11363649245956354228265),(2046,9482617333776198566028),(2047,1387177408666705956),(2048,14093884496543895789647),(2049,277331515939669825596911108140),(2050,609136323133350497794323972231),(2051,1008923424519667808),(2052,2576170584953281332432423753203756),(2053,1884323),(2054,14093884498193834369118),(2055,990910679572619397),(2056,1711436584522055740),(2057,8486484173537817460935),(2058,8376892688969730191000593328693289),(2059,66527433597015),(2060,7674750854956036792462),(2061,14647106643980540108804),(2062,139104395993301),(2063,262463237855265752723526688774),(2064,1108007568553976006),(2065,111225344837124888237309997),(2066,66527433597013),(2067,569519521350397852855865434266),(2068,1139542661952872654),(2069,21103604058730494755186195042805252104),(2070,119688268305299409180672066),(2071,1040450275608510599),(2072,11363649245956488470569),(2073,28409064391208423985656142097124633493288001970198),(2074,89464347758918368374218759),(2075,5192928284428424355194879103131861),(2076,11363433064927097757716),(2077,141574248110178724484604095163747841376273),(2078,8781695141206178521223),(2079,108202919607636518030991401),(2080,419245490366227133614272204014627229769734),(2081,61151911480016112704235382378603331625),(2082,102763306790159455309414420),(2083,10805313564),(2084,15975344272682642743337),(2085,633902378470199081579782070392),(2086,2535563669436711720926666868187157),(2087,141304357847136),(2088,462801633149620047120925035161663618474004),(2089,72543150154257864512987270),(2091,1139536063472894039),(2092,93997782959210404992327709),(2094,5192928284126082183797983338430668),(2095,32040297805993102333558828),(2096,77380144857966263838302384),(2097,881482829618542753614930550825),(2098,972894631259349149),(2099,107599010140684363212816420),(2100,16118796223202414948826817560521736221),(2101,1008892638194090080),(2102,66527366414377),(2103,77379554476576516424859807),(2104,2535603290470878943056944557228052),(2105,633902378359595182179548192902),(2106,87046828413307655228211228),(2107,7969930299079227113617),(2108,15385147559110341468186),(2109,111225344837137533896097839),(2111,14093884496544566591535),(2112,124826276857168573564903465),(2113,5192925804921273141655914646208686),(2114,76473450277056119081025696),(2115,1031441426750709908),(2116,1013431426489106595),(2117,6652910155882276769684384611631109),(2118,13024081429407973490743),(2119,77380144799408472895103136),(2120,87421308928120),(2121,1148541615004549240),(2122,1013429776952729720),(2123,9408852910118408527992),(2124,103366736641765695759507487),(2125,68010121084113462272213138),(2126,633902075796053850299794268351),(2127,172882219891435472147105185094641662697513),(2128,126456656355462),(2129,1148540514217484408),(2130,9003074083390563582116),(2132,9408924967162288111778),(2133,9076843046387409870887),(2134,1008916275814727767),(2135,108203030288100962167349295),(2136,5192928280498714375092290679185553),(2138,14093884496541143916583),(2139,14020088513048997437500),(2140,59243748473242993550229637),(2141,8781695123062088728678),(2142,12544348973408069525572),(2143,8265145769249046364316),(2144,1085487370991116421),(2146,106390084249006641569767504),(2147,42374213577184149730500987348122329238),(2148,5866771765802279403640),(2150,1108007568553951430),(2151,65289632116567778966773893),(2152,2535563671855448907461402672087084),(2153,14020097521898996146268),(2154,1135030266232430748),(2157,62871780364728738858016904),(2158,71335183677961896652873934),(2159,8855446084306689687696),(2160,4503205024969083694547007855313016),(2161,1873567272162541630),(2162,1139534415615606904),(2163,1076480171736399992),(2164,8892344072205713907872),(2165,11437445226701668032534),(2166,126035128889807458127282212),(2167,7637744768020833730696),(2168,37480611392548597034950684),(2169,7637744766371566289032),(2170,37480611401557445557133340),(2171,9076784491345179041942),(2172,75864707303714712369528861),(2173,1148557008569884834),(2175,1008924524165496928),(2176,61964864567030738534408327),(2177,995412629462950021),(2178,1148557009576755357),(2179,812122821504678280811744927761),(2180,15237452002731508555814),(2181,9445881522749001294014),(2182,604183958291987807583545737422),(2183,262470492295739760873408970758),(2184,73752592523266991143714902),(2187,7969898751339095310469),(2188,28320028710927873761723731219455199240286527176710),(2189,131402243891334),(2192,1013422626704695429),(2193,2576106208444534829790038247866390),(2194,66496823744056356223737996),(2195,139103724937379),(2197,1966243),(2199,7261659776110605797251718872227881),(2200,633902075796053850299794325710),(2201,38386973855493776128262164),(2202,314468205850280745918492221481),(2204,309521885637935051963451965500),(2205,77378263010813479612579997),(2207,77078097884002593556127901),(2208,108206203155103788065808425),(2210,500916249433740747871159991840370332123180),(2211,56826413324834500674486412),(2212,7748474768760792842387),(2213,139102583947384),(2214,9335137989218249908424),(2216,9039863975001919627396),(2217,1099004218328064141),(2218,959380530956247174),(2220,571993587560425658023180025988),(2221,72846340893921841952358536),(2223,8191340761509711290518),(2224,9408825870374541697174),(2225,9445746397715736666272),(2226,250085953045711798476992749576),(2228,1031448024424554697),(2229,138546787311701),(2230,9445881518898898518175),(2231,4847810366198719481694669007994928),(2233,6896281736338437305702642129993734),(2234,106389641527147773028458513),(2235,67103315993876210384027793),(2236,1878069770264928316),(2237,77078245480485829578571931),(2238,111229993457173206344794153),(2240,76775681912126304075489481),(2241,7969714102104635875461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c1cb812711c5 0x37c02b89a50062 0x324c28a805b0936 0x14d41e085d30c1a) (w 0x2bec20840e58976 0xf0430684bb0062 0x174c07283cf1f3a 0x126c06f80570a6a)) (q (w 0x20541fc403180b6 0x4224009837306e2 0x126c01889010032 0x16042c680df00b6) (w 0x1402018c53500ae 0x2bd456487810f82 0x16e4c58a5880af 0x16c52b8683138d))) (q (q (w 0x2964526876b14b2 0x37e769876a80b7 0x1d943c485df0f89 0x4be000916a81cb) (w 0x2c8a098c1350a1d 0xc6c67543678a3a 0x10162418fd88783 0x94c4a58d411ad5)) (q (w 0xc9c660819a8823 0x2ca4427444f84a6 0x68c5f444dd96d6 0x89c08b82f08347) (w 0xb240d182f089bf 0x104c2d481fa8347 0x10b458c455f8812 0x394a2d4c5d51a26)))) (q (q (q (w 0x1f0662e8517024a 0xe44362868f0c75 0x14e409381448c77 0x3fc205484f80f2) (w 0x1094181440b820a 0x100a181c4d109ae 0x2c524c5c68f2182 0x29ca013c249004e)) (q (w 0x1ef643287bd11ee 0x29362ff8b131aa9 0x3f22539c9d114e5 0x299a3dec2290f7a) (w 0x1a0c33886c91016 0x220c53146c99392 0x31e47ad8dd09017 0x1e243b5865f1b4a))) (q (q (w 0x298c67e86ef1fba 0x27243ec89991106 0xd14364876a9333 0x1b265338a691332) (w 0x4b24ccc107210d 0x10a531cf4b068e 0x2bee10d864304fa 0x41cc531ca630f9d)) (q (w 0x2aa415b8ca49647 0x29a45488a091296 0x2d763b58b419536 0x190c13a803d189e) (w 0x2bec0b284c70dae 0x9d625d87610eae 0x37a46b1800500e5 0x196c19c8333106e))))) (q (q (q (q (w 0xb242db87bd172a 0x2aac53b86dd0452 0x2a6c5348a911412 0x19413a89290ed6) (w 0xeac32f83db00da 0x1d5425d8b230042 0xf148aa83730e9e 0xfec22f845d08c2)) (q (w 0x100c347868b0812 0xe5450d8e810a7e 0xf213ac01f176e 0xd4410c87cb16ba) (w 0x131c7a5806d03ba 0x13640a284bb02ca 0x3341ed80650a7e 0x8741288c290e0a))) (q (q (w 0x16642c684390c86 0x32741d5868f0cbe 0x12ec1ec805f00c6 0xe541fd84030d16) (w 0x454c5db8e810a7e 0x12f413a886f0ec2 0x2aaa066c7571436 0x7dc74a80cb1682)) (q (w 0x2c5c504445d82ca 0x1e6c49b880108bf 0xc6c22e8a770af2 0x1dac4eb895f1552) (w 0x3bc35586cf00ca 0x3347da843f1d2e 0xf6402f801f22a6 0x1a2c1d5827510de)))) (q (q (q (w 0x100c1fd865f0d1e 0x14fc1ca876107b6 0x3a0425d84bd0eae 0x2622066ca1b176e) (w 0x1c4c38d86e1056a 0x24dc49988011226 0x9d654d81650f36 0x2ee447987331aa5)) (q (w 0xc6c50482c90ff2 0x1aac321820d0af2 0x2a8c18d857904ea 0x2aa453b895f1522) (w 0xdd4347804513ae 0x1d840778109141e 0x426c2358757072a 0x286c25e8bb7019a))) (q (q (w 0x117621685a687b3 0x16e432dcb311891 0xc6c848897d0396 0x42bc5b947058af2) (w 0x1fe45dc88f30e66 0x15e418d8a090592 0x1aac1db8643041a 0x1a2c548827507b2)) (q (w 0x257c551831b0af2 0x1a3c4eb8aa914ee 0x5941ca87610c62 0x12ec534846b0eae) (w 0xdd40228fb501de 0x33484d845d1f6e 0x9d65db8a1b097a 0x2824164822910bd)))))) (q (q (q (q (q (w 0xadc0f48e75021e 0x113a1dbc9d71546 0x1f143e78b6506aa 0x2bfc57d8aab06ea) (w 0x190c35586d704fa 0xff454883b7041a 0x115422b8aa31296 0x37cc5548459090e)) (q (w 0x3a5c5d3856110de 0xe543b08275020e 0x1d5c3aa874f0a7e 0x2edc066846b1d02) (w 0x4a13aca1b097a 0x283c216835588aa 0x9d432f863107fe 0x3a0425e853f072a))) (q (q (w 0x9d60668a1b176e 0xe543ab881517a1 0x10b443784850ec2 0x9d40668a1b097a) (w 0x1cec1128546876f 0xb9c170820f0422 0xf66158907a844b 0xff618d85790ff1)) (q (w 0x9d41db88150c61 0x283c31b835484eb 0x3ad21aac75707fe 0x21bc814842f1a3a) (w 0xede25e87550ec2 0x18c63b08d1d0f59 0x25f4504833b0f79 0x3d2c59090910dba)))) (q (q (q (w 0x1c623e2caa30f1a 0x1fe636e85b71c1a 0x1f143fc8a631555 0x252c4af81cf056e) (w 0x275c53b8aa31522 0x12ec3a7876b14d2 0x18c42ce84d90ac2 0xadc3fc44d98eaa)) (q (w 0x2a444a5895f039e 0x29a44eb8a771546 0x2f1c01e876b0f8b 0x18c42b0859d09b2) (w 0x1d3c3b084c70c86 0xf625d87570eaa 0x13665ca82291411 0x13645558b21178d))) (q (q (w 0x252c15b871b121a 0x275c53b8aa31522 0xf4355876b14d2 0xedc22c848708ae) (w 0xd5432f868f0d16 0x14fc1ca82750f1a 0x11ac74084bb0e9e 0x12f45db80cd2136)) (q (w 0x9ba01ec01f1436 0x45a42c68f671aae 0x237c03c86d5072a 0x14fc01e84191436) (w 0x17c0c740cd8ec2 0x1a2c7ac418f87f6 0x40a42a6845c84eb 0xf24369850f07f6))))) (q (q (q (q (w 0xd5603c853f024e 0x237c03c82751f25 0x1d8429f84191436 0x2cca1dbc395007a) (w 0x25f41fe81cb0b72 0x136653b895f1552 0x29a4077813b037a 0x40a4137854d0aa6)) (q (w 0x7c22a806300be 0x3341aa85611df6 0x14fc20c8a1b11be 0xedc1ca89990ec2) (w 0xf436a842d08d6 0x7cc26984d88c63 0x301455485530e0a 0x158481484a704de))) (q (q (w 0x257c53b842d08d6 0x8d412b834a894f 0x22c1888d888697 0x1aac412891307b2) (w 0x181470788dd11ae 0x73c15b8a9b0b72 0x42441a580668117 0x1f14555808b12fa)) (q (w 0x115c86a845b1296 0x129c2098441090e 0x2a8c548895f13ae 0x18c41ff865f14ee) (w 0x3bc00f816508d6 0x1e413a85611df6 0x3341aa83b714d2 0x14fc20c8a1b11be)))) (q (q (q (w 0xf44cc86d50ec2 0x13c4304408b872a 0x12040e782f10c0a 0x8a44a5886111a6) (w 0x28240c783fd0592 0x1e42b080ef03ba 0x252c0f9818e8697 0x2aa41a584d90902)) (q (w 0x2a444af89d72052 0xfec1e28a771546 0xd541db8a690116 0x237c03c80cd04ea) (w 0x26641ca801f1436 0x3bec07787610832 0xf436a85610a7e 0xfe403c83728117))) (q (q (w 0x286c516418f8806 0x1d8429f803d0832 0x8a408c88028697 0x117c50488530592) (w 0x3bc09d902712fa 0x2aa418d8a691522 0x161c1e489d712be 0x9d41ff854d0aa6)) (q (w 0x7c1a580790032 0x1b542168efb1332 0x1064347818f090a 0x286c29f8761007a) (w 0x4ee0458bb7072a 0x1db4291880b1391 0xd56727876a8697 0x9d41ff83c90696))))))) (q (q (q (q (q (q (w 0x1a3c0c7849b00f2 0x2edc50d87610832 0x14fc01e813b0116 0x6d42d3413b872a) (w 0x126c09d841706ee 0x22c347818f085a 0xf44cc86d50832 0x1d845db8a1b0a7e)) (q (w 0x12f4437403d872a 0x1d346e9408b897e 0x63e3ec8e3c8277 0x6d611082292175) (w 0x32921a5c3532139 0x1f941b243958756 0x424c3ed861c876f 0xcb66b0832c87f3))) (q (q (w 0x2bd456485b71675 0x129e0188726882f 0x1002269c7d71dbd 0x100625389c90012) (w 0x271464c85250e05 0x2724036840f0fc6 0x10043b5440f894e 0x1fd2200c53d081e)) (q (w 0xec4328440f8096 0xcd62df8334894f 0x1db4296806d1389 0x38ea036c4011396) (w 0x1b44eb44018b36 0x2714295876c80db 0x136603689c713ae 0x1daa278c47b2189)))) (q (q (q (w 0x2722100c9d70402 0x271c4eb82011712 0x1c4a036c4d900da 0x11cc1f1420188de) (w 0x4ba26cc37b08df 0x1148b945238e6e 0xe8c21982b88a9b 0x3e47e542b98b4a)) (q (w 0x34bc1df84b30096 0xdec61884d909ae 0x45ca025c47b0a4e 0x2c403345a59f02) (w 0x2b446098cc48b4f 0x18c609784af1652 0x160a36ac03b1ff9 0x9ba381c4c70002))) (q (q (w 0xf451087dd070e 0x15040fb8cad0b1e 0x1c0c53447058fc2 0x1c9e02d87038002) (w 0x1d7c02d47058e0a 0x16e17287030e0a 0x1c165238e9d14d1 0x1c9a39bc7e1194d)) (q (w 0x1cde39b872785ca 0x14bc2cb82ff1c61 0x291c0048a390976 0x41728a3885ff) (w 0x1cdc02d82ff146e 0xbfe343806c8003 0x16c1ee45978002 0x274c8728b0687bb))))) (q (q (q (q (w 0x415c530474f8cbe 0xf743a7806d0cfe 0x16c000859705ca 0x1f748a540018e6e) (w 0x165e2e689aa87bb 0x29623a7d01d0e4d 0x1ea43c289930a7a 0x1c0c0fb87e113a6)) (q (w 0x1d3c000876b05ca 0x1cdc17287031b5a 0x3c3408080a68003 0x9e4137808b1a66) (w 0x187c4968b71094a 0x3424393853d12fe 0x36b400083230656 0x44ac17281f70e06))) (q (q (w 0x16c3f087370e9e 0x16e367826e8003 0x26aa053c1db0191 0xcc457540c998ae) (w 0xc8e0f9901884f3 0x2d12026c0810099 0x49c2768a4716ee 0x1e9c6a587a88e07)) (q (w 0x2bd485a8be88e4f 0x4ba39bc339159a 0x1034252474f9e6e 0x1de485b440d8826) (w 0x8943ff8f948f8b 0x1cec16582cd0422 0x89633982e105ce 0xfb41f18023081d)))) (q (q (q (w 0xb2e0a98d3e8047 0xb36554857114b1 0x66a1f6c1cf17f1 0x120442842b98572) (w 0x27f45c489fe881f 0x1f8618d87968fbb 0x2e1a3fcd03f1411 0x104c2d147ff8cfe)) (q (w 0x220471348038812 0xfa602983e89017 0x3c9a428c1f5129d 0xcec059485f83b6) (w 0x42a471484b890df 0xea436944b98eca 0x10d421783fa9103 0x25fe3ab90049253))) (q (q (w 0x401432e82a90171 0x2b3c4b140b980ce 0x2b3c4bb48db91b6 0x236e46d855d152a) (w 0x258e8ac8a1711bd 0x28b24bbcdff1aa5 0x40ea4c4c121024e 0x264e33f85270702)) (q (w 0x22061ad8ea11101 0x142c75090df07f5 0x266685e812e8a17 0x271651690911a9d) (w 0x27324e3cad30bfd 0x26924e4c4ed1712 0x2a124ddcf9d1376 0x2acc45b49cb807a)))))) (q (q (q (q (q (w 0x208c0d18180939b 0xf063bb83c093a7 0x264a4fec5bf18a5 0x116c05d49ff8426) (w 0x9441608c0901a6 0xe2205dc07b03e6 0x3f5447280f91722 0x3ea21c4cbc110da)) (q (w 0x1e9222dc595092a 0x420442947a59946 0x280c01e89fa941f 0x28044b08a6e9437) (w 0x1b1e363872c94c7 0x214c42d8acd13a5 0x1be63ef86f893a7 0x3e7c6ba8f7915d9))) (q (q (w 0x2a5670985e50faa 0x161e2cc85870031 0x14e4276855d12c5 0x33f422a872e92c7) (w 0x1f6474786ef0aa2 0x31e47cf4ab38d12 0x29da583c0e70d12 0x10b407d4b239eaa)) (q (w 0x147c599c6cd0e5a 0x401c6fd87431fba 0x293c7cf84bb205e 0xf6c28c852b13e2) (w 0x33f40728b0714ee 0x147e37787d9133a 0x1794317875312cd 0x145c59c865c960f)))) (q (q (q (w 0x259c56d83450ea6 0x1bbc2f283cd1b52 0x1b24b3c7d90ec6 0x195c51d851f1646) (w 0x1f6407289671f3e 0x59a28fc99d0dde 0x297c53b81678a4a 0x84c6d745258a3e)) (q (w 0x2b14036826519ae 0x1aac00f8ae910c2 0x149451d868d0e52 0x1f643b186ef0c52) (w 0x29dc197899d19fa 0xd1c4b98119068a 0x996500851f14be 0xd141328cbf14dd))) (q (q (w 0x36947ad8f9e84cb 0x1e244ce8cfd18f2 0x1bbc3b182650f8e 0x4643c042658fb2) (w 0x99434690ac8a4b 0x99653b851f14be 0x3a0438f8b691f3d 0x1a344ce87570aaa)) (q (w 0x3d1c01f8dc68a3f 0x432201fc3c90976 0x37744334555814a 0x259e2dc8aeb0232) (w 0x34c2a9842d0025 0xd840cd819121e6 0xd924b9c08d06b2 0x2652574c7d90682))))) (q (q (q (q (w 0x44488c49958a6e 0x357c3d44b23a09a 0x15d457f47a99eea 0x1a045484aff8d66) (w 0x1e0c5a146818cd6 0x177c2f2826e9673 0x2d064b287ac9677 0x2d0e03689811189)) (q (w 0x28b25a2c49f20ed 0x285c8054b439686 0x2d76276837111be 0x2e7c748871d10ad) (w 0x7dc3b38cdf0caa 0x237c80585370fc6 0xdc41038db506ee 0x2d96344900a90af))) (q (q (w 0x215e1b888df10ae 0xe942c68d4511bd 0x2d7442b8fab074e 0x231c0b38a2c874f) (w 0x23141d388e1071e 0x3e2c80541678736 0x81c1bb8df50e3a 0x59c24d83a506e2)) (q (w 0x126c1d28b6511be 0x59e0b3837111be 0xe3e1b88b6511bd 0x18745cf8c0d2111) (w 0x402c29e81f70c3e 0x1f8c1b88207071e 0x59e5a1816711be 0x59c4648b891365)))) (q (q (q (w 0x59e1b883a711c2 0x28b4463867b0411 0xdc446f900b142e 0x405a104c167120e) (w 0x241c0368a2d0cfa 0x82610488c502ce 0xdc45db82ff118d 0xbfe1b889b30412)) (q (w 0x234c49a84210779 0x2ca45c18ac915ea 0x12bc2db8545115a 0x2bbc50b841b1332) (w 0x1a1c4d289910ad6 0x14a43bb82070ce2 0xbfc4648a2d00da 0x241c1b8837910f6))) (q (q (w 0x197c17e88cf02ce 0x237c1bb8db50412 0xbf61b8865f1376 0x59c48390251191) (w 0x1da217fca2d05fa 0x2edc463852d05fa 0x241c104837105fe 0x1b20b3ca2d02ce)) (q (w 0x126c4f642099eaa 0x57e169815e85fb 0x3cba169c53913b5 0x115c60242ff8bce) (w 0x7fe10581fe86e3 0x1cf2105c1dd1ddd 0x79c8c1438f8a82 0xe9e0ea9100874b)))))))) (q (q (q (q (q (q (q (w 0x36ca1dec7651cb5 0x449c52d441b8216 0x155e20485568a5b 0x3fda33dc53b1955) (w 0x14e4369473d8ec6 0xe1e3af83868da7 0x42623b4c76512a1 0x126451748578a36)) (q (w 0x22b62f2898690f7 0x164a20cc53f0831 0x14d4541459380f6 0x16a629b85a8919f) (w 0x3cf20c7c345031d 0x1d7440943458a42 0x25463c18da09027 0x26fa290c5210c99))) (q (q (w 0x44ac7b9464d8eca 0x1bb634e86ec930f 0x13624c5c3991315 0x14e451244d98a4e) (w 0x269634d90029323 0x2ea1ecc66d07b1 0x36409740bb801a 0x26ee339901481b3)) (q (w 0x372a34ec69d1779 0x14e412c469b8d36 0x7560ea8aa684b3 0x7024dfc08d1db5) (w 0x39f40c541c183ae 0x7be0f790b08317 0x4ba10bc0f9042d 0x149c27849db9452)))) (q (q (q (w 0x27b63728dba89e3 0x31ea25cc3410971 0x1d8c12a4a1783c2 0x2896333913484ab) (w 0x1dfa028c051025d 0x79c6d541e183c2 0x28a60eb8f508eff 0x1e92517c75f206d)) (q (w 0x84400247a58ebe 0x28d61ac8a34800b 0x107a4e1c6851385 0x594005441f8d5e) (w 0x1abe60e8b868017 0x12aa1b6c36d0c05 0x18b409744ab8a16 0x180e3858a3e8a17))) (q (q (w 0x28a2316c8151459 0x1d9c70b4a299606 0x19c446388e3165e 0xddc3b5806d0d0e) (w 0xdce516862d06e6 0x3942316c53f07fd 0x15e41f648e38ec6 0xf446343ed8636)) (q (w 0x1dac33e8687118a 0xa7c11948c780da 0x231c76088c8853f 0x1b1438e8a06947f) (w 0x7dc3f1863f1e8a 0x402c597868901ce 0xdcc29b8205040e 0x28fc4838b8911c2))))) (q (q (q (q (w 0xddc0b388df118a 0x59e4c088c71192 0x1b2023c0470015 0xa0a0b3ca2d02ce) (w 0x816126824904be 0x3efa103c7610c85 0x97e76686ef0ea6 0xa0e3c2832b0d49)) (q (w 0x143a1b9c0ab13ed 0x9221bbc12516ee 0x225441c806b07d2 0x73c0bd80c087d3) (w 0x16748768aa882f7 0x19fc2b0899314b2 0x35c00387ec8d4b 0xbe469b8e03044e))) (q (q (w 0x93c17b8dc9113e 0x107c7f386b10dc6 0x3854590871b1802 0x3040e68e051552) (w 0x1a940cd8085017e 0x3e9c077817b12be 0x2b3457a8809122e 0x21041888b6b158a)) (q (w 0x3f6c41c8837107e 0x2a6c38582b71f8a 0x11f403882c91456 0x1e33f82130c52) (w 0x26cc5238b771f11 0x2fe209840909da 0x1d4c3aa89e50f81 0x431c0e181bf0e86)))) (q (q (q (w 0x4943b285e90bc6 0x11c452a40c183a6 0x5ee2e9859681af 0x33a100c6df0401) (w 0x87202ac0d300aa 0x2451b42f98072 0x104e35686ae8013 0x11646788e2102cd)) (q (w 0x2b2c34586270546 0x3f42151c3c70ece 0x14e403f83ff0732 0x165e73d868d078e) (w 0x43fc4c7851f1c65 0xf1c2ae8e7b0b2e 0x165e29c899d0ece 0xd522f1c88300d9))) (q (q (w 0x440c76143558b2e 0x24ec2c4815a8b2f 0x6520adccd90b2e 0x30e22cbc31103d2) (w 0x418c11488ef10d2 0xf47e846a594e2 0xa7445a8e148d5f 0x30dc88583650b3e)) (q (w 0x25422747c18656 0x94410e8642889f 0x1a4634882350722 0x124c10e82510d51) (w 0x24a41c883fb0c86 0x227e0ac91489013 0x41ac01d813115bd 0x16841e783fb120e)))))) (q (q (q (q (q (w 0x17942428e771d02 0x371c6be8d5b1b2a 0x4c63b2899d1f3e 0xf1c2d0c88314e1) (w 0x2d1c3b548839276 0x43fc03f898b06ba 0x29ba462c4911106 0x20f447b8b8515f2)) (q (w 0x31f2463c2290ce2 0x227c10e8e0713ba 0x445c1f98167124a 0x1d9419781e9028a) (w 0x26741e4840b078e 0x3f2400f45078a0e 0x141e1e38a710a0e 0x130c74090470289))) (q (q (w 0x1d940b685070a22 0x26741e4840b118a 0x1c2c82788c710ca 0x28041e38a710756) (w 0x141e740887a8817 0x2c7c283818f0d51 0x3a041fd839302ce 0x39dc289850f02a2)) (q (w 0x1244462840b17de 0x267403688830262 0x1abc55887650a32 0x63c11a43939cf6) (w 0x143c0a8851f0eca 0x23143b28e770a26 0xf1c11b423580da 0x360211ac2350792)))) (q (q (q (w 0xf1c11c90a10dee 0x24ec2ef87891e76 0xe4c11a81310982 0x1abc55887651cf6) (w 0x9943b441318a32 0x29c4337876a846b 0x297c25d8a3b1e3a 0x8d47cf4239949e)) (q (w 0x29ba11aca5f0472 0x12ec78d87611302 0x297c11a806d020e 0x32842958e7b149e) (w 0x29dc28c81311476 0xbc42798d528263 0x8d61148acd1722 0x8e62cd839b09c5))) (q (q (w 0x2a546ba892d21fd 0x1d844ce8d0d12a2 0x188450543938976 0x3c4c5c88fd31aa6) (w 0x4244f990ff10a6 0xe4c53c8dc101de 0x31c452f84bb0ed2 0x191c098895b0a32)) (q (w 0x31c452f43c98ec2 0xf24531440b8eca 0xf2633983db0816 0x401c3b083931b81) (w 0x3a6408781270d4a 0x12ec1e483ab07be 0x102c6388a5f0ed2 0x14641ed86470262))))) (q (q (q (q (w 0x1ebc6ba43939402 0x29e43af87d51612 0xf2625d83110636 0x384a1efc7d5145d) (w 0x31bc6e083a121fe 0x29e44748a6f0ec2 0xf241328a7507be 0x12ec817900712b6)) (q (w 0x297c1e4839314e2 0x256c28c83db18e2 0x260453b41318262 0x214a132c03d14de) (w 0x188c1649031046a 0x99451d42358cce 0x7c53b88150262 0x29d47478a6e8263))) (q (q (w 0x99653b86830cfa 0xf1c132876b14ed 0x29dc558852b1476 0x4c62d08131149e) (w 0x354a132c3811701 0x20045c889372022 0x368c6c0439390a6 0x40fc6a986db0e76)) (q (w 0xf261148acd1722 0x4c6036813114ed 0x31ba1efce831d31 0x27bc036440b8742) (w 0x217a248ca3b14ee 0x217c04144f38bce 0x27940e145079a22 0x152a295c50f0a3f)))) (q (q (q (w 0x12ec79483cf0b0e 0x188623190608b43 0x1b0c22185a10be6 0x19be0778e188b43) (w 0xd56248835514ed 0x2ac2248c9771f91 0xd5452f8ca10d5e 0x1a3c8ad435594ee)) (q (w 0x157415146a58722 0xf4c4bf835a8547 0x92a354c767205e 0x12ec1ef46af906e) (w 0x19b412086ae87bf 0x55435181668483 0x1a8e0df81c302a6 0x2fb21aac3550f65))) (q (q (w 0xa361588c55051a 0xcf2047c08f0175 0xc547d940bb901e 0x13fc22484fc867b) (w 0x1ad437687128893 0x1bcc68487a689ff 0x115477846af8e3a 0xb1e16385168e77)) (q (w 0x44fa0d5c7650355 0x200481847b38eca 0x161e2c38aec902b 0x220e524803d150d) (w 0x1cba462c3471b51 0x204a37ac6f513ea 0x1b0c1af8b5703fe 0x145a1afc4430d12))))))) (q (q (q (q (q (q (w 0x1cec163481388ae 0x177c02d8aec858f 0x16e68689512052 0x4c00c801d02cd) (w 0x762448fd88027 0x231e4db8b8b02cd 0x2842464c7411969 0x300c14b48e18d12)) (q (w 0x241e3778da7052f 0x256e1de85a904dd 0x22f425c8347011d 0x16a44c3826f094a) (w 0x44ac4ca85371a26 0x26544ad44b98baa 0x3b7445e826e92b7 0x25fe0f88eaa92ef))) (q (q (w 0x19364ca864d0025 0x7c489d49818b52 0x19740308ea483e3 0x1bbc56d876304be) (w 0x1862ea8ecd0ea6 0x4c24a86cd0e59 0x3cfa030c061079a 0x5c0b3425f8a7a)) (q (w 0x4a008c01b0022 0x16040094017a11e 0x97c84786190912 0x5a00dc53d03ee) (w 0x5e2978cb319ba 0x14be83785db0025 0x32cc65b845b0025 0x160417e445b83ee)))) (q (q (q (w 0x97e29d825f0c32 0x97c2ec85cf0025 0x10e4009425f8cf6 0x14d4557897b0c3e) (w 0x14bc23185f68b9f 0x43a430e897b180e 0x176e55681308bb3 0x19ee07984cd0045)) (q (w 0x1fd488780251a5d 0x114e36f8452804b 0x373a366c2612045 0xae2012c563004a) (w 0x3d9426b831101de 0x15c459483790746 0x16f623685bc8573 0x192a4bdc5b320f1))) (q (q (w 0x2a413743b98772 0x15602a80d10126 0x15424b848b04dd 0x3061a380c08153) (w 0x2eba325c7db12b5 0x256e2b285750f22 0x31a24cac5290261 0x17ac009499d85fa)) (q (w 0x1e6a4d9c1db22c2 0x40b43e288a30d66 0x2b44610904493bb 0x4a4f7c5711652) (w 0x1e0c68683bd1172 0x4a45cd12b0faa 0x34343ae83bd1672 0xee24f9d12b0faa))))) (q (q (q (q (w 0x2474399838b0dbe 0x1f143cd87970d66 0xee656885711eca 0x128a36fcb890b05) (w 0x34c877827f085e 0xf4c88d44a38122 0x27d656386550cb2 0x241c31784950025)) (q (w 0x1f5c2ea8ecd0ea6 0x167c2d1462f9232 0x254477a8b390bbe 0x1cf400880c70eba) (w 0x2c1c00945a38faa 0x241e37787d901ca 0x241a4fbc0e50025 0xab4693490798f2))) (q (q (w 0x26a238ac7150e26 0x27448a249a9876a 0x28065ef806c93a3 0x1b4500906d151d) (w 0x281e2d98f969403 0x13c455e89a90b7a 0xf22517c57102ca 0x144428787550756)) (q (w 0x14e47c143c98eca 0x1d9409280c1218e 0x28fe0eb85e9068e 0xf26875810f0791) (w 0x1b7c500864b1329 0x2f7a325ca01132a 0x312a500c06d132a 0x79c71d49f593ea)))) (q (q (q (w 0x151e7c08546949f 0x1db252ac59f0f59 0x233c25c4a5b932a 0x192c25cc7db03ee) (w 0x1a2c31b464b94b6 0x26543b846378c4e 0x192c36f8a008ee3 0x32ec34380648dbf)) (q (w 0x1b432586df14ce 0x1f603e89728c97 0x1d543c48c930025 0x2de6f680b68dbf) (w 0x27ca4cac22914e5 0x1bf411949f38b46 0x2cbc34586271992 0x28063b283911596))) (q (q (w 0x59c10d807b0945 0x4a464b8d3304b6 0x70c05280ab1062 0x4a60ee8125068e) (w 0x1b4325867514ad 0x192e558876c8947 0x4a33ac0ad0b09 0xac47f4a578c76)) (q (w 0x2b444f78f650f36 0x9b410e48ff8ae2 0x198c346829684db 0x126c3eb86ef0f6e) (w 0x1d4c3c48a56852f 0x1f2469d8cc30e86 0x443b285d50c5e 0x128c26987d700da)))))) (q (q (q (q (q (w 0xa5c51c44d38cbe 0x19c434384d3148a 0xa5e251806d0022 0xa7a269c06b221d) (w 0x251a14fcfc31042 0x233c32646638592 0x128c3eb85a903ee 0x14dc2d486de8c9b)) (q (w 0x19343eb85d51d9a 0x128c38586c90946 0x231a2d4c7711976 0x291469d8cc319e6) (w 0x16a403684a30ce2 0xa7c530464d94b6 0x2e2414b864d0c5e 0x16a432f867d14b6))) (q (q (w 0xa5e251806d0022 0x1822d4c3151afd 0x9443eb86ef1232 0xbea030c5d52152) (w 0x6dc0c842fb8122 0x24644708012836f 0x27da317c6ef0fae 0x294c37789f10cae)) (q (w 0x4455885db0bc6 0x146425182970fb2 0xa5c06f45db8eda 0x33f40308a3081bf) (w 0x1db42ed80df1b36 0x1432030c0110946 0x1d947a38b3b007e 0xfe298912b0976)))) (q (q (q (w 0x37e4f28aa507ad 0x3ca411b8c8b0ed5 0x18425d87650a66 0x1d84205423780da) (w 0x8dc6c88ed8852f 0x1a4c37a423780c2 0x3946fd43d787ae 0xf5c3778f1d1192)) (q (w 0xa5c3ec8ddf0586 0x3ca409081670212 0x1d9429990210a22 0x4411b80610976) (w 0xf469d876a846f 0x18403682371b22 0xf5e0838a4e846f 0x28ca205c10902cd))) (q (q (w 0xa6464b41e783ce 0x3c6c4cf84350e86 0x1f6408381e909c6 0x166c08380fb0022) (w 0x3b84098820881f7 0x24ba098c2370baa 0x34ea104ccc30aae 0x194104803d0cae)) (q (w 0x4c030876b0d06 0x4c411b85e50bbe 0x2e72098c01100da 0x18242ff804b0b62) (w 0x82623d86471aee 0xe8c13982f91681 0x1d743d6819b0ea6 0xf8c26983ea846f))))) (q (q (q (q (w 0xa661098b2684e7 0x92217cc20f063d 0xb8a035c06b0456 0x1a82115c2e105f2) (w 0x83c16c82af2012 0x14c0e882490496 0x211488783e11052 0x12b461884cf09a2)) (q (w 0x182413983ab0a2e 0x16b414c8d771652 0x18240e785bf0b62 0x179c751405388fa) (w 0x293c0ca826f02a6 0x95c055894d024a 0x9be0088be51022 0x49413784f30b3d))) (q (q (w 0x269216cc32b04df 0x300217cc9471ff2 0xb8a18fc6e50562 0x277a251c2e121ea) (w 0xd2435144d38b76 0xd26008808d0122 0x1eb2279c26313a1 0xe9c7c845d58e8e)) (q (w 0x35606a81668bb7 0x1d943e88e3f1a99 0xa1c6e645e38022 0x19844e58a46850f) (w 0x59a326ca910d02 0x198625d8101205e 0x56c6548ba71355 0x12ec2988dd51ab6)))) (q (q (q (w 0x1d047a046818022 0x41c09281d309ca 0x1a8625d84ed1f1e 0x106c3a482cb02cd) (w 0x40bc2728f1321ee 0x13b47c78107024a 0x26aa165c7670976 0x1a8220dc0e70aae)) (q (w 0x179c13b45578596 0x2a1420d8aa284ef 0x2a12350c67f0d0a 0x205447746c99c32) (w 0x122c24b80128dbf 0x87c3a582908deb 0x2c0c51e42918982 0x1dc6008832903ae))) (q (q (w 0x179c0e1850508d1 0x4c14d829d0952 0xd0c367836516c6 0xa0c45a81d70f56) (w 0x2892141c0110656 0x1ef214dc44d135a 0x33d214ec6dd065e 0x3d3c15a820f17aa)) (q (w 0x1b7433682290f7a 0x8b46df84f288d3 0x2b345c88af51226 0x8b636e885310b2) (w 0x145a279c319102d 0x28a43b845058e76 0x179e00883290656 0xca44cd8d4d2151))))))))) (q (q (q (q (q (q (q (q (w 0x3fac55a47718022 0x2b4457a8c5f1c72 0x1f263bb88d311a2 0x54c620818b0325) (w 0x40e00881d70206 0x62e19381ed032d 0x64a0cbc7671111 0x3c2c04683211516)) (q (w 0x42e085800f03da 0x2de20c9c4651eb9 0x2a120f6c5cd0ba6 0x3194868432191d2) (w 0xcf411287910402 0x200447a891309e6 0x32044a2893f1282 0x472100c66d0eee))) (q (q (w 0x3fd2112c83d1132 0x9417144f38dca 0x20045e18111022e 0x237446a8d6f09a6) (w 0xb2423d8bfd039a 0x37a012c33b0b7e 0x9dc6c38aab053a 0x2a446a481dd05fe)) (q (w 0x3e3c5048aa30c9a 0xa761cd803d09da 0x16a2e6c5bf123d 0x25f42e68aab1642) (w 0xb240208a85053a 0xde40b38a911412 0x138407781010cc2 0x12ec7c791111d6e)))) (q (q (q (w 0x15842768a5916b2 0x1060088aa31552 0xce448d84cd0945 0x1ef4116894b0d56) (w 0x282416c82370592 0x2a6c0b28353027e 0x18a40f4832b098e 0x2a8c36e866d033a)) (q (w 0x257c3ae91051556 0x14e428c85611552 0xa0c23d84ed16ee 0x2a8c276853916ee) (w 0x257c3ae856f0ac6 0x2aa44eb80410ae6 0x246a14eca770ac2 0xb6411b894b0d56))) (q (q (w 0x8b425180ef099a 0x594523852708f6 0x15bc2b184c71536 0x67431481e90656) (w 0x1ef419c832f0592 0x2aac55186dd0cda 0x15cc4af875d220a 0x19362b08aa90082)) (q (w 0x54450583f1087d 0xe4436787ad0ea6 0x282432682d31356 0xcac2b0829d005e) (w 0x2f94092875d03d2 0x1042b9895f1552 0x4a14eca7713ae 0x1b4412d8d611d96))))) (q (q (q (q (w 0x65411b81550d9e 0xcac2b08353027e 0x14e45f2812503d2 0x158429c82830022) (w 0x1d5409542838eba 0x1b3c11b87ad1f22 0xbc4c28d610c6e 0x49414e8a910506)) (q (w 0x7a419584c70ac2 0x275c020857312be 0x44554875d14ee 0x197415b916e8257) (w 0x3416a82331296 0x1fc442942838d0a 0x3d8c3fa822b0222 0xbd41418167008a))) (q (q (w 0x130c731816b04ae 0xcac0b28561095a 0x16fc554857312be 0x2a443b3833b0592) (w 0x51c4be8a090b9a 0x22c432e404590ea 0x3174231879d04b6 0x373c02290cd0eb6)) (q (w 0x2fc40098441079a 0x8dc07486cf0da2 0x2a6c0b2813f032a 0x14640f4832b098e) (w 0x2a4431387670a72 0x13b45bb8a090b9a 0x257c3ae91051556 0x25f42b08aa90ae6)))) (q (q (q (w 0x1c84123416b8022 0x19745ad8221041e 0xbd436d86e50dc6 0x2a6c1568d41169a) (w 0x2c9411542578d0a 0x88443a82f517d2 0xf448028dcf04b6 0x4416485730882)) (q (w 0x1040b58aa28457 0x5ae0958a7713ae 0xd6c68180910455 0xf4c354894b04ae) (w 0x3e44099813d004a 0x158c54d816501de 0xcec2df81e90ade 0x173454886270ece))) (q (q (w 0x4414555816b1412 0x2aa42b9895f0eba 0x149c095897d0ac2 0x2a8c3428a770082) (w 0x114795402593ae 0x11041e68dcf1cee 0x3a43678bf10026 0x149c0128195046e)) (q (w 0x131c54d816507b6 0x189c3b381e90656 0x5ac50485cd1522 0x257c3ae91051556) (w 0x158455480410ae6 0x2a8c4eb812b12fa 0x2a441518a4714ee 0x25f40b58a090b9a)))))) (q (q (q (q (q (w 0x1d748828aab0256 0x257c5548aa30ac2 0x29dc4eb80410ae6 0x1ac40238c2c804b) (w 0x85c87580f3099a 0x3864391844d0d7e 0x13b43118a090592 0x2042022c2131536)) (q (w 0x252c077826f0686 0x1584164800716ea 0x257c0f4832b1546 0xe0428c82130ae6) (w 0x440ce84ed16ee 0x260c00940479412 0x1eb43da8ddb0ea6 0x4332095c0110ece))) (q (q (w 0x1d9c1e6865308c6 0x1d9c0a1836113ea 0x4ac3a287470a72 0x66c70a89b90122) (w 0x2dd44a580ef149e 0x11c50482c9000e 0x14e45bb86970702 0xcac2b084ed0a32)) (q (w 0x15cc4af81e91552 0x351c0228a910426 0x275c0208025150a 0x293a023ca771546) (w 0x1c192894b01de 0x17520b5c1e90a4e 0x263c740892902a2 0x5ac523855d078e)))) (q (q (q (w 0x49401789871ac2 0x7a41958aa30ac2 0x442b9895f1412 0x4ac3a38f12842f) (w 0x2443ea85590be6 0x38544dc8989130e 0x3bc16a81950336 0x5ac34b83251296)) (q (w 0x15841ed8527000e 0x28243b381e90656 0x2a4410b857312be 0x2a145518d47008a) (w 0x22044c3412b94ee 0x1d9c0828f910266 0x1e1c729416b878e 0x26e473a87ad0f6a))) (q (q (w 0xcac882816b032a 0x12aa115c55d03d2 0x66c70a803b0faa 0x26247c882d500fe) (w 0x1d1c3068513205e 0x4ac52383c70456 0x2a443b38047042e 0x945428d47008a)) (q (w 0x15cc4af832b03d2 0x2a8c4eb8041098e 0x965548a770ac2 0x13847e989891e25) (w 0x15cc52c8f8f1d6e 0x152c3aa878512be 0x290c3618e650656 0x1f7c2b084ed0eba))))) (q (q (q (q (w 0x199c6958a088083 0x19841bc8a910c46 0x444475b84e101de 0x29645ac84bb1f1e) (w 0x3822022c56109da 0xf8c26080478ab2 0x373c220846d1356 0xfa41778f63021e)) (q (w 0x2b140ca88691136 0x18d407788ef11da 0x2ddc33f8381064a 0x5942b084ed0a32) (w 0x257c0f482131536 0x2a443b382c90ae6 0x15644d5412b889a 0x8ae7898511042f))) (q (q (w 0x6a416a81cd1295 0x51c115810f1312 0x2db48178f91032a 0x113454887670256) (w 0x282419d85bf0592 0x179c3558aab12fa 0x266c7b081e90ee2 0x1142b9895f0656)) (q (w 0x1f7c0368041150a 0x29dc2b08aa9004a 0x36446a688da804b 0xb2c81790651f6e) (w 0xc44548893d133e 0x351c4748b930826 0x44443b08a851412 0x7a44eb84bb0ac2)))) (q (q (q (w 0x15c452c8f8f020e 0x942bc895f09da 0x1e4436f404194ee 0x36da022c44d162a) (w 0x34b2095cfb71312 0x325c49c818f127a 0x291c4cf867f0622 0x2a44165897d0256)) (q (w 0x275c0208aa3008a 0x1d0c3b08379150a 0x44442718a090e82 0x12ec7c7810703d2) (w 0x15c42bc8a5912be 0x15842768a77004a 0x27b481f40258022 0xeac19987951546))) (q (q (w 0x18642878fc90fc6 0x7b45668b91126e 0x2c5c54288531002 0x19cc5048777144a) (w 0x26244c08a911556 0x158407781090cc2 0x275c0fb853702ca 0xc4523856d0636)) (q (w 0xb94554857d14b2 0x1f8c00b4041804a 0x216447590671546 0x2a147fc867f0426) (w 0x28243b083790592 0x291c020911109c6 0xc6c52c84bb0062 0x14dc2b084ed0afa))))))) (q (q (q (q (q (q (w 0x275c1728aa903ee 0x1f8c22d4041804a 0x84c73340458a6e 0xc443428a851ff2) (w 0x267c52383790ec2 0x41c0188a7b2222 0x7dc2b084ed0976 0xb244eb82e51552)) (q (w 0x11455185371412 0x4ae012804112be 0xf3c28780df12f9 0x1ef42d6832f0676) (w 0x2a4455586dd0402 0x7dc54d81651302 0x14dc50482e51552 0x3e44077812b14b2))) (q (q (w 0x291c34281051312 0x1044af80451546 0x417a06fc9d7004a 0xc1c1118663067a) (w 0x251449e8bf51002 0x2aac4be8ab70eee 0x12e42568b8f0b5a 0x191c81783d3130e)) (q (w 0x2a6c5428b8b01be 0x28244eb82e51552 0x3bc01280450a6e 0x1044af8f91020a) (w 0x2dbc308899081bf 0x2a44523870306f2 0x37c70c8eb91962 0x7dc54d80ef1f22)))) (q (q (q (w 0xb244eb82e51552 0x257c0228aa31412 0x4ac52c80250082 0x185c2ad8fc081bf) (w 0xcec4be85d7171e 0x260455586dd0f7a 0x14dc50481f70ac2 0x275c548866d01be)) (q (w 0x1044af80451546 0xa444ce418f804a 0x1ef419d897d024a 0x2dbc3ed8aab0dba) (w 0x1584548866d031e 0x14dc50489d703ee 0x1044af80451546 0xd64017418f804a))) (q (q (w 0x175c09289870c32 0x7b602281f70a6e 0x20c21f8747205d 0x261c0bd8a4f0862) (w 0x66c01789a70746 0x189c09582e50ac2 0x1140c784b90546 0x7dc0a2804112be)) (q (w 0x806012853701be 0x10c4041801515bd 0x7ec2528015a242 0x8041ac8fa90776) (w 0x37c0fb8145043e 0xa8c2b081ed0ece 0x11429b818f0972 0x37e012804112be))))) (q (q (q (q (w 0xcf420384c90cf5 0x345423584f30b92 0x251430b8663156e 0x21a40bd8b6b1132) (w 0xbbc890886110ca 0x1a1406f810f1312 0x2a6c0b282a3148e 0x15a416489d703ee)) (q (w 0x2a8c0958a590af6 0x25f419d82e51552 0x12e4555856103da 0x257c5048045031e) (w 0x37e01285370082 0xc5418c84f31a29 0x2a1463a88e915ea 0x7b44be833b01be))) (q (q (w 0x63c25c8aab0eee 0x114551812b14b2 0x275c020895f1412 0x2a6c01282e51552) (w 0x2b02012c1650ac2 0x1cdc4008af50946 0x17fc39a88dd11a2 0x34a020c2c91656)) (q (w 0x162400940df885a 0xc64423412b8b36 0x166c0094165862a 0x14c43408cd902b6) (w 0x3dd42f1415b8022 0x25c460b418f9b2a 0x4435380c3015a 0x12c41bd869a8187)))) (q (q (q (w 0x2b4426884d70f26 0x43dc00942019652 0x8de2f28f568457 0x1d5439d86210a19) (w 0x2d5c6638dd90e96 0x4419586c30886 0xa0e39c8f8484af 0xa7610986ad10b9)) (q (w 0x26aa17acd1f1509 0xa4629a85150522 0x96a19ec0110681 0x44581425b8022) (w 0xe8e008878a8683 0x34221ddc011192d 0x4469043d18022 0xfc60088d3287a7))) (q (q (w 0x195a1bac01106e9 0x446ef445b8022 0x13260088e068957 0x38ca266c01119f9) (w 0x447b4450d8022 0x14c60088c8e8a2b 0x21ca152c0110549 0x4475445358022)) (q (w 0x31e00880c68a97 0x3bd22adc01121f5 0x4431945638022 0x15ce00888108adf) (w 0x2d8a2bdc0111885 0x447f445c98022 0x178e0088f048bab 0x2612149c0110525)))))) (q (q (q (q (q (w 0x4407145e78022 0x1836008895081c7 0x1a9a308c011142d 0x4474046218022) (w 0x110e00884428c67 0x421231ac01122a9 0x4412c46378022 0x1936008877284b3)) (q (w 0x2972329c0111ded 0x440f046578022 0x19ee008877e83c3 0x1be20e0c0110381) (w 0x4451a46818022 0x1a9e0088e7c8d37 0x45da354c0111439 0x4459e46b18022))) (q (q (w 0x1b960088ae88dbf 0x1a8a37cc0111565 0x4402d46a38022 0x1c8600887b280b7) (w 0x7c2357c0110d5d 0x443e041f18022 0x6ae00881aa8e8b 0x16821afc01106bd)) (q (w 0x4409445a18022 0x2a146a3829c8023 0xa761e3830a8253 0x1b741148bd31801) (w 0x40a4886430b8d0a 0x1dce25d8f1321ee 0x143c814827709c1 0x9de09284bb1afa)))) (q (q (q (w 0xcbc13b85090a3d 0x1d9c54886dd0f7a 0x1a1409281dd0ee6 0x3e3c5ac8a471546) (w 0x59a13bc4ed14b2 0x17cc496850981c6 0x3bb478985112052 0x1d9c2768f8f0976)) (q (w 0x72c84686048a3f 0xcec2e68a910a3e 0x9413b897d0b7e 0x29dc3d88a4708f6) (w 0x9de5048a591546 0x147e6fd8eb70cc1 0x1d9c78990f72052 0x4942768f8f0976))) (q (q (w 0xac440090408be7 0x3bfc7ea806b11f6 0x84c3428a251a6a 0x407c81847738592) (w 0x45c40089e91f4e 0xcec3028d6f11ba 0x17cc4be81cb0b7e 0x9416487731522)) (q (w 0x1a1423d8a2b1536 0x2a141098aa3148e 0x29645ac82771412 0xdec84f427794ee) (w 0x2df474385b10b76 0x149c342847b1016 0x2e0c4d491728be7 0x137442d8d77112a))))) (q (q (q (q (w 0x149c07b89cf1776 0x279469480128ee7 0x38040e1885f083a 0x17fa3bfc1250b5a) (w 0x3a3412d478b961e 0x2ac009855302c6 0x70c42f841d0e96 0x16b4700877f037e)) (q (w 0x1dcc1888f9b0f16 0xce42f981cf1296 0x2a4436e87bd065e 0x11ec5158a9b004a) (w 0x291c29380f70d0a 0x1ee45f445f3824a 0x12c8b98d43044e 0x22544878b830b62))) (q (q (w 0x216c2ff8d7710c2 0x11ec4e78bbb09ba 0x12e29380f70d0a 0xdec26b8be3077d) (w 0x3dc7cd8b5b111e 0xc7a3b9c313062e 0x1dca18fcfe714fe 0x1dce29385b10b76)) (q (w 0x23442588af506d9 0x38742ff8b2b06f6 0x11ec02583170ee6 0xc7c29380f70d0a) (w 0x25f40ee85f28097 0x13b402586470b9a 0x291c5158a9b004a 0x12e50486290f1a)))) (q (q (q (w 0x12c1b6c3251509 0x29dc13b80f70a4e 0x40a2025ca471546 0x3e3c02d87a50f5e) (w 0x16e3c184ed0976 0x27cc2d6831120d1 0x149c1928a850c1a 0x72c02d8a5901ee)) (q (w 0x2aac5908d4912fa 0x943c689d70096 0x2a8c523847b12be 0x268c4c4404b94ee) (w 0x3e3c25d83df0ed2 0x16aa02dc76509da 0x282213bc9890cc2 0x320456c90011fae))) (q (q (w 0x28ac54d8a9115fe 0xf7e3bb8a4708f6 0x43dc22f80ef1b81 0xc6c09283df0ece) (w 0x24ac57a89371002 0x29dc554895f174a 0xf7e2768f8f0976 0x2a122d5c1cb13f9)) (q (w 0xf7c3b085f396aa 0x24cc48986b50d0a 0x2aa42d5897d174a 0x257c53b8a4708f6) (w 0x2964293888487bf 0x2aa44af83df0b57 0x196a1efca4714ee 0x370479480ef0b5a)))))))) (q (q (q (q (q (q (q (w 0xc6c012876900b6 0x3e3c25d87651552 0x3b3c4be81cb09da 0xa5a02dc95f14ee) (w 0x16c13b860d8212 0x13b47c784bb0ec2 0x2aa423d895f0be6 0xf7c5558a4714ee)) (q (w 0x12c55489d70b56 0x29dc551895f148e 0x34d46358fa68097 0x1ca02dca090592) (w 0x41647ea90eb206a 0x282407880f50452 0x263c548821300b6 0x2a146a38aab1312))) (q (q (w 0x12ec01e803f0832 0xf6c5518a5916b2 0x350c2148712807f 0x2e44412890d02fe) (w 0xeac0a3903f11f6 0x16c42dd8377037e 0x1b7433684ed0b5a 0x2c3c3024073824a)) (q (w 0xc0a039c07302ff 0x2ca448687152072 0x2e4401b88691002 0x40fc0b388fb11e6) (w 0xddc0df83ab01c2 0x13b42d685bb0bf6 0x3dc5158a9b004a 0x1b7433687bd065e)))) (q (q (q (w 0x252c2e6897d024a 0x154c3d64037839e 0x358400981bf0f0a 0xc4435586c1083a) (w 0x243417090390e26 0x43401b908110a6 0x73c4a58e490102 0x4940ee82d300e6)) (q (w 0x25f419783390666 0x37416485cd0f7a 0x28ac012805b1412 0x3dc263878d07b6) (w 0xde36e866d12be 0x1ce50485cd12f9 0x83c16e40e1824a 0xb242348f4f04d6))) (q (q (w 0x9ae36e866d0f7a 0x24fc1fd88f52281 0x1df44d587bb0722 0x283a13bc5450b62) (w 0x3d3c13590390bfa 0x1ef44be82d304ee 0x16c5048a850b9a 0x11dc240894b0102)) (q (w 0x1b7401b846b08e2 0x14e45158a9b004a 0xde336895f01ee 0x27cc18889d305c1) (w 0xb241148e19150a 0x3dc26380251412 0x29dc6a4897d0396 0x2a8c54880371556))))) (q (q (q (q (w 0x29dc02589d7007e 0xddc4be403792be 0x16e27685ad0b7e 0x43dc39f8e2f1355) (w 0x7cc29c812505a6 0x21bc4be426b8102 0x236456e894b04d6 0x216442d8af511d6)) (q (w 0x28241648fa710a6 0x84c4af8a2b004a 0x3e9a135c3db00b6 0x351c13542778592) (w 0x2a8c3d882a3150a 0xfc07b84c70a72 0x1d9c4af8a7713ae 0x12c01b855d078e))) (q (q (w 0x10bc2168bce807f 0x24ec4d585f51322 0x2aac59088ad018e 0x1e3401b83c7007e) (w 0x1fe201bc04b0a72 0x2bd4806805b0756 0x2e9436e892b1722 0x265201fc66d07b6)) (q (w 0x16a43cb87c5083a 0xf2449b8d4d063a 0x218447988531002 0xf452c8c47139e) (w 0x944748a09150a 0x19b418d85391456 0x2a444eb803f1556 0x17ca01fcaa312be)))) (q (q (q (w 0x9ae55185390546 0x24ec4d58a010641 0xf1c4eb826b115a 0xdc554831b007e) (w 0x2a8c4af804b0a72 0x179405f403794ee 0x25f45c8912e807f 0x1ef43cb833b1256)) (q (w 0x2aac36e87771412 0x2aa40128a911302 0x12e523868505ca 0x1834792817b130d) (w 0x281458b8a5901de 0x2004504831b0a6e 0x23a43cb8a85126e 0x12c25c8aab0eee))) (q (q (w 0xb94554831b13ae 0xdc4af8aa3004a 0x2fe3ed88ce8097 0x24dc4008a051411) (w 0x2aa405f8aab0782 0xc452c82e503ee 0xde4af80370096 0x70c542834d198d)) (q (w 0xeac4f2874b12c2 0x2a44523850f0a22 0x4942768f8f0976 0xe6c542404b83ba) (w 0x5ee2cc829b09c2 0x31bc0a28cc71fc1 0x1a7c31a874b0622 0x7746b085110096)))))) (q (q (q (q (q (w 0x3e3c25d8037024a 0xdc4396404b89da 0x1cec5738c730a1e 0x110c36186351312) (w 0x416454285a10c1a 0x12c4be833b1f92 0x45344eb817b1356 0xdc4af87df16b2)) (q (w 0x12ec3d88a911412 0x12e2768a591f1e 0x5146c390d51cd5 0x18343b08f1b2222) (w 0x289458b8a8501de 0x25f409281dd13ae 0x24ac4008af5159e 0x2aa418d8ba5126e))) (q (q (w 0x296425d8f8f0096 0x282453b895f09da 0xebc5a8404b9522 0xdec39c8bab0c9e) (w 0x2e0c26b8bf30706 0x273c43088f310b6 0x149c07b82c909ba 0x50409a8b4a82f7)) (q (w 0xa9c10e8365001a 0x2594396870904a2 0x10cc216874b0eaa 0x290c6638fa51006) (w 0x1f7c06e84430d86 0x4d418d8aa8826b 0x19cc542817b0622 0x131c4eb83890452)))) (q (q (q (w 0x2a6c01287b10096 0x29dc523803712be 0x117a025ca911412 0x1d846e080ef13a6) (w 0x3e3c3b484bb004a 0x63c554831b09da 0x3b3c4be81cb006e 0x3a6209ac95f14ee)) (q (w 0x41641d590eb021e 0x8a409a8a8512c2 0x63c554831b13ae 0xdc4af84ed1f1e) (w 0x1d945048a91148e 0x2aa209ac04b1556 0x5ec188831b1cd2 0x38641148673150a))) (q (q (w 0x4d452c80f713ae 0x94548804b1556 0x291c01b895f1536 0x147a025ca0914ee) (w 0x13b47c784bb1eea 0x2dac0b88922826b 0xcec0d482ef10c2 0x16b44be83790396)) (q (w 0x1b2c6be810f18de 0x4d41e68f130c6a 0x40bc55586a1150a 0x3e3c0c789150836) (w 0x13b452c8b590976 0xb24523803712be 0xd7c1b641358ece 0x4d426380f70a4e))))) (q (q (q (q (w 0x291c01b895f0fbe 0x106c3068508826b 0x12ec2768f8f205e 0x2240438a808283) (w 0x4f421c8bb0810f 0x7cc24c80d30e5a 0x1c40438c3c8113 0x5c4044894a82e3)) (q (w 0x60404281490296 0x20f45158a9b12d6 0x40c442d882310b2 0x279c55587d90636) (w 0x2160e582c90426 0x1d0c3db8b330679 0x4c04280ef1b82 0x3b3c78e80e512fa))) (q (q (w 0x2aac3ec86ef099a 0x504542821313ce 0x9427684bb1f1e 0xb2453b803712be) (w 0x4d455485ab1552 0x257c504804b13ae 0xca2025ca77148e 0x3ce44e740859eea)) (q (w 0x29644af831b1412 0x7dc01b87e3002e 0x2aa44c08aab0eee 0x25e2044c04b05ca) (w 0x175c09281e521ee 0x4d60fb82e50a6e 0x4c3e185ad22c5 0x43c32a821f0db6)))) (q (q (q (w 0xcec17682ef0442 0x2aac3bb813512fa 0x2bd4313862f0d12 0x9944298a85159a) (w 0xb243b389d7139e 0xc6c52c8a090112 0x1f8c5548cb3002e 0x12c29b82e503ee)) (q (w 0x5e523803712be 0x3dd419d82d312f9 0x2a1482c829b1f92 0x282400b895f007a) (w 0x43c0e2897c8097 0x42fc7e490eb0676 0x214c7328acd0aa6 0xaa415389cf0f0a))) (q (q (w 0x420c73683111be6 0x1b0c0ff87310e52 0x21b4542868f0886 0x1f7c0258a5901ee) (w 0x2aac00b803712be 0x12e4eb8a091522 0x200401e89cf14b1 0x2e945128937150a)) (q (w 0x28240258aa90636 0x275c548801712be 0x1fba025caab14ee 0x137c443833111e6) (w 0xc6c35c86bb1f92 0x2aa422690590cce 0x3b3c0c78a8512fa 0xdc4af84c7007a))))))) (q (q (q (q (w 0x226164801707b6 0x87209ac1ab03fd 0x249457786a50066 0x43c11b8e131356) (w 0x2b347e490eb065e 0x4d45548a0510a6 0x3dc70c8a850d1e 0x1f64504808914b2)) (q (w 0xdc4af89d70096 0x12e54880170a72 0x1a94577807f13c1 0x18cc6f840898d1e) (w 0x49487b8b351be6 0x4d62ae87670a72 0x12ec3af84191459 0xd6a0a4c55d137a))) (q (q (w 0xbbc110810f17f6 0x9dc4298acd05da 0x29641af80f7150a 0x39e455487df0292) (w 0x257c50482c90676 0x25f43b3868d0a72 0xf1c555805b026a 0x12c4eb8a7707b6)) (q (w 0x1fda0a4c037002e 0x2a6449d87571be6 0xf1c0a4814b91c6 0x14e401b804b0d1a) (w 0x3864504404b802e 0x26ac0369181150a 0x7dc7e387e31966 0x296407b8539006e)))) (q (q (q (w 0x257c00b804b0062 0xdc24d8d131522 0x28b2018c0170096 0xc42ae892706ba) (w 0x5c29c804b0936 0x16fc5264017806e 0x1c415b830a8063 0xcac09f826e806f)) (q (w 0xeda0a4c19d0097 0x350405581490776 0x6fc0aa80371296 0x1e2c19785ad0386) (w 0x19ac0128a090f7a 0x5c0f486dd08f6 0x2a8c53b8aab01c2 0x2a444eb8a470a32))) (w 0x293 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072801),(1,21103786612797236257140692157595197488),(2,51509734987502575441508606129801043986),(3,26586994084655733492965369702202548241),(4,9334953287748799856712),(5,2150148362716445149295238034014212),(8,42374010710993315879635935133087015057),(9,14631420108),(10,2509133319543287945632605112731230810760413321),(11,118207969951797),(12,119860593524871),(13,1153054010859307221),(14,633901471333094497890808266959),(15,52),(17,67963434172371949241304661630266810386),(18,118205553811509),(19,59156649663194098976360092661241380869),(20,34714098371530974360876913147404806476809793323014),(22,110510717608056),(23,66498889919009148548333701),(24,314470019017608721975933853727),(27,314470925933356871582451310609),(30,15369674953),(31,9408807865321276768328),(32,11602052036812193182577634497638061032813799637012),(34,132506252402845),(35,74357018548593358036713543),(36,628947897750361596845895303334),(37,5132043906534888269607284902076446),(38,9335079439119793856599),(39,767548819398283230912360726549),(40,2576128492271788788931211150401568),(41,51852216190533063587883237672305483752684866859021193099556952485112167930704549348786193),(42,4868318109604165922084120947654791),(43,8377209640306520280664074363527190),(44,7969930299079092658311),(45,64987068286962637006954568),(46,113260906021007),(48,17114497145),(50,16107044936),(53,89464348038160787060326407),(54,40),(57,391227440236680472423964254249),(59,61964864567030737729060999),(62,77680900222019817689981061),(66,9335137985919043608696),(67,17613609726801645126155907480527446029),(68,76775681912126303471509705),(69,117112150016204),(71,95118360191109),(76,4462640200925449885942090529144952),(78,515044717463179285298995593348),(79,389300641935207681905832873525591345864708),(81,10805313566),(83,594278926082371301625245606023),(84,4868335443787030466444542472159367),(89,520010609877152226476819235011253307211807),(91,347129557320011837441339113889681342857350),(92,40878446666613352337753491002952319111),(93,38085074311363110877102110),(95,1148541614467653792),(96,77077876473534115690569885),(97,72543408287077706507665553),(98,549710667148427718203127546004),(99,140204712976573),(100,4320663338536144873755187755516024),(102,1080989819751538889),(106,8993669139),(107,106389641527147772424486943),(108,38386863175029333871370295),(109,10404368998033204142103),(110,139104663568484),(111,66800715491499987898040456),(112,4361091961064795826297234403008553),(113,69823915677937673894011027),(114,1153061708313092311),(115,1085494519158989007),(116,1466523),(117,116010960257179),(125,5172623588276254949805232859185309),(126,3099179116718851145732),(129,66498779107938667360051345),(133,67405731970261601278369925),(134,116558702747783),(137,129660504112334830194294803),(142,29964084410450290624274734428778812914859222835208),(148,4624703864185918933741988657569812),(149,121510330744989),(150,117658348609669),(151,8322211925),(152,17114521721),(154,8892371093252916633720),(157,1148548762098712766),(160,8892371100950437994616),(164,42207857213996081289626279063254401077),(165,5172611206156332417705326904131704),(166,2150128559605231334346751075393563),(167,4990007617579657207836815506710601),(168,1130522268155822230),(173,77077913299467169254580344),(175,139100771573907),(178,14610384314609596538926),(179,9798992004),(180,572005537026596895),(181,23204014896510702077882097650630194835499221426296),(191,21103786600415720133422095515322228768),(194,67102393467518591308046478),(197,990887036314665105),(201,8228180198765087563912),(203,8523395679382683246727),(204,544759510679549845812714553484),(209,11437229052819035906075),(212,232751467765222564116929134614),(214,67405731857672160349945996),(215,62870636590030026458628232),(218,71939646448099337735315495),(219,552178082938475752425625084044),(224,8191151593282797183118),(234,544757999522153730336105742449),(236,77379554463061318959358109),(240,66497893664223128965972104),(241,39881403965418964260411043342315602065),(243,8892253978219175354504),(246,8523409192930679971997),(247,633902377990565719615758114961),(248,9445746380120866013341),(252,1085491220020134033),(253,9445746396616225054880),(254,1026886692785168425),(255,1139543212245459132),(256,38091780385587971747457608859307510148510251319316),(257,77380661380308926490812592),(258,34714633822169376651974338519127311924646327222280),(259,8707894651364685938852),(260,9718804788957442277837600727195366557589200213032589822084498768338845712),(261,140202162643103),(266,13134536689678197006341),(267,1004415980292759672),(268,8265145769249180598430),(270,11544076420),(274,4739243232086026291824411923596831229741441032),(277,74356907868126720044556438),(278,28226666637072000750229735318814877604840821153842),(279,7969930299079091871753),(281,11678310534),(282,255046176753645897292802596905),(284,8449581680390233628820),(287,9335137994716411928752),(288,314470925933343347038734303240),(295,37480611392548597035008028),(298,5172618635912188359347474317852807),(299,633901773564567412648008982648),(300,7933005284632152948881),(301,12483674284),(303,9445881507353623863456),(305,13577312605488242360365),(307,15385147558008279416877),(308,232759326963785807757710794759),(310,11879620740),(311,42041703677374488687321789091235897374),(313,3657466509564386253091740805359641346506563602),(314,69823915664418627398992007),(315,11363649243207575085076),(316,11437373171306787676191),(317,77380107959970117470109856),(321,15237506058024617926694),(323,33854018585804027250221100),(324,38085074311364760010285086),(325,1139542655241158743),(326,7464659632430172956683038963916841),(327,1013427027905683604),(328,557138004968402303043056615544),(329,1139543211171373213),(330,9445746397715736731805),(331,8449581681490282053765),(332,8458022326779689468425633375100969),(334,70126220946839223790018693),(335,1148550411634647231),(336,609136323133382041685091147919),(337,76775645023141755679858889),(338,67103500272163014149587092),(348,4650048415742175479030548151321317002521018453),(351,72845455265533977341075596),(355,42540285934638239735802494555430191254),(357,69823583618528295586603128),(358,1135023662383767645),(359,15385156547615750807578),(360,767554863178799545422083964932),(361,118211393167519),(362,990895282651799685),(363,11363649242107861958661),(364,5132043905929502882983596273049630),(370,16980386007),(372,2109598406346506581414622848909320),(378,68915745150309656871477289),(380,419248647505930095806747381927993737068585),(381,343040685466027991642178910073360972128392),(382,123709689569481),(383,972895730904850567),(384,1139536064412590180),(387,15385134050509878386741),(388,5192853998655858991077697386668178),(390,9445881518899099820187),(391,75565944255605904046964895),(399,314470925711887846411140980777),(400,68913383944546372064550953),(401,936859235224002702),(402,30528623955072463600427028),(404,139104395952301),(406,594276206479018638505562841208),(410,1720444883153936415),(414,17114325164),(415,9076883578784258318534),(416,12819202207),(418,3579060206902842753046),(420,631416521322206814367288270989),(421,76775681939149551442665663),(426,1835104),(429,5152341173534668555024111376777366),(430,72846304000439192561197189),(431,9445872508951670333652),(433,38386641791581349694816287),(435,38387564200847579160420425),(436,262473514794756239832910438404),(437,983027757818553239522601254916),(439,30226798351064124178899015),(441,67102393539577285327405201),(442,116008275722372),(446,31133566376633007601950749),(450,20741554862911310952776803763145071690522204413890618173276204),(451,9445872508401713111253),(452,314467903544966815519147991081),(453,30225949719762040749342724),(454,11953940570859454898180),(455,1148550411231764639),(457,6267574083974059259697620790468649),(458,270885868099081109402000475304615513292841),(463,1031444175261311109),(465,140204578291884),(466,972863841242325125),(467,7564070381167729320071),(468,1026937276964839556),(476,312069148069782775421019825514267179038937391992815620),(477,12685000861),(478,9445881515601102069975),(479,54504960150234700260387877024921362500),(480,14020097521897116704797),(487,999917878962151559),(488,16980091054),(489,77380661402821424854696095),(490,609136625549371947772553003141),(491,8117526771865392226449),(492,13577312601638340780073),(494,9335137992516650139768),(500,1029997548003702126206439948295),(502,309517654397539374763381858321),(503,9408852909568518979797),(504,12483698833),(505,609136927743874817037295599753),(506,544758907139085357161963921540),(508,77077323008157661598580856),(510,15385147560757058314260),(512,64382863906313925882445969),(514,633901470742785173434417144009),(515,15053020595190753755202),(517,117107988775046),(518,1080984321119551632),(519,106389641527147773028442129),(520,52291945363579514813087760),(521,8458299659199629940526130424881193),(522,15237433991633413251142),(523,124826276843654475745517590),(527,7464808181607777688554819541139497),(528,940940819941250607205258559565),(543,604186074244249557507080036548),(545,139104396026033),(546,13577312602189103489072),(547,1720444885033271343),(548,12617969311018801291286),(550,3984960646211910934569),(551,52291945368091361583186053),(552,124826276857160326758129737),(553,1022572628404580881875769827342),(557,1148550411634450633),(558,9298167940976811319452),(559,1387174659954745364),(567,812120101421584150095326658628),(570,539068416266718458408634578121970246172713),(584,257522661627091298389806456873),(593,6247289199093316013143160040685588),(595,8376907544552654404374836162322487),(596,1080987069898621072),(597,1148553161084747948),(604,1148549861878800599),(610,1148541610709139598),(612,16174760113),(614,140203907670193),(617,314470925711955414151191838752),(620,99135754568062822179741766),(623,11437229051169969790983),(625,990910679573102740),(629,9261364524272049627284),(632,106390084321065885277790281),(633,21104030014093996422269803700605632556),(634,309071608233917839066560810585508399901809738808180740),(639,33615942775718235544610121124229751718698532847657),(642,42540285934638239994079430685012394134),(643,2720993120856038376058605270695764257680728198),(645,567611260880941893578702492884932848320581),(646,8523395679932774531204),(647,999917878962077846),(650,77380587633871626241040558),(656,99135754568063921825587208),(657,391859901724794909),(658,124825059259460919339827231),(661,4665503919507254166315983365726358),(662,1139543212379906256),(663,633893310419688775145080750239),(664,77077544414117043620905126),(666,9408947495606255083677),(675,540419576098433886984191124404908700254212),(676,12544213862120780636180),(677,1148557009576927463),(678,6896353541092103813877025575870484),(680,77077913371533560258347208),(682,48060594305458320926867576),(683,66498853138132982180323448),(685,140204712960191),(686,127008023060627),(687,633901470742758149637293736092),(689,1148557009576845532),(693,1085494517682479270),(695,1139544862318362798),(697,76472675441731484377055377),(701,7674705809613712924814),(703,2515281262251981731506388558430236),(705,1013427578130604118),(706,1080987620459790493),(707,77380661434354321445208199),(713,882795697455374469),(715,990878240020267069),(719,1139542661952815261),(721,631425893449112178297476407508),(722,540424893010434364458247192645979915853830),(723,62569216823395208158838919),(724,1711436584052023349),(734,106389051208817216559063071),(736,103367843513966311968006217),(740,633901773675207330398156882065),(741,2555846082063747991168796903096350),(742,314470925933356861686712442911),(743,77379997225455333127299232),(746,1139527817203277981),(748,2854841154172281938007876078684444402661327008),(749,61964864562526038858539128),(753,73752592523262044147015828),(755,8523395679932774604932),(757,77076658808251026444042385),(760,1071984270166769830),(769,500950148459646026404114794812494722703377),(774,1031443076353794181),(776,66498594640497929928933512),(778,1148538315798208669),(781,633893310308972276954982228088),(784,6530863560755663478926),(786,222108194734179),(790,8560248627436069617800),(792,69288483981876201850640153902001537096),(793,116011966808201),(795,9335137973273452036256),(796,9445818460256972906672),(797,9003096601389707141321),(798,2576175538829796663165456852115536),(799,1062977070777794724),(802,421971238626495623837783361260723659489286),(805,123159665344633),(806,633902075796035834801705967775),(808,8376907544552654404374835960995895),(809,9408879927867479416964),(811,8892321532763476041876),(817,11363757329598632009769),(818,108202661339699891323461673),(820,51509734982558371181429147004546760708),(823,45036287264834416225460265),(826,72543851207093859141165199),(827,314474553079768624539030429769),(829,65289779492336695667474577),(832,76473782561672966144917711),(840,40546322234122937482680104716283994244),(844,138552828133500),(845,76171219011327288455700637),(846,277332120254960645426268094510),(849,549702807765541161659186462852),(850,8892362086603686486152),(851,105016045330589),(852,9408924948468644176029),(855,633901773896676373714698035409),(856,8191322753158381486225),(858,111225787599515054718165033),(859,12617996333166656675859),(862,13429734148748914294828),(863,93997782959226897801060393),(864,37480722248663321169739820),(867,77380144857962414540718253),(868,564536929489133959621862826004),(870,13577312602188096708653),(873,968387732828618887),(874,77681601364929454737096837),(875,1135039063399170220),(876,138554371768461),(879,968384434159108228),(882,9408924948467973193888),(883,140203907473567),(884,7637807818416556556438),(885,13503521126143398363182),(886,38085258954455229361668140),(890,123709689569425),(892,9408924972111030304968),(895,9113790571682171748500),(896,140202833731759),(897,999917323836915784),(898,846815671781787608762110640150),(899,1144046262788145326),(902,314474553079750605192651513876),(903,544758907138986251032730960005),(904,1085495618804056136),(911,9076883578784056991945),(912,1148550410560331933),(913,257522661737839316826474324009),(915,633901773896676373164203671724),(923,15237582629110666403887),(925,9445818463005751959728),(926,9445881522747994726607),(930,5192928284428498142148630194397332),(935,4685909891720541708343),(948,9408875425917187055816),(951,9002997515050206601364),(952,77078356138422377825673336),(960,124825059259460919339827222),(972,37783433354946639397535773),(975,8782545833105299738314094001070109),(976,21104030006662124282079054351051431972),(977,345764107516461582118808967110381446242440),(980,5192923329947150980261801287450744),(981,1153060608667254972),(987,9445881521099398504638),(990,314470019275912664308439752745),(991,945896811412547764048678862926),(994,1711436583985127484),(996,480499806122379202895107205605555138125877),(997,1153061708313116862),(998,131401304367238),(1001,9408978976266580131912),(1006,117661972242486),(1008,14020088513049064284189),(1011,1751936540138848260),(1012,67102393472023290916814995),(1013,1769950938648330244),(1014,1787965337157812228),(1015,886396201694690895436865437737),(1017,1823994134176776196),(1018,1842008532686258180),(1021,37782326460230224746815508),(1022,255044061096568090691153240086),(1023,8458299659199629886465889714741289),(1024,3547445),(1026,77380661434351572666007672),(1027,1130524467044843668),(1028,2721002650424049996017439648463043023468560516),(1030,1751958533056086060),(1031,1769972931565568044),(1033,74356870952122223957688470),(1036,14093884498192760496175),(1038,17946687563786840534433245854643429417),(1039,3350811),(1041,3514653),(1043,3514655),(1047,3318049),(1048,77077212197062438848536726),(1049,108313439240333),(1050,131957436235919),(1053,1153060609606721693),(1054,3481897),(1056,3547433),(1057,124826092160020613624643610),(1059,1783483730447679532),(1060,14499618272979467206722),(1061,1819512527466643500),(1062,1842030525603495980),(1063,968384431541878919),(1064,9445818456959310438545),(1066,240188780625143531241661005846),(1067,12618009843415648755743),(1071,8191286718314182787217),(1073,93998483759847569669636122),(1076,3547447),(1077,14942340130748496445506),(1078,314467903544966805623409025044),(1080,279807698323486957053413761044),(1083,1010191111911895880212456988738),(1084,38085074311364760144543774),(1085,1085480220675416200),(1086,3187015),(1089,1135024212408041544),(1090,562998337637621789),(1094,218259904036963),(1099,2576145825245727513670405222178824),(1100,3481929),(1101,3514697),(1103,7748474770410060284051),(1104,224307217989731),(1105,14610298737421724516418),(1106,7969709594656583590021),(1107,1878068121400131634),(1108,20937876497287303352027812375535460393),(1109,2576145827664243249198766473297964),(1110,9408879927867479810249),(1111,126035128795223068785541180),(1116,77078356133924276696440989),(1118,9445881510652964200638),(1120,3514711),(1122,1148550411634589855),(1125,9371954918371362455710),(1126,936835043887792261),(1132,3514721),(1135,131951194325124),(1139,314474552489432276835339001887),(1140,4612194980714644938793),(1141,3481957),(1144,2109625641027444592700024500305942),(1147,3481959),(1151,69288544858817991858394197531233321004),(1152,1013431426489106552),(1155,633902378027517761156409909424),(1161,3481969),(1162,77380587593325485431103688),(1165,34156139297190099395354641),(1166,309519165997544756919897989124),(1168,71947000835518941093781409164471451652),(1170,9445818460806594502829),(1171,1085494518890438791),(1172,8744729581171271843976),(1174,1031445275444158597),(1175,1026930674324283433),(1181,1148538315999994054),(1185,1013431426018943096),(1191,9445818456959310438560),(1193,314474552489441284032781590545),(1195,963886878959804444),(1196,8043744303019680432249),(1197,4103507276490550193379988303330092996650025004),(1198,8892344071105665376389),(1200,255046176163273525740431646761),(1201,8523364146483743998084),(1203,240186664045584383773675610126),(1204,123709353992325),(1208,1080985420899664029),(1209,77679387575490026620911749),(1211,77380661375804778315612350),(1213,126035128817742716189532186),(1215,9445818456959444689053),(1216,1148544363917926600),(1219,8855477608954795319428),(1220,118207634505848),(1221,72846230222470646263251077),(1222,999920074226901139),(1223,1040449725517078678),(1224,8855477605105967636676),(1225,250093207781356225952919879697),(1227,9445818456959444779153),(1228,1531277205459083332),(1229,139104395829405),(1231,4462664967283387205360403575185556),(1232,124523196739431040662667272),(1234,33853944789819433645621292),(1235,138554573168781),(1237,119860593524856),(1239,75566940564456010818404530),(1240,125359158239381),(1241,77076548127786034296701073),(1242,140204712960173),(1243,1085493419378811013),(1245,1022569605868670920266206339113),(1246,1040449725718405255),(1247,66801010639403517983391877),(1248,314470925970209835031416348720),(1249,2292152472179321684107138955509768),(1250,549702807322814793142898819192),(1251,14056855885013754511440),(1252,1144024267118796885),(1254,12581147859022191575048),(1258,2535563662182935433296210846588946),(1260,421971238626495625348940635779010127872006),(1261,26297272802364132197392413),(1262,8032775075259019681438149892390972),(1265,77681674985272013136994439),(1266,126457260597391),(1267,38388006895661207953637405),(1269,1144031967324389497),(1270,314474553079813667132507963450),(1273,631425893449103168348838592700),(1276,1396198901773951026),(1279,250093207781356225953725227025),(1280,77077544427637740054094025),(1282,11363757346091440709661),(1283,254427888556626361948802748116903133633098379780415494),(1285,9003056068993060733060),(1286,4686035992508094652447),(1288,77380144857964065217847501),(1289,9039850436711890976915),(1290,1148541615004549255),(1292,106389641527147773028917327),(1293,117104699834422),(1295,13577871053491303743536),(1296,1153045214430666959),(1297,71636972226331059244212378),(1298,38387195256940211869229097),(1299,8301940144665397461127),(1302,80273342496888),(1303,2329656650847804675006424812287432594769205158964095164447),(1304,963886881912594521),(1311,9408920467960707145885),(1312,4949482416688578074037550645952645),(1319,8117490733720443977873),(1322,626473226745220435059404144797),(1330,10920940888539839766533),(1334,1139537163924217958),(1341,123709353918621),(1343,3023159),(1344,2150098843603716459575852614696964),(1350,7305658338148367868039),(1355,657605269384102008),(1358,14610298719827592028177),(1359,123324527485173324740878398),(1360,217903744076398367667885776903),(1370,1720444885033271358),(1371,14093884498192558907423),(1372,12617996333166656921622),(1373,1040455223679312073),(1374,940937193163751225972681711689),(1375,309519165702428380786294431785),(1377,9408852908468805959840),(1378,3416421),(1379,113260906135695),(1380,3383639),(1381,1071983720276877513),(1382,3383607),(1383,14093884498192760234015),(1384,3416445),(1385,3121505),(1386,309521886043776935682948923472),(1387,314474552895283167754157989920),(1389,1153061708313116883),(1390,106389641527148872808505361),(1391,544759509646406076895413289100),(1392,115463853326531619520241686),(1393,12655038443398636167190),(1394,12617996333166656643094),(1397,11437373172956055117855),(1399,1085493418036633764),(1400,9408839395470833500310),(1401,1148536666665402527),(1402,3383679),(1403,314474553079768622890031177759),(1405,604183958513249633632395526277),(1406,3121521),(1407,314474553079782138637051363405),(1408,4685981958111478079561),(1410,119305065365576),(1412,1148557009576755388),(1413,28413151358217949831938068),(1414,76472675630905755987345438),(1416,2892087),(1417,3137889),(1418,13134545706772720951337),(1419,1387141674270367764),(1420,1148541614937571544),(1421,119303454752840),(1422,3121461),(1423,64987179143083960426365063),(1424,141295700902008),(1425,127542070749670741596469139698989565142350272045990893362857828358),(1428,3416405),(1429,240188780772721990180549558292),(1430,1139543211977023645),(1432,15827743316089871400992),(1434,8523368657784919367830),(1435,3449173),(1436,9445881522748867059900),(1439,9408920465211995185272),(1440,626471413061293559543624073380),(1442,8892303531561723658385),(1444,7010478906672380297358),(1447,314474552378733797443608436758),(1449,1148550408748392593),(1450,4612194980714175078429),(1451,9445872508951536042172),(1452,139104663568468),(1453,262470492037476332793191841836),(1455,945889557857503962288917823510),(1456,589386673542727774707744133008072867201028),(1459,9335025395928627650708),(1460,8560262140434176327816),(1461,3416373),(1462,1153060607593439420),(1464,9445872495206566863053),(1469,68010158000121807321170079),(1471,61149619874779626261293144548225712176),(1473,3514709),(1476,8120885333),(1478,1013427024684040328),(1479,123709488152735),(1480,3383655),(1481,37783101291044110716018729),(1483,345764107516461581816024105375965100703879),(1484,7305586271207541497895),(1485,7969714102104635891848),(1488,3121509),(1489,1391681012522254396),(1490,14020097521897922011165),(1492,7969898750788869718161),(1494,1085481869137510536),(1497,5152286701149998147341654684778638),(1498,66196547653035009932132484),(1503,765084727047605651275338293284),(1505,3449161),(1506,2109610787560546446077945300156424),(1508,3137847),(1509,38387896201690914952200230),(1510,15827698258648691277843),(1515,1544803399852851260),(1516,1589839396126556220),(1517,1387141674270367780),(1518,262470492369558262365773406226),(1520,557139516568425717738950090902),(1522,1139531116677685405),(1523,99136086568917154631327761),(1524,1396149973036736550),(1525,232759326963785807757710770198),(1526,89464348029142593159110694),(1527,1148536666665304223),(1531,38388006895662307465281567),(1535,12617996333166656921670),(1536,111225344864155832655675433),(1541,106389641527148872540069905),(1543,3121493),(1544,67102393593621030745907350),(1546,812122821504678280811744927752),(1548,2576175538829722858170914072797232),(1549,812122821762973238486863757380),(1551,309521886043754414385807376404),(1553,2292184664666116030829683314130976),(1554,6287858970060702717543058422087702),(1555,2292179711696774792755625400336416),(1557,95043827675928402801898306081223493289915441576509481),(1559,309519165997544756919495245870),(1561,13429734148748914237484),(1562,9408947493956786569375),(1565,8560320698775009263749),(1566,89464237222577360865640456),(1567,9076770979992178516051),(1568,66498779238544706425299091),(1570,126035128835757662777286697),(1572,15790975927630359339028),(1574,70126220906302428560302216),(1576,4868332964281059952614886513688712),(1579,66196547783641049131622548),(1580,9298113862040577310770),(1581,14020088513050473963612),(1582,9076897086833086128283),(1583,14020088513050473570349),(1584,106389051217826615441072201),(1585,279805582297442758076450619465),(1587,26296424243129542303277076),(1590,314470925970209835031416348680),(1592,123158724812887),(1595,8744747577974843482260),(1596,9445818464106941358256),(1599,9445746394416463192209),(1602,9039760383413524357277),(1604,314474553079809160784370073648),(1606,66497856833787026402869393),(1608,1153045213558153375),(1609,8523409190731657134287),(1613,1153060608063275196),(1615,1085491219550249117),(1618,172884213875445638383925584918761343156265),(1623,77380144799411771631329440),(1628,9076838540034976899143),(1630,9113547359708362563741),(1633,1035937873579024425),(1635,9445872513900143747260),(1637,309521886228293921513503588400),(1638,77380661366797576711749703),(1639,93393320049403090404974596),(1640,279805582297442755326731616278),(1641,1148541614803345624),(1642,14130597807717649653791),(1648,1013423726283423879),(1649,812120101089506725772176728081),(1650,1080989263015518249),(1651,648584324622721065),(1652,515043811359123902082040602744),(1654,1531277205459083284),(1655,1013432525396369528),(1659,9408965512753543889007),(1661,124824616379946375282081811),(1663,1139543212379906212),(1664,8560248631284561657991),(1666,12617996332616766791702),(1667,70125999554385140944257157),(1669,37782178881774034973245469),(1671,127008827703396),(1672,9002984002601855557765),(1674,1720444885033402430),(1675,1720444882952609847),(1676,11400641839687277518884),(1677,1080973869852729385),(1681,61964864639088881522802824),(1682,115461677079162465094197310),(1687,812122821762973238486863740936),(1688,103064763508823717417771046),(1690,108203546837467422882455593),(1691,1720444883154198590),(1692,123314603042287727034376258),(1693,1035953266741813289),(1694,8043721781722672668792),(1695,7932901679850289528979),(1699,125351909728297),(1700,140204712845471),(1702,1148540514956050552),(1704,35394914626682385956511679857583784068),(1708,9445881522747994783951),(1710,77380661434341676591579256),(1711,76473819329044928821534840),(1712,1004420928095117432),(1713,11437373169107428777991),(1714,62871559003799854209179781),(1715,1148557009710989502),(1716,9408924948467973095583),(1718,8191327264457543114887),(1719,13023973324872827199510),(1720,732891938021799531370334461990),(1721,1032479775865302696979031826468),(1723,106390158035981836896297033),(1726,972895730905170079),(1730,8154442782410202652792),(1731,65289927277984856847450232),(1732,1148557009576886460),(1733,9445881487010175377565),(1734,119688342168844044039979074),(1735,99139259480963673854910472),(1736,1040453574143418569),(1738,1148557009375387855),(1739,515045321926098099812703469702),(1740,103669226418631032005124134),(1742,8301958157414907936913),(1746,9408924972660920287408),(1748,1148550411634589886),(1752,59847953106111429574983815),(1756,15680200863405396246536),(1758,562167573919705870970982284226597272862724),(1760,5111771402567281864138860839272596),(1761,72845418376549429549342860),(1762,8892371093253319286929),(1766,33854018585804027250196524),(1771,102763306808175503287689289),(1772,1139532215585316984),(1776,9445818460256972906630),(1779,9445818437715709124753),(1782,9408965504507206557855),(1783,7261417109033268289162141384499241),(1785,1085487370991116408),(1790,9261373541367982907558),(1791,2941239),(1792,122408425186410819356295234),(1794,111225787599528250737033264),(1796,9076798001593969721415),(1797,12618009845614873600022),(1800,8080520668436440973452),(1801,1148538315999994006),(1802,5192923328738667914020240177209492),(1804,31133566480215799031472148),(1805,2576106208444387255837448571453462),(1807,4868352776762445137906007257776264),(1809,574473094970082798742581878982),(1810,13023869716791220813832),(1814,65289558329592586257440904),(1815,7969916788280344584325),(1818,314473646274705433077383626784),(1820,1720444885033402462),(1823,1148557009375371469),(1824,1589840495839526974),(1825,7221379655909477970148592739524681),(1826,5192923328738667914020240177209365),(1827,633898146196772226001441906808),(1829,68010268680581851062206621),(1830,981899631557910648),(1834,106389641527148872808988745),(1835,106389051217824415410790417),(1836,515044718053547161499015979150),(1838,77379554463060768935116959),(1839,549707643026093256057979797638),(1841,217903139613488559253786796037),(1846,9445818459157327061168),(1849,12618126940854452674582),(1850,594276508267553501820363112594),(1855,111225344855152483302244369),(1859,2292184663456931934276724996833312),(1860,963883583378350223),(1861,12027736545556649533446),(1862,9335178527112722612397),(1865,103366625961301252696891399),(1866,1148541614803321040),(1867,990909029500354717),(1869,1148541614803296464),(1871,140204712829085),(1872,1144037465621373086),(1875,124523196739434889154707464),(1878,37782510954695860020707388),(1879,106390158035981836896362576),(1880,9445818456959444656288),(1884,2535581006945598143872200264294441),(1885,9445881516150320652447),(1886,77380661294709194334920854),(1887,106389641527148872540086289),(1888,8120967253),(1892,9408884439714182586569),(1894,9445881521099398504670),(1896,68009641239055924328562821),(1898,2292184663456931943283924251574304),(1899,8781695141208057897161),(1902,9445881510652964102334),(1906,65289853509024612403519621),(1910,8523368657784918950023),(1913,604187282837982738961495277700),(1916,123314344747334449559576642),(1918,68009715161149554038136982),(1919,38387195256937462955900969),(1920,9445881514501254660255),(1921,9445818437715709255840),(1923,9335178530960543547549),(1924,255042247670882120309248696342),(1928,312047864918728498110835887475382331331835396293566470),(1929,9076770979996205965462),(1930,1855516035382657044),(1931,36875853429412795251048468),(1932,15348159470078624301064),(1934,9408879927867479834831),(1935,557121078272726585324201902213),(1936,128452537694571912117952529),(1937,9408852909568586023069),(1938,8449622214436684669076),(1944,972865490509791241),(1945,633902377990552182424838856854),(1946,68010268423848631332905102),(1952,4990042280206309504225031604060308),(1953,8120967255),(1956,139102651064477),(1959,2576128490155799620174094440783916),(1961,9002997515050206584980),(1967,4612235504314862706717),(1968,1139543212715376797),(1969,15089819494550180372486),(1970,126035128817741066922393660),(1973,37783433282871452972195881),(1974,512564606734553706001419346056),(1975,12027736547755672788998),(1976,232759024658503399257558917151),(1978,1139532216055480440),(1982,132506252460233),(1983,4686022490505305563183),(1984,14647097636781151133702),(1987,2535563662182935433296210846433284),(1990,631425591254555267487008948396),(1992,86321663099000),(1996,1950088878576943126),(1997,14905446626656480772125),(2000,1008928926440464542),(2001,812120101421584147895967621137),(2003,11363649242107862130708),(2005,1026935627428962436),(2006,9003096605238333579460),(2007,119687567288493311217205314),(2008,8744770122914773704864),(2011,120960574890117),(2014,1022421581635739802),(2019,132506252435657),(2020,11437445230550093045801),(2022,633902378470275641673935995000),(2023,9445818456959310438557),(2025,1031444175731146949),(2029,257522055762161382530610438152),(2030,9445881521099197178046),(2033,1080981018557595780),(2034,14610330271413866733609),(2035,11437553313092724973609),(2038,12618144953603694714902),(2039,106390158108042179981795401),(2040,10921215642752396894216),(2041,67103463518288104782012558),(2044,11363649245956354228265),(2047,1387177408666705956),(2048,14093884496543895789647),(2055,990910679572619397),(2057,8486484173537817460935),(2061,14647106643980540108804),(2069,21103604058730494755186195042805252104),(2071,1040450275608510599),(2072,11363649245956488470569),(2073,28409064391208423985656142097124633493288001970198),(2078,8781695141206178521223),(2079,108202919607636518030991401),(2081,61151911480016112704235382378603331625),(2084,15975344272682642743337),(2085,633902378470199081579782070392),(2086,2535563669436711720926666868187157),(2088,462801633149620047120925035161663618474004),(2089,72543150154257864512987270),(2092,93997782959210404992327709),(2094,5192928284126082183797983338430668),(2098,972894631259349149),(2099,107599010140684363212816420),(2103,77379554476576516424859807),(2104,2535603290470878943056944557228052),(2106,87046828413307655228211228),(2111,14093884496544566591535),(2112,124826276857168573564903465),(2117,6652910155882276769684384611631109),(2119,77380144799408472895103136),(2120,87421308928120),(2121,1148541615004549240),(2122,1013429776952729720),(2123,9408852910118408527992),(2129,1148540514217484408),(2130,9003074083390563582116),(2133,9076843046387409870887),(2140,59243748473242993550229637),(2151,65289632116567778966773893),(2153,14020097521898996146268),(2154,1135030266232430748),(2157,62871780364728738858016904),(2158,71335183677961896652873934),(2160,4503205024969083694547007855313016),(2161,1873567272162541630),(2163,1076480171736399992),(2164,8892344072205713907872),(2165,11437445226701668032534),(2167,7637744768020833730696),(2168,37480611392548597034950684),(2169,7637744766371566289032),(2171,9076784491345179041942),(2172,75864707303714712369528861),(2179,812122821504678280811744927761),(2180,15237452002731508555814),(2181,9445881522749001294014),(2183,262470492295739760873408970758),(2187,7969898751339095310469),(2189,131402243891334),(2192,1013422626704695429),(2193,2576106208444534829790038247866390),(2194,66496823744056356223737996),(2200,633902075796053850299794325710),(2201,38386973855493776128262164),(2204,309521885637935051963451965500),(2211,56826413324834500674486412),(2213,139102583947384),(2216,9039863975001919627396),(2223,8191340761509711290518),(2224,9408825870374541697174),(2225,9445746397715736666272),(2226,250085953045711798476992749576),(2230,9445881518898898518175),(2233,6896281736338437305702642129993734),(2234,106389641527147773028458513),(2236,1878069770264928316),(2237,77078245480485829578571931),(2238,111229993457173206344794153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x642d8841d0459 0xe2402084a305fe 0x29640778f910a4e 0x1e347a48be505b2) (w 0x5b454d8a2b004a 0xc7c164819d08f6 0x1b7433587bd065e 0x5c50480371296)) (q (w 0x5fa00ccaa31556 0x212c4158e0103a2 0x1ddc57f8f6b101e 0xdc19980191552) (w 0x282416487bd063e 0x28ac012819d0292 0x19ac00b816d1536 0x1b7453b8a4708f6))) (q (q (w 0x275c5488aa31556 0x29dc54889d700e6 0x3e4200ccaab1546 0xde54d80ef0a9a) (w 0x1c415b8e2522e9 0x2a14197872280e7 0x2aa459088b90e8a 0x7a43b287b11522)) (q (w 0x22645174149802e 0x21844328b2915a2 0x13c430481a11f92 0x114c5ad417188f6) (w 0xf640d281a712f6 0x43ac0d18abd0b52 0x2b4413389131f92 0x234446b88691652)))) (q (q (q (w 0x11ec0b888dd11a6 0x1b220b8c2c90452 0x2aa40a488b901de 0x2964504817182e2) (w 0x28ac01285190a66 0x2a8c33580171536 0xa5c542417b9522 0x2aa47a08b931312)) (q (w 0x2a4474f81070976 0x5c50481e90eca 0x2964293817082ff 0x275c0bd8a0902fe) (w 0x28ac01280c112fa 0x19ac53b80171536 0x645238a911546 0x40045898d768033))) (q (q (w 0x1d2c3aa85048183 0x1b0c6638d611356 0xcac4cd8be50886 0x1ac2d241718fbe) (w 0x20f43cb82db02ca 0x21945948ad10402 0x224a035c67310c2 0xdec7d182e90506)) (q (w 0x1c433987b91c02 0x30cc56a417b88fa 0x1c423e817b178a 0x26aa0bdc7770ce6) (w 0x3db40bfcd6122be 0x5ec4a582c503ce 0xccc425880d11fa 0x3dfc0358fc9065e))))) (q (q (q (q (w 0x2aa43bb8f6b0182 0xb241c48a8502e2 0x940a18a090452 0x7a43858a9b1456) (w 0x14cc52c8519002e 0x275c5238a91024a 0x1cec40982c68303 0x376409c874b0eaa)) (q (w 0x110c3618b57198e 0x2a1455487df0656 0x8a4164838917ee 0x29640c0897d1412) (w 0x5c5238a910a66 0x15ec42f418193ae 0xbfc04189e52026 0x26ac6b08d111afa))) (q (q (w 0x3d042c4859b0e82 0x25f40928557028a 0x41c25d8aa917ee 0x282411481e91e92) (w 0x107435e418f9522 0x14ac2d68d6115ae 0x20ac47e817b03a2 0xccc407884b101a)) (q (w 0x3040358fc9065e 0x2aa43bb8f6b1efe 0x940ce812502e2 0x1c2c0b68a9b1456) (w 0x2a14293822903d2 0xb240c78a590712 0x60450489d71522 0x95a035ca47002e)))) (q (q (q (w 0x25f45fb8aa90fbe 0x29641c48a8500d6 0x282411482c9031e 0x291c54880170302) (w 0x37643b8406b93ae 0xc9c17d40c19b2a 0xb140f38d4d0956 0x14cc060876503d2)) (q (w 0x281a0bdc143027e 0x18041bd83b5075e 0x226446c8fa307d6 0x218443288671652) (w 0x73423e80710ce6 0x198c108800a8303 0x237442088010492 0x137c0d381110c02))) (q (q (w 0x7340c08fc921d6 0x8a4339807108fa 0x5ec4a5400b8592 0x14642998a590016) (w 0x2a6c515802509da 0x2aa4504872112fa 0x12aa0bdc0170182 0x4844c48181889e)) (q (w 0x12ec07d8f411a9a 0x1c843b281e9020e 0x3d04261867a831f 0x35341e789aa8347) (w 0x6967c8813d03ce 0x23c0f38d4d0955 0x6940d18989026e 0x149c005894b058a)))))) (q (q (q (q (q (w 0x5ec3b4818f14b2 0x25f450480c11552 0x1ac55587650e42 0x9427681e913ae) (w 0x2a4400b8a9b1456 0x2e53b8019148e 0x6629c90650659 0x16b402d898d0dbd)) (q (w 0x24c308406b87b6 0x12044a58081011f 0x2c54360417b88d6 0x17fc13187130996) (w 0x239448684a302f6 0x1ac840885311a2 0x2f946ec89ab083a 0x5b454d80251552))) (q (q (w 0x7a407091170592 0x19b43de83390666 0x17344be82d30dba 0x14e400b8a0913ae) (w 0x322457f8e0080d7 0x19b436e82b70902 0x2ea42ed8d6082f7 0x212c0bd894b0d62)) (q (w 0x296403587771ed6 0x25f419983390032 0x19b407085cd0f7a 0x9450482c913ae) (w 0x14e400b8a9b1456 0x29dc5518aab0dba 0x2a1433781488033 0x2aa47a488b914b2)))) (q (q (q (w 0x2a8c548866d002e 0x20243488b1e80d7 0x24a428987470eae 0x4f436f87031c3e) (w 0x28fc3b280ff1f22 0x26ac00b81e9222e 0x6401f85391c26 0x38600583db1522)) (q (w 0x2bc441f85ad1661 0x39d403484c30496 0xadc24080e1028a 0x19b401280bd039a) (w 0x28fc4be81e91546 0x14e400b8a090452 0x29dc005801913ae 0x96471640e19522))) (q (q (w 0xe44070894b0102 0x5c01f8e131356 0x2c00c853907b6 0x16cc61740e19522) (w 0x39fc06b83d90c0a 0x19b40e682b70902 0x365c1de8d3c81af 0x252c046807d219e)) (q (w 0x244c46c85a901ae 0x2184432886715a2 0x43ac7c8807f0732 0x38408781271312) (w 0x28ac0128b93150a 0x28fc4be81e91546 0x14e400b8a0900d6 0x2c00c8a7713ae))))) (q (q (q (q (w 0xccc12740199522 0x1c8c512828504c2 0x95c5428eff0cce 0x2aa47a487df14b2) (w 0x5c504816d1536 0x224542406b93ae 0x296436f886d1b0e 0x445c077810701fe)) (q (w 0x1ac5fb897d024a 0xb245558a770032 0x2a444eb8a090452 0x2c29c801703d2) (w 0x84c333902a81af 0x1d646b0863b150a 0x54c69f8e5f0e92 0x213c0a28a2d00d2))) (q (q (w 0xb4c88b80d71752 0x1ac5fb897d024a 0x7a400c8a771556 0x5c50482290592) (w 0x2a44005853913ae 0x38643528a8480d7 0x14e450480ef027a 0x249437b825a81af)) (q (w 0x227c1f984c918f2 0x213c0a28a2d0986 0x384c88b89ab01ae 0x275c1ed8a91007e) (w 0x1f643b281e90a72 0x5c035815b14b2 0x60201fc0190016 0x1afc542898b0bbe)))) (q (q (q (w 0x26248758f9100fe 0xfc0878121024e 0x1d940ad872114b2 0x275c0f48a0900d6) (w 0x2c29c8a91002e 0x4443f6400b8032 0x175c2954019822e 0xcbc19d897d024a)) (q (w 0x282455186dd0f7a 0x14dc4c080451556 0x19cc00b800b03d6 0xfe5238a9113ae) (w 0x4942eb8e4b0521 0x1ef2035c1eb0a6e 0x2a8c36e833b0cda 0x2fc0228aab1412))) (q (q (w 0x25f40f58a9113ae 0x5c005803f00d6 0xfe37e825a8017 0x3e4426884ad1dd9) (w 0x16fc891406b81de 0x13c8288be8817f 0x237446988691652 0x35e23d84d30c12)) (q (w 0x3bc01b85bb0081 0xefa070c16d1536 0x20a4424887d06f6 0x35dc69b81d11056) (w 0x234c487893d0c06 0x1a1423d8839112a 0x1b3c1e689aa81ff 0xde425686430a2e))))))) (q (q (q (q (q (q (w 0x135c26885ad041a 0x2a6c012804105c6 0x14643b3801702da 0x1e34164853314b2) (w 0x4463ae800b0c4e 0x244c46c86030411 0x2194433883d1132 0x2ca40888121809e)) (q (w 0x28ac3ae80ff16d6 0x2c323801702da 0x296406b868508f6 0x9454d85190a66) (w 0x2184027411189da 0x4445428299064a 0x1464342802509da 0x14a088c53314b2))) (q (q (w 0x243448888411786 0x17fc3dc8c01122e 0x14e15b868508f6 0x21045e189130c05) (w 0x237446a88d70293 0x9bc029c94b00a6 0x2ca425180e101e6 0x2a6c515802516d6)) (q (w 0x2c3b3864702da 0x296428c868508f6 0x1e3418f82c90a66 0x2f94088832f0656) (w 0x2a8c555819d002e 0x12c4a540e18eba 0x20e444a890f0c06 0x1464342875d01c2)))) (q (q (q (w 0x5c5f28111065e 0x12e5518aab033a 0xc944a580ef05b1 0xcbc0258a85000e) (w 0x7a45518be50222 0x14cc52c8519002e 0x13c2025c19d1556 0x2af45ad40e19c82)) (q (w 0x4465948ad10b52 0xc541d584d916b5 0x13c3a387fb0a2e 0x444430889501fe) (w 0x3842d685bb0b62 0xc7c34284ed01ae 0x38616487771ed6 0x12c470087c909e1))) (q (q (w 0x2ca456888a7157a 0x3802088c7770592 0x35dc27883bf06f6 0x2284088889511a6) (w 0x203c425884d1116 0x3dac54280e10666 0x12c55487770cee 0x9427682c9063e)) (q (w 0x5c0b68a9b1456 0x11ec00587670c8e 0x296428c8aa30d0a 0x28240ce8aab0a66) (w 0x34dc23a404b94ee 0x2bd44898f81066a 0x10446888d7022e 0x239c37185ff1ade))))) (q (q (q (q (w 0x282419d80310b7e 0xc623d8a9b1456 0xc44be81250095 0x5c0b680251556) (w 0x296428c8aa314ee 0x29fc176404b8a66 0x12cc2e58a81088a 0xb8c26885490422)) (q (w 0x2a046dc40e18592 0x13c07c80f310ca 0x13c45408e24822f 0x134407082110966) (w 0x2dac342811705c6 0x16a416482671652 0x32e460040e195a2 0x210444d8917220e))) (q (q (w 0x47208bc2b7107e 0x11ec44a890f22fa 0x16a405d411d8d0a 0x83c08e8ad101c2) (w 0x45c125824d0446 0x252c02e8071056e 0x107454286270022 0x70c4d58abf1412)) (q (w 0x82c1a38aa922be 0x6740928d490bd2 0x2a6c515802509da 0x1a1453b800b0ece) (w 0x146400b81e91546 0x12c3d8853314b2 0xc92008ca4713ae 0x1cf4542859f1c8a)))) (q (q (q (w 0x2c06387d50b46 0x2ee52c801703d2 0x16f42d68e0904e5 0x219c44c88d909e2) (w 0x12cc54082ed10ca 0x134410884ad0962 0x2dac342847b05c6 0x16a416482671652)) (q (w 0x35c401140c795a2 0x2d6c20382730562 0x236427885bd0b66 0x2194433883d1132) (w 0x2fa4011c68508f6 0x31c07c80f31502 0x2b4413385a9157a 0xbba063c2c91652))) (q (q (w 0x234c2788609033e 0x386164847b10c2 0x2a042c980731295 0x134417184b3041a) (w 0xb243428a9b1456 0x8c17940738042 0x8403980f31502 0x16a455e810f1312)) (q (w 0x2b4413382b9018e 0x940708b6b1652 0x1d9c00b8a9b1456 0x296453b8a470016) (w 0x1ce55489d70592 0x643348b110b79 0xb8c258821116b6 0x6642382c909a2)))))) (q (q (q (q (q (w 0x3e04540802309bd 0x211c00c80f901e6 0x2ca45688267157a 0x182200cc2c916d6) (w 0x6446984f10342 0x940398331066e 0x11ec4eb8a9b1456 0x2aa452c8a4714ee)) (q (w 0x25f450480bb0033 0x1464299804b0022 0x7a455189d7148e 0x3c4c4b84011802e) (w 0x12ec3b381250596 0x267c3b082f48047 0x3c744b8804b89ca 0x25f447380739556))) (q (q (w 0x41c25d8aa90046 0x11ec00580251e92 0x7a45238a771546 0x275c00b80111412) (w 0x10461f84d0818f 0xa6454280dd0242 0x28ac01284ed1652 0x2c3b3816d1536)) (q (w 0x4940ce868508f6 0x28246a48aab0f1a 0x37407f4041802e 0x21840278325150a) (w 0x9427680d70082 0x191c0b68a9b1456 0x3524555819d0016 0x14a020c0171412)))) (q (q (q (w 0x2a1406e80f305b2 0x2ca414c84a300d6 0x2a6c515802516d6 0x2c3b3864702da) (w 0x4940ce82c90d0a 0x3524555831f0f1a 0x10419780171412 0xf342cf40419546)) (q (w 0x16b42f3850f005e 0xcac02088d30bfe 0x2a8c23d800b004a 0xbe092801703d2) (w 0x212c42688a10221 0x229405b4041863e 0x82c1a38755001a 0x2aac57986530bd2))) (q (q (w 0x99c03585a90082 0x28ac0128b2915a2 0xb240f486471536 0x53c09280171412) (w 0x252a020c00b0ece 0x41445283ab220e 0x13c42d685e70a1e 0x2aa4020889511a6)) (q (w 0x2a8c0058017005e 0x2ec555402f824a 0xbc4be80310032 0x5b401280c714b2) (w 0x7a45518a77148e 0x275c00b80111412 0x1dbc78989aa8033 0xbbc3b08239021e))))) (q (q (q (q (w 0x251457b8869150a 0x12ec567833b0b7e 0x2aa44be8073005f 0x3d2408384bb0046) (w 0xb2400c852714b2 0x940f480111412 0x291c0058767002e 0x4655189d714ee)) (q (w 0x6646b86db0449 0x264c4a540239d0e 0x26ac5428dc50426 0x944cd8be502e2) (w 0xc6092800b002e 0x251412282871a29 0x219443485bb107a 0xb8c826804f1796))) (q (q (w 0x1e4c355863f041a 0x2b4415c87970b52 0x1ddc1648f6b16d6 0x2fa48558d148083) (w 0x189c0208861127a 0x10638586470d12 0x2b52027c12502fd 0x13c20e89a51c02)) (q (w 0xcbc19c83331096 0x27fc54280e70082 0x28ac276807108fa 0x291c00587671536) (w 0x674008870b14ee 0x3dac52c801703a6 0x2aa43bb89d70592 0x3e447084041804a)))) (q (q (q (w 0x1a9c1a081970122 0x35844d5804f0982 0x14e0a181e6809f 0x1ae6e282c5009e) (w 0x1ac4a580411411 0x14642998a590062 0x275c53b8a470016 0x4400b87211556)) (q (w 0x3d240188a5880d7 0x3c4c6c24031802e 0x1d9c87b84bb0596 0x3e441dd81b680e7) (w 0x24c03a82bf019e 0x13c28681e70932 0x74c6e282c5074a 0x1044a5404f824a))) (q (q (w 0x1cc52c804f0a4e 0x2aac0358a090062 0x291c00580170e42 0x49400889d714ee) (w 0x11cc6c687c28063 0x10648283bf0dd6 0xf8c0ca8b6d008d 0x11042368dd91356)) (q (w 0xbbc448810f0082 0x3bc7c08f631fce 0xfa44308895127a 0x19fc1c08299064a) (w 0xb2419d85bf0426 0x28245558527150a 0x266c0608a5906be 0x13b47a487df0656)))))))) (q (q (q (q (q (q (q (w 0x191c54d8a2b004a 0x7a4385800b0ece 0x3cc41024041802e 0x2b441778fff021e) (w 0x21a44208801158a 0xcec23e8945127a 0x19fc10988e7159e 0x3944d540478592)) (q (w 0x1bbc3ec8f1d01f6 0x13e25d85330ece 0x282402780471555 0x41c2998141150a) (w 0x1c2c0058a9b004a 0x104554801703d2 0x275c008803112fa 0x1e5a023ca4714ee))) (q (q (w 0x2ca45689173209a 0x1ddc113846d127a 0xb245fb88e7159e 0x1f64377890680d7) (w 0x11ac5d64073899a 0x30f41df809100d2 0x41342de88910dca 0xfa47b1894b0622)) (q (w 0x2f6c41c889511a6 0xa6419289ff177e 0x1a2454282130702 0x2aac26680730cbe) (w 0x28ac01284ed00d6 0x7a400586471536 0x28240208aa9002e 0xc44be804714b2)))) (q (q (q (w 0x291c53b89d70022 0x3c4c4658510808f 0xbbc188810f133e 0x251449e88690ffe) (w 0x2a145558acf0676 0x12ec0a0804f0592 0x149c52c8a09020e 0x10455480470a32)) (q (w 0x2c3b3801703d2 0x444eb8a77148e 0x12a008c03112fa 0x14dc2c881070976) (w 0xc6008801703d6 0x2e3c0f683cd1285 0x223483f81648083 0x2b4418389450f2e))) (q (q (w 0x43c177886110d2 0xf342e984ad0a1e 0xb243bb86471926 0x16a45918796808f) (w 0x21a44008ad105de 0x2f2c4a2893d044e 0xcec1648777156e 0x12941ac82d48097)) (q (w 0x261c30c86172242 0x11c4a1804b0b5a 0xcec0188a591d72 0x2aa45558a0912fa) (w 0x275c17284b90082 0x2c54d8a2b004a 0x440f58537148e 0x440228aa3002e))))) (q (q (q (q (w 0xcac52a4011802e 0x3bc49481291552 0x2aac15187470c66 0x2cd40a88e751356) (w 0x49416990f717de 0x157429c8767004a 0x7a4551800b078e 0xc64eb8011002e)) (q (w 0x21a456289450165 0x43c020c2ef10c2 0x2a146a38e750426 0xa8c0b5805b0676) (w 0x14e41ed8a2b1556 0x2a8c00583c70aba 0x282416489d714ee 0x25f4008801703d2))) (q (q (w 0x40bc7c840478062 0x1f542cf8e1516da 0xcac02388ad13e6 0x4429c800b1e92) (w 0xba025c01703d2 0x945558047020e 0x2a8c29c800b0ece 0x5c50482c914ee)) (q (w 0x2aa4018897d0022 0x346413b402f8096 0x252a018c21320e2 0x2fb451682b71c5e) (w 0xc4077904d109e 0x1ab44748d731072 0x2a146a38a590426 0x24ec4d58a0120ca)))) (q (q (q (w 0x12c554802f115a 0x2a6c01281e91412 0xf1c2ae8539002e 0x275c551800b0022) (w 0x2e84833402f94ee 0x2a146a38c5b0426 0x2aa455582a30eee 0x14e401282e50972)) (q (w 0x26441bc89d71546 0x2c0178abb05fa 0x1c7476b40258022 0x37cc2c58f611936) (w 0xcac4cd835f1c46 0xf1c29c8f490fbe 0x27e41ad402f8d1a 0x8844a2856b10d2))) (q (q (w 0xf1c3b38bf7159e 0x121471140318676 0x11e3468409067e 0xb24018802f1551) (w 0x14e400b8aab1412 0x2c012813512fa 0x52a00bca770022 0xbe34683c70a72)) (q (w 0x2aec4938d071459 0x94346802f002e 0x4429c855d078e 0xa24177400b8016) (w 0x5e19d80be8023 0x961e08b1d1409 0xbe24887331795 0x16dc2b285751855)))))) (q (q (q (q (q (w 0x1bf41dd40318eee 0x14f4792404b8f96 0x16e3a184ea809f 0x1bec0cd84371355) (w 0x16c6f687cf0776 0x18541a3876309c6 0xeec0ea406b83ae 0x20e4487828c80e7)) (q (w 0x1024244861a8167 0x1f8c4bf90e0816f 0x14ec12f85d88177 0x2fe3f1849b007a) (w 0x1bc4379809904b5 0x37cc0aa86d90e56 0x1c4462b81950336 0x2402060c03d07b6))) (q (q (w 0x2dc487340c788ca 0x33e48a87290e62 0x169a06bcac91fd9 0x276450440dd878a) (w 0x13f45af82df096e 0x20045648af515ca 0xecc46e88d110d2 0x2aac2db88550c0e)) (q (w 0x29a46388a9b1456 0x291c23d85f90016 0x3c243b18a9081c3 0x28241a382c91ace) (w 0x291c2d685b912fa 0x17e40058a6918e2 0x3fe42ad8a8481cb 0x2b247ba8ae52216)))) (q (q (q (w 0x23442b187631002 0x33443038a9111ba 0x275c07087d501ca 0x4bc5548b592296) (w 0x17e40058a6918e2 0x3865518a4708f6 0x3ee5d984611d11 0x1e0435b8d171501)) (q (w 0x84478a8ac915ea 0x3fe2db82c9041e 0x34bc15a84231e9d 0x11d41b5806f049a) (w 0xbbc7f68d171fde 0x20f444c891311b2 0x216c5668ac915ea 0x3fc173885310b2))) (q (q (w 0x16dc1648685075a 0x200407f82e68223 0x16dc08885011186 0x42441188a8c81ff) (w 0xcac16a81d50ae6 0x252c2b0817712be 0x234448686031fde 0x3bc34288371126)) (q (w 0xdac037908a8223 0x216444c891308ea 0x1adc68b89d917b6 0x2b2457a82ef1fda) (w 0xeb41d98111159a 0x4bc5ac914b0756 0xb247848a910d0a 0x2aa450480ff0b6e))))) (q (q (q (q (w 0x28ac54d800b14d2 0x158409c84e2822f 0x306c7f780fb06f2 0x22644688111065e) (w 0x140445f8ac915c6 0x4bc5ac914b022e 0x3c245488685038e 0x3bc2db87b10592)) (q (w 0x17e46388a0901fe 0x2c5348aa9148e 0x214a07fca2b1536 0x2a1434b903100ae) (w 0x2a4455185b701fe 0x31c450482c91e12 0x291c2fc800b14d2 0x2c841a3880481ff))) (q (q (w 0x3c2454880ff1556 0x2aa48a58a090592 0x2c5348c71148e 0x3fe4eb80e10bf2) (w 0x3a7c55581691411 0x3fc4be81cb12be 0x29a42fc8c7101c2 0x3860058aa92296)) (q (w 0x120415b83d116fd 0x3744a580af1abe 0x28b41e58db100ce 0x3edc2f190910202) (w 0xf454286790a7e 0x2b404e40af83ba 0x11ac4a5809d9dca 0x16643028add0786)))) (q (q (q (w 0x14fc05785611eea 0x3fe2ea895f03ba 0x1a40268ce71fb5 0x19e4005914b14d2) (w 0x121c04e4111950a 0x16640e783c31296 0x257c05780ff1eea 0xcec4be85d503ba)) (q (w 0x3f3204ec53f0b6e 0x2aac59085630ec6 0xcbc1108111013a 0x43ac17782f11522) (w 0x216c566891311b2 0xb24818885310b2 0x2a8c534812f16b2 0x452c070803d150a))) (q (q (w 0x28244eb800b1552 0x1bcc26d856e813b 0x3eb43448729019e 0x13f2057c4430d86) (w 0x230c4778dbd042a 0x19fc818879f10a6 0xa4c4af80af150a 0x1ff40b48a9112fa)) (q (w 0x1c2c8a58a9b1456 0x2824523800b14d2 0x29a42db85f918e2 0x17c0b340e18016) (w 0x1bcc08082ab036a 0x15bc7db85e306ae 0x15ac0ee8f750f52 0x2b84197822112fa))))))) (q (q (q (q (q (q (w 0x2bd438882ef05e2 0x28944298a91159a 0x14fc1ed82c92062 0x2c8a5803d150a) (w 0x29a42db80e11412 0x8a447840e18016 0x39438241178592 0x2304542803d18e2)) (q (w 0x2824875886720b2 0x3a7c2a5895f1522 0x1f7c4eb80e11556 0x4bc8a58b59013a) (w 0x17e40058a691552 0x2e945698e54813b 0x1d4c15040e18af2 0x152072c7631bda))) (q (q (w 0x12fc1ba808b08ae 0x39cc3cb4055897a 0x234c4688ad11592 0x286448e411d9caa) (w 0x22bc46887c50f36 0x3e445d8ac915a2 0x146c50488571616 0x2c53485b90ae2)) (q (w 0x112c630869c8243 0x1c142808fed088e 0x2b2457a841711b2 0x15e45d2892b126a) (w 0x17e46388a471456 0x2c5348aab0b6e 0x5065eb8ab8826b 0x52e62f8afd0d69)))) (q (q (q (w 0x31b44e082430f41 0x52c7a786e3075a 0x2d3c08e8ead0aea 0x1a1423d85b70eee) (w 0x294301894a829f 0x237c41c8895121e 0x4cc08483fd0386 0x29a463880ef0202)) (q (w 0x291c34285f90016 0x103a0a8c7611546 0x1c415b81cf0046 0x3122011c68508f6) (w 0x3ebc3f680f1179a 0x12b40458aa1083a 0x3940a3825b18ba 0xb240e181bf1eda))) (q (q (w 0x56e2d685790ec6 0x1174045843b035d 0x24b427390d50a9e 0xe8457d815b0272) (w 0x189c3c685f90042 0x10ec06f415b8ec2 0x1d6c4d58fd3100e 0x3db425f80e902c2)) (q (w 0x56c84888df037e 0x1d8454d8a2b014e 0xb2462c85ad02a2 0x8c4a5878d1412) (w 0x189c3b1895f0af2 0x17e463888e9150a 0x2a8c0058a69148e 0xb041b083d281bf))))) (q (q (q (q (w 0x8c4a580df0576 0x257c2bc811d0b5a 0x1d8c4748a850c4e 0x7741648f091522) (w 0x28240a78aab068e 0x2a8c52385f918e2 0x28ac54d800b14d2 0x25405888de82b7)) (q (w 0xeec12d819b0132 0x4e441881c301ca 0xd1c0ee898d00d6 0x287c103406b820e) (w 0x244c5ed820d0476 0x13f446188bf1002 0xe6c27484ad17d6 0x1d8403585ad2146))) (q (q (w 0x11ec2b082cd020e 0x2a443138aa30d0a 0x291c50482c91e12 0x17e40058a6918e2) (w 0x8ec11e822481cb 0x21a440082f117b6 0x1dd43cb89371266 0x5ae3b182c90f9e)) (q (w 0x26620b8c97100d5 0x3e0488789dd181e 0x12bc3fd8aa101e6 0x5ac37d817114b2) (w 0x4742d685af0b6a 0x1a1423d878d01ca 0xb247848a910c4e 0x2aac1a388e9150a)))) (q (q (q (w 0x17e46388a09029e 0x2c5348aa3148e 0x3702072ca2b1536 0x1ec7a988df097e) (w 0x252c0df807502d7 0x4f408e80230b5a 0x15e43b08143026e 0x3944af8c5902b6)) (q (w 0x189c3c681dd068e 0x2aac3b188e9150a 0x28ac54d8aa3029e 0x28241648f091522) (w 0x2c5348c71148e 0x6476a40238bf2 0x1c415b81cd1d7e 0x218a00cc68508f6))) (q (q (w 0x51c5ad82790662 0xe8c0ca814b0502 0x1f3c04883590eea 0x110437d90f30f96) (w 0x952072c7630592 0xeec527819501d2 0x3a2432e86fd2236 0x1d8c0728c51158e)) (q (w 0x652072c10703d2 0xfc41ab8361061a 0x41c0f4876301ca 0x654182853081cb) (w 0x2b1c74489af0316 0x17bc62887890ab2 0x1d8c31380550326 0x28b202ac10b1f42)))))) (q (q (q (q (q (w 0x1f1c074815904aa 0xd5c1b083a3032a 0x15415d82c107e2 0x28ac0728fa10216) (w 0x291c0058a691536 0x25f43b186271412 0x2a8c4748a850ec2 0x323202ac10703d2)) (q (w 0x3a619e80e5869a 0x50c80780751de5 0x644a580e900aa 0x1d844af81e9020e) (w 0x15842ba82cd0af2 0x25f42dc811d1d5a 0x53c55587630046 0xb247848a910c4e))) (q (q (w 0x28ac4748a09150a 0x29a4638878d1536 0x291c23d85f90016 0x45c50440239546) (w 0x29a454883b100ab 0x42e55186850016 0x8e4eb80230139 0x45e52c803d0641)) (q (w 0x45c28d888512bd 0x50208ec00b14d2 0x146c55585b70eee 0x23dc1dc41418ae2) (w 0x19b4875886110ca 0x1fec07c80f311d2 0x21846b1414f8ae2 0x3ebc1b48f811eca)))) (q (q (q (w 0x146c2b887fb01f2 0x5662da85af0592 0x424409189730f99 0x45848b68c351fe6) (w 0x16b40ac841d1356 0xd1c0ee8a9b1456 0x15c43fd80ef1412 0x48e0058a690a36)) (q (w 0x88c56885a916c1 0x2ae45f588c31176 0x1a2c3138ec90246 0xb240a78a910ec6) (w 0x282454280f301f2 0xf6c54d88e90ff6 0x15c408e851b095e 0x2c53481170282))) (q (q (w 0x2d843bd8306822f 0x3e446188bb1142 0x23a47b1822301e6 0x2fac585814f1572) (w 0x146c25782c904d2 0x45c551411d8ae2 0xd1c2d687e8822f 0x146c0a0811d18b2)) (q (w 0x2a14164803d14b2 0x2a6c51588e91412 0xf6c0058a690f1a 0x1e484888df03ba) (w 0x45e551811700fe 0x2a1408ec03d14b1 0x25f41ed88e90242 0x2745518023022e))))) (q (q (q (q (w 0x2314555402393ae 0x43e208bc5ad0b6e 0x1d8c54287c70426 0x1f6437c86ef068e) (w 0x3c24548870b026a 0x31c45238a090592 0x4862fc800b14d2 0x23443ca842105f1)) (q (w 0x3daa091c92b10a6 0x112c34e8dcd0aea 0x2b2420b8e0b0a02 0x2d3c19c83330246) (w 0x1cb209ac2c90eee 0x201c1ce84351f56 0x41c30a812b1356 0x5045df8a588283))) (q (q (w 0x2a14109867f1ff2 0xd1c26687630f8e 0x1f6437386f90dde 0x4844af81351556) (w 0x2a4408b870b1456 0x291c50482c91e12 0x2c53485f918e2 0x8841978ccc8243)) (q (w 0x2b243c08aeb0a02 0x2a147fc8853159a 0x2a443ec86f90dde 0x2c53482c91e12) (w 0x5a4555414f948e 0x4844be85b9029e 0x2c5348c711412 0x19cc02a41218bf2)))) (q (q (q (w 0x17e46388a470762 0x47202ac00b14d2 0x40c43318a8511fe 0x2824875886116d6) (w 0x2a4409083db0e16 0x16e44be8117023b 0x36a20a7c00b14d2 0x56e1a3845b2146)) (q (w 0x282432381351556 0x2c5348a2b023a 0x4d60a781210e16 0x8642ac8a2312bd) (w 0xfb419e834d06a2 0x1e244a587b71d9a 0x26ac235849f0d56 0x116c6d282030e52))) (q (q (w 0x2aac3ec86ef099a 0x474504871102d2 0xf6c2fc800b14d2 0x47609a897d0242) (w 0x1a6c83281070191 0x56c55589e712be 0xb2401e878d03ba 0x3261ed87111412)) (q (w 0x1bbc3b18dfd0f6d 0x25f45678aab0fb2 0x884197856b0192 0x2bd438882f105de) (w 0x8d44298a91159a 0xf6c50482c92062 0xf454282130a32 0x29a408e851b14b2))))))))) (q (q (q (q (q (q (q (q (w 0x275c01181210016 0x45e44694023813a 0x27623d85ff18c6 0x235446b81491509) (w 0x2d64605800711ba 0x17e4638812f1552 0x29a42db8a470d0a 0xc3c4d540c98016)) (q (w 0x1eb474686cf04b6 0x189c32e874b0ea2 0x3dd438385f10d2e 0x1e8c7b6823307a2) (w 0x2aa45ac914b014e 0x77407d8a69025e 0x1aac2b08002823b 0xd843c387a70b92))) (q (q (w 0x47415683f106ae 0x2aa45ac81dd0bf2 0x2a44342847b025e 0x2a8c5348aab1602) (w 0x1a5c0244003948e 0x1eac64d874b0da2 0x115469240498a2a 0x9f40688af50f4e)) (q (w 0x3fbc87780ad11a2 0x8cc02485611eea 0xd041a6834f014e 0xc197834306a6) (w 0x17e44af80c91296 0x25f40ee89d7021e 0x452c0118a090232 0x2a440978aa916b2)))) (q (q (q (w 0x2c5348aab1602 0x246a001ca471546 0x2d0443f86ab071a 0x8401c83a10fce) (w 0x1b3c368809a8093 0x109c16786c08137 0x34bc48d825d112a 0x3c1c40383791066)) (q (w 0x1c54280490136 0x454515894b00e2 0x31c40978b590236 0x275c18f86850bf2) (w 0x6540a3819b148e 0x4644be81dd020e 0x16741958a690046 0x29e554800b2296))) (q (q (w 0x93208ec7a30ae5 0x21a442082cf0c8a 0xadc7f788dd11a6 0x28ac4a580a700e2) (w 0x1a1408d81151536 0x6540a389d7148e 0x4644be81dd020e 0xcac53480231412)) (q (w 0x2aa4005914b0b3a 0x15cc1a187a2814f 0x167408380a70186 0x77408785f90006) (w 0x8c504811912fa 0x2c554914b14d2 0x2f12001caab1546 0x1394273856106f2))))) (q (q (q (q (w 0x1d403d83748243 0x29c064895e826b 0x48425f81351296 0xc0348143027a) (w 0x25f40ee8aab0b6e 0x452c0118a090232 0x31c40978aa916b2 0x11ec2fc800b14d2)) (q (w 0x275c5238aa30d0a 0x26d48258f328007 0x158c54840a78faa 0x23ec2f586651eea) (w 0x2a14003879f1296 0x3a7c1a3895f014e 0x2a6c55186850006 0x25f40ee89d7021e))) (q (q (w 0x452c0118a090232 0x29a40978aa916b2 0x2a12001ca470016 0x26ec8188a91015e) (w 0x452c46e88d11002 0x29a40978aa916b2 0xf42064ca470016 0x4861628de70f46)) (q (w 0xec43398229005d 0x123486d402f8592 0x452c0908341010a 0xde44d04085858a) (w 0x139c32f83b11376 0x2bc25f80cf1522 0x4f402681670d86 0x1d403d80690286)))) (q (q (q (w 0x395c4a582c5010a 0x282455585b70192 0x291c0978b5903ba 0x257c2fc8a6918e2) (w 0x2c554914b0526 0x3dd475d856e8193 0x32471f86e72146 0x275c08780030fbe)) (q (w 0x8c504811912fa 0x4bc5548b592296 0x3fa001c00b14d2 0xadc0e78bed0442) (w 0x351c54285d512be 0x326005914b007a 0x70c0dd8493042d 0xab419780d11eda))) (q (q (w 0x36c41108bed17d2 0xf2c064894b014a 0x29a42db8d351522 0xf46a38a8503ba) (w 0x161a064c00b2296 0x1c6c11086ab01ba 0x33e15b848117da 0x26ac2c3843d00ed)) (q (w 0xe1c067894b0bd6 0x3245558b21068e 0x514080810911be 0x43c5518d470222) (w 0x8c08c897d03ba 0x14fc534812f16b2 0x20f44298b91159a 0x216c46c88591226)))))) (q (q (q (q (q (w 0xc01e8a852062 0x275c0058aa92296 0x1abc81e40779412 0x37cc4d887850ade) (w 0x59c1e58d010c5a 0x14fc0a281010212 0x33e1ed8711007a 0x57c7ba84c90c71)) (q (w 0x1e409e8a2d0bc6 0x33e0ee80cf00fe 0x8a43338027199d 0x1dc3ef80cf1522) (w 0x40c442c883d11d6 0xc01e8a850426 0x2aa4097914b16b2 0x4644be89d7021e))) (q (q (w 0x2c53480231412 0x36c167893c8007 0x3d3c5ad881f156a 0x3062013c119080e) (w 0xadc63680270d66 0x16dc756868500e2 0x1bc636407788f6 0x15d441580270fd6)) (q (w 0x4643038eaf03a2 0x1a1423d811b022a 0x15d43cb40cf8b6e 0x33c46987c915a2) (w 0x384756814b00ee 0x11ec2db8777063e 0x88c3bd800480ef 0x2b44125824d0052)))) (q (q (q (w 0x225443488411002 0x16d427c9107113a 0x1a1408d81150592 0x892014c2b700e2) (w 0x2a4436d87630c4e 0x395c04e8e8711ae 0x17e46388579039e 0x291c038868508f6)) (q (w 0x224c883409d856e 0x3f72067c3b11376 0x6b41ac83bb0dfa 0xe6c21f8807134e) (w 0xd1c005806b2146 0x34631381070ec2 0x395437d822511ad 0x189c068856112e2))) (q (q (w 0x257c0678a910ec6 0xadc2548029013a 0x2a6c51580bd00e2 0x1e34504811912fa) (w 0x1a1423d85f918e2 0x2a8c4748a85148e 0x3f4a014c00b14d2 0x30ec32088df02c2)) (q (w 0xe4c09d8bdb041a 0x1a145488695106a 0x23a45428761148e 0xd84799409d9546) (w 0x50c0b540cf8582 0x15e40a8809d01be 0x1e3450485f902da 0x2a8c4748a850ec2))))) (q (q (q (q (w 0x1ca04ec0a50b5a 0x33c04e895f12e2 0x6fc0e180a50156 0x17ac55185ad09f2) (w 0x43c1a380291296 0x282408c897d03ba 0x13ea039c00b14d2 0x1cd435987f510ee)) (q (w 0x2b243cb879b01ea 0x234c4688ad107fa 0x11ec75685791caa 0x24c0a181e0813b) (w 0x26cc4b884010472 0x1cc04e895f020e 0x28ac014894b0bd6 0x46c08a810f1536))) (q (q (w 0x17e46388a4703ba 0xd1c55188e9150a 0x29a4504811912fa 0x2f7420a40298016) (w 0x3ebc2788ead11a2 0x51403482e906f6 0x15c43fd80ef1f02 0xa452c8543095e)) (q (w 0x11ec34280771556 0x43c54d8a2b1546 0x77408d811513ae 0x8c504811912fa) (w 0x29a46388a470006 0x3a9a014c5f90016 0x1c41d886731376 0x24f43df407388fa)))) (q (q (q (w 0xdbc43588a71212 0x269203bc3ad09ee 0x1cdc33187951a2e 0x224c4008ad115ea) (w 0x1dc1f5889d112a 0x9a04ec7770592 0xacc15788990a42 0x2748188fdb10b2)) (q (w 0x11f4756895300e2 0x1e82013c5b700e6 0x2f2c10883390d3a 0x1bc445181b52036) (w 0xb2454d8a2b0882 0x2c53485b70e16 0xf5204eca910eee 0x3763b083a10dfe))) (q (q (w 0x3745058bb51fa5 0x1cba06fc6270ec2 0x27407d845506a6 0x2a1403b80df0de2) (w 0x195c013865f0cfe 0x2a6c51585610aea 0x25f40ee82c9021e 0x2f43bb870b0232)) (q (w 0x257c083847d1d5a 0x2a443a78a5912a6 0x31c455585b700e6 0x29a45048a470bf2) (w 0x2f6475740278016 0x31c4523847d004e 0x1ddc2fc800b14d2 0x2bd43df40279556))))))) (q (q (q (q (q (q (w 0x21ac818890910a6 0x1de16483ad00ee 0x3f4c05281571691 0x27406e8a0b02ce) (w 0x4644be810f01f6 0x1dc08385f918e2 0x2a6c38585b70eee 0x1d3c52c87611456)) (q (w 0x2c5348a471556 0x2a4434486271412 0x3760728340813b 0x345c3ca86bb0709) (w 0x2bd439b8899126e 0x40c442988591002 0x28ac03b809d150a 0x31c45238a091536))) (q (q (w 0x29a42db870b0bf2 0x1de55587770016 0xbc7bf83330245 0x1ddc2db82c91376) (w 0x2740fe807681bf 0x257c083810301ba 0x15842b285750af2 0x4644be81dd021e)) (q (w 0x9c4a5874f14b2 0x31c43858aab01be 0x29a45048a470bf2 0x345c32240278016) (w 0x21a44008af517b6 0x9c3cb89371256 0x28ac55585b70eee 0x282408d81151536)))) (q (q (q (w 0x1eda013c00b14d2 0x1b9c3ec86f90282 0x35a41dd86f7068e 0x14c4a5407783ba) (w 0x2a4434980730472 0x3aec63c85ad00ee 0x26ac6b483bb0dee 0x257c08386150cae)) (q (w 0x15842b8857914b2 0x31c452381dd1412 0x1b9c3ec85f914d2 0x101c619846e80a7) (w 0x1f9c3fa879b11fa 0x23e41088ad11136 0x40fc3318bdb11e6 0x258436d86730726))) (q (q (w 0x45c27c87cb1522 0x28ac2d685af0b6a 0x1c2c08d81151536 0x4644be83470fb2) (w 0x40c203bc00b14d2 0x1edc54287751746 0x2763ec800b0df2 0x17fc3bc87f51df1)) (q (w 0x234422f879714ca 0x26ec1c9892b106e 0x2a441d886730452 0xd1c0298077013a) (w 0x45454d8a2b004e 0x282408c897d0236 0x2c5348c71148e 0x8c4eb80290bf2))))) (q (q (q (q (w 0x41d489c40278006 0x146c2db877700a2 0x8341bc90b88053 0x2f6c26788df04b6) (w 0x2cdc05880b50286 0x24c44d58e751002 0x277420e8153126e 0x5640df81c31062)) (q (w 0x2a6c51585ad0b6a 0x1fec07784af07b6 0x146c62c91610ae2 0x2a1401e82c914b2) (w 0x2c5348aa311d2 0x28644ee40538f1a 0x3d945c188d3126a 0x1de2b8851b1332))) (q (q (w 0x109423b89c70f35 0xd1c02980770716 0x3e441680291556 0x15c444287fb1f02) (w 0x2a1401e8a590a36 0x2a6c5158aa311d2 0x46c08a89d7021e 0x282408c897d03ba)) (q (w 0xc0058a690046 0x302014c02707b6 0x28941fb8a910d36 0x41c32b8a85028a) (w 0x2c144af803d1d2e 0x15842b8857914b2 0xf6c3c681dd1412 0x2f6c68b800480a7)))) (q (q (q (w 0x21a44008af50e6e 0x14c3cb89371256 0x29a454d85b70eee 0x26aa029ca090016) (w 0x2c144af90650c2a 0xf6c2b8857914b2 0x40c4333839280ef 0x13dc88487ee813b)) (q (w 0x27442988f30d76 0x40c4622844d0c46 0xe48a3409d8452 0x24942648357043a) (w 0x3bc4d58e6d15de 0xb2462c87fb22c2 0x1f643c681dd1412 0x296434783470dce))) (q (q (w 0xf452c851b007a 0x56c548809d150a 0x14c55586e700ee 0x4644be810f022a) (w 0xa40058a691412 0x275c0118003004e 0x159c1a2886a8007 0x8e0bc8f9b0aee)) (q (w 0x244c19986cd049d 0x15ca013c8bf15c6 0x2c4033894b0462 0x109c46f89ab1236) (w 0x50c1bc803b086e 0xeb45b384e90afe 0x13f428084ad0756 0x31040cd80271c16)))))) (q (q (q (q (q (w 0x8c4af810718ae 0xc4454d8a2b0ac2 0x77452c85b70006 0x17e4638816912fa) (w 0x275c18f868508f6 0x2d645518b011522 0x291c504874f1552 0x9e555800b14d2)) (q (w 0x1417180f5049d 0xccc35b86cd1502 0x200456487811226 0x234446b8d6f10d2) (w 0xa616485b711ba 0x4e4099870f2121 0x1584011802712be 0x2a6c51580291fde))) (q (q (w 0x1d3c52c80030622 0x31c40b4897d03ba 0x11ec0058a690bf2 0x2aac551831f0d0a) (w 0x8e5238a0913ae 0x27b2013c7910061 0x3fbc56a88d101ae 0xab44e08c89004e)) (q (w 0x2d3c3f2832f06ca 0x1e343bb83150632 0xc4454d8a2b0046 0x25f40ee85b70006) (w 0x17e46388a0902d2 0x11ec0058a691556 0x275c5238aa30d0a 0x21ac22888d08047)))) (q (q (q (w 0x3e6c2bb85670c0e 0xa623d85b702f2 0x28ac16a80491295 0x2a142b08b5914b2) (w 0x270c1bc88068063 0x26c03882b71e0e 0x1c4a540399296 0x31c452382d50062)) (q (w 0x66c2fc800b14d2 0xc1888a59020e 0x2c45cc40318ac2 0x3f4c0a180fb1796) (w 0x201c02d835305ee 0x3c1c3d590f10eea 0x1c542809b0072 0x43c16485b71296))) (q (q (w 0x237c083819b18ae 0x45408d8aa90062 0xa44af8c410046 0x28ac54d8aa3063e) (w 0x5a44be856103ba 0xc442fc8c7113ae 0x28243a78a590006 0x2aac0058a69148e)) (q (w 0x37403a811c8073 0xc446f80390186 0xa44af81071882 0xc4454d8a2b0ac2) (w 0x7743a78a590006 0x17e4638816912fa 0x275c5558aa3063e 0x46c08a810f148e))))) (q (q (q (q (w 0x2c5348a090046 0xbac54f40299552 0x2f141248c1506fe 0x212c00287f300de) (w 0x244c68b86cd109a 0x21a44208af51786 0x237446888d511ae 0x1a1423d85b71fde)) (q (w 0xc608d8115063e 0x1e4401386e30c79 0xc401483150632 0x2a8c23d86850046) (w 0x291c0018a9b1456 0x29a455585f918e2 0x8e50489d70016 0xca42b783411e05))) (q (q (w 0x2d7c2398f4e804f 0x23744a28e0b1d5e 0x2a1433f879f1186 0x28ac3fe8a91015e) (w 0x257c5ac85b71536 0x291c3a78a590526 0x17e4638816912fa 0xa60058a691556)) (q (w 0xcbc296802f1521 0x2146f3848d009a 0x774555800b14d2 0x2a1433f879e805f) (w 0x395c54888dd015e 0x43c017894b00e6 0x15847ba84410052 0xa4c4af8317004e)))) (q (q (q (w 0xc4454d8b590fbe 0x1d3c52c85b70006 0x5a44be81dd148e 0x17e463889d71412) (w 0x8c0058a691556 0x25c84886a2804f 0x11042f680991356 0x2a6c515832f1e9e)) (q (w 0xf92014c19b1556 0xb8c1d6846d0056 0x2f0c5ad806f0422 0x24fc1118f871002) (w 0x2ad45e58115128a 0x15942ba8029169e 0x16dc54d8a2b0ac2 0xc6418a87770592))) (q (q (w 0xc6c4af810718ae 0x291c3a78a590622 0x17e4638816912fa 0xa60058a691556) (w 0x2f0c3df865f0a41 0x234446a8af500ae 0x1ff4038847d1d5e 0x373471a402b8b6e)) (q (w 0x20bc01581d1068a 0xce4426884b1216 0x2a6c3fe8b4f1522 0x16dc2fc8c71148e) (w 0x1efa015caab0eee 0x11f40398eaf1626 0x2e5c12d402f8b6e 0x252c06e809100ea)))))))) (q (q (q (q (w 0x1fcc0108167005e 0x28ac426884b1216 0x7742fc8c711536 0x28243a78a59020e) (w 0xc65558a69148e 0xe640c8bc91fcd 0x26401dc3410d45 0x55401884410bda)) (q (w 0x17e4620819b032a 0x29640ee810718ae 0x29a45238a090e9e 0x212c3f980211556) (w 0x6ea018ca2b1536 0x244056818d0682 0xbc4a582c51b86 0x242c018812b0882))) (q (q (w 0x45408d8039109a 0x257c014802b021e 0x1ddc18d83150632 0x8c38580271552) (w 0x1d3c4be8a5903ba 0x2a6c4eb8a0902d2 0x31c452380030622 0x2c5348aab0bf2)) (q (w 0x29c087810a8047 0xd1c851827b1ab2 0x9e005914b03ba 0x309c61182b10dd9) (w 0x16e408c81cb0ffa 0x275c342802712fa 0x158459c85f918e2 0x2d646c486ab1612)))) (q (q (w 0xc4c2208a69025e 0x282474f895f062e 0xc443d88b211aba 0x2aa4005914b0006) (w 0x291c551847b0046 0x2a4408c8054804f 0x1b9c2a589d712fa 0x2d646ae8a09004e)) (w 0x2aa40978b212296 0xc188800b14d2 0x13c0230f62 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072801),(1,65977207717941),(2,51509734987502575441508606129801043986),(3,26586994084655733492965369702202548241),(4,9334953287748799856712),(5,14429388853),(8,51510140682737276662112734594346500118),(9,14631420108),(10,2509133319543287945632605112731230810760413321),(11,314466089824173472353328816150),(12,334876235092686111687866232793448524800017),(13,1153054010859307221),(14,633901471333094497890808266959),(15,52),(17,1144024264568741941),(18,4686035991408583024669),(19,900788103248879669),(22,110510717608056),(27,6896408023450817967150560747044937),(28,314474552489409740693448286249),(29,67101729389236637372956804),(30,15369674953),(31,1148549312122667180),(32,1416251145018555534999555671417164243000352790),(34,132506252402845),(35,609139345632407532793595764934),(37,77380661335267431518019741),(39,1031448024021835924),(40,2576128492271788788931211150401568),(42,60450718663233240517910550),(44,7969930299079092658311),(45,1130524467246309524),(46,113260906021007),(48,17114497145),(50,16107044936),(53,347127895785017110528624035210917005467768),(54,40),(57,2089328377956747197193959246209041),(62,77680900222019817689981061),(67,17613609726801645126155907480527446029),(68,76775681912126303471509705),(69,117112150016204),(71,66498594847664613104951432),(76,4462640200925449885942090529144952),(79,389300641935207681905832873525591345864708),(81,10805313566),(84,4868335443787030466444542472159367),(89,1030003895786731936426280476713),(91,633898146196772221053572456568),(92,40878446666613352337753491002952319111),(93,40047557464889056429974982651913879672),(95,623994626140766117736364974240),(98,549710667148427718203127546004),(99,8302039257396532076664),(100,10160577224909034957468722407575641187225365396633486548540887740119949353),(102,1080989819751538889),(103,631421963775872411781722980497),(104,23295492565565738465082832129080570108569327697973),(106,8993669139),(108,38386863175029333871370295),(109,10404368998033204142103),(113,69823915677937673894011027),(115,1085494519158989007),(116,77077138428100542385520785),(117,116010960257179),(126,3099179116718851145732),(127,18481945452039293909536293703597002463275368163694627359367200),(133,594280736519225307722357743638),(134,116558702747783),(137,129660504112334830194294803),(148,4624703864185918933741988657569812),(149,121510330744989),(150,117658348609669),(151,8322211925),(152,17114521721),(157,1148548762098712766),(165,309521886228167803678889451561),(166,2150128559605231334346751075393563),(173,9408924972109150806136),(175,139100771573907),(178,14610384314609596538926),(179,9798992004),(184,347127895785017108715198380775628432711800),(194,67102393467518591308046478),(204,544759510679549845812714553484),(212,232751467765222564116929134614),(219,552178082938475752425625084044),(224,8191151593282797183118),(236,77379554463061318959358109),(241,39881403965418964260411043342315602065),(247,633902377990565719615758114961),(248,9445746380120866013341),(252,1085491220020134033),(253,9445746396616225054880),(255,1139543212245459132),(257,77380661380308926490812592),(266,13134536689678197006341),(270,11544076420),(274,4739243232086026291824411923596831229741441032),(277,74356907868126720044556438),(279,7969930299079091871753),(287,9335137994716411928752),(288,314470925933343347038734303240),(301,12483674284),(303,9445881507353623863456),(308,232759326963785807757710794759),(310,11879620740),(314,69823915664418627398992007),(315,11363649243207575085076),(317,77380107959970117470109856),(325,1139542655241158743),(327,1013427027905683604),(330,9445746397715736731805),(334,70126220946839223790018693),(335,1148550411634647231),(338,67103500272163014149587092),(358,1135023662383767645),(360,767554863178799545422083964932),(361,118211393167519),(362,990895282651799685),(363,11363649242107861958661),(372,2109598406346506581414622848909320),(381,343040685466027991642178910073360972128392),(382,123709689569481),(384,1139536064412590180),(387,15385134050509878386741),(388,5192853998655858991077697386668178),(401,936859235224002702),(402,30528623955072463600427028),(414,17114325164),(416,12819202207),(420,631416521322206814367288270989),(421,76775681939149551442665663),(426,1835104),(429,5152341173534668555024111376777366),(430,72846304000439192561197189),(431,9445872508951670333652),(433,38386641791581349694816287),(435,38387564200847579160420425),(441,67102393539577285327405201),(446,31133566376633007601950749),(453,30225949719762040749342724),(455,1148550411231764639),(458,270885868099081109402000475304615513292841),(463,1031444175261311109),(465,140204578291884),(466,972863841242325125),(467,7564070381167729320071),(468,1026937276964839556),(477,12685000861),(489,77380661402821424854696095),(491,8117526771865392226449),(492,13577312601638340780073),(494,9335137992516650139768),(503,9408852909568518979797),(504,12483698833),(506,544758907139085357161963921540),(508,77077323008157661598580856),(514,633901470742785173434417144009),(517,117107988775046),(518,1080984321119551632),(520,52291945363579514813087760),(521,8458299659199629940526130424881193),(527,7464808181607777688554819541139497),(548,12617969311018801291286),(550,3984960646211910934569),(559,1387174659954745364),(595,8376907544552654404374836162322487),(596,1080987069898621072),(610,1148541610709139598),(612,16174760113),(614,140203907670193),(623,11437229051169969790983),(625,990910679573102740),(633,21104030014093996422269803700605632556),(634,309071608233917839066560810585508399901809738808180740),(639,33615942775718235544610121124229751718698532847657),(643,2720993120856038376058605270695764257680728198),(645,567611260880941893578702492884932848320581),(646,8523395679932774531204),(657,391859901724794909),(658,124825059259460919339827231),(663,633893310419688775145080750239),(666,9408947495606255083677),(675,540419576098433886984191124404908700254212),(677,1148557009576927463),(680,77077913371533560258347208),(682,48060594305458320926867576),(686,127008023060627),(687,633901470742758149637293736092),(693,1085494517682479270),(705,1013427578130604118),(706,1080987620459790493),(715,990878240020267069),(722,540424893010434364458247192645979915853830),(736,103367843513966311968006217),(743,77379997225455333127299232),(746,1139527817203277981),(753,73752592523262044147015828),(757,77076658808251026444042385),(774,1031443076353794181),(784,6530863560755663478926),(786,222108194734179),(792,69288483981876201850640153902001537096),(793,116011966808201),(795,9335137973273452036256),(796,9445818460256972906672),(797,9003096601389707141321),(805,123159665344633),(806,633902075796035834801705967775),(808,8376907544552654404374835960995895),(811,8892321532763476041876),(817,11363757329598632009769),(826,72543851207093859141165199),(829,65289779492336695667474577),(832,76473782561672966144917711),(844,138552828133500),(851,105016045330589),(852,9408924948468644176029),(859,12617996333166656675859),(867,77380144857962414540718253),(873,968387732828618887),(874,77681601364929454737096837),(875,1135039063399170220),(876,138554371768461),(883,140203907473567),(884,7637807818416556556438),(890,123709689569425),(892,9408924972111030304968),(896,140202833731759),(902,314474553079750605192651513876),(904,1085495618804056136),(911,9076883578784056991945),(915,633901773896676373164203671724),(923,15237582629110666403887),(951,9002997515050206601364),(960,124825059259460919339827222),(972,37783433354946639397535773),(975,8782545833105299738314094001070109),(980,5192923329947150980261801287450744),(991,945896811412547764048678862926),(997,1153061708313116862),(998,131401304367238),(1001,9408978976266580131912),(1006,117661972242486),(1008,14020088513049064284189),(1012,67102393472023290916814995),(1015,886396201694690895436865437737),(1017,1823994134176776196),(1022,255044061096568090691153240086),(1024,3547445),(1038,17946687563786840534433245854643429417),(1041,3514653),(1043,3514655),(1047,3318049),(1049,108313439240333),(1053,1153060609606721693),(1054,3481897),(1056,3547433),(1057,124826092160020613624643610),(1059,1783483730447679532),(1060,14499618272979467206722),(1061,1819512527466643500),(1062,1842030525603495980),(1064,9445818456959310438545),(1071,8191286718314182787217),(1076,3547447),(1077,14942340130748496445506),(1080,279807698323486957053413761044),(1084,38085074311364760144543774),(1085,1085480220675416200),(1089,1135024212408041544),(1094,218259904036963),(1099,2576145825245727513670405222178824),(1100,3481929),(1105,14610298737421724516418),(1108,20937876497287303352027812375535460393),(1109,2576145827664243249198766473297964),(1118,9445881510652964200638),(1120,3514711),(1125,9371954918371362455710),(1126,936835043887792261),(1140,4612194980714644938793),(1152,1013431426489106552),(1161,3481969),(1162,77380587593325485431103688),(1168,71947000835518941093781409164471451652),(1170,9445818460806594502829),(1171,1085494518890438791),(1174,1031445275444158597),(1175,1026930674324283433),(1185,1013431426018943096),(1191,9445818456959310438560),(1195,963886878959804444),(1196,8043744303019680432249),(1197,4103507276490550193379988303330092996650025004),(1198,8892344071105665376389),(1201,8523364146483743998084),(1203,240186664045584383773675610126),(1204,123709353992325),(1208,1080985420899664029),(1209,77679387575490026620911749),(1211,77380661375804778315612350),(1215,9445818456959444689053),(1222,999920074226901139),(1223,1040449725517078678),(1227,9445818456959444779153),(1231,4462664967283387205360403575185556),(1234,33853944789819433645621292),(1237,119860593524856),(1241,77076548127786034296701073),(1243,1085493419378811013),(1245,1022569605868670920266206339113),(1246,1040449725718405255),(1247,66801010639403517983391877),(1250,549702807322814793142898819192),(1252,1144024267118796885),(1254,12581147859022191575048),(1258,2535563662182935433296210846588946),(1261,26297272802364132197392413),(1265,77681674985272013136994439),(1269,1144031967324389497),(1282,11363757346091440709661),(1285,9003056068993060733060),(1286,4686035992508094652447),(1288,77380144857964065217847501),(1289,9039850436711890976915),(1290,1148541615004549255),(1293,117104699834422),(1296,1153045214430666959),(1299,8301940144665397461127),(1302,80273342496888),(1304,963886881912594521),(1312,4949482416688578074037550645952645),(1319,8117490733720443977873),(1334,1139537163924217958),(1341,123709353918621),(1344,2150098843603716459575852614696964),(1355,657605269384102008),(1358,14610298719827592028177),(1360,217903744076398367667885776903),(1370,1720444885033271358),(1377,9408852908468805959840),(1378,3416421),(1380,3383639),(1381,1071983720276877513),(1382,3383607),(1383,14093884498192760234015),(1384,3416445),(1389,1153061708313116883),(1390,106389641527148872808505361),(1391,544759509646406076895413289100),(1397,11437373172956055117855),(1399,1085493418036633764),(1402,3383679),(1410,119305065365576),(1412,1148557009576755388),(1413,28413151358217949831938068),(1414,76472675630905755987345438),(1419,1387141674270367764),(1420,1148541614937571544),(1421,119303454752840),(1424,141295700902008),(1428,3416405),(1429,240188780772721990180549558292),(1430,1139543211977023645),(1436,9445881522748867059900),(1439,9408920465211995185272),(1442,8892303531561723658385),(1449,1148550408748392593),(1450,4612194980714175078429),(1452,139104663568468),(1453,262470492037476332793191841836),(1460,8560262140434176327816),(1461,3416373),(1469,68010158000121807321170079),(1473,3514709),(1476,8120885333),(1478,1013427024684040328),(1480,3383655),(1481,37783101291044110716018729),(1485,7969714102104635891848),(1492,7969898750788869718161),(1494,1085481869137510536),(1510,15827698258648691277843),(1517,1387141674270367780),(1520,557139516568425717738950090902),(1523,99136086568917154631327761),(1525,232759326963785807757710770198),(1535,12617996333166656921670),(1544,67102393593621030745907350),(1551,309521886043754414385807376404),(1554,6287858970060702717543058422087702),(1559,309519165997544756919495245870),(1568,66498779238544706425299091),(1574,70126220906302428560302216),(1579,66196547783641049131622548),(1580,9298113862040577310770),(1583,14020088513050473570349),(1587,26296424243129542303277076),(1590,314470925970209835031416348680),(1592,123158724812887),(1595,8744747577974843482260),(1599,9445746394416463192209),(1602,9039760383413524357277),(1608,1153045213558153375),(1615,1085491219550249117),(1618,172884213875445638383925584918761343156265),(1623,77380144799411771631329440),(1630,9113547359708362563741),(1633,1035937873579024425),(1637,309521886228293921513503588400),(1641,1148541614803345624),(1642,14130597807717649653791),(1648,1013423726283423879),(1649,812120101089506725772176728081),(1650,1080989263015518249),(1652,515043811359123902082040602744),(1654,1531277205459083284),(1655,1013432525396369528),(1659,9408965512753543889007),(1661,124824616379946375282081811),(1663,1139543212379906212),(1666,12617996332616766791702),(1669,37782178881774034973245469),(1671,127008827703396),(1672,9002984002601855557765),(1675,1720444882952609847),(1677,1080973869852729385),(1681,61964864639088881522802824),(1688,103064763508823717417771046),(1692,123314603042287727034376258),(1693,1035953266741813289),(1699,125351909728297),(1704,35394914626682385956511679857583784068),(1708,9445881522747994783951),(1713,11437373169107428777991),(1714,62871559003799854209179781),(1716,9408924948467973095583),(1718,8191327264457543114887),(1721,1032479775865302696979031826468),(1732,1148557009576886460),(1733,9445881487010175377565),(1735,99139259480963673854910472),(1736,1040453574143418569),(1739,515045321926098099812703469702),(1740,103669226418631032005124134),(1742,8301958157414907936913),(1771,102763306808175503287689289),(1776,9445818460256972906630),(1783,7261417109033268289162141384499241),(1791,2941239),(1794,111225787599528250737033264),(1797,12618009845614873600022),(1805,2576106208444387255837448571453462),(1820,1720444885033402462),(1825,7221379655909477970148592739524681),(1827,633898146196772226001441906808),(1830,981899631557910648),(1834,106389641527148872808988745),(1836,515044718053547161499015979150),(1838,77379554463060768935116959),(1841,217903139613488559253786796037),(1850,594276508267553501820363112594),(1861,12027736545556649533446),(1865,103366625961301252696891399),(1866,1148541614803321040),(1869,1148541614803296464),(1871,140204712829085),(1872,1144037465621373086),(1880,9445818456959444656288),(1884,2535581006945598143872200264294441),(1886,77380661294709194334920854),(1888,8120967253),(1892,9408884439714182586569),(1896,68009641239055924328562821),(1902,9445881510652964102334),(1906,65289853509024612403519621),(1910,8523368657784918950023),(1918,68009715161149554038136982),(1919,38387195256937462955900969),(1920,9445881514501254660255),(1924,255042247670882120309248696342),(1928,312047864918728498110835887475382331331835396293566470),(1931,36875853429412795251048468),(1932,15348159470078624301064),(1935,557121078272726585324201902213),(1936,128452537694571912117952529),(1937,9408852909568586023069),(1945,633902377990552182424838856854),(1946,68010268423848631332905102),(1953,8120967255),(1959,2576128490155799620174094440783916),(1961,9002997515050206584980),(1967,4612235504314862706717),(1969,15089819494550180372486),(1975,12027736547755672788998),(1976,232759024658503399257558917151),(1978,1139532216055480440),(1982,132506252460233),(1984,14647097636781151133702),(1990,631425591254555267487008948396),(1992,86321663099000),(1996,1950088878576943126),(2003,11363649242107862130708),(2007,119687567288493311217205314),(2008,8744770122914773704864),(2011,120960574890117),(2014,1022421581635739802),(2019,132506252435657),(2020,11437445230550093045801),(2023,9445818456959310438557),(2025,1031444175731146949),(2029,257522055762161382530610438152),(2033,1080981018557595780),(2034,14610330271413866733609),(2035,11437553313092724973609),(2040,10921215642752396894216),(2044,11363649245956354228265),(2055,990910679572619397),(2061,14647106643980540108804),(2072,11363649245956488470569),(2073,28409064391208423985656142097124633493288001970198),(2081,61151911480016112704235382378603331625),(2084,15975344272682642743337),(2086,2535563669436711720926666868187157),(2089,72543150154257864512987270),(2094,5192928284126082183797983338430668),(2098,972894631259349149),(2103,77379554476576516424859807),(2112,124826276857168573564903465),(2119,77380144799408472895103136),(2120,87421308928120),(2121,1148541615004549240),(2122,1013429776952729720),(2123,9408852910118408527992),(2129,1148540514217484408),(2130,9003074083390563582116),(2140,59243748473242993550229637),(2153,14020097521898996146268),(2158,71335183677961896652873934),(2161,1873567272162541630),(2164,8892344072205713907872),(2165,11437445226701668032534),(2179,812122821504678280811744927761),(2183,262470492295739760873408970758),(2194,66496823744056356223737996),(2200,633902075796053850299794325710),(2201,38386973855493776128262164),(2213,139102583947384),(2216,9039863975001919627396),(2223,8191340761509711290518),(2225,9445746397715736666272),(2226,250085953045711798476992749576),(2237,77078245480485829578571931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa62b0806b0599 0x2194617822305e1 0x1c415b82251996 0x26fc848402b8d0a) (w 0xac4a585eb026e 0x1f3c09d83610eea 0x1ac0b886fb0f96 0x2a8c0f48a471456)) (q (w 0xae3b183471412 0x2d6c2d282231399 0xadc174837b1f5e 0x16bc342847b00e2) (w 0xb242578aa10b6a 0x263416a89c4805f 0x6fc1d285548063 0x6c40e040498386))) (q (q (w 0x2344b981911b16 0x12409981372122 0x29642a1802f1296 0x28ac08580290056) (w 0x17e463883111536 0x7a418c83150f1a 0xc013831b12be 0x275c5238aa308f6)) (q (w 0x8c1a38a090592 0x29a42da85af0b5a 0x2754126402b8016 0x441c44e88410496) (w 0xbe3428071056e 0x1242f5812b0a85 0x13e4017894b0062 0x16b4015810f022a)))) (q (q (q (w 0x31c452383111536 0x7a42fc800b14d2 0xc013831b12be 0xd1c50489d71546) (w 0x344542402b8046 0xf5c4a584a9000e 0x158401482cd2146 0x291c18885f90016)) (q (w 0x257c0f4878d0046 0x2a8c00180270636 0x1e02014ca0913ae 0x237446888690022) (w 0x1ff454880291caa 0x17e46388a471536 0x9c18c80230f62 0x275c5348aa30006))) (q (q (w 0x67450482c90016 0x24344ad40118056 0x28ac0148a911376 0xc0138319062a) (w 0x1a1423d800b14d2 0x28245518a4713ae 0x88c00240298056 0x1c415b824d0496)) (q (w 0x25c41eb40058d0a 0xf847f2824a805f 0x2ffc267901b1502 0xbc52c84af1cc6) (w 0x144a585eb1366 0x21a44208b291592 0x395446e88d311a2 0x4408781150052))))) (q (q (q (q (w 0x2a6c51583470056 0x8c2fc8c710622 0x257c0f48319062a 0x29a400180270636) (w 0x291c4eb86850016 0x4650482c91546 0x7a40038d0f0031 0xc013831b12be)) (q (w 0x1ff454887631546 0x25f42dc8a090232 0x2c5348c710022 0x8c4eb8a470bf2) (w 0x1f3c14083a2800f 0x1d8c22086fb16b6 0x57401f87ce8033 0x28ac00c89ab0f12))) (q (q (w 0x243200cc7631536 0x240c11190430a4a 0x26ac220884916b6 0x66c04880190ab2) (w 0x41c1eb80e9032a 0x15942ba8791059a 0xc4454d8a2b0ac2 0x28240f4878d0f62)) (q (w 0x13fa00cca910b72 0x140411183ad185e 0x2b2429289131c16 0x6472a88d111ae) (w 0x4643fe80071296 0x2824008897d0b72 0x1ec42fc8c711456 0x257c18c83150046)))) (q (q (q (w 0x29a400180270636 0x275c342847b0016 0x14d2003caa3148e 0x25f41a386a9197a) (w 0x2a42008c5ad0b72 0x2d4c266894b00e6 0x85407e40199ad2 0x9dc35b8e9309fa)) (q (w 0x219c5b58ac51182 0xcbc1778f7110c2 0x133437c8365150a 0x25f408c80551522) (w 0x282416480110032 0x7a400387d900da 0x8c013831b12be 0x2c5348a4718e2))) (q (q (w 0x1e00183110bf2 0x362459c803d04f5 0x4bc590914b16b2 0x665558a691552) (w 0x18c4489878f0e35 0x2432011c86110ca 0x21e41ec86e10ca2 0x8c8758fc909f2)) (q (w 0x2a1401e8a590ae2 0xf6c54d866d1726 0xc642da85af000e 0x16dc2dc89d7056e) (w 0x1204001800b14d2 0x3814209890e8047 0x14fc01e8a851a8e 0x1c5a013c481056e)))))) (q (q (q (q (q (w 0xa63ba878f19ee 0xb6c014850b048d 0x244c67684cf209a 0x21844328b29107a) (w 0xf2c3e64029895e 0x3b2402e86550cb2 0xae3b1868b0c4e 0x351c7028d73121d)) (q (w 0x3092017ca850426 0xac01481c3021e 0x15c40118a910ec6 0x9c52c802f0a36) (w 0x2a6c4a582b70902 0x16d42d7800707b6 0xb2418c834703ba 0x2aac2dc897d13ae))) (q (q (w 0x16b40058a690b6e 0x33c69140238006 0xd1c0ee89b30692 0x5541f840298102) (w 0x1f40468d8b0322 0x77401481332122 0xa40118a088053 0xd1c00c831b12be)) (q (w 0x16e4555897d03ba 0x2c53485ad0b6e 0x2a8c00380030622 0x1c642b388aa8047) (w 0xadc2408add083e 0x20f4064402b8cf2 0x214c42c8a2d159a 0x178c7d390910202)))) (q (q (q (w 0xc2b0817d1f6e 0x23741648b5903ba 0x28243cf891711f6 0x19e454d85d512be) (w 0x4bc4eb803d150a 0x2c554914b14d2 0x3247f14031800e 0x1fcc01090911752)) (q (w 0x2f347f38d631096 0x216442d8acd107a 0x5bc0ba8fa710a6 0x20447d82c916b2) (w 0x23bc48b802b1296 0x19e4504879f11ba 0xf6c0978b0513ae 0x2a140018313062e))) (q (q (w 0x452c2ea895f007a 0x2c53480231552 0x1c5158a9b1546 0x3b941e18f74807f) (w 0x12609990910bc6 0x28b40528d5100b1 0x1245d481010212 0xfc30280ff08d6)) (q (w 0xac4a580810062 0x2d640ee80231456 0x2a4448b88ef11ba 0x2a6c3cf88fb0fde) (w 0x282418b8aa30cf2 0x2c144eb803d150a 0xc4c1ed8a69025e 0x452c00385d512be))))) (q (q (q (q (w 0xae001800b1552 0xac55583470031 0x1c00183110016 0x9a47c0401983ba) (w 0xb24257851b0e1a 0x121c46690908057 0x252c4d58ba9015a 0x41c832802718ae)) (q (w 0x211c0158a59160a 0x2aac50489d70072 0xf6c1888a9b1456 0x2c5348aa3000e) (w 0xc6418a81dd0046 0xc00c831b12be 0xf64745838a8057 0x2b2448984cf17fe))) (q (q (w 0x235c0b288911652 0x3e047b188d311a2 0x17fc31480f301f2 0x15c40178b2b04d2) (w 0x9c52c84af0a36 0xc54d8a2b0592 0x2c534800707b6 0x275c15b80190046)) (q (w 0x9e5048aa30902 0xe9c0658f91036d 0xa485180930926 0xac013894b0102) (w 0x77400c831b12be 0x6600380030622 0xcec00b81730351 0x10200bc2c90232)))) (q (q (q (w 0x282416481190676 0x2aac4eb8d470426 0x8c5348aa31456 0xf4542801912fa) (w 0x1c0058aa92296 0x1194191894a804f 0x23746ac8add08ae 0x351c226879f1522)) (q (w 0x1aac1388a0913ae 0x257c3d487270ac2 0x1e0c3ea8b091b12 0xf454280271d3e) (w 0x4bc8a58b59160a 0xc1888a9b1552 0x29a4551800707b6 0x2822013c0230016))) (q (q (w 0x29a45558029941a 0x9c00c897d0016 0x65402d917a8057 0x1b6c220812b1356) (w 0x1d8c3d887132086 0x12d4281402f9522 0x242c0178d391ede 0x2bac426832f1122)) (q (w 0x22ec48780b309be 0x1ab45c9841310c2 0x41c8328a851a8e 0x2a6c515853f007a) (w 0x2a8c00383db0622 0x7a418c83150046 0xc013831b12be 0x25f408c82c90056))))))) (q (q (q (q (q (q (w 0x275c0058a690032 0x2c2c8268bea8057 0x12bc28d8571005f 0xb2408c802b14b2) (w 0xc0058a691536 0x9c00c897d0046 0x53200cca0913ae 0x6a44b384790142)) (q (w 0x46419d8317002e 0x7cc4be895f1296 0x28ac0e381dd03d2 0x1f7c3d484411536) (w 0xc441ed8b050032 0x2d648a580070006 0x2aac2db812f1552 0x5e164800b14d2))) (q (q (w 0x3bfc3928c4d1521 0x1e1c156802d0d02 0x2a1431b836502be 0x452c3d4848503fe) (w 0xdf454840238016 0x8c197834f0c72 0x2a14005914b0f52 0x40cc177402383fe)) (q (w 0x25f408c833b0396 0x2c143ef8b590046 0x7fc54283db025e 0xc18880071552) (w 0x29a455585b70032 0x5c4eb82c90016 0x41c02d883a802f 0x5c50440238b3a)))) (q (q (q (w 0x4bc582802312be 0x1f7c00383db14d2 0x2aa4005914b0032 0x2a442268a08802f) (w 0x5c6c4854b0d56 0x2d640ff8a8513ae 0x2c5348aa9025e 0x6400380030622)) (q (w 0x1fbc6ff90ea802f 0x25141108f988047 0x8c54887bf0ad6 0x9e22082c90e16) (w 0x139c38f83f70695 0x1d443a487590db2 0x12fc07681910dd2 0x43c0a2802d02a6))) (q (q (w 0x2a1462b89ab004e 0x14fc01e810720ca 0xb5a013caab03d2 0x22dc23c89a51002) (w 0x33b45958c1f2036 0x9a40e88f812266 0x12bc28d857100a2 0x28ac0ce802714b2)) (q (w 0x6438580070622 0x16dc18d895f0f1a 0x242c42382c90eee 0xe4425882f109a) (w 0x2c5348aab13ae 0x5c18a8a9b0632 0x335456740278006 0x29a4013897d0676))))) (q (q (q (q (w 0x282455580170016 0x1b9c0958656804f 0x4ac63b402b9ad2 0x13347c687290406) (w 0x8c54887110dde 0x2a14015897d0232 0xf6c534803d020e 0x7a43ec8a0900da)) (q (w 0x18ec54240238016 0x2a441e988a92146 0x32f40aa8c851f7a 0xd1c0ad82c3057a) (w 0x29a454d8d690d52 0x282403687b10016 0xba015c1e90fb2 0x15c4015897d0232))) (q (q (w 0x8c52c84af0a36 0x1b40088a090592 0xc5418c895f004e 0x6400b878d0636) (w 0x2a6c0018311000e 0x102a001c00b14d2 0x1ec54b40078202 0x2ac0b1825a8023)) (q (w 0x217c0e181bf1356 0x7ec726401783b6 0x424a00cd06f0c3e 0x8e30c861f0856) (w 0x37ba013c1570549 0x278c206402b8d0a 0x647e98cef16f6 0x345a017c9010736)))) (q (q (q (w 0x223443588470b86 0x13842568f170c4a 0x1acc2b6802b005e 0x24dc3ca8c5f0f2e) (w 0x24045c88af50e6e 0x117c67088531002 0x2a6c51580ef000e 0x25f43bb81f70592)) (q (w 0xc6c0b68a09141a 0x14f45aa8a850ec2 0x2aa44eb852314b2 0x29a45238aa30002) (w 0xae0018a770016 0x344401a80332149 0xd0436b80170106 0x141c4d540178ec2))) (q (q (w 0x5140df8f5301d6 0x20c00783088063 0x41bc30e86f5018a 0x5c129803106a6) (w 0x7dc0a287610002 0x3e0278cef0a7a 0x3384480802f09c5 0x296429e802b001e)) (q (w 0x5b45aa8523150a 0x28344be81f7148e 0xc53b80011552 0x29a45048aa313ae) (w 0x19ec419400f8016 0x267c04c819b1882 0x641a9835917c2 0x14f42c88a7b020e)))))) (q (q (q (q (q (w 0x3c44871401783ee 0x11fc636814b1e9e 0x12bc3bb868500e2 0x15a41b38eb90a3a) (w 0x294310402b81b2 0x1074015894b0152 0x28ac2d68cef0ba2 0x28344be81f71536)) (q (w 0x2a8455180011552 0x29dc50482c9095e 0x2c534851d0006 0x20e47f8402f93ae) (w 0x225c1b08f1104fe 0xadc7d8916318da 0x252c4d5818700e2 0x78c8af81bf0162))) (q (q (w 0x3ae43bb8685030a 0xb242578aa11536 0xec193813f0a3a 0x41409e8f91005e) (w 0x45548a0d12fa 0x29a45048aa313ae 0xc53b81f70016 0x62405881bc8063)) (q (w 0xd4c30c85850067 0x3e4409f802f0062 0x28344be81f7027a 0xc53b80011552) (w 0xbe0058a691412 0x225c1068f111e31 0x1c415b804318da 0xe7c829894b012e)))) (q (q (q (w 0x55412d8efd0156 0xec8af81bf0386 0x25f43bb81f70d0a 0xb242578aa1141a) (w 0x2a140058a690a3a 0x2aa454d8a091d72 0x2a8c0018a770002 0x23c4a5403193ae)) (q (w 0x183c305841d0056 0x2a6c51585ad19de 0x45548a0d12fa 0x282416484af1542) (w 0x29a428e800314ee 0x22ca015c9d70016 0x217c267894b1e42 0x6641bc839f0ac2))) (q (q (w 0x28b410d80952172 0xc40a98155064e 0x28344be915f037e 0x2c534851d095e) (w 0x2a6c5048eb9150a 0xac4eb80011552 0xc53b81f7028a 0x13e455a40319546)) (q (w 0x225449e82d107d6 0x31b444b8f1110c2 0x1a1403882b708fe 0x398c5508eb90eee) (w 0xd6164851d095e 0x97401a82fb1295 0xcbc1a68341069e 0x7dc54d81450062))))) (q (q (q (q (w 0x45548a0d12fa 0x2a8c4eb800314ee 0xbc0058a691412 0x1ee435b403194b2) (w 0x243c1998719000a 0xd443088391176 0x11fc44b814b1e22 0x2a8475c8777056e)) (q (w 0x147463682c9095e 0x19d44c640358d0a 0x54c6ce8cef1e6a 0x1a401a894b0022) (w 0x25f40018a771536 0x282455189d7141a 0x26201cc00b14d2 0x1c401a403f8b0a))) (q (q (w 0xfc0588411006b 0xac006803b064e 0xbc01c81450062 0x3c4af801714b2) (w 0x25f40fb8a471536 0x29dc0008aa9141a 0x282455189d70006 0x3e555800b14d2)) (q (w 0x240400bc4971d35 0x2a444a58edd12ee 0x20f408990eb000a 0x214c42c885b159a) (w 0x319c22f832f0662 0x1f6c55182c91536 0x14f459f897d0232 0xc6c0058a691412)))) (q (q (q (w 0x29dc4eb80011552 0x2b6c688402b8006 0x424c480876108b2 0x25a48078a8507f2) (w 0x2f415b80831fb6 0x14f452389d70d0a 0xc53b87db03ee 0x1164480402f80d2)) (q (w 0x14f458c861d0f96 0x5a018c7db03ee 0x16041fa40178b1a 0x12fc00b83f90dea) (w 0x7dc29e807b0022 0xf9c277809e8023 0x22644138be70073 0x139c432886706f2))) (q (q (w 0xcf456d8aeb04ba 0x12940188459065e 0x1d8402783f9142a 0x11fc0178fdb150a) (w 0x1a4008894b056e 0xac07780f5028a 0x1a1454d8a2b0636 0x1f6c0fb8a471546)) (q (w 0x25f408c80011552 0x14f400789d7167e 0x29a4504800314ee 0x8c53d40118016) (w 0x44011c95f0b22 0x14f400781f70fb6 0x2e2008c00314ee 0x22fc11088991b1e)))))))) (q (q (q (q (q (q (q (w 0x14742578d0517d6 0x116411288b28057 0x18742b08585006e 0xac2d685c51632) (w 0x2f403882b708fe 0x1f6c0f58aa30d0a 0x3c2454887631f22 0x147459f897d0232)) (q (w 0x161424583f8805f 0x252c01bc1ef18fe 0x2a44313802f0077 0x2cfc4be81191e12) (w 0x7ac28e813d027e 0x119c01f402f8fb6 0x3af47998f010776 0x1f6c2ee8347098a))) (q (q (w 0x8944328aea807f 0x1d8c76e86fb065e 0x66c1a6804a8083 0x1f6c79184a50862) (w 0xac06a40438b0a 0x230c4348841000a 0x3dc46828ed10662 0x10402185ad2126)) (q (w 0x2f403882b708fe 0x189c3b187db0d0a 0x25f408c8f091522 0x257c0f5802f007e) (w 0x29dc164800f1a16 0x3ae4542851d0006 0x4bc54d8a09148e 0x2c534801114b2)))) (q (q (q (w 0xbea015c9d71546 0x3b741dd833d069e 0x34a024c7db0e02 0x42540498a4f06ae) (w 0x161407488bd12ee 0x514015894b0092 0x3c2454887db2296 0xbc01f897d0232)) (q (w 0x2a8c54d8eb9150a 0x4bc685895f03d6 0xc53b82c9001e 0x4452c851d1412) (w 0x275c0058a69148e 0x3a5400a90928057 0x1042c2804319a6 0x1a1405e82b708fe))) (q (q (w 0x2a443ed81eb1546 0xb244be81191e12 0x2c534800314ee 0x50c03489d7148e) (w 0x189c01581430076 0x25f408c8f091522 0x3c3ed802f007e 0x2a8c54d8eb9150a)) (q (w 0x1474685895f03d6 0x282416489d7148e 0x29a40088a59025e 0x3e0018a770016) (w 0x2f6c58b80f109e9 0x24dc49588691002 0x2a1449685610f2e 0x2a6c515831b16aa))))) (q (q (q (q (w 0x1ddc4eb800b14d2 0xc53b853d0042 0x29ec36a82948023 0x33bc008895f0b22) (w 0x7dc29e89690212 0xc53b80011552 0x1a9c1b983ba8023 0x3c7c6ce819119de)) (q (w 0x252c082807b011a 0x296428e803518b2 0x28344be90910022 0x2c4eb8a691536) (w 0x2aa40fb8a090592 0x460018a770002 0x1484980171295 0x2b3441e81130062))) (q (q (w 0x216442d832f0662 0x2a6c58b8c6710a6 0xb244eb800b14d2 0x29dc0008aa90636) (w 0xe467140058006 0x21944338899104e 0x139c575825d06f2 0xc456d832f067a)) (q (w 0xfe484984a508b2 0x3f6c5428761009e 0x252c03882b708fe 0x2c5348a9b1456) (w 0x1f6c0fb89d70d0a 0x3bc0008aa90636 0x2cfc4be800501ea 0x2a8c0018a770a7a)))) (q (q (q (w 0xfbc37a4005948e 0x7dc00b83f92126 0x1401140158a7a 0x1f6c0fb853d002a) (w 0x3a002c00314ee 0x4e459f40178266 0x10c48928ade8047 0x10c6698ac32126)) (q (w 0x161401181f70272 0xadc23f80170082 0x1f6c342894b00e2 0x2a147848a910c4e) (w 0x8c4be8a9b1d72 0x275c28e8d0b12be 0x29640058a690592 0x2aa4504810f000a))) (q (q (w 0x2a8c0088aab0002 0xc53b800f148e 0x5c09c8036802f 0x296428e8d0b12be) (w 0x4455587db000a 0x29a40fb80011552 0x291c0018a770016 0x43c5518a090592)) (q (w 0x31c72c4005801e 0xb1425081f90d8e 0x1f0c542894b0db6 0x25148188663013e) (w 0x21a407a8b6b104e 0x2bac633886110ce 0x33bc4be81190676 0x6c3bb831b0b5a)))))) (q (q (q (q (q (w 0x43f190e91552 0x29a454d8a2b03ee 0x29dc29e89d70016 0x2824007c95f0006) (w 0x187c04583f48023 0x403c3f190e91442 0x7ac5c68591020e 0xc53b853d0022)) (q (w 0x4b48a8876e802f 0x43a451080191356 0x16440f5853d0fc6 0x5c007810714f6) (w 0x29dc0028a090016 0x424c00d40178006 0x1f5c29e81f721d2 0x5c555800314ee))) (q (q (w 0x9c4d54017800a 0xc442a3401999de 0xcbc1998365108e 0x21a440082ef0cc6) (w 0x2fac27e82231186 0x6e09784af0592 0x1f0c54890491289 0x1cb439886db0d12)) (q (w 0x29dc24a89d70d8a 0x375c06d40238006 0x214c42d88431706 0xccc0118a851ff2) (w 0x406c40d83630eee 0x1f8c4bf85ad0036 0x4bc685895f03d6 0x398c5158a9b1542)))) (q (q (q (w 0x2c534851d095e 0xb240018a7713ae 0x2a442538836804f 0x1b6c32f86890496) (w 0x8c396873105d6 0x275c0058a690d8a 0x8e0018a77092a 0x2a7401191651509)) (q (w 0x406c0388777004e 0x1f8c4bf85ad0036 0x4bc685895f03d6 0x398c5158a9b1542) (w 0x2c534851d095e 0xb240018a7713ae 0x165c0dc83648037 0x644bf801b0622))) (q (q (w 0x257c0f580b70cae 0x4bc164851d1a16 0x29dc0058a690fc6 0xd3c608401b8006) (w 0x207454240238992 0x1cbc355865f0d12 0x12bc4eb86f10e5a 0x9e0058a690a3a)) (q (w 0x366426785c1221d 0xec428e84af1a62 0xcbc77e81f08057 0x8a478481150056) (w 0x8c0138a910ce6 0x250c30586130882 0x12bc5508a9b0ac2 0x342c4af87e303d6))))) (q (q (q (q (w 0xc53b89d70a3a 0x2c534812f0592 0x6443d894a8047 0x4fc01180b70036) (w 0x342c4af87e30286 0xb240018a770a3a 0x660058a69025e 0x16544a18cef0039)) (q (w 0x6200dc1eb1c8e 0x27243f1801b0272 0x257c8a580051556 0x29dc523851d1a16) (w 0x4bc50482c90006 0x2c534801714b2 0xd1c37380ba8033 0x390c451401b8bba))) (q (q (w 0x230c4778dd70892 0x3cc7c08921116e 0x2a14109867f064a 0x28ac7848a910df2) (w 0x398c09780051536 0xb24523851d1542 0x5c52c84af1412 0x644eb800b14d2)) (q (w 0x46400d897c803b 0x7ac002801d021e 0x291c28e8d0b12be 0x29640978a090592) (w 0x29dc0058a69002e 0x3e42002c0190006 0x163c8a540178066 0x423c84989968033)))) (q (q (q (w 0x6e0fa87d70a7a 0x9454280cd14b1 0xc53b89d716aa 0x2aa200ecaa3000a) (w 0x15040ce801d161a 0x2aac0018a77000a 0x4554402392be 0x8c4be8a0d004b)) (q (w 0x29a4555800314ee 0x2822011ca090016 0x8c00c8aa9003a 0xc53b800b12be) (w 0xd4c8af40199556 0x65200ec1052122 0xbf40ab801d06b2 0x7ac2a086190c2e))) (q (q (w 0x4148488016803b 0x39d41a987e8802f 0xf0c6528a908047 0x9e54d8a2b0756) (w 0x434c0798921126d 0xe6454281290426 0xb4010802707f6 0x8c087811f2122)) (q (w 0x29646488483002e 0x742b085910b0a 0x275c54d80011552 0x29a455580050a82) (w 0x29dc0f58aa30016 0x29da00bca090006 0x2a4200ec003004a 0x214c1c8908104ea))))))) (q (q (q (q (q (q (w 0x275c4748b17150a 0x1e40018a770a82 0xe545484021800a 0x28ac1c8827507f6) (w 0x13cc43840239536 0x8c54281290d5a 0x1e401083150632 0x2a6c51580ef1f22)) (q (w 0x123c4eb800b14d2 0x142a0906514b2 0x284a010c00314ee 0x424450581530e8e) (w 0x189c201807f005a 0x29dc00285410d16 0x8bc12040238006 0x8c5488229194a))) (q (q (w 0x29a454d8a2b0722 0x123c2a089d70016 0x840018a77000a 0x54c0d98e748047) (w 0x8c54288e90b2e 0x16b467785950042 0x74506897d002e 0x142a089d71412)) (q (w 0x2a8c0058a691556 0x5e0018a7703d6 0x275c55182b70032 0x249410e40219296) (w 0x18ac542868f15de 0x3c5c42d8b8309aa 0x12bc07b8a050f32 0x253c52c895d0ac2)))) (q (q (q (w 0x3df43f1800f19de 0xc6c53480050592 0xf74554877712be 0xc53b802103be) (w 0x3e5048aab0016 0x8e001800114ed 0x1f8c2fb80110abd 0x3df401181f71f8e)) (q (w 0x29dc0028541001e 0x840058aab0006 0xc7be8a76801f 0x1f8c0ec4011800a) (w 0x126c2a0801119de 0x140018a77001e 0x249c6f040118042 0x140c3e186491522))) (q (q (w 0x21a418388c1128a 0x2bac257886110ce 0x282452c81190676 0x3f1c3f18c9f0bee) (w 0x444be85c71efa 0x3c5968aa90eee 0x140018a770042 0x3e0058a691556)) (q (w 0x359467490911735 0x12742a08017055a 0x3c0fa80050102 0x4600c800314ee) (w 0x74008802912f9 0x460058a691556 0x7e45d6843b19dd 0x20424e85411efa))))) (q (q (q (q (w 0x29dc0078011000a 0x283455440178006 0x3c0fa801107ba 0x5c4be800314ee) (w 0x28240058a691556 0x142a08b3e801f 0x46007800314ee 0x208c17880870305)) (q (w 0x216c1988acd19f6 0x15f450289db10a6 0xc6c52c84af01ee 0x43ed8aa904be) (w 0x2824164811903ee 0x2c5348a9b1456 0x140018a7713ae 0x2e4be81c9001e))) (q (q (w 0x5e4af894b0022 0x365c065805f07f5 0xfe42af843b0866 0x150400a87db1d2a) (w 0x440fa8081093a 0x29dc00b81f50fa6 0x3c00283db0006 0x2c6420285848023)) (q (w 0x7ac3ed825f0a82 0x123c2ca8e94802b 0x1f4c2a080152126 0x141ed801103d6) (w 0x46007800314ee 0x3c008838f0015 0x257c0018a77000a 0x4340318a268017)))) (q (q (q (w 0x10ec2198d97168a 0x265c3e9855f2126 0x2040fa801b10a2 0x15041ed800b1296) (w 0x1f5c002838f0936 0xc53b800f0022 0x3f3c84b8eb08017 0x443eb800b03d6)) (q (w 0xc53b8005001e 0x1601e8a7c8007 0x41bc2978caf0025 0xf4544400ba11e) (w 0x29b4549400f9496 0x60008a6a8023 0x3b7200ac6db1421 0x5e3eb8551053e))) (q (q (w 0x2982000c00114bd 0x28e200cca890262 0x4c452540098012 0x28c05f401b9472) (w 0x7dc3f1800a803b 0x494169822a8017 0x115c46540218a72 0x36441cb8fb707f6)) (q (w 0x146614023878e 0x19c433e84bb1dda 0x96093806d0006 0x9e03f855d02cd) (w 0xa6013829d12c5 0x118c3698acb0751 0x26f4286835b1d42 0x1d9c29c800d024e)))))) (q (q (q (q (q (w 0x1dac001400d878e 0x29c47608a528057 0xac338867d000a 0x386a002c00300da) (w 0x7342df833b0a52 0x29bc4ba8a51021e 0xd6c4a48a030032 0x11c235849f0732)) (q (w 0x9c011835d07fe 0x15741e3800d02ce 0x4c427680050ece 0x19433e865f0a72) (w 0xc036802b0d06 0x249c014400587b6 0x126c2e985cf2262 0x14e40fb8f7d0fc6))) (q (q (w 0x197c3418065000a 0xc098806d0056 0xd4c326400587b6 0x35b40b38161037e) (w 0x1d043a685e11482 0x22434780210026 0x49429c80030262 0x34ec00282d303ba)) (q (w 0xc036868300ca 0x18cc5b4400d87b6 0x15741e3898f0042 0x14e432f800d0ece) (w 0x160158005024a 0xd7c299891521b9 0x39c31387df0d86 0x282c0718fd2801b)))) (q (q (q (w 0x94306876102ce 0x39c313865f0a66 0xac6618d1b125e 0x4e002806d0006) (w 0x25540228ec11475 0x3452487771ebe 0x197c68d8cc3125e 0x4c51b84ed0036)) (q (w 0x1b40158687000a 0xac34389fb0006 0x16001806d000a 0x25d2005c53d0015) (w 0x2006c96d007a 0x5471c4001800a 0x397434785ad12b2 0x2c6c51b8fc71efa))) (q (q (w 0xc03089eb0bf2 0x2562009c7e3000a 0x3f1c24d8e5d03b2 0x140018b1b146e) (w 0xc0200ac7e30bf2 0x1a1c0028009007a 0x1b4001802b0cfa 0xf45304009898e)) (q (w 0x19f434380051472 0x6603680030056 0x3200dc0031e86 0x5c0078a0d0016) (w 0x220c01e8d1b1986 0xac33e86870012 0xd5400c806d0006 0x4172005c0050036))))) (q (q (q (w 0x283400e400d8fae 0x1c147800d001e 0x24bc69d89270936 0x220c32f800b19ca) (w 0xac33e86870012 0xd5400c806d0006 0x1a1c50d80050036 0x1b4001802b0cfa)) (q (w 0x1c2fc864a800f 0x8fa004c003000a 0xa2c4db8cff04da 0x4400483550002) (w 0x19c434180050d32 0x1c03680030056 0x158456887e08003 0x544a7893d12ae))) (q (q (w 0x7dc3f1896f0026 0x160c0328b89141a 0xd543ee89eb0eee 0x1a1c00280010012) (w 0x184036802b0d06 0x1db2000c003000e 0x1400180071462 0x29445c48a608013)) (w 0x1b4015867d0002 0x240028003000e 0x3e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h59 h64 h76 h92 h96 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4056 u91 91),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1869,Z2457⟩,⟨⟨(R u76 Z185 76),Z3635,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1129,Z4143,Z1129,Z1129⟩,Z2031,Z2664⟩,⟨⟨(R u76 Z489 76),Z3817,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1470,(R Z2195 u59 59),Z2852⟩,⟨⟨Z694,(R Z3982 u84 84),Z694,Z694⟩,Z1726,Z2356,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨Z936,Z4090,Z936,Z936⟩,(R u37 Z1908 37),Z2488⟩,⟨⟨Z308,Z3663,Z308,Z308⟩,⟨(R u85 Z1167 85),Z4161,(R u85 Z1167 85),(R u85 Z1167 85)⟩,Z2057,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z542 76),Z3841,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1529 96),Z2228,Z2892⟩,⟨⟨Z734,Z4002,Z734,Z734⟩,Z1758,Z2376,Z3201⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3515,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,Z4108,Z995,Z995⟩,Z1958,Z2591⟩,⟨⟨Z379,Z3722,Z379,Z379⟩,(R u96 Z1222 96),(R u121 Z2102 121),Z2778⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z3884,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,(R u96 Z1583 96),(R u76 Z2267 76),(R u121 Z2930 121)⟩,⟨⟨Z774,(R Z4020 u84 84),Z774,Z774⟩,Z1796,Z2394,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1078 21),Z4125,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1997 101),Z2648⟩,⟨⟨(R u65 Z437 65),Z3773,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1311 u28 28) u58 58),Z2164,Z2813⟩,⟨⟨Z657,Z3961,Z657,Z657⟩,(R u96 (R u92 Z1650 92) 96),Z2329,(R u121 Z2980 121)⟩,⟨⟨(R u96 Z811 96),(R Z4037 u90 90),(R u96 Z811 96),(R u96 Z811 96)⟩,Z1822,Z2421,(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3397,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z4062 u91 91) u124 124),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 Z1889 101),(R Z2461 u64 64)⟩,⟨⟨Z261,Z3642,Z261,Z261⟩,⟨(R u21 Z1140 21),Z4147,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z2045,Z2674⟩,⟨⟨(R u76 Z500 76),Z3824,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u85 Z1487 85),Z2213,Z2858⟩,⟨⟨Z704,Z3990,Z704,Z704⟩,Z1734,Z2362,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3469,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z945,Z4096,Z945,Z945⟩,(R u37 Z1915 37),Z2541⟩,⟨⟨Z333,Z3670,Z333,Z333⟩,⟨(R u85 Z1171 85),(R Z4165 u124 124),(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2062,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z551,Z3868,Z551,Z551⟩,(R u96 Z1541 96),Z2235,Z2907⟩,⟨⟨Z747,Z4007,Z747,Z747⟩,Z1763,Z2380,Z3207⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1013 u28 28),Z4112,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u37 Z1969 37),Z2606⟩,⟨⟨Z400,Z3739,Z400,Z400⟩,(R u57 Z1239 57),Z2130,Z2793⟩,⟨⟨Z619,Z3910,Z619,Z619⟩,Z1595,(R u37 Z2287 37),(R u121 Z2934 121)⟩,⟨⟨Z779,(R Z4024 u84 84),Z779,Z779⟩,Z1800,Z2402,Z3260⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨(R u21 Z1085 21),(R Z4130 u124 124),(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z2009,Z2652⟩,⟨⟨(R u65 Z449 65),Z3778,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1353,Z2168,Z2824⟩,⟨⟨(R Z669 u69 69),Z3967,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2335,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u96 (R u76 Z815 76) 96),(R Z4041 u90 90),(R u96 (R u76 Z815 76) 96),(R u96 (R u76 Z815 76) 96)⟩,Z1842,Z2427,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4082,Z897,Z897⟩,(R u101 Z1894 101),Z2469⟩,⟨⟨Z287,Z3651,Z287,Z287⟩,⟨(R u21 Z1144 21),(R Z4151 u124 124),(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z2049,(R (R Z2695 u84 84) u124 124)⟩,⟨⟨Z524,Z3828,Z524,Z524⟩,Z1500,Z2219,Z2865⟩,⟨⟨Z718,Z3994,Z718,Z718⟩,Z1750,Z2368,Z3178⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3475,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z981,Z4100,Z981,Z981⟩,(R u101 Z1935 101),(R Z2563 u58 58)⟩,⟨⟨Z344,Z3710,Z344,Z344⟩,Z1189,(R u57 Z2070 57),Z2766⟩,⟨⟨(R u76 Z593 76),Z3876,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1565,Z2251,Z2911⟩,⟨⟨Z761,(R Z4011 u124 124),Z761,Z761⟩,Z1773,Z2385,Z3211⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1060 85),Z4116,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1974 37),(R Z2619 u59 59)⟩,⟨⟨Z404,Z3758,Z404,Z404⟩,(R u57 Z1251 57),(R Z2140 u58 58),Z2797⟩,⟨⟨(R Z640 u5 5),(R Z3943 u84 84),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 (R u92 Z1638 92) 96),(R u101 Z2310 101),(R u121 Z2938 121)⟩,⟨⟨(R (R Z798 u12 12) u32 32),(R Z4028 u84 84),(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1810,Z2412,Z3292⟩⟩,⟨⟨⟨Z160,Z3598,Z160,Z160⟩,⟨(R u85 Z1106 85),Z4134,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z2019,Z2656⟩,⟨⟨Z465,Z3784,Z465,Z465⟩,(R (R Z1365 u28 28) u59 59),Z2177,Z2838⟩,⟨⟨Z677,Z3971,Z677,Z677⟩,(R u101 (R u65 Z1692 65) 101),Z2341,(R (R (R (R Z3077 u28 28) u59 59) u64 64) u188 188)⟩,⟨⟨(R u96 Z819 96),(R Z4046 u90 90),(R u96 Z819 96),(R u96 Z819 96)⟩,Z1850,Z2431,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,Z4086,Z906,Z906⟩,(R u101 Z1901 101),Z2484⟩,⟨⟨Z293,Z3656,Z293,Z293⟩,⟨(R u85 Z1157 85),Z4155,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z2053,Z2700⟩,⟨⟨Z531,Z3833,Z531,Z531⟩,Z1518,Z2223,(R Z2884 u64 64)⟩,⟨⟨Z722,Z3998,Z722,Z722⟩,Z1754,Z2372,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3509,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z988 u91 91),Z4104,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u101 Z1939 101),Z2580⟩,⟨⟨(R Z350 u69 69),Z3716,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1206 u32 32),(R u57 Z2083 57),Z2770⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z3880,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,Z1571,(R u76 Z2258 76),(R u57 Z2926 57)⟩,⟨⟨Z766,Z4015,Z766,Z766⟩,Z1784,Z2389,Z3231⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1068 85),(R Z4121 u124 124),(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1987 101),Z2644⟩,⟨⟨(R u1 Z411 1),Z3762,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1296,Z2150,Z2804⟩,⟨⟨Z650,Z3951,Z650,Z650⟩,(R u96 (R u92 Z1645 92) 96),(R u101 Z2317 101),(R u121 Z2943 121)⟩,⟨⟨Z807,(R Z4032 u84 84),Z807,Z807⟩,Z1817,Z2416,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3610,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u85 Z1110 85),Z4139,(R u85 Z1110 85),(R u85 Z1110 85)⟩,Z2026,Z2660⟩,⟨⟨Z479,Z3791,Z479,Z479⟩,(R u21 Z1452 21),Z2188,Z2842⟩,⟨⟨Z687,Z3976,Z687,Z687⟩,Z1712,Z2345,(R u57 Z3111 57)⟩,⟨⟨(R u96 Z823 96),(R Z4051 u91 91),(R u96 Z823 96),(R u96 Z823 96)⟩,Z1865,Z2435,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4057 u91 91),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1870,(R Z2458 u64 64)⟩,⟨⟨(R Z190 u84 84),Z3637,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u21 Z1130 21),Z4144,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z2042,Z2665⟩,⟨⟨Z492,Z3820,Z492,Z492⟩,(R u85 Z1475 85),(R Z2196 u59 59),Z2853⟩,⟨⟨Z697,(R Z3983 u90 90),Z697,Z697⟩,Z1727,Z2358,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,Z4092,Z941,Z941⟩,(R u37 Z1910 37),(R u57 Z2490 57)⟩,⟨⟨(R Z326 u5 5),Z3665,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u85 Z1168 85),(R Z4162 u124 124),(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z2058,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z543 76),Z3854,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1530 96),Z2229,Z2897⟩,⟨⟨Z736,Z4003,Z736,Z736⟩,Z1760,Z2377,Z3204⟩⟩,⟨⟨⟨Z87,Z3517,Z87,Z87⟩,⟨Z1001,Z4109,Z1001,Z1001⟩,(R u37 Z1959 37),Z2592⟩,⟨⟨Z382,Z3724,Z382,Z382⟩,(R u96 Z1223 96),(R u121 Z2106 121),Z2790⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z3885,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u96 Z1587 96),(R Z2270 u124 124),(R u121 Z2931 121)⟩,⟨⟨Z775,(R Z4021 u84 84),Z775,Z775⟩,Z1797,Z2399,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1080 21),Z4126,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1998 101),Z2649⟩,⟨⟨(R u65 Z440 65),Z3774,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1312 u28 28) u58 58),Z2165,Z2814⟩,⟨⟨Z660,Z3962,Z660,Z660⟩,(R u96 (R u92 Z1651 92) 96),Z2330,(R u121 Z3036 121)⟩,⟨⟨Z812,(R Z4038 u90 90),Z812,Z812⟩,Z1839,Z2424,(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3401,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4079,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1890 101),Z2462⟩,⟨⟨Z262,Z3644,Z262,Z262⟩,⟨(R u21 Z1141 21),Z4148,(R u21 Z1141 21),(R u21 Z1141 21)⟩,Z2046,Z2676⟩,⟨⟨Z503,Z3825,Z503,Z503⟩,(R u85 Z1490 85),Z2214,Z2859⟩,⟨⟨Z705,Z3991,Z705,Z705⟩,Z1735,Z2365,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3470,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z946,(R Z4097 u124 124),Z946,Z946⟩,(R u101 Z1932 101),Z2547⟩,⟨⟨Z334,Z3680,Z334,Z334⟩,⟨Z1180,(R Z4166 u124 124),Z1180,Z1180⟩,Z2063,Z2753⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,(R u96 Z1542 96),Z2237,Z2908⟩,⟨⟨Z749,Z4008,Z749,Z749⟩,Z1765,Z2381,Z3208⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1014 u28 28),Z4113,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u37 Z1970 37),(R Z2615 u59 59)⟩,⟨⟨Z401,Z3746,Z401,Z401⟩,(R u57 Z1242 57),Z2132,Z2794⟩,⟨⟨Z621,(R Z3915 u124 124),Z621,Z621⟩,Z1599,Z2299,(R u121 Z2935 121)⟩,⟨⟨Z781,(R Z4025 u84 84),Z781,Z781⟩,Z1801,Z2408,Z3261⟩⟩,⟨⟨⟨Z151,Z3589,Z151,Z151⟩,⟨(R u21 Z1086 21),Z4131,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z2011,Z2653⟩,⟨⟨(R u65 Z450 65),Z3780,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1358,Z2169,Z2829⟩,⟨⟨(R Z670 u69 69),Z3968,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2336,(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u76 Z816 76),(R Z4042 u90 90),(R u76 Z816 76),(R u76 Z816 76)⟩,Z1843,Z2428,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4083,Z898,Z898⟩,(R u101 Z1895 101),Z2472⟩,⟨⟨Z288,Z3652,Z288,Z288⟩,⟨(R u21 Z1145 21),Z4152,(R u21 Z1145 21),(R u21 Z1145 21)⟩,Z2050,(R (R Z2697 u84 84) u124 124)⟩,⟨⟨Z525,Z3829,Z525,Z525⟩,Z1506,Z2220,(R Z2880 u64 64)⟩,⟨⟨Z719,Z3995,Z719,Z719⟩,Z1751,Z2369,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z4101,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,(R u101 Z1936 101),(R Z2565 u58 58)⟩,⟨⟨Z345,Z3712,Z345,Z345⟩,Z1194,(R u57 Z2074 57),Z2767⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z3877,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1566,(R u76 Z2253 76),(R u57 Z2923 57)⟩,⟨⟨Z763,(R Z4012 u124 124),Z763,Z763⟩,Z1774,Z2386,Z3225⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1062 85),Z4117,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1983,Z2641⟩,⟨⟨Z405,Z3759,Z405,Z405⟩,(R u121 Z1280 121),(R Z2141 u58 58),Z2798⟩,⟨⟨Z645,Z3947,Z645,Z645⟩,(R u96 (R u92 Z1639 92) 96),(R u101 Z2311 101),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z804 76),(R Z4029 u84 84),(R u76 Z804 76),(R u76 Z804 76)⟩,Z1811,Z2413,Z3293⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3602,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u85 Z1107 85),Z4136,(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z2022,Z2657⟩,⟨⟨Z469,Z3786,Z469,Z469⟩,(R (R Z1366 u28 28) u59 59),Z2179,Z2839⟩,⟨⟨Z681,Z3972,Z681,Z681⟩,(R u101 (R u65 Z1698 65) 101),Z2342,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u96 (R u76 Z820 76) 96),(R (R Z4047 u90 90) u124 124),(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,Z1854,Z2432,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z4087,Z928,Z928⟩,(R u101 (R Z1904 u69 69) 101),Z2485⟩,⟨⟨(R Z296 u69 69),Z3658,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1158 85),(R Z4156 u124 124),(R u85 Z1158 85),(R u85 Z1158 85)⟩,Z2054,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z532,Z3835,Z532,Z532⟩,Z1519,Z2224,(R Z2885 u64 64)⟩,⟨⟨Z723,Z3999,Z723,Z723⟩,Z1755,Z2373,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,Z4105,Z990,Z990⟩,(R u101 Z1940 101),Z2588⟩,⟨⟨(R Z352 u69 69),Z3718,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1216 96),(R u121 Z2093 121),Z2771⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z3881,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1572,Z2260,(R u57 Z2927 57)⟩,⟨⟨Z771,Z4016,Z771,Z771⟩,Z1785,Z2390,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4122,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1988 101),Z2645⟩,⟨⟨(R u1 Z417 1),Z3763,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1305,Z2154,Z2806⟩,⟨⟨Z651,Z3952,Z651,Z651⟩,(R u96 Z1646 96),(R u101 Z2320 101),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z808 76),(R Z4033 u84 84),(R u76 Z808 76),(R u76 Z808 76)⟩,Z1818,Z2417,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3613,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1111 85),Z4140,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z2028,Z2661⟩,⟨⟨(R Z480 u12 12),Z3792,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u21 Z1455 21),(R Z2191 u59 59),Z2849⟩,⟨⟨Z688,Z3977,Z688,Z688⟩,Z1723,Z2346,(R u57 Z3112 57)⟩,⟨⟨Z830,(R Z4053 u91 91),Z830,Z830⟩,Z1866,Z2442,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4060 u91 91),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1873 37),(R Z2459 u64 64)⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨(R u21 Z1131 21),(R Z4145 u124 124),(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z2043,Z2666⟩,⟨⟨(R u76 Z496 76),Z3821,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1478 85),Z2205,Z2855⟩,⟨⟨Z698,(R Z3984 u90 90),Z698,Z698⟩,Z1728,Z2359,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z4093,Z943,Z943⟩,(R u37 Z1911 37),Z2511⟩,⟨⟨Z331,Z3666,Z331,Z331⟩,⟨(R u85 Z1169 85),Z4163,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z2060,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z545 76),Z3861,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1536,Z2231,Z2898⟩,⟨⟨Z741,Z4004,Z741,Z741⟩,Z1761,Z2378,Z3205⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨(R Z1010 u28 28),Z4110,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u37 Z1960 37),Z2593⟩,⟨⟨Z386,Z3735,Z386,Z386⟩,(R u96 Z1228 96),(R u121 Z2109 121),Z2791⟩,⟨⟨(R u76 Z613 76),Z3886,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u96 Z1588 96),Z2276,(R u121 Z2932 121)⟩,⟨⟨Z776,(R Z4022 u84 84),Z776,Z776⟩,Z1798,Z2400,Z3258⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1081 21),Z4128,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1999 101),Z2650⟩,⟨⟨(R u65 Z443 65),Z3775,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1313 u58 58),Z2166,Z2815⟩,⟨⟨(R Z665 u69 69),(R Z3963 u84 84),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1656 96),Z2332,(R u121 Z3037 121)⟩,⟨⟨(R u96 Z813 96),(R Z4039 u90 90),(R u96 Z813 96),(R u96 Z813 96)⟩,Z1840,Z2425,(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3408,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4080,Z883,Z883⟩,(R u101 Z1891 101),Z2463⟩,⟨⟨Z284,Z3645,Z284,Z284⟩,⟨(R u21 Z1142 21),Z4149,(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z2047,Z2679⟩,⟨⟨(R Z510 u90 90),Z3826,(R Z510 u90 90),(R Z510 u90 90)⟩,(R u85 Z1493 85),Z2217,Z2862⟩,⟨⟨Z706,Z3992,Z706,Z706⟩,Z1737,Z2366,Z3158⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3471,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R Z4098 u124 124),Z954,Z954⟩,(R u101 Z1933 101),Z2553⟩,⟨⟨Z335,Z3707,Z335,Z335⟩,Z1182,Z2064,Z2764⟩,⟨⟨(R Z564 u91 91),Z3874,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1546,Z2240,Z2909⟩,⟨⟨Z754,Z4009,Z754,Z754⟩,Z1770,Z2382,Z3209⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1015 u28 28),Z4114,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u37 Z1971 37),(R Z2616 u59 59)⟩,⟨⟨Z402,Z3752,Z402,Z402⟩,(R u57 Z1245 57),Z2135,Z2795⟩,⟨⟨Z622,Z3940,Z622,Z622⟩,(R u96 (R u92 Z1633 92) 96),(R u101 Z2304 101),(R u121 Z2936 121)⟩,⟨⟨Z786,(R Z4026 u84 84),Z786,Z786⟩,Z1808,Z2409,Z3262⟩⟩,⟨⟨⟨Z154,Z3591,Z154,Z154⟩,⟨(R u85 Z1103 85),Z4132,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z2016,Z2654⟩,⟨⟨Z455,Z3782,Z455,Z455⟩,(R (R Z1363 u28 28) u59 59),Z2170,Z2832⟩,⟨⟨Z671,Z3969,Z671,Z671⟩,(R u37 (R u1 Z1677 1) 37),Z2339,(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u96 Z817 96),(R Z4043 u90 90),(R u96 Z817 96),(R u96 Z817 96)⟩,Z1844,Z2429,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4084,Z899,Z899⟩,(R u101 Z1896 101),Z2482⟩,⟨⟨Z290,Z3653,Z290,Z290⟩,⟨Z1154,Z4153,Z1154,Z1154⟩,Z2051,(R (R Z2698 u84 84) u124 124)⟩,⟨⟨Z528,Z3830,Z528,Z528⟩,Z1507,Z2221,(R Z2881 u64 64)⟩,⟨⟨Z720,Z3996,Z720,Z720⟩,Z1752,Z2370,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4102,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,(R u101 Z1937 101),(R Z2567 u58 58)⟩,⟨⟨Z346,Z3713,Z346,Z346⟩,Z1195,(R u57 Z2076 57),Z2768⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z3878,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1569,Z2254,(R u57 Z2924 57)⟩,⟨⟨Z764,Z4013,Z764,Z764⟩,Z1775,Z2387,Z3226⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1064 85),Z4119,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1985 101),Z2642⟩,⟨⟨Z406,Z3760,Z406,Z406⟩,(R (R Z1282 u90 90) u91 91),(R Z2142 u58 58),Z2802⟩,⟨⟨Z647,Z3949,Z647,Z647⟩,(R u96 Z1642 96),(R u101 Z2313 101),(R u121 Z2940 121)⟩,⟨⟨Z805,(R Z4030 u84 84),Z805,Z805⟩,Z1813,Z2414,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3604,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u85 Z1108 85),Z4137,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z2023,Z2658⟩,⟨⟨Z476,Z3787,Z476,Z476⟩,Z1447,Z2183,Z2840⟩,⟨⟨Z683,Z3973,Z683,Z683⟩,(R u101 (R u65 Z1703 65) 101),Z2343,Z3105⟩,⟨⟨(R u76 Z821 76),(R Z4048 u90 90),(R u76 Z821 76),(R u76 Z821 76)⟩,Z1857,Z2433,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3447,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z930 u84 84) u90 90),Z4088,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,Z1905,Z2486⟩,⟨⟨(R Z298 u69 69),Z3660,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1159 85),(R Z4157 u124 124),(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z2055,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z534 u12 12),Z3839,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1520,Z2225,Z2888⟩,⟨⟨Z724,Z4000,Z724,Z724⟩,Z1756,Z2374,Z3186⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,Z4106,Z992,Z992⟩,(R u101 Z1941 101),Z2589⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,(R u96 Z1217 96),(R u121 Z2096 121),Z2776⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z3882,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R Z1577 u32 32),(R u76 Z2262 76),(R u57 Z2928 57)⟩,⟨⟨Z772,(R (R Z4017 u84 84) u90 90),Z772,Z772⟩,Z1788,Z2391,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,Z4123,Z1076,Z1076⟩,(R u101 Z1995 101),Z2646⟩,⟨⟨Z429,Z3764,Z429,Z429⟩,(R Z1309 u28 28),Z2160,Z2811⟩,⟨⟨Z654,Z3957,Z654,Z654⟩,(R u96 Z1647 96),(R u101 Z2322 101),(R u121 Z2977 121)⟩,⟨⟨(R u96 (R u76 Z809 76) 96),(R (R Z4034 u90 90) u91 91),(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,Z1819,Z2418,Z3304⟩⟩,⟨⟨⟨Z180,Z3620,Z180,Z180⟩,⟨(R u85 Z1112 85),Z4141,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z2029,Z2662⟩,⟨⟨(R Z481 u12 12),Z3810,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u21 Z1456 21),(R Z2193 u59 59),Z2850⟩,⟨⟨Z690,(R Z3978 u124 124),Z690,Z690⟩,Z1724,Z2348,(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4054 u91 91),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1867,Z2444,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4061 u91 91),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2460 u64 64)⟩,⟨⟨Z258,Z3641,Z258,Z258⟩,⟨(R u21 Z1133 21),Z4146,(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z2044,Z2667⟩,⟨⟨(R u76 Z498 76),Z3823,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u85 Z1481 85),Z2207,Z2856⟩,⟨⟨Z702,(R Z3985 u91 91),Z702,Z702⟩,Z1732,Z2361,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z944,Z4095,Z944,Z944⟩,(R u37 Z1913 37),(R u121 Z2516 121)⟩,⟨⟨Z332,Z3668,Z332,Z332⟩,⟨(R u85 Z1170 85),Z4164,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2061,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z547 76),Z3866,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1540 96),Z2234,Z2906⟩,⟨⟨Z743,Z4006,Z743,Z743⟩,Z1762,Z2379,Z3206⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1011 u28 28),(R Z4111 u124 124),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u37 Z1961 37),Z2594⟩,⟨⟨Z395,Z3737,Z395,Z395⟩,(R Z1231 u84 84),Z2117,Z2792⟩,⟨⟨Z618,Z3907,Z618,Z618⟩,(R u96 Z1589 96),(R u37 Z2278 37),(R u121 Z2933 121)⟩,⟨⟨Z777,(R Z4023 u84 84),Z777,Z777⟩,Z1799,Z2401,Z3259⟩⟩,⟨⟨⟨Z139,Z3578,Z139,Z139⟩,⟨(R u21 Z1083 21),Z4129,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z2000 101),Z2651⟩,⟨⟨(R u65 Z446 65),Z3776,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1314 u28 28) u58 58),Z2167,Z2823⟩,⟨⟨(R Z666 u69 69),(R Z3964 u90 90),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1659,Z2333,(R u121 Z3039 121)⟩,⟨⟨(R u76 Z814 76),(R Z4040 u90 90),(R u76 Z814 76),(R u76 Z814 76)⟩,Z1841,Z2426,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4081,Z894,Z894⟩,(R u101 Z1892 101),Z2466⟩,⟨⟨Z285,Z3649,Z285,Z285⟩,⟨(R u21 Z1143 21),Z4150,(R u21 Z1143 21),(R u21 Z1143 21)⟩,Z2048,Z2685⟩,⟨⟨Z512,Z3827,Z512,Z512⟩,Z1496,Z2218,Z2863⟩,⟨⟨Z715,Z3993,Z715,Z715⟩,Z1749,Z2367,Z3167⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3473,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z956,Z4099,Z956,Z956⟩,(R u101 Z1934 101),(R Z2562 u58 58)⟩,⟨⟨Z343,Z3708,Z343,Z343⟩,Z1188,(R u57 Z2067 57),Z2765⟩,⟨⟨(R u76 Z592 76),Z3875,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1553,Z2250,Z2910⟩,⟨⟨Z755,Z4010,Z755,Z755⟩,Z1771,Z2383,Z3210⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4115,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1972 37),(R Z2618 u59 59)⟩,⟨⟨Z403,Z3756,Z403,Z403⟩,(R u57 Z1248 57),(R Z2138 u58 58),Z2796⟩,⟨⟨(R Z639 u5 5),Z3941,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u96 (R u92 Z1637 92) 96),(R u101 Z2307 101),(R u121 Z2937 121)⟩,⟨⟨Z792,(R Z4027 u84 84),Z792,Z792⟩,Z1809,Z2411,Z3263⟩⟩,⟨⟨⟨Z157,Z3593,Z157,Z157⟩,⟨(R u85 Z1105 85),Z4133,(R u85 Z1105 85),(R u85 Z1105 85)⟩,Z2017,Z2655⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,(R (R Z1364 u28 28) u59 59),Z2175,Z2837⟩,⟨⟨Z674,Z3970,Z674,Z674⟩,(R u37 (R u1 Z1678 1) 37),Z2340,(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188)⟩,⟨⟨Z818,(R Z4045 u90 90),Z818,Z818⟩,Z1845,Z2430,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z4085,Z903,Z903⟩,(R u101 Z1898 101),Z2483⟩,⟨⟨Z291,Z3654,Z291,Z291⟩,⟨(R u85 Z1156 85),Z4154,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z2052,(R (R Z2699 u84 84) u124 124)⟩,⟨⟨Z529,Z3832,Z529,Z529⟩,Z1517,Z2222,(R Z2883 u64 64)⟩,⟨⟨Z721,Z3997,Z721,Z721⟩,Z1753,Z2371,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4103,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R u101 Z1938 101),Z2579⟩,⟨⟨(R Z349 u69 69),Z3715,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1201,(R u57 Z2080 57),Z2769⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z3879,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1570,(R u76 Z2256 76),(R u57 Z2925 57)⟩,⟨⟨Z765,Z4014,Z765,Z765⟩,Z1782,Z2388,Z3227⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1066 85),Z4120,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1986 101),Z2643⟩,⟨⟨(R u1 Z408 1),Z3761,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1294,(R Z2143 u58 58),Z2803⟩,⟨⟨Z648,Z3950,Z648,Z648⟩,(R u96 (R u92 Z1643 92) 96),(R u101 Z2316 101),(R u121 Z2942 121)⟩,⟨⟨(R u96 Z806 96),(R (R Z4031 u84 84) u124 124),(R u96 Z806 96),(R u96 Z806 96)⟩,Z1814,Z2415,Z3298⟩⟩,⟨⟨⟨Z174,Z3608,Z174,Z174⟩,⟨(R u85 Z1109 85),(R Z4138 u124 124),(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z2025,Z2659⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,(R u21 Z1449 21),Z2185,Z2841⟩,⟨⟨Z684,Z3974,Z684,Z684⟩,(R u101 (R u65 Z1704 65) 101),Z2344,(R u57 Z3106 57)⟩,⟨⟨(R u96 (R u76 Z822 76) 96),(R Z4049 u90 90),(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,Z1860,Z2434,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3449,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z933 u84 84) u90 90),Z4089,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,(R u37 Z1906 37),Z2487⟩,⟨⟨Z305,Z3661,Z305,Z305⟩,⟨(R u85 Z1166 85),Z4159,(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z2056,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z539 76),Z3840,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1524 u32 32),Z2226,Z2889⟩,⟨⟨Z731,Z4001,Z731,Z731⟩,Z1757,Z2375,Z3198⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3514,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z993,Z4107,Z993,Z993⟩,Z1957,Z2590⟩,⟨⟨Z376,Z3721,Z376,Z376⟩,Z1218,(R u121 Z2100 121),Z2777⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z3883,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u96 Z1582 96),(R u76 Z2264 76),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z773,(R (R Z4018 u84 84) u91 91),Z773,Z773⟩,Z1791,Z2392,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1077 21),Z4124,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1996 101),Z2647⟩,⟨⟨(R u65 Z434 65),Z3769,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1310 u28 28) u58 58),Z2161,Z2812⟩,⟨⟨Z656,(R Z3958 u124 124),Z656,Z656⟩,(R u96 Z1648 96),Z2325,(R u121 Z2978 121)⟩,⟨⟨(R u76 Z810 76),(R Z4036 u90 90),(R u76 Z810 76),(R u76 Z810 76)⟩,Z1820,Z2420,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3632,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1128,Z4142,Z1128,Z1128⟩,Z2030,Z2663⟩,⟨⟨(R u76 Z486 76),Z3816,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1462 21),(R Z2194 u59 59),Z2851⟩,⟨⟨Z693,(R Z3981 u84 84),Z693,Z693⟩,Z1725,Z2354,(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4055 u91 91),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1868,(R Z2456 u64 64),Z3337⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
