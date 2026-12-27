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
private def s2570404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 47833655336967) (lf 140203773255855) (lf 139653412798566)) (node (lf 14161240211) (lf 53331750395977) (lf 3187075) (lf 14161240211)) (node (lf 1319071) (lf 16846135515) (lf 3440993) (lf 1319071)) (node (lf 16174686353) (lf 1062977070778040484) (lf 1335336) (lf 16174686353))) (node (node (lf 11074117765) (lf 99135754527527676485877768) (lf 2056403) (lf 11074117765)) (node (lf 14429642899) (lf 123709085556881) (lf 3211553) (lf 14429642899)) (node (lf 55528894308389) (lf 121510733455517) (lf 3457393) (lf 55528894308389)) (node (lf 33538661785629) (lf 66528037642343) (lf 1597480) (lf 33538661785629))) (node (node (lf 40134926016521) (lf 7315529805) (lf 16980598971) (lf 40134926016521)) (node (lf 10404369013426501156891) (lf 990910679573102740) (lf 3506487) (lf 10404369013426501156891)) (node (lf 10920940892388331929608) (lf 69825364418639) (lf 3539327) (lf 10920940892388331929608)) (node (lf 12819325087) (lf 893035) (lf 15435874356) (lf 12819325087))) (node (node (lf 113810124972175) (lf 5302181903) (lf 9445881521099734106334) (lf 113810124972175)) (node (lf 34636831121431) (lf 66526426882121) (lf 3244363) (lf 34636831121431)) (node (lf 15906218149) (lf 8265145767599913156766) (lf 10469425180) (lf 15906218149)) (node (lf 581699) (lf 8855504637150434525356) (lf 17047249022) (lf 581699)))) (node (node (node (lf 1597573) (lf 127008023060679) (lf 13577312605488510992464) (lf 17046683755)) (node (lf 10537312389) (lf 53331750363153) (lf 3293443) (lf 10537312389)) (node (lf 1319069) (lf 1810525) (lf 3539297) (lf 1319069)) (node (lf 170428463505446) (lf 1612349146718330950) (lf 13423108168) (lf 170428463505446))) (node (node (lf 13221798021) (lf 8560262138234951729288) (lf 991333) (lf 13221798021)) (node (lf 118208171532435) (lf 14430150867) (lf 3506473) (lf 118208171532435)) (node (lf 1368103) (lf 139103053717709) (lf 3424633) (lf 1368103)) (node (lf 16980091067) (lf 66527500754985) (lf 876584) (lf 16980091067))) (node (node (lf 9731907717) (lf 14832771277) (lf 141304224653533) (lf 9731907717)) (node (lf 120409073901723) (lf 1540282755513507910) (lf 3326271) (lf 120409073901723)) (node (lf 1433773) (lf 123710025195679) (lf 9664004112) (lf 1433773)) (node (lf 17114325151) (lf 2056427) (lf 16912449588) (lf 17114325151))) (node (node (lf 97316511015053) (lf 16040730831) (lf 9445881518900173848766) (lf 97316511015053)) (node (lf 8191210140627843104910) (lf 14564384981) (lf 3359055) (lf 8191210140627843104910)) (node (lf 7449600047) (lf 12986944728738600517712) (lf 10469965852) (lf 7449600047)) (node (lf 1613893) (lf 62129856897071) (lf 13422755912) (lf 1613893)))) (node (node (node (lf 1335443) (lf 118211393151111) (lf 9445818464107210014896) (lf 139654083887216)) (node (lf 1237015) (lf 132505178595529) (lf 3482023) (lf 1237015)) (node (lf 303139) (lf 53332555767837) (lf 3539303) (lf 303139)) (node (lf 4228358203) (lf 9076870068535266394310) (lf 1925283) (lf 4228358203))) (node (node (lf 13355835527) (lf 12175328519692063703106) (lf 827445) (lf 13355835527)) (node (lf 1777815) (lf 14430134419) (lf 3260715) (lf 1777815)) (node (lf 56628540203047) (lf 1826911) (lf 3539321) (lf 56628540203047)) (node (lf 16980091037) (lf 66528037642281) (lf 442420) (lf 16980091037))) (node (node (lf 42333143965709) (lf 15906480325) (lf 1153060609606779068) (lf 42333143965709)) (node (lf 51129505521685) (lf 135804653068487) (lf 3227975) (lf 51129505521685)) (node (lf 4094042157) (lf 140202699612375) (lf 15771762704) (lf 4094042157)) (node (lf 1564849) (lf 110016824868412175078228012) (lf 983094) (lf 1564849))) (node (node (lf 7674638256168252850316) (lf 13893165199) (lf 17249067261) (lf 7674638256168252850316)) (node (lf 18144022470673) (lf 123709622493385) (lf 3473751) (lf 18144022470673)) (node (lf 1450033) (lf 12986944727638820388896) (lf 10603626526) (lf 1450033)) (node (lf 117111478853765) (lf 140203907735783) (lf 14362280022) (lf 117111478853765)))) (node (node (node (lf 4630585349) (lf 8486466157489704943750) (lf 2023651) (lf 4630585349)) (node (lf 47832447049751) (lf 132505178595473) (lf 3391763) (lf 47832447049751)) (node (lf 1859747) (lf 105181121517887267174711324) (lf 3285391) (lf 1859747)) (node (lf 9224227824150620029082) (lf 9076870068535266164902) (lf 17046986878) (lf 9224227824150620029082))) (node (node (lf 7305658333200028598407) (lf 1794255) (lf 16577781975) (lf 7305658333200028598407)) (node (lf 972865490509791368) (lf 990910679573217476) (lf 3522869) (lf 972865490509791368)) (node (lf 26940786663433) (lf 69825498701911) (lf 3359103) (lf 26940786663433)) (node (lf 69823216705567) (lf 128108608659657) (lf 14227767348) (lf 69823216705567))) (node (node (lf 918828892453707908) (lf 15906480269) (lf 210015244632158) (lf 918828892453707908)) (node (lf 8117414157133615939732) (lf 9076770979996205891734) (lf 3457353) (lf 8117414157133615939732)) (node (lf 11879686309) (lf 122609976598687) (lf 86871887822876) (lf 11879686309)) (node (lf 2105521) (lf 139104396091597) (lf 15436636262) (lf 2105521))) (node (node (lf 1234000593027235859) (lf 1712209) (lf 17249050865) (lf 1234000593027235859)) (node (lf 10805829789) (lf 1794139) (lf 3277149) (lf 10805829789)) (node (lf 11879702673) (lf 9445746396616225063072) (lf 126454441230366) (lf 11879702673)) (node (lf 8412634141899923931268) (lf 140203907735727) (lf 126459138850916) (lf 8412634141899923931268))))) (node (node (node (node (lf 1106053) (lf 98531217785703672605851654) (lf 8855513644349823500462) (lf 16108052592)) (node (lf 1220629) (lf 62127843418185) (lf 3195139) (lf 1220629)) (node (lf 15100813471) (lf 16846151899) (lf 3473761) (lf 15100813471)) (node (lf 102266595197074) (lf 1044961022799544484) (lf 426019) (lf 102266595197074))) (node (node (lf 13221601413) (lf 99135754527527676485861384) (lf 1859795) (lf 13221601413)) (node (lf 10671546503) (lf 132506252353737) (lf 3178789) (lf 10671546503)) (node (lf 88255274378863047984037892) (lf 123709890928845) (lf 3482023) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 62129454243913) (lf 13422362664) (lf 68723570810925))) (node (node (lf 9740205138888510980100) (lf 6241755205) (lf 17114816699) (lf 9740205138888510980100)) (node (lf 87421711769747) (lf 1761367) (lf 3522871) (lf 87421711769747)) (node (lf 10920940892388331913224) (lf 69825364418591) (lf 85771570872336) (lf 10920940892388331913224)) (node (lf 17114325179) (lf 909419) (lf 1925172) (lf 17114325179))) (node (node (lf 113811198713999) (lf 100949364644900102929432590) (lf 9445881521099734106302) (lf 113811198713999)) (node (lf 7010483411371519295630) (lf 66526963769417) (lf 3260747) (lf 7010483411371519295630)) (node (lf 12684992653) (lf 9371954918371161129118) (lf 13087506460) (lf 12684992653)) (node (lf 1614019) (lf 9298240007368015970476) (lf 123158724870216) (lf 1614019)))) (node (node (node (lf 1204359) (lf 118210990497927) (lf 13577312605488510992432) (lf 17047576702)) (node (lf 14295474325) (lf 62127843385361) (lf 3326211) (lf 14295474325)) (node (lf 10805813393) (lf 68725987057755) (lf 3359079) (lf 10805813393)) (node (lf 170428463505430) (lf 1612349146718330918) (lf 14228414548) (lf 170428463505430))) (node (node (lf 7231862348606289805445) (lf 8560262142083443753096) (lf 991317) (lf 7231862348606289805445)) (node (lf 118208171532423) (lf 14698586323) (lf 3522857) (lf 118208171532423)) (node (lf 30239724216359) (lf 121510330736797) (lf 3449251) (lf 30239724216359)) (node (lf 139100906021021) (lf 57731273269289) (lf 16107044904) (lf 139100906021021))) (node (node (lf 13490004101) (lf 15906513101) (lf 139104127525053) (lf 13490004101)) (node (lf 981886983818403986) (lf 1540282755513507862) (lf 3350935) (lf 981886983818403986)) (node (lf 1532079) (lf 123710025162959) (lf 9664102416) (lf 1532079)) (node (lf 140200551866527) (lf 1941613) (lf 17046683700) (lf 140200551866527))) (node (node (lf 6493974569610265067656) (lf 14027448463) (lf 9408965512754617893054) (lf 6493974569610265067656)) (node (lf 8191210140627843072142) (lf 123709622509769) (lf 3359063) (lf 8191210140627843072142)) (node (lf 16040583343) (lf 12986944728738600517664) (lf 139648446742556) (lf 16040583343)) (node (lf 97926681115943859833552900) (lf 69826572574799) (lf 139651399532616) (lf 97926681115943859833552900)))) (node (node (node (lf 1597587) (lf 127008023044231) (lf 9445818464107209818288) (lf 16912449656)) (node (lf 47830836371475) (lf 114912858284177) (lf 3547567) (lf 47830836371475)) (node (lf 1351843) (lf 68725987057741) (lf 3309933) (lf 1351843)) (node (lf 1414164371881811994) (lf 9076870068535266394278) (lf 16107462768) (lf 1414164371881811994))) (node (node (lf 11208417415) (lf 1695949) (lf 696373) (lf 11208417415)) (node (lf 10805747849) (lf 1744981) (lf 3309867) (lf 10805747849)) (node (lf 127005338427527) (lf 53332690034775) (lf 3187075) (lf 127005338427527)) (node (lf 139100905906333) (lf 62129453998121) (lf 548916) (lf 139100905906333))) (node (node (lf 86321394720901) (lf 13758931085) (lf 1139548160517701820) (lf 86321394720901)) (node (lf 51131384602653) (lf 9076798002144061571270) (lf 3375433) (lf 51131384602653)) (node (lf 7315267629) (lf 122610245099679) (lf 9664659472) (lf 7315267629)) (node (lf 1564833) (lf 139104396091621) (lf 17046683702) (lf 1564833))) (node (node (lf 7674638256168252850312) (lf 16040845519) (lf 17249067249) (lf 7674638256168252850312)) (node (lf 53328528793629) (lf 15101272277) (lf 3490135) (lf 53328528793629)) (node (lf 62125695688745) (lf 9445746397716005191888) (lf 10603642910) (lf 62125695688745)) (node (lf 125908377247941) (lf 132507192058063) (lf 139652339056726) (lf 125908377247941)))) (node (node (node (lf 4630814725) (lf 1646665) (lf 2023635) (lf 4630814725)) (node (lf 47832446984199) (lf 123709085556937) (lf 3211543) (lf 47832446984199)) (node (lf 1351717) (lf 123709890978005) (lf 3342703) (lf 1351717)) (node (lf 1548349) (lf 9076870067985174806694) (lf 426024) (lf 1548349))) (node (node (lf 1122313) (lf 1794243) (lf 206716307046488) (lf 1122313)) (node (lf 1269787) (lf 990910679573217428) (lf 3359031) (lf 1269787)) (node (lf 26940786647049) (lf 53332690001951) (lf 3383707) (lf 26940786647049)) (node (lf 69823216672815) (lf 132506789388489) (lf 14362001460) (lf 69823216672815))) (node (node (lf 87420906365063) (lf 8707854109071898083468) (lf 210015244632126) (lf 87420906365063)) (node (lf 8117414157133615939724) (lf 9076798002144061472918) (lf 3490121) (lf 8117414157133615939724)) (node (lf 15906250925) (lf 140202699579551) (lf 10940022812) (lf 15906250925)) (node (lf 2105505) (lf 139104396091565) (lf 16107724912) (lf 2105505))) (node (node (lf 10134659219) (lf 53331750412361) (lf 17249050849) (lf 10134659219)) (node (lf 88521357631633) (lf 6241869851) (lf 3318163) (lf 88521357631633)) (node (lf 16174686383) (lf 15504023779) (lf 131951999451166) (lf 16174686383)) (node (lf 1630279) (lf 132507191861423) (lf 15301804132) (lf 1630279))))) (node (node (node (node (lf 1204357) (lf 118211393167559) (lf 9372026984762365821102) (lf 983147)) (node (lf 14295408787) (lf 62128917192781) (lf 3227907) (lf 14295408787)) (node (lf 10805829777) (lf 14967070875) (lf 3490145) (lf 10805829777)) (node (lf 1387141674136010772) (lf 1062975421309026468) (lf 1335348) (lf 1387141674136010772))) (node (node (lf 11074183301) (lf 8560262142083443769540) (lf 1126035161941164210) (lf 11074183301)) (node (lf 14429708439) (lf 8855446076609906966728) (lf 3227941) (lf 14429708439)) (node (lf 125905692565637) (lf 139103322218709) (lf 3252619) (lf 125905692565637)) (node (lf 11658900734477227884572) (lf 62129454243881) (lf 14362001448) (lf 11658900734477227884572))) (node (node (lf 9731907719) (lf 7315628109) (lf 2072701) (lf 9731907719)) (node (lf 102815008792731) (lf 52232775721031) (lf 3391803) (lf 102815008792731)) (node (lf 385069) (lf 123710025195735) (lf 86871082516496) (lf 385069)) (node (lf 12819226783) (lf 1941739) (lf 16107044916) (lf 12819226783))) (node (node (lf 96217938911367) (lf 14027448519) (lf 9445881521099733975230) (lf 96217938911367)) (node (lf 8191075032088930599054) (lf 123709622509781) (lf 3293515) (lf 8191075032088930599054)) (node (lf 15906349229) (lf 9371950412022486253726) (lf 126454307012636) (lf 15906349229)) (node (lf 1630403) (lf 1957999) (lf 126457259802696) (lf 1630403)))) (node (node (node (lf 1335431) (lf 127007083520135) (lf 13577312605488242360368) (lf 16107110512)) (node (lf 14295408773) (lf 62128917192721) (lf 3350935) (lf 14295408773)) (node (lf 1319057) (lf 53332555816989) (lf 3424615) (lf 1319057)) (node (lf 170427993604118) (lf 1612345848116068390) (lf 15302156388) (lf 170427993604118))) (node (node (lf 4764917767) (lf 647245) (lf 991285) (lf 4764917767)) (node (lf 963857191810515078) (lf 14295916691) (lf 3195179) (lf 963857191810515078)) (node (lf 30239321546759) (lf 139103053717661) (lf 3473785) (lf 30239321546759)) (node (lf 12684992669) (lf 66527500738601) (lf 983080) (lf 12684992669))) (node (node (lf 13490069641) (lf 14027432077) (lf 1153060609606910172) (lf 13490069641)) (node (lf 1286173) (lf 1540279456911376406) (lf 3547567) (lf 1286173)) (node (lf 1053944579064430754) (lf 140202833862863) (lf 13087408144) (lf 1053944579064430754)) (node (lf 140200551768223) (lf 68727060930605) (lf 15435874358) (lf 140200551768223))) (node (node (lf 7674566190327676371080) (lf 14966972615) (lf 141304359002353) (lf 7674566190327676371080)) (node (lf 8191210140077751713934) (lf 15101272279) (lf 3408215) (lf 8191210140077751713934)) (node (lf 16040452239) (lf 12986944728738600452128) (lf 10940039198) (lf 16040452239)) (node (lf 125907840344261) (lf 69826572574767) (lf 15772319828) (lf 125907840344261)))) (node (node (node (lf 873787397950718084) (lf 7896134315035445444742) (lf 9445818463007429755056) (lf 17046683768)) (node (lf 47832446984211) (lf 132506252353743) (lf 3383707) (lf 47832446984211)) (node (lf 1368227) (lf 53332555702301) (lf 3342701) (lf 1368227)) (node (lf 12819341499) (lf 8781695141208057757862) (lf 983075) (lf 12819341499))) (node (node (lf 13355901063) (lf 1794253) (lf 17114783975) (lf 13355901063)) (node (lf 1220745) (lf 121510330785941) (lf 3326251) (lf 1220745)) (node (lf 95668720124038) (lf 69825498701915) (lf 3219847) (lf 95668720124038)) (node (lf 1564735) (lf 66527500509225) (lf 1597492) (lf 1564735))) (node (node (lf 95118293082253) (lf 15906611405) (lf 1153060608667254972) (lf 95118293082253)) (node (lf 85837127663781805736280084) (lf 8191327264458147414166) (lf 3408201) (lf 85837127663781805736280084)) (node (lf 4094009381) (lf 140202699612319) (lf 138548129792016) (lf 4094009381)) (node (lf 2105535) (lf 132507057823949) (lf 13423370312) (lf 2105535))) (node (node (lf 7674638256168252833928) (lf 14966972559) (lf 17249067233) (lf 7674638256168252833928)) (node (lf 53328528777233) (lf 14564368585) (lf 3539287) (lf 53328528777233)) (node (lf 62125695672361) (lf 9445746397716005191840) (lf 109961766567966) (lf 62125695672361)) (node (lf 125908377182341) (lf 132507192058031) (lf 126458870415456) (lf 125908377182341)))) (node (node (node (lf 9463472261) (lf 99135754527527676485877828) (lf 2023603) (lf 9463472261)) (node (lf 10256632915856606773254) (lf 114912724066449) (lf 3277083) (lf 10256632915856606773254)) (node (lf 29140078370853) (lf 139103322218715) (lf 3375473) (lf 29140078370853)) (node (lf 33539064504349) (lf 1908841) (lf 442408) (lf 33539064504349))) (node (node (lf 40134925950983) (lf 1053962173398220994) (lf 17114833147) (lf 40134925950983)) (node (lf 32437673631771) (lf 972894631594852500) (lf 3424567) (lf 32437673631771)) (node (lf 10920940892388331929636) (lf 69825498701855) (lf 3441023) (lf 10920940892388331929636)) (node (lf 69823216672799) (lf 131957033582792) (lf 15033172020) (lf 69823216672799))) (node (node (lf 96216999387271) (lf 1695823) (lf 210015244501054) (lf 96216999387271)) (node (lf 8117414157133615890572) (lf 53332287348809) (lf 3162443) (lf 8117414157133615890572)) (node (lf 12684992677) (lf 140202699514015) (lf 10469310492) (lf 12684992677)) (node (lf 1153025970829394080) (lf 139104127590605) (lf 983107) (lf 1153025970829394080))) (node (node (lf 12013707411) (lf 62127843434569) (lf 17248952545) (lf 12013707411)) (node (lf 10805829789) (lf 1558297154291458074) (lf 3375457) (lf 10805829789)) (node (lf 11879686289) (lf 1876069) (lf 10604183582) (lf 11879686289)) (node (lf 47834058006599) (lf 140203773452495) (lf 131956831289446) (lf 47834058006599))))) (node (node (node (node (lf 1335429) (lf 113812943986823) (lf 1974385) (lf 1925240)) (node (lf 117108525670547) (lf 62128917192777) (lf 3252619) (lf 117108525670547)) (node (lf 10805813393) (lf 14698569883) (lf 3514795) (lf 10805813393)) (node (lf 34638307581975) (lf 1062977070777794724) (lf 1597603) (lf 34638307581975))) (node (node (lf 13221666949) (lf 7969930299079227113608) (lf 1024121) (lf 13221666949)) (node (lf 14429642887) (lf 8855378520966094717072) (lf 3375401) (lf 14429642887)) (node (lf 94569074278532) (lf 139103322218701) (lf 3375481) (lf 94569074278532)) (node (lf 12685107357) (lf 66527500755017) (lf 15435874344) (lf 12685107357))) (node (node (lf 13490004103) (lf 14027432133) (lf 68726792364093) (lf 13490004103)) (node (lf 120407194837147) (lf 52232641372183) (lf 3277117) (lf 120407194837147)) (node (lf 10994736881380318609442) (lf 140202833862875) (lf 10939924496) (lf 10994736881380318609442)) (node (lf 17114325167) (lf 1958123) (lf 983092) (lf 17114325167))) (node (node (lf 113810124955783) (lf 14966989007) (lf 9445881521099197104318) (lf 113810124955783)) (node (lf 8191210140627843104918) (lf 119311441764553) (lf 3342667) (lf 8191210140627843104918)) (node (lf 15906218125) (lf 1843297) (lf 131951865233436) (lf 15906218125)) (node (lf 1728707) (lf 69826572574823) (lf 131954818023496) (lf 1728707)))) (node (node (node (lf 1597575) (lf 127008023109831) (lf 13577312604388730732592) (lf 138554572243056)) (node (lf 117108525670533) (lf 123709085573321) (lf 3449251) (lf 117108525670533)) (node (lf 1843361) (lf 68725987057749) (lf 3457383) (lf 1843361)) (node (lf 1531963) (lf 13208364209916567142438) (lf 15436374118) (lf 1531963))) (node (node (lf 4765048839) (lf 630851) (lf 1024053) (lf 4765048839)) (node (lf 1237141) (lf 14698602707) (lf 3244331) (lf 1237141)) (node (lf 56628540153895) (lf 9298167940976811278492) (lf 3506553) (lf 56628540153895)) (node (lf 16980091053) (lf 66528037642313) (lf 17046683688) (lf 16980091053))) (node (node (lf 24740957921293) (lf 14832738501) (lf 1153060609606910140) (lf 24740957921293)) (node (lf 51129505521691) (lf 12617996333166656798742) (lf 3178821) (lf 51129505521691)) (node (lf 1417261) (lf 123710025097375) (lf 109960827043856) (lf 1417261)) (node (lf 1564861) (lf 62129722466349) (lf 16107044918) (lf 1564861))) (node (node (lf 7674638247921714299016) (lf 16040714439) (lf 141304359002337) (lf 7674638247921714299016)) (node (lf 1318945) (lf 14564384969) (lf 3424599) (lf 1318945)) (node (lf 8781505959783715618958) (lf 12986944728738332016672) (lf 10603528222) (lf 8781505959783715618958)) (node (lf 125908377215173) (lf 110621361574202983892762670) (lf 14228062292) (lf 125908377215173)))) (node (node (node (lf 1089541) (lf 8486430125394151096454) (lf 2056439) (lf 139654889193596)) (node (lf 47830836371463) (lf 123709085573265) (lf 3178761) (lf 47830836371463)) (node (lf 1466531) (lf 68725987057693) (lf 3211631) (lf 1466531)) (node (lf 12819325083) (lf 9076843046387410583718) (lf 1335416) (lf 12819325083))) (node (node (lf 13356032135) (lf 1695939) (lf 17114783959) (lf 13356032135)) (node (lf 1777801) (lf 121510599237829) (lf 3375413) (lf 1777801)) (node (lf 126455515504802) (lf 53332690001999) (lf 3416479) (lf 126455515504802)) (node (lf 69823216705591) (lf 132506789404901) (lf 13422362676) (lf 69823216705591))) (node (node (lf 918828891648401540) (lf 14832738445) (lf 2089087) (lf 918828891648401540)) (node (lf 85837127663781805736230924) (lf 9076798002144061571222) (lf 3424585) (lf 85837127663781805736230924)) (node (lf 7315365933) (lf 140202699579599) (lf 139647641436176) (lf 7315365933)) (node (lf 1548465) (lf 132507057823917) (lf 14228676692) (lf 1548465))) (node (node (lf 1543675923) (lf 16040714383) (lf 141304224686305) (lf 1543675923)) (node (lf 1297054836638056464) (lf 15101272265) (lf 3440987) (lf 1297054836638056464)) (node (lf 62125695639569) (lf 9445746397715736690848) (lf 117658348077086) (lf 62125695639569)) (node (lf 7822338331541218279556) (lf 140203907735759) (lf 15033368672) (lf 7822338331541218279556)))) (node (node (node (lf 10000343173) (lf 99135754527523827993837576) (lf 2056419) (lf 10000343173)) (node (lf 10671546515) (lf 132506252353741) (lf 3522845) (lf 10671546515)) (node (lf 29139809902597) (lf 139103053766869) (lf 3441009) (lf 29139809902597)) (node (lf 68723570860085) (lf 62129454243941) (lf 548904) (lf 68723570860085))) (node (node (lf 40134925950981) (lf 6241787981) (lf 16980599003) (lf 40134925950981)) (node (lf 50029859676187) (lf 990909030104334484) (lf 3473719) (lf 50029859676187)) (node (lf 10920940888539839889416) (lf 69825364451415) (lf 3473791) (lf 10920940888539839889416)) (node (lf 11732696719070832476190) (lf 131957033566408) (lf 15301640244) (lf 11732696719070832476190))) (node (node (lf 96217938927759) (lf 6376005711) (lf 1720444884026638398) (lf 96217938927759)) (node (lf 1302559) (lf 66526963769431) (lf 3195211) (lf 1302559)) (node (lf 11611185293) (lf 9371954918371161194702) (lf 10469408796) (lf 11611185293)) (node (lf 565315) (lf 139104127590573) (lf 1597560) (lf 565315))) (node (node (lf 12013723795) (lf 62128917192783) (lf 3162371) (lf 12013723795)) (node (lf 10805829777) (lf 14967087323) (lf 3408225) (lf 10805829777)) (node (lf 16174686381) (lf 1062977070778040516) (lf 139648580960286) (lf 16174686381)) (node (lf 56630687899719) (lf 140203773452463) (lf 15436021862) (lf 56630687899719))))))
set_option maxRecDepth 65536 in
private def p2570404 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18660ff82dd0591 0x53230dc1bd08b9 0xde20e1c1c3038e 0x94c02b447588ea) (w 0x10dc1ab82d28c3b 0x188629d84ea8c3f 0x13c4248850f0719 0x7fc1d5812f059e)) (q (w 0x6ec09581888923 0x12bc09181470c47 0x121424084870946 0x7e2251c00108fe) (w 0xae415d83d3004e 0x1896155843f089a 0x13bc247853d08b9 0x189e21082ba891f))) (q (q (w 0x10f42264629889a 0x18b621b82d68c57 0xb6a317c53b0a71 0x16fa16ac2d50836) (w 0xb6e2e285c907a6 0x532318c4170899 0x16e2319c1c1038a 0x114231ac5b705ea)) (q (w 0x13f231bc43d08e2 0x18ee29c86398a76 0x11c430a463d86de 0x18e4275463f8c26) (w 0x1416283850489d7 0x27231cc43d089d 0xa8c1bc409d8936 0x126e29d851c8547)))) (q (q (q (w 0x1392320c3d308a9 0x51c11884b309f6 0x98613082c88c87 0x12d2322c10101d5) (w 0x53225ac147091a 0x22c2dc46478882 0xcb415d46498abe 0x165c2ef80148c97)) (q (w 0x193608785bc8bbf 0x142a294c52b0a51 0x4a401c464f8a76 0x12ce25981468ca3) (w 0xb3a24dc49b0a71 0x7d415e453985be 0x1956182835e8ca7 0x195e07580e304da))) (q (q (w 0x13ba32cc1ef0705 0xb24277c53d0a56 0x197629584d68cb7 0x10f4230465f8a02) (w 0x14f429584bc8cc3 0x198e22e8189097b 0xdfa332c3390591 0x6cc0a6466787ba)) (q (w 0x18ec22e41ab8356 0x122e246848a8367 0x1304246c50709e5 0x110e221814c89e7) (w 0x136a279c4f30319 0x12a625484db8a0e 0x2283c28d06dd 0x12aa242c487090a))))) (q (q (q (q (w 0x124c26144878926 0xa1c1d982208957 0x36e06280da8987 0x872249c4930971) (w 0x12bc0a344b9850e 0x13862708230895f 0x140c290c5230a41 0xdc4334c40f0c77)) (q (w 0x136629184d88cd7 0x2336c05301b9 0xb3223fc48108fe 0xf2422142cd89e6) (w 0x110e21e84628793 0x120624a84bb0319 0xdba061c0c301b1 0xb0224ac2cf09d6))) (q (q (w 0xce42d744bb83ea 0x12403645a58b4a 0x31e06380d880db 0x3ac074809f0195) (w 0x116424d840a81d3 0x1162337c3ed02e6 0x2fc321467187ce 0x15406e40bd817a)) (q (w 0x69c0d6814c817f 0x6b61378404834f 0x190a28fc52b0a3d 0xf340db81bb067e) (w 0x116c22c825f0482 0x147429e840d0816 0x142c286853b0a56 0x9061f3812f071e)))) (q (q (q (w 0xde212fc3430c35 0x143a1e6c3270536 0xd2c1bb450b8a46 0x147c26b4295852a) (w 0x1041458223081e 0x13be27782ca89af 0x143e1da83a90bc9 0x97a28fc3d3089d)) (q (w 0x97e04c834309de 0x2277c24b06f1 0x13c05e448b8916 0x13e07880d501ae) (w 0x88a05ec15b0709 0x2642bd40d58082 0xc05645238b9e 0x14ac28640ad800a))) (q (q (w 0x14ae19282ba8a1b 0x186e0d781a90299 0xb221c8c37b0721 0xec42f3467383fe) (w 0x107c1c24675876a 0x119233cc44d0cef 0xf261e4814d0396 0x119e233841708d1)) (q (w 0x4da234c0230c39 0x45c0c14137822a 0x60e0f28218822f 0x85a10cc3c70805) (w 0x79410a421783ca 0x7de0f181f6842b 0x4d20fcc1e303f1 0xf1c2024115822a)))))) (q (q (q (q (q (w 0xf861e283e0826b 0x49a1e2c3c507c5 0xf1c0d641278226 0xf1e1e083d0835b) (w 0x80a0efc1df03d5 0xf0c1f741eb83c2 0x48e08881228407 0x9821e8c23b0c49)) (q (w 0x5dc26b42618682 0x9061d2824087c7 0x2088c1110945 0x120c00043a58912) (w 0x1e624c80788003 0x51a1f7c4ad028d 0x13140c941478962 0x100e26e82308327))) (q (q (w 0x8c2202c4df0461 0x1394118448389c6 0x8c627382308913 0xbf2131c4e904c5) (w 0x14ec13142fd89ee 0x1e629b807884c7 0x127a0c9c5370325 0x14cc2014499899a)) (q (w 0x629a80008807 0x10121f7c53507dd 0x149425244058a6a 0x128e29284d0893f) (w 0x120a0a3c519028d 0x13ec1d244838a32 0x122627d8488874b 0x52252c4cb0991)))) (q (q (q (w 0x79c00a4237846e 0x78e0f1801483cf 0x520f2c1e50029 0x168400a423b8476) (w 0x12c62ea8014895b 0x52262c5d70029 0x176c00a44c98bc2 0x13362ec80148997)) (q (w 0x52268c5b50029 0x158c00a44d78a9a 0x4e009823c802b 0x8f226ec5870479) (w 0x3c11e40098012 0x8f62c884dc801f 0x12c2256c5810959 0x162c26244b18b12))) (q (q (w 0x13262cc84c8898b 0x1332265c5930995 0x161426844cd8b1e 0x135e2a384d689a3) (w 0xf4200ac55b0029 0xecc1f143d1846a 0xab40f881e687c7 0x137619282bb0582)) (q (w 0x2400780130bbd 0xd3400744df8c0e 0x594228434d868e 0x1084272c3e109c7) (w 0x18a415d82c104a2 0x7fc2e044e7864a 0xf9c2e044e98b6e 0x139422644f78b8a))))) (q (q (q (q (w 0x10a421685be89cb 0xae412884e489f7 0xe6c1f2845a84a3 0xb9c15e4519883e) (w 0x14ce14382228a4b 0x1154228815b0c8d 0x14de21e84648a6b 0x5f60be81790299)) (q (w 0x8c219ac33508b9 0xf1a29dc27f050a 0x14da289c4890a26 0xd4426f4547886e) (w 0xd6c0e485468a9b 0x94c02c435b88e2 0x158e097838c8a8f 0x137a2c3c25508a1))) (q (q (w 0x18e42288255063e 0xd4c26f458b887a 0x4b40c6458f86b2 0x2400784c88b23) (w 0x11c429b45a18c16 0x6e60dc845c8b6b 0x7722eac62f08b9 0xd6416a45d7836a)) (q (w 0x2a405585de8bb3 0x176e23886388153 0x178621c820905a5 0x116230ec46d0cc1) (w 0x11e430846258786 0x11cc30b461188e2 0x78a307c6110c1e 0x1552308c1130052)))) (q (q (q (w 0x88a2aac543065a 0x163c16a46178cbe 0x4140ee40a98152 0xaa42f046478302) (w 0x110422745e185ce 0x184600786108cbf 0x1682288c4ab0a21 0x5322d0c60b0026)) (q (w 0xb620bfc17f02f6 0x185c1b4460b8426 0x4c00784ca8c2f 0x18ec1b644cb8c06) (w 0x79a33ec40f0cf7 0xca431542b18562 0x7403843d987b2 0x1414297467f80e6))) (q (q (w 0x1a0e144836e8d03 0x1c4039801d00b1 0xdde1478376803b 0x1132342c3250581) (w 0x13ac165468787a6 0x1a06340836e89d7 0x79a344c4710885 0xf9c22f468b808e)) (q (w 0x168c1d385a688bf 0x1a361ef8452874f 0xe02347c3af0b55 0x7fc167469186f6) (w 0x6c419686368d27 0xf940b8840a8d2b 0x1a660d9836a8d2f 0xfac0fe826104c5))))))) (q (q (q (q (q (q (w 0x126c20442618c42 0x126e15482b884c7 0x3b407580fd0195 0xbc40f782b881db) (w 0x88626982208d37 0x9e15c80270575 0x3aa34ec3f908cd 0xb6234fc46702da)) (q (w 0x58409346a18872 0x1a8e0d8845082c3 0xaf22d9c42d0b65 0xd7423346a583de) (w 0xcb422946a787ee 0x10f40d7844e8d53 0x9b416c46ab87be 0x16cc2ee46ad85ae))) (q (q (w 0xaec12782bc8b67 0xb4c01a82d68d5f 0x84610882d485a7 0xf4c1c040ab8156) (w 0xce01982d88d63 0x14960f782a90a49 0xaa4174808b0c95 0x76e0ed80b88c97)) (q (w 0x1152106c20d0451 0x43c1ba44ef89de 0x7bc16046b388f6 0x197e1e9865e8d6b) (w 0x1a92108c0a70421 0x9a423346b7855a 0x108422646b984ce 0x91e123824b0572)))) (q (q (q (w 0x89a1b2c10306c9 0x29c16a804704ce 0x194e04686528d77 0x126a35ec6b90825) (w 0xabc16b449b83de 0xe0c0b0837e855f 0x21435b41618846 0x1afe23b86408d6f)) (q (w 0x10f41e9846d0899 0x1b0e19282b88d83 0x11be192846f0c55 0x13120afc15f024d) (w 0x17b400780090026 0xb5c10982b08bdb 0x49a158c43905aa 0x65c06546c58052))) (q (q (w 0xa3c14d800e832f 0x5940ca814c8d8f 0x132a0cac451089a 0x392265c6030012) (w 0x164409140e5832e 0x12bc1d2849f0136 0x9dc10c41238966 0x7ec01c416d82da)) (q (w 0x12fc285838a832f 0xfc421a844284ef 0x127e07a850687e3 0x1192301c33908b1) (w 0xbdc15146c9886a 0x1b2e21082be8547 0x160e2c1842d0b29 0x7da2cac26706f1))))) (q (q (q (q (w 0xc9c27740298052 0x13be23886aa83ef 0x126a1f8c46d07e1 0xbd435b42e785ce) (w 0x91e12482468937 0x13721e8c31f07a1 0xf0428944dd85e2 0x146620b85188a27)) (q (w 0xe62130c34104c1 0x9821a0c3950832 0x4c308426184fa 0xe5628783a684fb) (w 0xa21ccc12f0319 0x11c43644029849e 0x2540c6424f887a 0xcf419d85f2874f))) (q (q (w 0x15dc19c857e8a1f 0xd0c165450f8a1e 0x4c26b43438132 0x135e2a8800f0012) (w 0x1b0a2a8c59506e9 0x54c289457785ca 0x19c20a9c409081a 0xcfc22c45958c7a)) (q (w 0xa8414b80088be7 0x13941ef844c852f 0x18f61d7843a8c23 0x8fe1b7823f06d5) (w 0x902027c583009d 0x160c23f42418b06 0x62c1800088ff 0x1212245c5830915)))) (q (q (q (w 0x160c1d244858b06 0x12ce2c184b2874b 0x12ba25ac5830969 0x160c1f744af8b06) (w 0x51e2c1814687df 0x48a321c5830c85 0xbfc1b041238b06 0x1aae17485f08b07)) (q (w 0x125a241c48309f1 0xa1c206449788fe 0x199616f866489f3 0xde235bc2e10591) (w 0x32a364c10f05da 0x772040c081060e 0x2720adc16502b6 0xbd4160409d8002))) (q (q (w 0xdfa0b2c1f1011a 0x7aa183c3810d8a 0x6220f5c4e10946 0x10b42e144a3825e) (w 0x25416545c38c0e 0x1a2621a86888c0f 0x62629884ab0311 0x10a2bbc2a90aed)) (q (w 0xdc0194043892e 0xde31086188067 0xda224bc4b50a35 0x146e14382dd0672) (w 0x18660ff865b0ce1 0x49a32dc031042d 0x90c1b846c5804a 0x1212111c2810446)))))) (q (q (q (q (q (w 0x12ba096c4af025a 0x55c207428187da 0x93e0e4824e82af 0x131a366c0c501c5) (w 0x19020d2c1a5028e 0x2cc11344c788f2 0x16c02280388167 0x1b460db845c8d9f)) (q (w 0x446090811d0221 0x12ba369c19108b9 0x57a257c17502e6 0x1b561c2815f8042) (w 0x87a2e9c4710ba5 0xe3a01ec201007a 0xedc1bf438f825e 0x6c00c813e8daf))) (q (q (w 0x157a00cc3a70916 0xf7c093401b8362 0x1b5e1bd86d68db3 0x5320e1c5c30385) (w 0x170c319414d8b86 0x6ae2e181aa8c67 0x186a0d3c5c3034d 0x170c1e4461b8b86)) (q (w 0x262e180088793 0x5f229ac5c30a69 0x170c007417d8b86 0x4e2e18012801f) (w 0x5fa1a6c5c30699 0x170c0ca417f8b86 0x1b1e2e186c6832b 0x9f214bc5c3052d)))) (q (q (q (w 0x93c2e0427d8b86 0x272127c5710b96 0x103a03bc5b300ee 0x276204820302e6) (w 0x13322e1c00909a1 0x13360048013001e 0x170e009800f0b85 0x12b600480130959)) (q (w 0x3aa34ec1cd0d39 0x396051806701ca 0x72c233816d01d5 0x72e1e4814d086a) (w 0x119a1e4c1cd0d3d 0xf240e5469f87ca 0x3e407f85428397 0x1564083854481f3))) (q (q (w 0x3140a640f981f2 0x6ac06e80d900aa 0x9b4137846080ab 0x9cc1b040c58306) (w 0x520d5c5370886 0x560048013001e 0x10321e4c00f0959 0xd3c2e1446187d2)) (q (w 0x5fc0ee44ad8692 0x6b60d683928a87 0xe4e04f80a30bbd 0x104a1a7c34f09bd) (w 0xd5426f43fb87f6 0x1b7623b86868db7 0x92c1bc836506e5 0x13942268233046a))))) (q (q (q (q (w 0xfa4098838a86cb 0xfa61ae86da8263 0xb2236dc207001d 0xb1433846df83f6) (w 0x106620c8382858b 0xde230cc3390c31 0x18403946e1853e 0x1b9613484de8dc7)) (q (w 0x1982373c2790439 0x5540d243fd87fa 0x102431d836e82ab 0x44608f81108c77) (w 0x852279c4f30595 0x13bc0e142158062 0x14da375c4650dd3 0x118e21e846304e6))) (q (q (w 0x70a376c2ff0b85 0x57409346ef87b6 0xfc437786388de3 0x19a6334851a87e3) (w 0x1bbe21584330b8d 0xe0a379c0910595 0x17421c1c37f0db2 0xa4420a46d984be)) (q (w 0x10fc0bf81ed04fa 0x163213ec38106fe 0x4642c083ad0d62 0x168a089c39d0226) (w 0x107c13e41198cea 0x9f61e9851f0cbe 0x6aa1c0c3ff0d11 0x1ba431b853705fe)))) (q (q (q (w 0xeb42df41ab886a 0xec42cd43ad8b36 0xec42fe43ff8b8a 0x150433845378b4e) (w 0x163631786708a83 0x13e06b8051009d 0xe02028c1ad072d 0x35e30d81af0386)) (q (w 0x6320d6c3bb04f9 0x44c2c9427784ee 0x18cc2a141138762 0x2400784b084fb) (w 0xfd430d43818026 0x197c0bf43978822 0x7b60f686668963 0x1a422a1c3db0299))) (q (q (w 0xd741c045bf876e 0x107c183465f86aa 0x12f422f4667889a 0x92c272445f8946) (w 0x5741c244bd889a 0x12a625485328d13 0x151a044c0890cd9 0x16cc02140238046)) (q (w 0x7ae0f081ea8087 0x2e11c800b01c9 0x114422a84410a85 0x10fc18e836481cb) (w 0xd3e1a4834e8a87 0x3b22a3c5870c71 0x3240cc40ed839a 0x66621a83fc8193)))))))) (q (q (q (q (q (q (q (w 0x50a0e6c4970405 0x148425f43fd8952 0xe841d485aa892f 0x19d434781188743) (w 0x44e08985808233 0xd2618e834906e9 0xdec2df815d060d 0x12a620f845082bb)) (q (w 0x1a1225fc43f09c9 0x19641788383004a 0x13961bd83b903de 0x161e18f83290791) (w 0xcc419c833b049d 0x196606b8636849f 0x14d60ee81790a69 0x138e21e84e30c55))) (q (q (w 0x342ad832d0989 0x772262c011000e 0x90c0ef455b82f6 0x14c04780dc8cdb) (w 0xc7419385ec80a7 0x3ac1338072811f 0xca426f432780c2 0xca400a4675863e)) (q (w 0xcfc17e4015863e 0x6740d084b285fb 0x1a3e19c82ca867f 0x21c06146918c42) (w 0x19642318674810f 0xbc29c40c3886a 0x1ad2017c09b031a 0x4c0f1453985e2)))) (q (q (q (w 0x7d40f9823d001e 0x18f414386808d63 0x48408e81228d03 0x16dc29c84fa8243) (w 0x16cc09041238c7a 0xc7c19485c28243 0x10341e782808c7b 0x13842578283081e)) (q (w 0x121404b82ca8503 0x15607d8054812f 0x502141c3310d65 0x1aa1e7c1770082) (w 0x123c165448580ba 0x15f4257c1bd0132 0xde41238331069e 0x1744087847b0d66))) (q (q (w 0xbcc192842d0c2a 0x139c2a886b0869f 0xaac342832508f6 0x65a270c2f30a56) (w 0xb3c02e8133008a 0x26430d82a7091e 0x15c4228869b037a 0x12b421f82ab0a86)) (q (w 0x154412383310b86 0x193423d86b306f2 0xb0c042808d09a2 0x172c2c282f3064a) (w 0x138202ec34f0b62 0x18841a185710206 0x16c402e81230a4e 0xd3c2e585c70b8a))))) (q (q (q (q (w 0x7d4273405d864a 0x1a1421685df08f6 0x40e179852b055a 0x17442be81bd091d) (w 0xa0c165842d0c2a 0xc9405781030146 0x40e02e809105e6 0x170c15580af0a55)) (q (w 0x11ec1bc8551048e 0xbcc02e81030c9a 0x26c2c8405d864a 0x40e21685f6815f) (w 0x17602e81238b7a 0x8f40f381e30d85 0xa7c00780090026 0xa8c1bc855107a2))) (q (q (w 0x65e23b82f3064a 0xa7e02e8283821e 0x115422083db04f9 0xa7c081427d88a2) (w 0x16f432681968207 0x1b0a02ec05d0206 0x10b42f7410383f2 0xaac15c41f98b72)) (q (w 0x18aa151c31f053f 0xd741f4867507ba 0xd3e09784808687 0x104a1f8c0d707e1) (w 0x1af41b0447784ce 0xd86233831f0896 0x3ac07183050195 0xaec04281e300ca)))) (q (q (q (w 0xd7a032c2b9004e 0x32e07380e304ea 0x572073c4310bf5 0x38a13ac3d3076e) (w 0x63404880650102 0x9f2032c16f0252 0xd3a040c32d01fa 0x165c06140fd8132)) (q (w 0x38c32a80ea8187 0x13ea071c05f064e 0x70c1fc83610d82 0x6a42c2817f029a) (w 0x10a416d427d835e 0xd9c13e85db088a 0x4bc279427d8586 0x5341aa869c85b7))) (q (q (w 0x6bc0d485850b86 0x170a182c1c90d4e 0x1a9c1828637063e 0x72a182c1c907b2) (w 0x17121a7c0910202 0xcb43514305860a 0xd7e17085e286ab 0xafa1b0c4210571)) (q (w 0xfea15fc3850d8a 0xfe60d4861b02fe 0x1a9a072c61b01c9 0x9c08143fb8392) (w 0x10b42de4103864a 0xbcc08784748897 0x11d6192843d097a 0x2400981e70d85)))))) (q (q (q (q (q (w 0xd1c1a686b1047a 0xf7419282f30d66 0x78c15c434788de 0x214123823d001e) (w 0xde42a18421011a 0xbcc087836509ce 0x114242434d864a 0x2140be83658476)) (q (w 0x8c0d4861b054e 0x184434d80270576 0xaac151845106aa 0x91c2c984cb087e) (w 0xbcc192810f06f2 0xbcc08785508047 0xd32237c32506ab 0x40a1a6c32506aa))) (q (q (w 0xc9425e82470842 0x121611e81e68207 0xd7a13ec30504f9 0x6c4040435f85be) (w 0x19405b80e28103 0x5bc094818d0122 0x4a618a837080cb 0xaec05c82ad0d15)) (q (w 0x10b413e85ca82df 0x5940b7418d880e 0x27c0f1416f85ea 0xbd40b782c10146) (w 0x166a04fc08b02ca 0x10b42e540a3885a 0x16dc27486e684fb 0x5fc1dd81e90826)))) (q (q (q (w 0x9d42c28667057e 0x107c32083d3035e 0x10b434384410842 0x63419c845907ca) (w 0x14bc26d85270c5e 0x720bfc2df0876 0x170a038c07102c6 0x12c213ac58507f2)) (q (w 0x11641f284130b0a 0xca418f83d304ea 0xc241b48279085a 0x14bc317850502fe) (w 0xce416f843b0a4e 0x6bc183417f831a 0xf4c3438641083e 0xf4c0ae85c0831b))) (q (q (w 0xe041f9841082bb 0x5740d684b1072a 0x63418f8329085a 0xe741d483b50226) (w 0x13ec1e980a302fe 0x18d415c41138246 0xdac079856e8247 0x1004233833106ba)) (q (w 0x18c00e415d838e 0x1004233406382fa 0x5fe0d7861b0386 0x6bc0d480630c35) (w 0x7740e4856e80c7 0x14d20c6c0ef01e6 0x4040ee41c3821a 0x56c1f041c78392))))) (q (q (q (q (w 0x13436f822682b7 0x10b42e2427585ea 0xae21c0c113060f 0x784164439585ea) (w 0x110c20d812283c3 0x43403841238dde 0x35c0be812302da 0x152c0d481ef0dd2)) (q (w 0x33421685b70b0a 0xdbc14682790d02 0xec421d852f0a0a 0x35e31583dd05be) (w 0x9f406b842d0035 0x5f4082807081af 0xe3c16382768247 0x5b6097846707ca))) (q (q (w 0x161412785b10dd2 0x10ec293864f085a 0x9f419883b105be 0x13ec051838101ae) (w 0x5fc2e140d78226 0xcc4216817f8b0a 0x10ec297850506d6 0x48a127c2df0762)) (q (w 0x16842ab81a900c2 0xa3412785990a1e 0x14141b5837104f2 0xb7c161843b0a5e) (w 0xcb418f83290762 0x28c1c080d70612 0x7bc17a829e81af 0x7435c82a50b86)))) (q (q (q (w 0x1ba430d817d00be 0x6a42c2854b0ae2 0x3cc31583dd09c6 0x10b400d80cd01ea) (w 0x15c200ec27d01de 0x3cc0bf85c306ba 0xca418f842d0036 0x71413380e8819b)) (q (w 0x155c2bf805f00c6 0x6a430d80f501e6 0x3342cc856b0b42 0x74196831f0652) (w 0x35c07784fb0226 0x102c1ae869e803b 0x63407981710ade 0x6fc1a7818a80c7))) (q (q (w 0x14ec2b78131094a 0xdc419883330676 0x5340c7806306d6 0x193c282852102ba) (w 0x149c297852d0956 0x169c1d0843b0a62 0x161c231859d086a 0x18dc2ae83cb0612)) (q (w 0x1ba434a84ef0c72 0x16042d485ab0b5e 0x71a031c2df0b3e 0x119c1f2840b02e2) (w 0x13411340cd8392 0x9b40f782f501af 0xb0c2c185450aea 0xda413c80f301ea))))))) (q (q (q (q (q (q (w 0x89a074c3090662 0x135c17a804d03ca 0x3c00486b10026 0x3a41ae865f047a) (w 0xcc41b48279050e 0x119a074c0f50612 0x15b437481dd0d2e 0xf2c07980e9019a)) (q (w 0x114418f863907ba 0x1562074c0ef087a 0xf9423380fd06ba 0x5c421a840b0aca) (w 0x1ba42b081dd08c6 0x1bbc0748015098a 0x114419686390796 0x17f2074c0ef087a))) (q (q (w 0x6ac2e7833b05b6 0x164c182857b0a46 0x44c03182df0586 0x3f6216801d09f6) (w 0x6ac374816d0af1 0x193c16185730ada 0x334198843b0a4e 0x14841b583310676)) (q (w 0x10ec297852d0a0a 0xc2431c83cb05be 0x3f41d8843d08a2 0x44c27d801d00c6) (w 0x141429080e8819b 0x10ec293852f0a5a 0x18c07e83b105be 0x33408984fb003a)))) (q (q (q (w 0x134115401d84fa 0x49c33c406385ea 0x414038867f07ba 0x7cc13a40cd80be) (w 0x3f625785b081d3 0x5e407e80cd0ae1 0x141c18482790a96 0x7bc282836b06de)) (q (w 0x186c21d85b70a5e 0x17142c283ff0d02 0x6c419c82df085a 0xb0c03240cd835e) (w 0x14c4255805f08ae 0x1941f2845880cb 0x18bc19c83690612 0x10ec29785050a4e))) (q (q (w 0x3a42db406585be 0x19413c828700e2 0x17c0e286210b62 0x152c2b8852702f2) (w 0x3d4079861b0876 0x6c2e2858507fe 0x6c419c82df085a 0x7406680ef0352)) (q (w 0xe5200dc11309f6 0x70c2a7405f83de 0x1144210805f0b12 0x141c184845d036a) (w 0x14bc317850506d6 0xec4340843b0a4e 0x13ec16f80a30702 0x19600d801d0672))))) (q (q (q (q (w 0x1992038c36108a1 0x134066c22703f6 0x11740b885d681d3 0xc2422a83cb081e) (w 0x3f619c82870a36 0x16dc31a81ef00e1 0x7bc07440718dde 0x1bbc2db86350a96)) (q (w 0xc241b4828d04f2 0x3f403882df0672 0x188431785050a42 0x10ec293852f0a5a) (w 0xb7c216859b0762 0x13ec089830701de 0x6e032801b003a 0x9e400ec1ef04e9))) (q (q (w 0xb7c340836f0b46 0x1c617a86a480cb 0x149a00dc01b0895 0x76403940e98b1a) (w 0x416142812881fb 0x24e1658093012d 0x6a04bc4830631 0x5ba091c36708f2)) (q (w 0x16c07e41298de6 0xce423885ca81fb 0x12ac017848a8263 0xb7c30381e10a62) (w 0xda2017c5270c42 0x18220aec285062a 0x1942a4416d8c4a 0x14bc31085050a0e)))) (q (q (q (w 0x169427d843b0a4e 0x16ac16f82c308e2 0x1961b3801b08f2 0x5fe0f781650705) (w 0x62e1bd837f0892 0x1941ce83a10a6e 0x169434085a303de 0x16ac16f82c308e2)) (q (w 0x13ec1b3801b08f2 0x63636d822680cb 0x762f5801d0aad 0x3a616f80e90875) (w 0xb24165802d03d5 0x63e21685b6805b 0x5b400e80e90059 0x1a04146827f08e2))) (q (q (w 0xdbc1868279060e 0x149c317862106d6 0xb7c21d852f0a0a 0x87401f81de81d3) (w 0x144a0d5c2870986 0x7fc04e8203028a 0x101426785170356 0xa1c0a983c30806)) (q (w 0x3a42168130828b 0x9c40ec867e81d3 0x3f411384c90306 0x7bc17a849b009a) (w 0x143c2f585570202 0x7bc031413188e2 0x4c42f585570772 0xee4115406388e2)))))) (q (q (q (q (q (w 0x9e414680628263 0x6fe238860882a7 0x14bc26d85b30289 0xb7c21d852d0a42) (w 0xa34238801c828b 0xb7c222860f0d02 0xa1c183401d84f2 0x48c297850506de)) (q (w 0x5ba0e1c2df0876 0x164c2f3808b0212 0x1592084c0910ace 0xb040b7c3b90116) (w 0x63c0f782f5044a 0x7ec0e181090ce2 0x9e400e82c90596 0x18841b5836f0612))) (q (q (w 0x14bc28285270c5e 0x48c07482df0876 0x761b3801b09f6 0x16cc04b815306e1) (w 0xccc19b86ef0586 0xce40df84450c1e 0xcdc199860f028a 0x48c074801d0672)) (q (w 0xd9c00d86ef088a 0x141403284fb06fa 0x7616f843b0a5e 0x145c00083a70ba5) (w 0xfc09c81ff013a 0x8b4111821d007a 0x9142078243045e 0xce4307828506e2)))) (q (q (q (w 0x27a01ec445047e 0x15ac28785eb0b32 0x27e04582c0813b 0xb0c07c84710139) (w 0x5dc01e833b0672 0xdc41848245081e 0xce43078285020a 0x1414290801d047e)) (q (w 0x14bc29684ab09b6 0xb7c222843b0a62 0x7603283670036 0x46429b81ef0315) (w 0xea423c803d873a 0xd9c00d8065003a 0x11e4183401d89f6 0x640c385d480cb))) (q (q (w 0x12ac017803f0a66 0x136c13082cb0462 0x188429884870a5e 0x6616f843b0a4e) (w 0x64017c42d0b61 0x100c26781ab0402 0x136c377815d061a 0x18bc238816d0b66)) (q (w 0x14bc282828706d2 0xb7c21d852704c2 0xfc0ba81408033 0x3da000c00107de) (w 0x6dc00084a1079e 0x3842d98607030e 0xe1c1bd83bc8003 0x7a41e5811b070a))))) (q (q (q (q (w 0x10406a840f0286 0x62204ec21b02ee 0x188429884870002 0x24c14040d58a4e) (w 0x6142d840938372 0x1dc25083ef0da6 0xfc06a809301ee 0xfb40ba813b0272)) (q (w 0x90c204840f0a66 0x14c42498097048a 0xb2c35b82010b66 0x1414143836904c2) (w 0x14b4290847102da 0x1bbc317852f09b6 0x10ec2938621088a 0x4017407785be))) (q (q (w 0x1dc19a85f302d2 0x1adc1658201013a 0x194143827d0032 0x7427d837d02da) (w 0x18bc3108531090e 0x148429784db0a4e 0x28c16f843b0a5a 0xd9c00d847908e2)) (q (w 0x419c827c8003 0x61b3801b08e2 0x66196808b0251 0xbe1b380650035) (w 0x33414e82930791 0x7bc07a8549009a 0x642ae406585ea 0x16bc2d282a300ca)))) (q (q (q (w 0x168c23881ef05ea 0x6c16f82c30b02 0x168200cc0ef06ce 0x76a032c29d0526) (w 0x794167808d0122 0x19411380fd03f6 0xbd424d804d0546 0x16642ab857f03de)) (q (w 0x32a03bc4710bd6 0xcd417e81b50176 0xda413f802d05f2 0x2440b683670586) (w 0x10b42e0402d8596 0x59402f81610772 0x35c2a2409383de 0xc241b4802d04f2))) (q (q (w 0xb240fd858d0126 0x1dc0c781ef05ea 0x18bc29480ef02ba 0x4017852f0a0a) (w 0xb7c21d85270c42 0xd9c00d847109f6 0xb600e80f301ea 0x7bc17a82a300c9)) (q (w 0xce403185eb0aae 0x13ec16180f5005a 0x6c2388001003a 0xcb404f402d86ce) (w 0x17ac2b581ef05ea 0xb04216864880c7 0x332032c2f503de 0x155400a804d0526))))))))) (q (q (q (q (q (q (q (q (w 0x1bbc2228065065a 0x5617a81ef0c42 0x17c160816f02c1 0x103418483e702ca) (w 0x54146817706d2 0x14140c781ef05ea 0xbc29685210a5e 0x10ec29386210032)) (q (w 0xb4031801d05be 0x41b3801b08e2 0xb4031833909f6 0x13ec1b3801b08e2) (w 0xe8401e40018002 0x41b3801b08f2 0x12bc300400189f6 0x79a00ac5cd0af2))) (q (q (w 0xa0c08940198012 0x1a2415f401d88f2 0xbe000844a805b 0xb0c01ec4750699) (w 0x19ca026c02f003a 0x43c17983750662 0x11bc1a34063864a 0x149c310806280cb)) (q (w 0x4640c782e10876 0x13341a4801480c7 0xdd41bc8331048e 0xc94087835505e6) (w 0x18c03285e505c2 0x11ec017801d009a 0x2340b04015805e 0x18bc1628388809b)))) (q (q (q (w 0xf2031c3e70c9e 0x7401782c308f6 0x11ec2378022807b 0x1de1aa85a08047) (w 0x9e41b983310ce1 0x14b431785210812 0x24e1f3843b0a4e 0x14341c481fb0165)) (q (w 0xde419886710a7a 0x1474204827906e6 0x1dc1f3809300c6 0x11341e583dd00ca) (w 0xbc40f782a30742 0xc9429c869b0842 0xbc01e847b0046 0x17e200ec015003a))) (q (q (w 0x1332011c01d0852 0x11ec22683dd06aa 0x108417881ef0546 0x17d419280230d36) (w 0x5600a8001003a 0x6c00a847100b9 0x19200ec35f0002 0x54000805d08e2)) (q (w 0x63a000c01d007a 0x6a000c00105c2 0xdfc272817f0892 0x541dc837b03de) (w 0x171a000c001007a 0x5600085fb0862 0x6e2fb82dd0bd1 0xe4200ec4d3043d))))) (q (q (q (q (w 0x4ac096402387e6 0xb0402682b8805f 0x1361d984f8807b 0x115202ec31d0d65) (w 0x16e2031c3db035e 0x9bc20940658dde 0xbac1a5837680ef 0x25e21585c68127)) (q (w 0x7e404b843303f1 0x15da051c325013f 0x3c009823d03c6 0x2ce15082970bda) (w 0x7e40cb8247054d 0xdd42a883450166 0x11ec37780a30d92 0x172051c2ed021e))) (q (q (w 0x10ac2f6405d868a 0x79c26f81e30d86 0x240078013047a 0x24c176805d079a) (w 0x17623d810f0146 0x24e215842d0b71 0xf1a04ec28b0139 0x1862051c4b50a2a)) (q (w 0xd442e140b385ba 0x403240cb86ae 0xb7424a40018b76 0x16fa032c1ff050e) (w 0x3d434140cd87a6 0x4421685de81ab 0x1e2c2800d000e 0x362ef842d09a1)))) (q (q (q (w 0xdd2008c1bd08bd 0x150206bc3450636 0x56405e40e18956 0x3a604682bc817b) (w 0x1aa011c20f0045 0xaba03ac07504d6 0x7fc16640f786a6 0x9ec24a40f9825e)) (q (w 0x9f430a40fd866e 0xbfc13686b0820b 0x10e415482b105b2 0x9bc13982d48213) (w 0x46619186e08227 0x3a208dc3530d61 0x4c40c1412383e2 0x1342001c0030096))) (q (q (w 0x7e00f8085008e 0x4a61198239065d 0xbfc13382490b85 0xc5c32482ba8257) (w 0x1342096c2b30612 0xdb2098c0a70142 0xca415c41398366 0x50637484628277)) (q (w 0x17220a2c50d0715 0x109c2e34153884e 0x116c0a2853c82b3 0x5ec30d84b0828b) (w 0x1ab41ea86ec82bb 0x134420c838705a6 0x2340428131024e 0xaa417482bd007a)))))) (q (q (q (q (q (w 0xb5c1818424807b 0x109203dc07b00fa 0xaf4180810900fe 0x10e4154807b0576) (w 0x10e4011407b86f6 0x1ac41ea86d68047 0x16dc1da859a80fb 0x824095822480ff)) (q (w 0xea42cd41098bc2 0x7bc17381090b82 0xba41d6839d00fe 0x16002807a80ff) (w 0x109409a814b022d 0x84c18180cb0736 0x10e4154803305a6 0x194c2684033846a))) (q (q (w 0xaa42c280050066 0x4c416c400586f6 0x21421c84d10426 0xae412a8385004a) (w 0x142e186b10d5e 0x4c2002c37b0552 0xaa400286ad0ca6 0xaf2002c2e90872)) (q (w 0xba4042807b0d62 0x182c11d40258552 0x7d43588131004a 0x9621c82a90b0a) (w 0xedc36b83d70079 0xcc17480248067 0x1600283b70046 0xf42012c0cb0c59)))) (q (q (q (w 0x4b42e4803388f2 0x10ec297850506d6 0x192407985b705c6 0x3a201ec2b30576) (w 0x24c03dc1f50552 0x4ac16a813109f6 0x24c17482650002 0x18f404940cb8002)) (q (w 0x4bc2cd40cb8196 0x171c065815281d3 0x42623c86868197 0x45e1a983590b85) (w 0x24a095c47902b9 0x171c00080cb05ce 0x4b621b81408197 0x50623884370dd5))) (q (q (w 0x14940f7801f044d 0x410280970b72 0x4b200fc0cb0b8e 0x18f417340cb88e2) (w 0x7c04985c70002 0x171c00082ef0b8e 0x12e025868a803f 0xfdc1ab84370c39)) (q (w 0x171c00f84fa8127 0x8e1db8022803f 0x1a8202cc16300b1 0x6f434c412d8426) (w 0x9407985cb067a 0x172432583290abe 0xc2417482a9084e 0xaf40fa84fa82a7))))) (q (q (q (q (w 0x4c404682e90552 0x1ac409d41318b8e 0xd4421384fb0b92 0x10dc31680250d5a) (w 0x9609882e90552 0x1ac4340803d0b89 0xb8c27d863d0572 0x109c2e4801f0b6e)) (q (w 0x45c2de857101e6 0x157c03f8331068a 0xae435881f30c96 0x109c2e4863d09f6) (w 0xe3201ec2a905d2 0x142e0807f01d2 0x42427d40e989f6 0x15c2084c4270b92))) (q (q (w 0x116c0da81bd0c8a 0x14fc08484f7022f 0x7ec01880e90a16 0x10fc01e82d50b62) (w 0xae404286b109a2 0xaa431e80270576 0x942e5813105d2 0x13ec00284270b92)) (q (w 0xa1c0798594807b 0xd642de857105c6 0x45a09dc3310696 0x9c41c4850b0a7e) (w 0x13dc09d82d503f6 0x16f208bc5c10b8a 0x42421d832505c6 0x109c2e4801f0b6e)))) (q (q (q (w 0x7ec074864f0a4e 0x16c408b841705aa 0x157c01e82a90d5a 0x172400f85b70c96) (w 0x172c27d8005084e 0xba4098807f004a 0xb8c0a9810881d3 0xd2c1ac85bd0ae2)) (q (w 0x105c2d8811701d2 0x16dc2af803d0d5a 0x1724002801f0c96 0xba4154842709f6) (w 0x942e5807f0262 0x69c06d40058b8e 0xf6200fc17902fa 0x5ac330402588da))) (q (q (w 0x11b421e8465032a 0x1fe35582ba807b 0x3ec0be81c10d99 0x3a636a825a81b7) (w 0x184a084c32908a5 0x1bbc2f74117885e 0x94c12680e88263 0x8da09dc25704b2)) (q (w 0x3320a9c085011a 0xa61e986d70052 0x23a066c47307f5 0xd7c00d408f864a) (w 0x22608380888037 0x6b2083c47107e1 0x11e4072415d88f2 0x20623c808081cb))))))) (q (q (q (q (q (q (w 0x72a051c3c10145 0x7f407e4163800e 0x7e085801e81fb 0x32027c0f1009d) (w 0xc6c34d40f18012 0x5dc021410b8556 0x16e2021c13f027a 0x17240008097000a)) (q (w 0x196a000c1590b8e 0x99c005400584e2 0x1cc035824d054a 0x35a005c05b008a) (w 0x6dc0c9405b85ca 0x25e19080c680d7 0x4b2063c3570a99 0x10b430640d7814e))) (q (q (w 0x4ac20a412d8002 0x4f623c83b707a6 0x320acc03501d5 0x190a029c053010e) (w 0x98c30141658cde 0x1b6086806c82d3 0x40e192810306f1 0x62086c0a50bb1)) (q (w 0x6614d828f0d8e 0x3c20b5c0090909 0x5aa009c013001e 0xca400940f1801e) (w 0x1ac415c416b863e 0xc7c11a84be82db 0x187c137866082df 0x20bac43706ae)))) (q (q (q (w 0x5ee2d68179885a 0x18a0bfc2050d75 0xcac009406388f2 0x154400941898642) (w 0x16320c5c47b03ee 0x92426f418f8672 0x1bc41c2419385fe 0xae41608423011a)) (q (w 0x23604684ba834f 0x5120d5c6210595 0x22c0384145825e 0x76c0e480ac80e3) (w 0xe140b3802a815b 0x2b4235402b824a 0x902062c0c5015b 0x17442a9861302ee))) (q (q (w 0x10b430285f10bfe 0x57c082806d024b 0xac2d983c5070a 0x10a015c2a90846) (w 0x129c1d380af0242 0x63c07081bb036e 0xf9c0978339028a 0x17fc2e886150bee)) (q (w 0x137421686050be2 0x86c0bd812d0056 0x31400b81fb073a 0x79420d84210552) (w 0x9b4138820702a6 0xee4119822704de 0x12c17a822b0776 0x400381ef0936))))) (q (q (q (q (w 0x119c09281048057 0x5ec08081d30b06 0x2e415485b303b6 0x1bc09682f5056a) (w 0x49c0a480bd0432 0xca41918255070a 0xd400181fb0776 0xee415481830062)) (q (w 0xbd40f782270456 0x409d80070096 0x126c155802b01e2 0x10b408b40038846) (w 0xc07483dd0063 0x7bc01580f10002 0xe24d82ab0846 0x22015c249065d))) (q (q (w 0x5cc230400984ca 0x5840f68008806b 0x422004c4230452 0x3c40b5824b034e) (w 0x114a021c2ab0842 0x6f40a2406d834e 0xe4c1f3857d0ba2 0x183422281db0c7e)) (q (w 0xce433d840c80df 0x2b430a40b987ce 0x3d40bb806f0172 0x18342ff85530ad2) (w 0x10b42f885ad0bee 0xad418482a90836 0x1be210806d065a 0x15a407a81770171)))) (q (q (q (w 0x17dc30685ff0aa6 0x10b4056c5f10b5a 0xcb40378661020a 0x108420d806d0612) (w 0x18fc330406d8552 0x103c28e818f0c2a 0x18342ff855302ee 0x10b42f885ad0bee)) (q (w 0xa4c133806d0796 0xeec1dc804304d2 0xc42228009073a 0xaa420d82f503de) (w 0xc00c82790096 0x424d82ab000e 0xc8c363818c8007 0x11c02f81ef0216))) (q (q (w 0xc091849b001a 0xee4106400985ea 0x5ac17f802a8033 0x82c0bf82d5044e) (w 0xae02382f5014e 0x994018c16b022d 0xc02f81790002 0x4dc0a580ec8087)) (q (w 0x13c0cd85da8097 0xf2c24c8521006a 0xdb433e85090a06 0x3d40bb86050676) (w 0xe4c0258038806b 0x2b430a80350afa 0x99c094826b0aa6 0xc411c825d0526)))))) (q (q (q (q (q (w 0x18342ff85690b5a 0x10c114839d0bee 0x20c00085b304f2 0x11c00c83090d4a) (w 0x2401581790be2 0xbd4091849b001a 0x7bc001807100be 0x89c10380308013)) (q (w 0x3402381790012 0x48c0f780010936 0x26001805f05ea 0x8ac112804703c9) (w 0x48c24d85de8033 0x45a015c2f50006 0x4015800f063e 0x64148805f0492))) (q (q (w 0xbd400181230776 0x2400381ef0936 0x3c2001c001085a 0x4a004c2ad0556) (w 0xc1aa819702de 0xbdc08783cd064a 0x17c200cc09f08f6 0x11ba015c5e90d26)) (q (w 0xb2018c09f08f6 0x107c210843f0d62 0x541e986bf0dba 0x17c4377808f0262) (w 0xb6216805d0062 0x10fc0c582f30bdd 0x1bbc087847b08a2 0xc4377808f085a)))) (q (q (q (w 0x14ac0428364806b 0x164009800902fa 0xde40468247054e 0x186c04f82f30206) (w 0x23c01a81a90362 0xb4003810f0dde 0x400c847b0062 0x661ee80128013)) (q (w 0x158a005c0ff0015 0x29c2ef402d8a22 0xc2fd40318142 0xe6128844c806b) (w 0x3e194831f001d 0x10e1d183af0bfd 0x114a023c43d0a8d 0xd64055404b8cee))) (q (q (w 0x1661338192809f 0x4f202fc00702b9 0x8cc03e406d800e 0x1c616e80fc80df) (w 0x73203ec43d0281 0x3ec029408d8786 0x23e08f812080a7 0x27204fc3b307f9)) (q (w 0x14075409d880e 0x84400786308143 0x11da007c2a905a6 0x4ac007836304e6) (w 0xb4251400f87a6 0x1de1328076805b 0xe5c320805f0051 0xa609583b707a6))))) (q (q (q (q (w 0x5ac1a880190c55 0x4a00cc0cb00fa 0xb9414a805b0232 0x16e0a881568027) (w 0x17e0028159042d 0x13203ec08b0575 0x31a026c3ed02e6 0x1c21b803d004a)) (q (w 0xe7c01a85e8807b 0x3201ac5ff0086 0x10e154808501ae 0x137a03ec6ab00f9) (w 0x46a011c02300de 0x6d40a2406f86b2 0x2a430a805f07ce 0xd6c080804f00de))) (q (q (w 0x174430680350bfe 0x7cc00182c30d56 0x4619e8010806b 0x4430a863f0031) (w 0x10c42fd80350afa 0x10c00685ff0ba2 0x1fc01382b9010a 0xb0c2f782a90d56)) (q (w 0x1c30686130612 0x462fb85ad0866 0xae435880310d59 0xc442f786ab004e) (w 0x18c4210843f0ad2 0x131c1e986870362 0x39c23c83090586 0x462fb86130022)))) (q (q (q (w 0x17bc2b482a900f9 0x17dc008830f062e 0x45a008c3090586 0x46008802780ba) (w 0xd604986750079 0x1a40308189003d 0x53200fc00701b6 0x1c319403d800e)) (q (w 0x13e003861a8087 0x79a02ec00702f9 0x1c0ca405f800e 0x1f6003810680d3) (w 0x196203fc0070dd1 0x1c0724085800e 0x15600380548127 0x202053c0070a69))) (q (q (w 0x1c0954081800e 0x2ae00381528153 0xa200cc0070031 0x1c0074029800e) (w 0x3dc0b5816c800f 0xae2007c2a90d5a 0x43416a816b00de 0x282037c0a50552)) (q (w 0x5140da806f05a2 0x3c21c85ff07ce 0x18341d980a50202 0xb0c2f786ab0bd2) (w 0x6f40798138801f 0x44007857d067a 0x18342fb85e9050e 0x132007c0e70ba2)))))))) (q (q (q (q (q (q (q (w 0x3a008c623092e 0x5d40b5400f8866 0xaa435580190072 0x17ba00cc43d0586) (w 0x18fc00c80398866 0x11142d6800f0c2a 0x39a007c1170ad2 0x10cc2f780198006)) (q (w 0x3e013800f009b 0x3ac2fd81cf0a3d 0xb5c00284170862 0xb0c35582a905aa) (w 0x17ea002c101014a 0xca421882b903e6 0x3c2c78004804f 0xb5402c8412800b))) (q (q (w 0xc403b86290226 0x1ec05483d30156 0x1421885fb000e 0x11e4019802709be) (w 0x1aac1548457001e 0x10cc08b82c30bde 0x3c01a8116800b 0x1601c80050c2a)) (q (w 0x1aac1e8802301cd 0x1e00782c30bde 0x1c159802901cd 0x1408b800f08f2) (w 0x1e33a8062800b 0x3c23e80130071 0xe400c8005021e 0x143258038800b)))) (q (q (q (w 0x148404e4005822e 0x592007c4870cba 0x4e19c830b0626 0x104420a82470dc9) (w 0x13ac1b7402387a2 0x17c400d86150672 0x17a41438367000a 0x3e421a85fe804f)) (q (w 0x15f42e881c90b6a 0x6c2f483310676 0xa61b380050be2 0x118c218807f0bf5) (w 0x17fc04284350cea 0x9c238802900ca 0x17c430981310b5a 0x9e30685e9000a))) (q (q (w 0x1e406782fb0181 0x51c259849d074a 0x195c13882148063 0x181c368802e8067) (w 0xbe310862f0902 0x13b424781b70061 0xbc27e851b0d1e 0x4419c811d023e)) (q (w 0x6140d584b6805f 0xc619c8201005e 0x124c057802f0309 0xc416784f50956) (w 0x4cc367402f8672 0x22402980550726 0xc2406885690362 0x147404e851b0aa6))))) (q (q (q (q (w 0xecc25384d309fa 0x7ec34880318106 0xbc07c85ff0262 0x17c430980df0ba2) (w 0xd62ee8605000a 0x7a418480b10581 0x6d425c851b0066 0x123c26c84fd0062)) (q (w 0xd416784f10c42 0x17fc1d980ef0262 0x20c19c845701f2 0x6c06f85d1005e) (w 0x17c430985e906ce 0x39c2ee8605000a 0x724061402f8c1a 0x17fc01786150c7e))) (q (q (w 0x184c09885d101f2 0x142f8801b0bd2 0xbe2d6802706ce 0x15a434a86d90c29) (w 0x9c017857d01e6 0x4c42f883670036 0x4c400c80050c26 0xfd415b8092804f)) (q (w 0x1b5c1db84110046 0x39c017c0a907a6 0x4c424880318bfe 0x17442f480050be2) (w 0x17c419c83670036 0xb3201ac04d000a 0xa40154039825e 0x12342fd80030036)))) (q (q (q (w 0x17441cc84c10862 0xd430a807d0bfe 0x4c401384790b5a 0xd9c00285f10c26) (w 0x9e0e780be8007 0xa60ff80390ba1 0xae00285f10bfe 0x17a2001c42f0005)) (q (w 0x17c41b3801b0052 0x3c2fd4029800a 0x10c428485010a06 0xecc1b3801b093e) (w 0x142f883390bd2 0xf406484de801f 0x1074229868d07ba 0xefc1bd839b082e))) (q (q (w 0x13c33a81350682 0x2c0718327022a 0x40401986130262 0xf2c1848668806b) (w 0x764220844f014e 0xd40b8805d03ae 0xa1c309810106ce 0x185405985ff0766)) (q (w 0xd62f4860d0be2 0x105c1ef83bf00a1 0xe603484550952 0x18bc22782650a31) (w 0x18427e816700e6 0xc2433a851b00ea 0x74400581150072 0x7140ea8043039e)))))) (q (q (q (q (q (w 0x3c2a98035036a 0x16b404883670ad2 0x174404c857d0202 0x17fc30981310006) (w 0x142f886150166 0xf8a005c5e90c1a 0x12c26783cb0cda 0x5c01081f508fe)) (q (w 0xf741ef8056802f 0x91403580a28043 0x14cc1f1814f09aa 0x1aa436581e908d2) (w 0x10c42fd80170042 0x2542ee85530082 0xd9c00d86ef0136 0x17a42d680110766))) (q (q (w 0x22c06c80bb01ba 0xc04c857d0202 0x4c419681b10be2 0x15201ac613000a) (w 0x4440a1403981c6 0x13fc255848700d6 0x1040bb851b0a12 0x18142ee8553006a)) (q (w 0x17a41d9809b012a 0x22c06c80bb0b5a 0x174404c857d0202 0xcb40d885f10006) (w 0xd630980050262 0x7c02a81c501c5 0x2c196808b006a 0x15f4080809106ce)))) (q (q (q (w 0x17c400185d10132 0x183400286130262 0x7a430b400b8c2a 0xf615d82bd0612) (w 0x12e022804900bd 0x154c01a800f0ad1 0x2d401e82ad0096 0xce4005803b016e)) (q (w 0x17c400d81310c2a 0xecc1438367000a 0x2e2d685e90c1a 0x11c4277834302c5) (w 0x24400580e7001f 0x174404c857d0202 0x17c430981310006 0xdc018400b800a))) (q (q (w 0x17c4309813109fa 0x13a01ac5e9000a 0xf60c0864701c6 0xb60ff83ab0059) (w 0x10c00382990dc5 0x1e0c08131007a 0x7fc01b81e90039 0x8c2ff82bd073a)) (q (w 0x341e9802f055a 0xec05b80b5002a 0x60400380450092 0xce401a80d50aa6) (w 0x6c2f481010c2a 0x2042b483670be2 0x1e00286130262 0xfa433a869d0125))))) (q (q (q (q (w 0x11e40038025019a 0x2642be80910016 0x184c09880030ba2 0x4c400c80050be2) (w 0xdc1104003885e 0xa2402081ff0756 0x2e0138042800f 0xc5418680710911)) (q (w 0x69200cc0d3067e 0x123c29081b700b6 0x177400c82cb09e2 0x6c19c80030c0a) (w 0x441d9828706ce 0x17a42e8860d0b5a 0x6630a80050be2 0x146a00ec69109f9))) (q (q (w 0xd9c00d801d0032 0x185430680050be2 0x111c00940198bd2 0x6621780188027) (w 0xdbc244826109f9 0x34c19f8315061a 0x154a00ec2870672 0x17bc2ee8089002e)) (q (w 0x1b2a00bc5fb0612 0x5dc354809f03d2 0x8e2a980210082 0x6c2f48431002d) (w 0x3741b380050be2 0xc0cd85ef0116 0x19c32840178612 0x1ac405b80330cc6)))) (q (q (q (w 0x1b2c31381d50322 0x8c354845502aa 0xce421885fb0042 0x22c06e80970122) (w 0x26c3098017001a 0x15a40438019012a 0x18143068011003a 0x15f418481010bba)) (q (w 0xd9c00d85ad04be 0x1bbc2f780030336 0x142f885e90ba2 0x11401c40218c2a) (w 0x34010801f0016 0x15a40458087002e 0x18142ee8309003a 0x1bbc2f780030336))) (q (q (w 0x6c12f857d0202 0x1854306801106ce 0x25404885e90b5a 0x17c42e880190136) (w 0x1172005c613000a 0xe9401f813f030e 0x1b4402d84b3011e 0x12ac243862f0a42)) (q (w 0x146c28484fd0a06 0x441d982870672 0x5a2006c09b012a 0x68c223801307d6) (w 0x64006800b033e 0x177430682870766 0x18542f480030c0a 0x17442d680050be2))))))) (q (q (q (w 0x24c021855a8017 0xb42ff400d80c6 0xa6400a81b500da 0x4600285f10c8e) (w 0x442a980070061 0x66c23c800d0cea 0x1bbc2f783390006 0x97c2be81010bd2)) (q (w 0xd9c00d85ad0ba2 0x2c00285f10c2a 0x2440154007822e 0xfa40ad8199001e) (w 0x2e09881010392 0x19ac31d81730119 0xcec04c80f30922 0x16b41d9800b0afa))) (q (q (w 0xc2402383670036 0x17c42ed83cb0c6e 0x15a40d0819d04ba 0x18fc2c585d10d2a) (w 0x4c4001819b08ae 0xa1c0038613000a 0xa2005c5e90c1a 0x16b42be85ff0132)) (q (w 0x174400580cd00fa 0x184c31f81310b16 0xc0cd80050be2 0x134217800708ae) (w 0x17dc00481168007 0x842d0006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570404 : (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) p2570404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h76 h92 h96
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1774,Z2852,Z4153⟩,⟨(R u65 Z450 65),Z2022,Z3318,(R u65 Z450 65)⟩,⟨(R u96 (R u76 Z809 76) 96),(R u101 Z2310 101),Z3760,(R u96 (R u76 Z809 76) 96)⟩,⟨(R u96 Z1228 96),(R Z2589 u122 122),(R Z3982 u84 84),(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z67 65),Z1843,(R u121 Z2940 121),(R u65 Z67 65)⟩,⟨(R u76 Z542 76),Z2052,Z3470,(R u76 Z542 76)⟩,⟨Z898,Z2362,Z3829,Z898⟩,⟨Z1517,Z2652,(R Z4021 u84 84),Z1517⟩⟩,⟨⟨Z160,(R u37 Z1908 37),(R u121 Z3138 121),Z160⟩,⟨(R Z642 u5 5),(R Z2169 u122 122),Z3578,(R Z642 u5 5)⟩,⟨(R Z1014 u28 28),Z2399,Z3886,(R Z1014 u28 28)⟩,⟨(R u96 Z1582 96),(R u37 (R u21 Z2710 21) 37),(R Z4043 u90 90),(R u96 Z1582 96)⟩⟩,⟨⟨Z335,(R u37 Z1971 37),Z3258,Z335⟩,⟨Z730,Z2231,Z3665,Z730⟩,⟨(R u85 Z1109 85),Z2430,(R Z3945 u91 91),(R u85 Z1109 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2802,Z4102,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1799,(R Z2880 u64 64),Z4160⟩,⟨(R u76 Z496 76),Z2029,Z3325,(R u76 Z496 76)⟩,⟨(R u96 (R u76 Z815 76) 96),Z2329,Z3764,(R u96 (R u76 Z815 76) 96)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2615 u49 49) u59 59),Z3994,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z71 65),Z1868,(R u58 (R u57 Z2948 57) 58),(R u65 Z71 65)⟩,⟨Z551,(R u121 Z2093 121),Z3514,Z551⟩,⟨Z936,Z2372,Z3860,Z936⟩,⟨(R u96 Z1530 96),Z2656,(R Z4028 u84 84),(R u96 Z1530 96)⟩⟩,⟨⟨(R u76 Z178 76),(R u101 Z1933 101),Z3198,(R u76 Z178 76)⟩,⟨Z660,(R (R Z2191 u41 41) u59 59),Z3612,Z660⟩,⟨(R u85 Z1060 85),Z2412,(R Z3900 u84 84),(R u85 Z1060 85)⟩,⟨(R u96 Z1589 96),(R u101 (R u85 Z2746 85) 101),(R Z4048 u90 90),(R u96 Z1589 96)⟩⟩,⟨⟨Z382,(R u101 Z1987 101),Z3262,Z382⟩,⟨Z774,(R u76 Z2253 76),Z3680,Z774⟩,⟨(R u21 Z1144 21),(R Z2456 u64 64),(R Z3958 u124 124),(R u21 Z1144 21)⟩,⟨Z1712,Z2813,(R Z4111 u124 124),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1809,Z2907,Z4164⟩,⟨Z512,Z2043,Z3335,Z512⟩,⟨(R u21 (R u1 Z836 1) 21),Z2342,Z3792,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1449 21),Z2641,Z4008,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2955 57) 58),(R u65 Z127 65)⟩,⟨(R u92 (R u76 Z601 76) 92),(R u121 Z2106 121),Z3522,(R u92 (R u76 Z601 76) 92)⟩,⟨Z954,Z2382,Z3864,Z954⟩,⟨(R u96 Z1542 96),Z2665,(R (R Z4034 u90 90) u91 91),(R u96 Z1542 96)⟩⟩,⟨⟨Z262,(R u101 Z1937 101),(R Z3207 u122 122),Z262⟩,⟨Z684,Z2213,Z3645,Z684⟩,⟨(R u21 Z1078 21),Z2420,Z3913,(R u21 Z1078 21)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z2778,(R (R Z4062 u91 91) u124 124),(R u96 (R u92 Z1637 92) 96)⟩⟩,⟨⟨Z403,(R u101 Z1997 101),(R u96 Z3294 96),Z403⟩,⟨Z779,Z2260,Z3721,Z779⟩,⟨Z1182,(R Z2461 u64 64),(R Z3964 u90 90),Z1182⟩,⟨Z1753,Z2837,(R Z4130 u124 124),Z1753⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1817,(R u121 Z2936 121),(R u1 Z39 1)⟩,⟨Z531,Z2047,Z3403,Z531⟩,⟨(R u85 (R u65 Z875 65) 85),Z2354,Z3823,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1496,Z2645,Z4016,Z1496⟩⟩,⟨⟨Z139,(R u101 Z1895 101),(R u121 Z3039 121),Z139⟩,⟨(R u76 Z613 76),(R Z2164 u122 122),Z3570,(R u76 Z613 76)⟩,⟨Z995,Z2388,Z3880,Z995⟩,⟨Z1569,Z2676,(R Z4039 u90 90),Z1569⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1941 101),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z298 u69 69)⟩,⟨Z720,Z2220,Z3656,Z720⟩,⟨(R u85 Z1103 85),Z2426,Z3940,(R u85 Z1103 85)⟩,⟨(R u96 (R u92 Z1650 92) 96),Z2793,Z4090,(R u96 (R u92 Z1650 92) 96)⟩⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z2011,(R u96 Z3305 96),(R (R Z429 u25 25) u41 41)⟩,⟨(R u76 Z804 76),Z2276,Z3746,(R u76 Z804 76)⟩,⟨(R u96 Z1216 96),Z2487,Z3974,(R u96 Z1216 96)⟩,⟨Z1761,Z2841,Z4141,Z1761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1788,Z2855,Z4155⟩,⟨Z459,Z2023,Z3319,Z459⟩,⟨(R u76 Z810 76),(R u101 Z2316 101),Z3761,(R u76 Z810 76)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z2591 u122 122),(R Z3983 u90 90),(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u65 Z68 65),Z1844,(R u121 Z2942 121),(R u65 Z68 65)⟩,⟨(R u76 Z543 76),Z2054,Z3488,(R u76 Z543 76)⟩,⟨Z906,Z2366,Z3830,Z906⟩,⟨Z1518,Z2653,(R Z4022 u84 84),Z1518⟩⟩,⟨⟨(R Z163 u12 12),(R u37 Z1910 37),(R u121 Z3144 121),(R Z163 u12 12)⟩,⟨Z645,Z2170,Z3579,Z645⟩,⟨(R Z1015 u28 28),Z2401,Z3896,(R Z1015 u28 28)⟩,⟨(R u96 Z1583 96),(R u37 (R u21 Z2716 21) 37),(R Z4045 u90 90),(R u96 Z1583 96)⟩⟩,⟨⟨Z336,Z1983,Z3259,Z336⟩,⟨Z771,Z2240,Z3666,Z771⟩,⟨(R u85 Z1110 85),Z2432,Z3948,(R u85 Z1110 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2803,Z4105,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1800,(R Z2881 u64 64),Z4161⟩,⟨(R u76 Z498 76),Z2030,Z3327,(R u76 Z498 76)⟩,⟨(R u96 Z817 96),Z2332,Z3784,(R u96 Z817 96)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2616 u49 49) u59 59),Z3996,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z87,Z1870,(R u58 (R u57 Z2949 57) 58),Z87⟩,⟨Z556,(R u121 Z2096 121),Z3515,Z556⟩,⟨Z941,Z2373,Z3861,Z941⟩,⟨Z1536,Z2657,(R Z4030 u84 84),Z1536⟩⟩,⟨⟨(R u76 Z182 76),(R u101 Z1934 101),Z3204,(R u76 Z182 76)⟩,⟨(R Z669 u69 69),(R (R Z2193 u41 41) u59 59),Z3613,(R Z669 u69 69)⟩,⟨(R u85 Z1066 85),Z2413,(R Z3901 u90 90),(R u85 Z1066 85)⟩,⟨Z1595,Z2753,(R Z4049 u90 90),Z1595⟩⟩,⟨⟨Z400,(R u101 Z1988 101),Z3263,Z400⟩,⟨Z775,Z2254,Z3716,Z775⟩,⟨(R u85 Z1170 85),(R Z2458 u64 64),Z3960,(R u85 Z1170 85)⟩,⟨Z1737,Z2814,Z4113,Z1737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1811,Z2909,(R Z4165 u124 124)⟩,⟨Z525,Z2044,Z3339,Z525⟩,⟨(R u85 (R u65 Z862 65) 85),Z2343,Z3816,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1470 u25 25) u61 61),Z2642,Z4010,(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1889 101),(R u58 (R u57 Z2956 57) 58),(R u65 Z128 65)⟩,⟨(R u76 Z602 76),Z2117,Z3524,(R u76 Z602 76)⟩,⟨Z981,Z2383,Z3866,Z981⟩,⟨Z1546,Z2666,(R Z4036 u90 90),Z1546⟩⟩,⟨⟨Z284,(R u101 Z1938 101),(R Z3209 u122 122),Z284⟩,⟨Z687,Z2217,Z3652,Z687⟩,⟨(R u21 Z1080 21),Z2421,(R Z3915 u124 124),(R u21 Z1080 21)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z2790,(R Z4064 u91 91),(R u96 (R u92 Z1638 92) 96)⟩⟩,⟨⟨Z404,(R u101 Z1998 101),(R u96 Z3299 96),Z404⟩,⟨Z781,(R u76 Z2262 76),Z3722,Z781⟩,⟨Z1189,Z2482,(R Z3965 u91 91),Z1189⟩,⟨Z1755,Z2838,Z4132,Z1755⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1818,(R u121 Z2937 121),(R u1 Z45 1)⟩,⟨Z532,Z2048,Z3424,Z532⟩,⟨Z883,Z2356,Z3825,Z883⟩,⟨Z1500,Z2646,(R (R Z4017 u84 84) u90 90),Z1500⟩⟩,⟨⟨Z141,(R u101 Z1898 101),(R (R (R Z3077 u28 28) u59 59) u64 64),Z141⟩,⟨Z618,(R Z2166 u122 122),Z3572,Z618⟩,⟨Z1001,Z2389,Z3881,Z1001⟩,⟨Z1571,Z2685,(R Z4040 u90 90),Z1571⟩⟩,⟨⟨Z331,Z1957,(R (R (R Z3233 u59 59) u61 61) u64 64),Z331⟩,⟨Z721,Z2221,Z3658,Z721⟩,⟨(R u85 Z1106 85),Z2427,Z3942,(R u85 Z1106 85)⟩,⟨(R u96 (R u92 Z1651 92) 96),Z2794,Z4096,(R u96 (R u92 Z1651 92) 96)⟩⟩,⟨⟨(R u65 Z434 65),Z2016,(R u96 Z3306 96),(R u65 Z434 65)⟩,⟨Z805,(R u37 Z2285 37),Z3756,Z805⟩,⟨(R u96 Z1217 96),(R u121 Z2516 121),Z3977,(R u96 Z1217 96)⟩,⟨Z1765,Z2842,(R Z4145 u124 124),Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1796,Z2856,(R Z4156 u124 124)⟩,⟨(R u76 Z489 76),Z2025,Z3321,(R u76 Z489 76)⟩,⟨(R u96 Z811 96),(R u101 Z2317 101),Z3762,(R u96 Z811 96)⟩,⟨(R (R Z1309 u25 25) u28 28),(R Z2592 u122 122),(R Z3984 u90 90),(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1865,(R (R u121 Z2945 121) u122 122),(R u65 Z69 65)⟩,⟨(R u76 Z545 76),Z2058,Z3491,(R u76 Z545 76)⟩,⟨Z928,Z2367,Z3854,Z928⟩,⟨(R Z1524 u32 32),Z2654,(R Z4024 u84 84),(R Z1524 u32 32)⟩⟩,⟨⟨(R u76 Z172 76),(R u37 Z1913 37),Z3158,(R u76 Z172 76)⟩,⟨Z647,Z2175,Z3591,Z647⟩,⟨(R u21 Z1044 21),Z2409,Z3897,(R u21 Z1044 21)⟩,⟨(R u96 Z1587 96),(R u101 (R u85 Z2736 85) 101),(R Z4046 u90 90),(R u96 Z1587 96)⟩⟩,⟨⟨Z343,(R u101 Z1985 101),Z3260,Z343⟩,⟨Z772,Z2250,Z3668,Z772⟩,⟨(R u85 Z1111 85),Z2434,Z3954,(R u85 Z1111 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2806,Z4107,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1801,(R Z2884 u64 64),(R Z4162 u124 124)⟩,⟨(R u76 Z500 76),Z2031,Z3328,(R u76 Z500 76)⟩,⟨(R u96 (R u76 Z820 76) 96),Z2333,Z3787,(R u96 (R u76 Z820 76) 96)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2618 u49 49) u59 59),Z4002,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1873 37),(R u58 (R u57 Z2950 57) 58),(R u1 Z103 1)⟩,⟨(R Z564 u91 91),(R u121 Z2100 121),Z3519,(R Z564 u91 91)⟩,⟨Z944,Z2374,Z3862,Z944⟩,⟨(R u96 Z1540 96),Z2662,(R (R Z4031 u84 84) u124 124),(R u96 Z1540 96)⟩⟩,⟨⟨(R u76 Z185 76),(R u101 Z1935 101),(R Z3205 u122 122),(R u76 Z185 76)⟩,⟨Z671,(R (R Z2194 u41 41) u59 59),Z3620,Z671⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2416,Z3905,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1599,Z2768,(R Z4058 u91 91),Z1599⟩⟩,⟨⟨Z401,(R u101 Z1995 101),Z3292,Z401⟩,⟨Z776,(R u76 Z2256 76),Z3718,Z776⟩,⟨(R u85 Z1171 85),(R Z2459 u64 64),Z3962,(R u85 Z1171 85)⟩,⟨Z1750,Z2815,Z4119,Z1750⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1813,Z2911,(R Z4166 u124 124)⟩,⟨Z528,Z2045,Z3341,Z528⟩,⟨(R u85 (R u65 Z868 65) 85),Z2344,Z3817,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1475 85),Z2643,(R Z4011 u124 124),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1891 101),(R u121 Z3036 121),(R u65 Z129 65)⟩,⟨(R u92 (R u76 Z605 76) 92),Z2150,Z3525,(R u92 (R u76 Z605 76) 92)⟩,⟨(R (R Z983 u84 84) u91 91),Z2385,Z3868,(R (R Z983 u84 84) u91 91)⟩,⟨Z1553,Z2667,(R Z4037 u90 90),Z1553⟩⟩,⟨⟨Z287,(R u101 Z1939 101),(R Z3210 u122 122),Z287⟩,⟨Z694,Z2218,Z3653,Z694⟩,⟨(R u21 Z1081 21),Z2424,Z3916,(R u21 Z1081 21)⟩,⟨(R u96 (R u92 Z1639 92) 96),Z2791,Z4080,(R u96 (R u92 Z1639 92) 96)⟩⟩,⟨⟨Z405,(R u101 Z1999 101),(R u96 Z3300 96),Z405⟩,⟨Z792,(R u76 Z2264 76),Z3724,Z792⟩,⟨Z1195,Z2484,Z3969,Z1195⟩,⟨Z1758,Z2839,Z4134,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1839,(R u121 Z2938 121),(R u65 Z62 65)⟩,⟨(R Z533 u12 12),Z2050,Z3446,(R Z533 u12 12)⟩,⟨Z894,Z2358,Z3826,Z894⟩,⟨Z1506,Z2647,(R (R Z4018 u84 84) u91 91),Z1506⟩⟩,⟨⟨Z151,(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),Z151⟩,⟨Z621,(R Z2167 u122 122),Z3575,Z621⟩,⟨(R Z1011 u28 28),Z2392,Z3883,(R Z1011 u28 28)⟩,⟨Z1572,(R (R Z2698 u84 84) u124 124),(R Z4041 u90 90),Z1572⟩⟩,⟨⟨Z332,Z1958,(R (R (R Z3234 u59 59) u61 61) u64 64),Z332⟩,⟨Z723,Z2228,Z3661,Z723⟩,⟨(R u85 Z1107 85),Z2428,(R Z3943 u84 84),(R u85 Z1107 85)⟩,⟨(R u96 Z1656 96),Z2796,(R Z4097 u124 124),(R u96 Z1656 96)⟩⟩,⟨⟨(R u65 Z440 65),Z2017,(R u96 Z3310 96),(R u65 Z440 65)⟩,⟨(R u96 Z806 96),(R (R Z2299 u41 41) u61 61),Z3758,(R u96 Z806 96)⟩,⟨(R u96 Z1222 96),Z2541,(R Z3978 u124 124),(R u96 Z1222 96)⟩,⟨Z1770,Z2849,Z4150,Z1770⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1798,Z2859,(R Z4157 u124 124)⟩,⟨Z492,Z2028,Z3322,Z492⟩,⟨(R u76 Z814 76),(R u101 Z2320 101),Z3763,(R u76 Z814 76)⟩,⟨Z1358,(R Z2593 u122 122),Z3992,Z1358⟩⟩,⟨⟨(R u65 Z70 65),Z1866,(R u58 (R u57 Z2947 57) 58),(R u65 Z70 65)⟩,⟨(R u76 Z547 76),Z2060,Z3508,(R u76 Z547 76)⟩,⟨(R (R Z930 u84 84) u90 90),Z2369,Z3858,(R (R Z930 u84 84) u90 90)⟩,⟨(R u96 Z1529 96),Z2655,(R Z4027 u84 84),(R u96 Z1529 96)⟩⟩,⟨⟨(R u76 Z176 76),(R u101 Z1932 101),Z3178,(R u76 Z176 76)⟩,⟨Z648,Z2188,Z3602,Z648⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2411,Z3899,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u96 Z1588 96),(R u101 (R u85 Z2742 85) 101),(R (R Z4047 u90 90) u124 124),(R u96 Z1588 96)⟩⟩,⟨⟨Z344,(R u101 Z1986 101),Z3261,Z344⟩,⟨Z773,Z2251,Z3670,Z773⟩,⟨(R u85 Z1112 85),Z2435,Z3957,(R u85 Z1112 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2811,Z4110,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1808,(R Z2885 u64 64),Z4163⟩,⟨Z503,Z2042,Z3333,Z503⟩,⟨(R u96 (R u76 Z822 76) 96),Z2341,Z3789,(R u96 (R u76 Z822 76) 96)⟩,⟨Z1447,(R Z2619 u59 59),Z4004,Z1447⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1874 37),(R u58 (R u57 Z2953 57) 58),(R u1 Z104 1)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u121 Z2102 121),Z3521,(R u92 (R u76 Z594 76) 92)⟩,⟨Z945,Z2379,Z3863,Z945⟩,⟨(R u96 Z1541 96),Z2664,(R Z4033 u84 84),(R u96 Z1541 96)⟩⟩,⟨⟨Z261,(R u101 Z1936 101),(R Z3206 u122 122),Z261⟩,⟨Z675,(R Z2195 u59 59),Z3632,Z675⟩,⟨Z1076,Z2417,Z3906,Z1076⟩,⟨(R u96 (R u92 Z1633 92) 96),Z2769,(R Z4061 u91 91),(R u96 (R u92 Z1633 92) 96)⟩⟩,⟨⟨Z402,(R u101 Z1996 101),Z3293,Z402⟩,⟨Z777,(R u76 Z2258 76),Z3719,Z777⟩,⟨Z1180,(R Z2460 u64 64),(R Z3963 u84 84),Z1180⟩,⟨Z1752,Z2832,(R Z4121 u124 124),Z1752⟩⟩⟩,⟨⟨⟨Z35,Z1814,(R u121 Z2935 121),Z4167⟩,⟨Z530,Z2046,Z3351,Z530⟩,⟨(R u85 (R u65 Z873 65) 85),Z2345,Z3820,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1487 85),Z2644,(R Z4012 u124 124),(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1894 101),(R u121 Z3037 121),(R u65 Z130 65)⟩,⟨(R u92 (R u76 Z611 76) 92),Z2154,Z3563,(R u92 (R u76 Z611 76) 92)⟩,⟨(R (R Z984 u84 84) u91 91),Z2387,Z3875,(R (R Z984 u84 84) u91 91)⟩,⟨Z1566,Z2674,(R Z4038 u90 90),Z1566⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1940 101),Z3211,(R Z296 u69 69)⟩,⟨Z697,Z2219,Z3654,Z697⟩,⟨(R u21 Z1085 21),Z2425,Z3917,(R u21 Z1085 21)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z2792,Z4082,(R u96 (R u92 Z1643 92) 96)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z2000 101),Z3304,(R u1 Z408 1)⟩,⟨(R (R Z798 u12 12) u32 32),(R u76 Z2267 76),Z3737,(R (R Z798 u12 12) u32 32)⟩,⟨Z1201,Z2486,Z3971,Z1201⟩,⟨Z1760,Z2840,(R Z4138 u124 124),Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1842,(R u121 Z2939 121),(R u65 Z63 65)⟩,⟨(R u76 Z539 76),Z2051,Z3458,(R u76 Z539 76)⟩,⟨Z897,Z2361,Z3828,Z897⟩,⟨Z1507,Z2648,(R Z4020 u84 84),Z1507⟩⟩,⟨⟨Z157,(R u37 Z1907 37),(R u121 Z3137 121),Z157⟩,⟨Z622,(R Z2168 u122 122),Z3577,Z622⟩,⟨(R Z1013 u28 28),Z2394,Z3884,(R Z1013 u28 28)⟩,⟨(R Z1577 u32 32),(R (R Z2699 u84 84) u124 124),(R Z4042 u90 90),(R Z1577 u32 32)⟩⟩,⟨⟨Z334,(R u37 Z1960 37),(R (R Z3236 u59 59) u64 64),Z334⟩,⟨Z724,Z2229,Z3663,Z724⟩,⟨(R u85 Z1108 85),Z2429,(R Z3944 u90 90),(R u85 Z1108 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2797,(R Z4098 u124 124),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z446 65),Z2019,Z3317,(R u65 Z446 65)⟩,⟨(R u76 Z808 76),(R u101 Z2304 101),Z3759,(R u76 Z808 76)⟩,⟨(R u96 Z1223 96),(R Z2588 u122 122),Z3980,(R u96 Z1223 96)⟩,⟨Z1773,Z2850,(R Z4151 u124 124),Z1773⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570404 ok2570404)
