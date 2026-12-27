import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 12214362166) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883271) (lf 57731139051561)) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 139652339056726) (lf 11879702695) (lf 11879702695)) (lf 16040714439) (lf 111225344864161882050265136)) (node (node (lf 47830836371475) (lf 3277179) (lf 47830836371475) (lf 47830836371475)) (lf 93696104730989123407855654) (lf 2040009) (lf 16712130743)) (node (node (lf 855771350710796430) (lf 139648580960286) (lf 855771350710796430) (lf 855771350710796430)) (lf 9298010295745849426076) (lf 8265145767599913156766) (lf 8389533793))) (node (node (node (lf 873787397950718084) (lf 3227955) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1044931881915941000) (lf 14227767363) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 647245) (lf 1117020816129425576)) (node (node (lf 9961593105863934074886) (lf 3244381) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695639569) (lf 15435956326) (lf 62125695639569) (lf 62125695639569)) (lf 123709085573321) (lf 2056437)) (node (node (lf 118209782210711) (lf 92368640737296) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813353) (lf 68725718605909) (lf 8255135803)) (node (node (lf 811043) (lf 15033172003) (lf 811043) (lf 811043)) (lf 17114325175) (lf 55531981545509) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3244349) (lf 13221666949) (lf 13221666949)) (node (lf 3288703013) (lf 16913031292) (lf 3288703013) (lf 3288703013)) (lf 1053962173398220994) (lf 68726792429645)) (node (node (lf 82209907429036952849072140) (lf 3342691) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12282405043) (lf 139654620758136) (lf 12282405043) (lf 12282405043)) (lf 14698586323) (lf 8121131109)) (node (node (lf 120407194837147) (lf 100066027552796) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 123709890863261) (lf 114852565098911132447113276)) (node (node (lf 125905692598437) (lf 17046986878) (lf 125905692598437) (lf 125905692598437)) (lf 12752224432) (lf 57731273482279) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (lf 15906611405) (lf 69826438291503)) (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (lf 99517816152213) (lf 12617996332616565440534) (lf 16443547829)) (node (node (lf 121506572181645) (lf 10940039198) (lf 121506572181645) (lf 121506572181645)) (lf 12685107381) (lf 69825364418639) (lf 115457101795695841518534718)) (node (node (lf 56628540137479) (lf 139649252048936) (lf 56628540137479) (lf 56628540137479)) (lf 46734143692805) (lf 1908841) (lf 3211553)))) (node (node (node (node (lf 286727) (lf 3162411) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 117659958689846) (lf 26940786647049) (lf 26940786647049)) (lf 7896134315035445444742) (lf 66527500509225)) (node (node (lf 9887797121271134789636) (lf 3391829) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12819226791) (lf 15772418144) (lf 12819226791) (lf 12819226791)) (lf 1712209) (lf 958515)) (node (node (lf 47832446984199) (lf 3416479) (lf 47832446984199) (lf 47832446984199)) (lf 93696104730988573316399126) (lf 8255152219) (lf 16577781975)) (node (node (lf 18144022470673) (lf 12080930868) (lf 18144022470673) (lf 18144022470673)) (lf 34638307647519) (lf 6510321697) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 483375) (lf 15033172035) (lf 483375) (lf 483375)) (lf 876623) (lf 893035)) (node (node (lf 96217938927759) (lf 3277151) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686313) (lf 917611) (lf 11879686313) (lf 11879686313)) (lf 123709085524113) (lf 2056439)) (node (node (lf 1237129) (lf 117657408552976) (lf 1237129) (lf 1237129)) (lf 1531963) (lf 53332555767837) (lf 16980598971)) (node (node (lf 1859747) (lf 15435874339) (lf 1859747) (lf 1859747)) (lf 105015911309471) (lf 107598678058756990325784612) (lf 3178765))) (node (node (node (lf 1543577607) (lf 3162431) (lf 1543577607) (lf 1543577607)) (node (lf 3020201997) (lf 117661166649416) (lf 3020201997) (lf 3020201997)) (lf 7315529805) (lf 110016824868412175078228012)) (node (node (lf 936828446616682632) (lf 3506533) (lf 936828446616682632) (lf 936828446616682632)) (lf 12282388627) (lf 51132995510293) (lf 8389566549)) (node (node (lf 33537051025429) (lf 116558702215196) (lf 33537051025429) (lf 33537051025429)) (lf 1548349) (lf 139103053652125) (lf 1139548161054572732)) (node (node (lf 99517413499013) (lf 13087604776) (lf 99517413499013) (lf 99517413499013)) (lf 565315) (lf 61029808136231) (lf 3293463))) (node (node (node (lf 40134925950981) (lf 3293511) (lf 40134925950981) (lf 40134925950981)) (node (lf 1433647) (lf 14227996756) (lf 1433647) (lf 1433647)) (lf 1695823) (lf 140203773452495)) (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (lf 846776247694688404) (lf 14967038151) (lf 8121147495)) (node (node (lf 990895282651824268) (lf 10603749406) (lf 990895282651824268) (lf 990895282651824268)) (lf 139100906021045) (lf 140202833862875) (lf 1148555360443547838)) (node (node (lf 100617059377319) (lf 109963242962996) (lf 100617059377319) (lf 100617059377319)) (lf 97926090784102505085681668) (lf 57731273498665) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 89464347826474012186542088) (lf 12214689846) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 57729259987013) (lf 136904835915977)) (node (node (lf 112710479126669) (lf 3539285) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (lf 62127843418185) (lf 1007715)) (node (node (lf 12282159251) (lf 3359103) (lf 12282159251) (lf 12282159251)) (lf 135802505322647) (lf 6376087579) (lf 13872496543863466164280)) (node (node (lf 1297054836638056464) (lf 1335363) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 11732412989545260630046) (lf 1859683) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 1433773) (lf 15436636262) (lf 1433773) (lf 1433773)) (lf 1679555) (lf 1941739)) (node (node (lf 927828394321764486) (lf 3408225) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 16912449643) (lf 1466419) (lf 1466419)) (lf 1728595) (lf 2056419)) (node (node (lf 32437673631771) (lf 136349106503696) (lf 32437673631771) (lf 32437673631771)) (lf 4228341787) (lf 68725718556701) (lf 8389615725)) (node (node (lf 29139809902597) (lf 1925283) (lf 29139809902597) (lf 29139809902597)) (lf 140200551833775) (lf 128108474179749) (lf 3326223))) (node (node (node (lf 4765048839) (lf 3326271) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 13422649416) (lf 7315234829) (lf 7315234829)) (lf 7315628109) (lf 139104127393965)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (lf 33538661720085) (lf 12544308434414017740820) (lf 7852433461)) (node (node (lf 51129505521685) (lf 126454307012636) (lf 51129505521685) (lf 51129505521685)) (lf 33538661785629) (lf 1826911) (lf 2089087)) (node (node (lf 8412490009117514285188) (lf 123156577386536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1614019) (lf 108203214782563847118569510) (lf 3277083))) (node (node (node (lf 11342520455) (lf 3457353) (lf 11342520455) (lf 11342520455)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 7449731143) (lf 1144045712696787118)) (node (node (lf 10182836931262867980292) (lf 3375481) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 9002857884217955877012) (lf 1843415) (lf 8523800663)) (node (node (lf 17044242358287) (lf 117658348077086) (lf 17044242358287) (lf 17044242358287)) (lf 16980091061) (lf 140202699612375) (lf 8523849849)) (node (node (lf 127005875314855) (lf 125356405981236) (lf 127005875314855) (lf 127005875314855)) (lf 8412670170696942895236) (lf 66527500755017) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 1335431) (lf 1335431)) (node (lf 792726454291169416) (lf 138550679928886) (lf 792726454291169416) (lf 792726454291169416)) (lf 12101424440460528091144) (lf 136904835899561)) (node (node (lf 918828892453707908) (lf 3490135) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941189333009) (lf 136354743648356) (lf 26941189333009) (lf 26941189333009)) (lf 62128917192721) (lf 811059)) (node (node (lf 12282159239) (lf 3342721) (lf 12282159239) (lf 12282159239)) (lf 1107989974220161174) (lf 14967070875) (lf 8389615707)) (node (node (lf 1335331) (lf 14227767331) (lf 1335331) (lf 1335331)) (lf 12819325087) (lf 8634112179769926238370) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3522871) (lf 10000375941) (lf 10000375941)) (node (lf 1925295) (lf 1597552) (lf 1925295) (lf 1925295)) (lf 1794255) (lf 1941613)) (node (node (lf 44531361898505) (lf 3162467) (lf 44531361898505) (lf 44531361898505)) (node (lf 3959873587) (lf 16643981424) (lf 3959873587) (lf 3959873587)) (lf 6107619411) (lf 1728691)) (node (node (lf 10404369013426366930962) (lf 10469269532) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 68727731888189)) (node (node (lf 55528894275589) (lf 16644333688) (lf 55528894275589) (lf 55528894275589)) (lf 12819341489) (lf 9003056068993060733092) (lf 3490067))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 11879686285) (lf 138551887888456) (lf 11879686285) (lf 11879686285)) (lf 14027432077) (lf 69826572574823)) (node (node (lf 3422773267) (lf 3244397) (lf 3422773267) (lf 3422773267)) (lf 93091568007182266614972436) (lf 1761367) (lf 16712114357)) (node (node (lf 85835946946058649289785356) (lf 136349911810076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11658900734477227950124) (lf 53332690001951) (lf 8523604031)) (node (node (lf 56628003282983) (lf 15771959336) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 9076870068535266394310) (lf 3359007))) (node (node (node (lf 11342585993) (lf 3244363) (lf 11342585993) (lf 11342585993)) (node (lf 4228243471) (lf 15772336214) (lf 4228243471) (lf 4228243471)) (lf 14027448519) (lf 7584211025)) (node (node (lf 12147990677) (lf 3506553) (lf 12147990677) (lf 12147990677)) (lf 34638307680279) (lf 1745097) (lf 7986667575)) (node (node (lf 86440483642843358226989070) (lf 10604077086) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 103915996946589) (lf 122609976598687) (lf 8523817057)) (node (node (lf 127005875298439) (lf 12080513076) (lf 127005875298439) (lf 127005875298439)) (lf 56630687899719) (lf 62129454227529) (lf 3260711))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 13087719478) (lf 22542605918217) (lf 22542605918217)) (lf 98531217785703672605851654) (lf 66528037642313)) (node (node (lf 24740957921293) (lf 3211601) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819243183) (lf 125359358771296) (lf 12819243183) (lf 12819243183)) (lf 13893165199) (lf 1007733)) (node (node (lf 47832446984211) (lf 3309947) (lf 47832446984211) (lf 47832446984211)) (lf 93696104730989123407855638) (lf 1117015867253227720) (lf 17114783975)) (node (node (lf 999903581552459926) (lf 11274616867) (lf 999903581552459926) (lf 999903581552459926)) (lf 1564735) (lf 1843297) (lf 8121098337))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 385069) (lf 14228676692) (lf 385069) (lf 385069)) (lf 745549) (lf 1049465172316979368)) (node (node (lf 9961593105864873598982) (lf 3277149) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11216124826914795126800) (lf 136354877866086) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 123709085573265) (lf 2007267)) (node (node (lf 118209782145159) (lf 98965710602256) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136309) (lf 51133398294557) (lf 114248139091603012690067514)) (node (node (lf 1351843) (lf 15033720928) (lf 1351843) (lf 1351843)) (lf 12819226783) (lf 59930162274341) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3277117) (lf 13221798021) (lf 13221798021)) (node (lf 4094042157) (lf 17046683715) (lf 4094042157) (lf 4094042157)) (lf 1679437) (lf 68726792429613)) (node (node (lf 82209907429036952849055752) (lf 3375461) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12550840499) (lf 139654889193596) (lf 12550840499) (lf 12550840499)) (lf 14698602707) (lf 8121131093)) (node (node (lf 981886983818403986) (lf 10469531676) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845889723) (lf 139103322218653) (lf 139104127525053)) (node (node (lf 99517145063557) (lf 98967321215016) (lf 99517145063557) (lf 99517145063557)) (lf 1556656) (lf 61029808365639) (lf 3293461))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906349229) (lf 126458065109076) (lf 15906349229) (lf 15906349229)) (lf 14832738445) (lf 110620845065368920025317422)) (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (lf 103915996881045) (lf 12618104422856248672278) (lf 16443416757)) (node (node (lf 846763051944411276) (lf 92369580261406) (lf 846763051944411276) (lf 846763051944411276)) (lf 12685107357) (lf 52232641437727) (lf 140203773386943)) (node (node (lf 88858040197222780681601030) (lf 100067638165556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55530236715013) (lf 62129454243941) (lf 3244321)))) (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 123157516910646) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8486430125394151096454) (lf 136904835916005)) (node (node (lf 86321394720901) (lf 3424597) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745419407) (lf 15033303136) (lf 11745419407) (lf 11745419407)) (lf 53331750412361) (lf 974947)) (node (node (lf 10256632915856606773254) (lf 3441021) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 100617327796375) (lf 6241869851) (lf 16577781943)) (node (node (lf 53328528793629) (lf 12214255651) (lf 53328528793629) (lf 53328528793629)) (lf 69823216672815) (lf 12986944728738600452128) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 483363) (lf 15033983072) (lf 483363) (lf 483363)) (lf 876635) (lf 909419)) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686289) (lf 1925232) (lf 11879686289) (lf 11879686289)) (lf 941365585509941392) (lf 2023651)) (node (node (lf 1220745) (lf 123154966773776) (lf 1220745) (lf 1220745)) (lf 4228358203) (lf 68725987057693) (lf 17114816731)) (node (node (lf 1351717) (lf 15436374118) (lf 1351717) (lf 1351717)) (lf 140200551866551) (lf 107598678076773038304034852) (lf 3244301))) (node (node (node (lf 4764803079) (lf 3211583) (lf 4764803079) (lf 4764803079)) (node (lf 7315234853) (lf 123158724870216) (lf 7315234853) (lf 7315234853)) (lf 6241755205) (lf 139104127590605)) (node (node (lf 936845489248256140) (lf 3539301) (lf 936845489248256140) (lf 936845489248256140)) (lf 1482805) (lf 12544308438262509879364) (lf 8389566517)) (node (node (lf 51129237069845) (lf 117658213859356) (lf 51129237069845) (lf 51129237069845)) (lf 33539064504349) (lf 8265136760400524181660) (lf 1139548160517701820)) (node (node (lf 125906229502117) (lf 109962437656616) (lf 125906229502117) (lf 125906229502117)) (lf 581699) (lf 108203214782563847118798918) (lf 3326231))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 5436465223) (lf 140203773452463)) (node (node (lf 46731190509573) (lf 3506547) (lf 46731190509573) (lf 46731190509573)) (lf 1098981675319574692) (lf 14430036119) (lf 8121147479)) (node (node (lf 1302559) (lf 13087522846) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 140202833862871) (lf 1148555359906676926)) (node (node (lf 96218610196615) (lf 116560312827956) (lf 96218610196615) (lf 96218610196615)) (lf 97926681079912863791333380) (lf 66528037642343) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 15772074038) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 40136939708425) (lf 136904835915945)) (node (node (lf 774704907479523460) (lf 3359063) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452239) (lf 126459138850916) (lf 16040452239) (lf 16040452239)) (lf 62128917192777) (lf 1007699)) (node (node (lf 10671546503) (lf 3383707) (lf 10671546503) (lf 10671546503)) (lf 135801968320663) (lf 8255135771) (lf 136905708437736)) (node (node (lf 1297089471455674396) (lf 1597603) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 11732696719070832541742) (lf 6913040483) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 1532077) (lf 1925187) (lf 1532077) (lf 1532077)) (lf 1794253) (lf 1958123)) (node (node (lf 927837190414786694) (lf 3490145) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3691421747) (lf 16913358972) (lf 3691421747) (lf 3691421747)) (lf 5839167571) (lf 2056403)) (node (node (lf 50029859676187) (lf 138548129792016) (lf 50029859676187) (lf 50029859676187)) (lf 8254906427) (lf 105181121531399715726917660) (lf 8389615709)) (node (node (lf 55528894308389) (lf 917539) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833759) (lf 9003074085041039229124) (lf 3375377))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 15772221512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6241755149) (lf 1067481769849749676)) (node (node (lf 3422724115) (lf 3506535) (lf 3422724115) (lf 3422724115)) (lf 93089501971846011145191444) (lf 102762974726246480931749908) (lf 16980582645)) (node (node (lf 51131384602653) (lf 10469859356) (lf 51131384602653) (lf 51131384602653)) (lf 68723570810925) (lf 53332690034775) (lf 8523833439)) (node (node (lf 8412526040113556504708) (lf 125355600674856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630403) (lf 131407277777063) (lf 3293467))) (node (node (node (lf 9731907717) (lf 3490121) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 5302181903) (lf 7584211053)) (node (node (lf 10537312403) (lf 3408249) (lf 10537312403) (lf 10537312403)) (lf 1098981675319459988) (lf 1761481) (lf 8523800631)) (node (node (lf 52231030431771) (lf 123155906297886) (lf 52231030431771) (lf 52231030431771)) (lf 12684992669) (lf 122610245099679) (lf 8523849841)) (node (node (lf 127004935774343) (lf 126455917625396) (lf 127004935774343) (lf 127004935774343)) (lf 1630279) (lf 66527500754985) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957412) (lf 139650191573046) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12101532526851584983048) (lf 128108474212521)) (node (node (lf 17043571204103) (lf 3539287) (lf 17043571204103) (lf 17043571204103)) (node (lf 62125695688745) (lf 138553766936676) (lf 62125695688745) (lf 62125695688745)) (lf 101553901350691461298487368) (lf 679987)) (node (node (lf 14429642887) (lf 85771570872336) (lf 14429642887) (lf 14429642887)) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 8389615675)) (node (node (lf 303139) (lf 14228414548) (lf 303139) (lf 303139)) (lf 17114325179) (lf 1876069) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 1532067) (lf 16643981379) (lf 1532067) (lf 1532067)) (lf 1925327) (lf 68727060930661)) (node (node (lf 26940249612297) (lf 3195235) (lf 26940249612297) (lf 26940249612297)) (node (lf 3691405331) (lf 16912449648) (lf 3691405331) (lf 3691405331)) (lf 5839151123) (lf 9224480056518695862450)) (node (node (lf 10404369013426501148690) (lf 10940022812) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819341499) (lf 139103053766813) (lf 8389501021)) (node (node (lf 88255274378863047984037892) (lf 16912449571) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12752224432) (lf 9003074083391570215076) (lf 3522835))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 139651399532616) (lf 15906250925) (lf 15906250925)) (lf 14832738501) (lf 62129856897103)) (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568025196665124454420) (lf 65427317907527) (lf 16980549861)) (node (node (lf 85837127537679366701088780) (lf 138548935098396) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 11658900734477227950108) (lf 69825498701855) (lf 69827243663455)) (node (node (lf 30239321546759) (lf 11275206696) (lf 30239321546759) (lf 30239321546759)) (lf 46734412161093) (lf 9076870068535266394278) (lf 3490079))) (node (node (node (lf 13490069641) (lf 3260747) (lf 13490069641) (lf 13490069641)) (node (lf 7449600047) (lf 14362214486) (lf 7449600047) (lf 7449600047)) (lf 14966989007) (lf 7584210993)) (node (node (lf 12147925125) (lf 3539321) (lf 12147925125) (lf 12147925125)) (lf 30239992635415) (lf 2040021) (lf 17114800375)) (node (node (lf 86441664369572614550798358) (lf 10604118046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971885) (lf 140202699579551) (lf 8523751521)) (node (node (lf 6715398561535624495238) (lf 136351522422836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 47833655336967) (lf 62129454227497) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3506473) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 109963377180726) (lf 26940786663433) (lf 26940786663433)) (lf 127007486173319) (lf 66528037642281)) (node (node (lf 42333143932933) (lf 3342673) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702671) (lf 126458870415456) (lf 11879702671) (lf 11879702671)) (lf 16040845519) (lf 958563)) (node (node (lf 47830836371463) (lf 3342715) (lf 47830836371463) (lf 47830836371463)) (lf 93696104703966975552176150) (lf 1794139) (lf 17114783959)) (node (node (lf 999903581552459918) (lf 11275624488) (lf 999903581552459918) (lf 999903581552459918)) (lf 34638576148511) (lf 6510338141) (lf 1729451534465237088))) (node (node (node (lf 1409359877) (lf 3309875) (lf 1409359877) (lf 1409359877)) (node (lf 483373) (lf 14362001475) (lf 483373) (lf 483373)) (lf 876621) (lf 1117020816129196200)) (node (node (lf 87420906365063) (lf 3342685) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (lf 123709085556937) (lf 2007251)) (node (node (lf 7896026205551422750854) (lf 100065222246416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136297) (lf 53332555767885) (lf 17114833147)) (node (node (lf 1368227) (lf 15301640227) (lf 1368227) (lf 1368227)) (lf 17114325167) (lf 107598678076773038304280644) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3309885) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315267629) (lf 17047249022) (lf 7315267629) (lf 7315267629)) (lf 5436448837) (lf 110016382146554406048989228)) (node (node (lf 114910844559497) (lf 3391845) (lf 114910844559497) (lf 114910844559497)) (lf 12148170899) (lf 8043744303020015894674) (lf 8121131061)) (node (node (lf 981886983952621714) (lf 13087506460) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824091) (lf 139103053717709) (lf 1139548161054703836)) (node (node (lf 125906229469349) (lf 100066832859176) (lf 125906229469349) (lf 125906229469349)) (lf 1540272) (lf 61029808365607) (lf 3211543))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 14227955796) (lf 15906218125) (lf 15906218125)) (lf 15906480269) (lf 110621361578709332567638062)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (lf 134702859460757) (lf 12618104419007622332438) (lf 2023543)) (node (node (lf 990895282651873428) (lf 98966650126366) (lf 990895282651873428) (lf 990895282651873428)) (lf 16980091067) (lf 69825364418591) (lf 1148555360443678942)) (node (node (lf 88859811084653856798556166) (lf 12080144436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 66527500755045) (lf 3326241)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 125356540198966) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1646665) (lf 128108608659657)) (node (node (lf 112709673787525) (lf 3473749) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (lf 62127843434569) (lf 974931)) (node (node (lf 10256777031044682629126) (lf 3473789) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105015642742935) (lf 6376087635) (lf 16577650871)) (node (node (lf 53328528793617) (lf 12215148598) (lf 53328528793617) (lf 53328528793617)) (lf 69823216672799) (lf 15101305041) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3506485) (lf 2483200005) (lf 2483200005)) (node (lf 876603) (lf 15301640259) (lf 876603) (lf 876603)) (lf 12175328519692063703106) (lf 876643)) (node (node (lf 96217938911367) (lf 3342687) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879653521) (lf 16643981419) (lf 11879653521) (lf 11879653521)) (lf 1008921229322158224) (lf 2023635)) (node (node (lf 10067542152) (lf 126453501706256) (lf 10067542152) (lf 10067542152)) (lf 4094124083) (lf 68725718556749) (lf 17114816699)) (node (node (lf 29140078370853) (lf 1925155) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 130307766132963) (lf 3211535))) (node (node (node (lf 2617434119) (lf 3244351) (lf 2617434119) (lf 2617434119)) (node (lf 4094009357) (lf 125357748158536) (lf 4094009357) (lf 4094009357)) (lf 7315497029) (lf 139104127590573)) (node (node (lf 936845489248256136) (lf 3359079) (lf 936845489248256136) (lf 936845489248256136)) (lf 33538661834773) (lf 12544200348022960848916) (lf 7852564565)) (node (node (lf 51131384569883) (lf 123155772080156) (lf 51131384569883) (lf 51131384569883)) (lf 68723570860085) (lf 9298167940976811344028) (lf 9335178535360133824700)) (node (node (lf 125906229436549) (lf 116559507521576) (lf 125906229436549) (lf 125906229436549)) (lf 680003) (lf 108203214782563847118798886) (lf 3162395))) (node (node (node (lf 9740205138888510980100) (lf 3375433) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 6376005711) (lf 140203773255855)) (node (node (lf 46732801187861) (lf 3539315) (lf 46732801187861) (lf 46732801187861)) (lf 1098981675319574676) (lf 9076798001593970114710) (lf 8121147447)) (node (node (lf 52229017165847) (lf 109961766567966) (lf 52229017165847) (lf 52229017165847)) (lf 12685058221) (lf 140202833862863) (lf 1148553160883421374)) (node (node (lf 127005338443943) (lf 117659824472116) (lf 127005338443943) (lf 127005338443943)) (lf 125907840344261) (lf 62129454243913) (lf 3260709)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 12214730806) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 44535120453641) (lf 128108608430249)) (node (node (lf 918828891648401540) (lf 3408215) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 15301697636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 53331750363153) (lf 1007667)) (node (node (lf 12282224791) (lf 3408255) (lf 12282224791) (lf 12282224791)) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 1297089471455674384) (lf 13422362659) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 11732696719070832476190) (lf 106993846205060452603936802) (lf 3318163))) (node (node (node (lf 11074084997) (lf 3473719) (lf 11074084997) (lf 11074084997)) (node (lf 1433763) (lf 1925315) (lf 1433763) (lf 1433763)) (lf 1925325) (lf 1925347)) (node (node (lf 927837191354310790) (lf 3514795) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3959857203) (lf 17046683755) (lf 3959857203) (lf 3959857203)) (lf 6107603027) (lf 2056371)) (node (node (lf 10404368998033204142098) (lf 139647641436176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840795) (lf 139103322218715) (lf 8389615677)) (node (node (lf 55528088969221) (lf 1335408) (lf 55528088969221) (lf 55528088969221)) (lf 140200551768223) (lf 9003074085041039229092) (lf 3490065))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 13422690376) (lf 11879686309) (lf 11879686309)) (lf 14027432133) (lf 1135037413930401964)) (node (node (lf 1812127763) (lf 3539303) (lf 1812127763) (lf 1812127763)) (lf 93091568025198314593337380) (lf 12544308438262509764628) (lf 16712114405)) (node (node (lf 33537050976269) (lf 15771861020) (lf 33537050976269) (lf 33537050976269)) (lf 68723570810909) (lf 53332690001999) (lf 8523735135)) (node (node (lf 1368103) (lf 126455112319016) (lf 1368103) (lf 1368103)) (lf 1728707) (lf 128108608413863) (lf 3326235))) (node (node (node (lf 11342520453) (lf 3162443) (lf 11342520453) (lf 11342520453)) (node (lf 3154436111) (lf 126458199326806) (lf 3154436111) (lf 3154436111)) (lf 7449862223) (lf 62129856946257)) (node (node (lf 12147925139) (lf 3449251) (lf 12147925139) (lf 12147925139)) (lf 1499191) (lf 2040023) (lf 7986798679)) (node (node (lf 52228882882575) (lf 125354929586206) (lf 52228882882575) (lf 52228882882575)) (lf 16980091053) (lf 140202699612319) (lf 8523849825)) (node (node (lf 100617059360903) (lf 12080472116) (lf 100617059360903) (lf 100617059360903)) (lf 47834058006599) (lf 57731273269289) (lf 3211559)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 13422362691) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12101532530700077023240) (lf 136904835670185)) (node (node (lf 25840603766799) (lf 3359067) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941055115281) (lf 139653278580836) (lf 26941055115281) (lf 26941055115281)) (lf 101553901283135817486237712) (lf 111830139851395718072385586)) (node (node (lf 14429905047) (lf 86871082516496) (lf 14429905047) (lf 14429905047)) (lf 1107989974220062870) (lf 1810525) (lf 8523833435)) (node (node (lf 319523) (lf 14362001443) (lf 319523) (lf 319523)) (lf 12819292335) (lf 59930162520133) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064430754) (lf 16644595832) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1794243) (lf 62129722662989)) (node (node (lf 44533509398537) (lf 3228003) (lf 44533509398537) (lf 44533509398537)) (node (lf 3959840787) (lf 17046683760) (lf 3959840787) (lf 3959840787)) (lf 6107586579) (lf 2007157)) (node (node (lf 87421711769747) (lf 92369446043676) (lf 87421711769747) (lf 87421711769747)) (lf 12685107379) (lf 139103322218709) (lf 8389369917)) (node (node (lf 88255274414894044026257412) (lf 16912769148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12752224432) (lf 9003074085041038983332) (lf 3178773))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 12684992677) (lf 117661971955796) (lf 12684992677) (lf 12684992677)) (lf 15906480325) (lf 62129856897071)) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593222676) (lf 52232641372183) (lf 16980549845)) (node (node (lf 85837127663781805736280084) (lf 139648446742556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11658900734477227884572) (lf 69825364451415) (lf 69827243532351)) (node (node (lf 56628540153895) (lf 136350717116456) (lf 56628540153895) (lf 56628540153895)) (lf 55530505183301) (lf 9076843046387410583718) (lf 3522847))) (node (node (node (lf 13490266249) (lf 3293515) (lf 13490266249) (lf 13490266249)) (node (lf 7449468943) (lf 136353804124246) (lf 7449468943) (lf 7449468943)) (lf 14027448463) (lf 7584194609)) (node (node (lf 14295670933) (lf 3187075) (lf 14295670933) (lf 14295670933)) (lf 34638307581975) (lf 1843401) (lf 16712130791)) (node (node (lf 86441664369572614550798350) (lf 136350046027806) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905971869) (lf 140202699514015) (lf 8389599345)) (node (node (lf 8486285992611741450374) (lf 138550545711156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56629748359175) (lf 66527500738633) (lf 3326247))))) (node (node (node (node (node (lf 155655) (lf 3522857) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 116560447045686) (lf 31338833174537) (lf 31338833174537)) (lf 127008023044231) (lf 62129453998121)) (node (node (lf 9887797121270329483268) (lf 3375445) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040468655) (lf 15033262176) (lf 16040468655) (lf 16040468655)) (lf 16040714383) (lf 958547)) (node (node (lf 47832447049751) (lf 3391869) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730989123407757334) (lf 6376104027) (lf 17114783927)) (node (node (lf 999903581552427150) (lf 12080021539) (lf 999903581552427150) (lf 999903581552427150)) (lf 69823216705591) (lf 6510338081) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 876589) (lf 14362894422) (lf 876589) (lf 876589)) (lf 745551) (lf 1117020815994978472)) (node (node (lf 113809185431687) (lf 3211615) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702673) (lf 139653412798566) (lf 11879702673) (lf 11879702673)) (lf 123709085556881) (lf 2007219)) (node (node (lf 1237141) (lf 109960827043856) (lf 1237141) (lf 1237141)) (lf 66524279119913) (lf 68725987057749) (lf 16980599003)) (node (node (lf 1466531) (lf 15302156388) (lf 1466531) (lf 1466531)) (lf 17114325151) (lf 107598678076773038304280612) (lf 3227913))) (node (node (node (lf 1105927) (lf 3326269) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 116561655005256) (lf 4094009381) (lf 4094009381)) (lf 6241787981) (lf 110016824881924623630434348)) (node (node (lf 792713258540826760) (lf 3457381) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550856883) (lf 1744981) (lf 8389566565)) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (lf 16845856923) (lf 139103053717661) (lf 1139548161054703804)) (node (node (lf 125905424130181) (lf 11274838056) (lf 125905424130181) (lf 125905424130181)) (lf 1597507) (lf 56631493189671) (lf 3277079))) (node (node (node (lf 40134925950983) (lf 3260743) (lf 40134925950983) (lf 40134925950983)) (node (lf 8707709976289488437388) (lf 15772319828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8707854109071898083468) (lf 110621361574202983892762670)) (node (node (lf 46731190509587) (lf 3359091) (lf 46731190509587) (lf 46731190509587)) (lf 134702322458773) (lf 12618104422856248573974) (lf 8523817079)) (node (node (lf 990895282651873420) (lf 100066161770526) (lf 990895282651873420) (lf 990895282651873420)) (lf 103916399665309) (lf 105785658228184424664121374) (lf 1148555360443678910)) (node (node (lf 88859811120685952352403462) (lf 13087703092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55531042021381) (lf 57731273498697) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (node (lf 89464347790445215167578120) (lf 126456051843126) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 44535120453701) (lf 128108608659625)) (node (node (lf 95118293082253) (lf 3490133) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226767) (lf 138553498501216) (lf 12819226767) (lf 12819226767)) (lf 53331750395977) (lf 974899)) (node (node (lf 10671546515) (lf 3506557) (lf 10671546515) (lf 10671546515)) (lf 135802505322663) (lf 8255168603) (lf 2039929)) (node (node (lf 53328528777233) (lf 1597475) (lf 53328528777233) (lf 53328528777233)) (lf 69823216607263) (lf 123709958095056) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380318609442) (lf 15435874371) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1695949) (lf 1007723)) (node (node (lf 113810124955783) (lf 3375457) (lf 113810124955783) (lf 113810124955783)) (node (lf 797232803100295312) (lf 16644923512) (lf 797232803100295312) (lf 797232803100295312)) (lf 1008921229187940496) (lf 2023603)) (node (node (lf 17044376608787) (lf 9664593936) (lf 17044376608787) (lf 17044376608787)) (lf 8254890043) (lf 51132995575837) (lf 2072701)) (node (node (lf 55528357437477) (lf 1335403) (lf 55528357437477) (lf 55528357437477)) (lf 105015642808479) (lf 130307766132901) (lf 3244303))) (node (node (node (lf 4764917767) (lf 3277119) (lf 4764917767) (lf 4764917767)) (node (lf 7315365933) (lf 126457259802696) (lf 7315365933) (lf 7315365933)) (lf 5167947789) (lf 130307497500845)) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (lf 29140480991253) (lf 12544308438262509879316) (lf 7852564533)) (node (node (lf 33537319477269) (lf 125354795368476) (lf 33537319477269) (lf 33537319477269)) (lf 68723570860061) (lf 9298167940976408625308) (lf 1139544861982818492)) (node (node (lf 6641602578041397330052) (lf 117659019165736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 811075) (lf 108203214755541699262988326) (lf 3244315))) (node (node (node (lf 9731907719) (lf 3408201) (lf 9731907719) (lf 9731907719)) (node (lf 3288719375) (lf 139652204838996) (lf 3288719375) (lf 3288719375)) (lf 6375989319) (lf 1076488969238724782)) (node (node (lf 46732801122309) (lf 3252619) (lf 46732801122309) (lf 46732801122309)) (lf 1098977826827436180) (lf 1761493) (lf 8523800679)) (node (node (lf 52231030448159) (lf 116558836432926) (lf 52231030448159) (lf 52231030448159)) (lf 12685058205) (lf 140202833862815) (lf 9408965512754617893054)) (node (node (lf 100616656707719) (lf 123157382692916) (lf 100616656707719) (lf 100616656707719)) (lf 7822338331541218279556) (lf 62129454243881) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 136351656640566) (lf 128104984289447) (lf 128104984289447)) (lf 12101532530700077023300) (lf 136904835899593)) (node (node (lf 918828892453732493) (lf 3473751) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450033) (lf 15301738596) (lf 1450033) (lf 1450033)) (lf 62127843385361) (lf 811091)) (node (node (lf 14429708439) (lf 3506559) (lf 14429708439) (lf 14429708439)) (lf 1107989974220161190) (lf 14967087323) (lf 8523849851)) (node (node (lf 1297089471455658000) (lf 13423108168) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 12819325111) (lf 15504023779) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3506487) (lf 13221568645) (lf 13221568645)) (node (lf 1532079) (lf 917571) (lf 1532079) (lf 1532079)) (lf 1695939) (lf 2056427)) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 17047576702) (lf 3557187603) (lf 3557187603)) (lf 5704933395) (lf 1859763)) (node (node (lf 10404369013426501156891) (lf 86871887822876) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8254873627) (lf 123709890977949) (lf 68727732019293)) (node (node (lf 55528894341157) (lf 16643981347) (lf 55528894341157) (lf 55528894341157)) (lf 9371806279240076607646) (lf 8707908163813707907236) (lf 3522833))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 12685025453) (lf 136352864600136) (lf 12685025453) (lf 12685025453)) (lf 15906513101) (lf 1957999)) (node (node (lf 3422740499) (lf 3178861) (lf 3422740499) (lf 3422740499)) (lf 93091568025198314593337364) (lf 9003002017000365523092) (lf 16712114389)) (node (node (lf 51129237020685) (lf 10469900316) (lf 51129237020685) (lf 51129237020685)) (lf 68723570745373) (lf 69825498701911) (lf 8523735103)) (node (node (lf 30239724216359) (lf 11275165736) (lf 30239724216359) (lf 30239724216359)) (lf 1859779) (lf 131407143297191) (lf 3522845))) (node (node (node (lf 13490004101) (lf 3195211) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 14362173526) (lf 7449468967) (lf 7449468967)) (lf 6375989263) (lf 62129856946225)) (node (node (lf 10537312389) (lf 3473785) (lf 10537312389) (lf 10537312389)) (lf 31339772698647) (lf 1843413) (lf 7986798647)) (node (node (lf 52231030431759) (lf 126454441230366) (lf 52231030431759) (lf 52231030431759)) (lf 16980091037) (lf 140202699579599) (lf 8523817073)) (node (node (lf 127005875364007) (lf 15772057652) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 66528037642341) (lf 3227943)))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957384) (lf 13423370312) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 12101532530700077006856) (lf 1117020816129425608)) (node (node (lf 25840603750407) (lf 3178845) (lf 25840603750407) (lf 25840603750407)) (node (lf 62125695672361) (lf 15435915366) (lf 62125695672361) (lf 62125695672361)) (lf 101553901350691461298487312) (lf 2023669)) (node (node (lf 100615985488007) (lf 9663963152) (lf 100615985488007) (lf 100615985488007)) (lf 9076653868811560468630) (lf 53332555817045) (lf 8523833403)) (node (node (lf 417827) (lf 14362632278) (lf 417827) (lf 417827)) (lf 12819292319) (lf 59930162520101) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3178813) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 16912449603) (lf 1417261) (lf 1417261)) (lf 1925339) (lf 62129722662957)) (node (node (lf 82209907429028706310520840) (lf 3309923) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 92484965266054652776169490) (lf 138555109113976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14430150867) (lf 8389599349)) (node (node (lf 102815008792731) (lf 98966515908636) (lf 102815008792731) (lf 102815008792731)) (lf 12685107355) (lf 139103322218701) (lf 68726792364093)) (node (node (lf 99517413531813) (lf 17046683683) (lf 99517413531813) (lf 99517413531813)) (lf 1556668) (lf 1892455) (lf 3227925))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 11611185293) (lf 123159530176596) (lf 11611185293) (lf 11611185293)) (lf 13758931085) (lf 69826438291535)) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (lf 103915996995733) (lf 12618104422856248672326) (lf 16980549813)) (node (node (lf 85837127663781805736280076) (lf 10603487262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 11658900734476825231388) (lf 52232909938719) (lf 69826438225983)) (node (node (lf 56627600613383) (lf 138549740404776) (lf 56627600613383) (lf 56627600613383)) (lf 55531042054213) (lf 9076870067985174806694) (lf 3178785))) (node (node (node (lf 7379454313395251101828) (lf 3342667) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 91277957943850287122137102) (lf 138552827412566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14966972615) (lf 62129722499121)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 93694038668630720082395158) (lf 2040033) (lf 16712130775)) (node (node (lf 86441664369572614550765582) (lf 138549069316126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905906333) (lf 9371954918371161194702) (lf 8389599329)) (node (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (lf 56630687948871) (lf 66527500738601) (lf 3375401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137a391c62f0e45 0x155426f4ac587f2 0x4240064ac787fe 0x1abc18e4ac98206) (w 0x1a9c1794315862a 0xb0418c42e985d2 0x2b2e25984e2863b 0x2b361cd83a50479)) (q (w 0x1382567c9091189 0x1d2a270c4e70d1a 0xbb2273c74f0d42 0x244c449468d86de) (w 0xc123a7c86d0e97 0x234441b85cf0d32 0x225c44c879d0f3e 0xfe42fa81dd09c2))) (q (q (w 0x244c418479d8df2 0x241e48489068f3f 0x16de2db86a30b79 0x8bc1c581d70601) (w 0x1e3c3f3880d0376 0x343c3878d0f12 0xa4c05945bd8de6 0x1a3c34d84e28de7)) (q (w 0x15b42b4844095a3 0x2b56159830295a7 0x1c943a24ad7820e 0x133a56dc6dd15b3) (w 0x3ec0104add8966 0x244c4884adf81ea 0x43c08980209223 0x2b8e08384e495c3)))) (q (q (q (w 0xbb2572c4b30df2 0x237c3fc4ae78d3e 0x1b6436f8abe8ff3 0xe641d1823c95d3) (w 0x2bb62c985ca95d7 0x2bbe27d8501148d 0x2bbc52b84f914d5 0x140427f8a4a95df)) (q (w 0x2a3427e8a5695e3 0x1c943a44af395e2 0x224c489888695eb 0x2be61d3818095ef) (w 0x2bee1b886df15e9 0x239e3d188e70d39 0x2bf652584f914bd 0x2bf427e84f7148d))) (q (q (w 0x2bfe1d3876895fb 0x2c0646888e5112d 0xc52581c79f104d 0x1a5c2d44b058766) (w 0x1c1c1d98318960f 0x2c2e48488889613 0x12cc2c584cd1162 0x2c3e19182d8961b)) (q (w 0x4ea459c8b51165 0x4ea289c513066e 0x1c3418c4b118452 0x222e47a888a9627) (w 0x23d652d84fd1521 0x2c564b684fd12e5 0x2a0a58bc7250e8d 0x1f140854b198bca))))) (q (q (q (q (w 0x2c6e154823c8f8b 0x2c764f4850113f5 0x253258fc8310601 0x2c3a590c94709fa) (w 0x1a241694b0f8566 0x1bfc54042d385ba 0x1b4c4fe42dd8df6 0x3f453546ff8db2)) (q (w 0x1e543e44b2393f6 0x1b4c36e8a6a8f2b 0x27e407e8a688f93 0x2044455887c964b) (w 0x27ea593c22f085a 0xc6a594c6df0da6 0x2b341e14b2b83de 0x1b7c1b88748965b))) (q (q (w 0x133434384d4965f 0x13561d383c2899b 0x1e644094b3192de 0x24244794813845e) (w 0x2bec4ae4b339052 0x1c1c18c4b3592b6 0x2ce60f78314966f 0xe9c0c34b3b873e)) (q (w 0x6fc56683bc967b 0xe841df4b3f86e2 0x2d0e34c85a89683 0x8f25a2c6f11581) (w 0x1e643e54b478e52 0x95411e47cb8216 0x2d2e48488289693 0x2d364dc8a3d0041)))) (q (q (q (w 0x2d3e44788b51059 0x2d4e2688b5185b2 0x2d56279850114f9 0x2d5452b84f51491) (w 0x2d5e472888c96ab 0x16a42688b59918e 0x2d761be82ec96b7 0x8f25afc1e90629)) (q (w 0x1a6c26943ab8756 0x22d44474b6185b6 0x2d963688b5296c7 0x8725b3c6fb0e25) (w 0x139a5b4c1a3034a 0x2c2c4794b6b8c72 0xe6412d823c96db 0x244c46643998746))) (q (q (w 0x2dc6383831a96df 0x2bd2408c811045d 0x1d125b9c6dd0a7a 0x15bc59e4b758d4e) (w 0xc0c3cd8832967b 0x2c3c19182b31052 0x825bbc6ed0d8a 0x2d724b0c96112d6)) (q (w 0x824b5c2c10dbe 0x286c5aec1190222 0xddc1e24b79948a 0x20a4484880096f7) (w 0x11fc28c857e9053 0xb5a5bec1870302 0x3740104b7f8d36 0x2e0e39287649703)))))) (q (q (q (q (q (w 0x20345c2c8ef0f19 0x98432a4b87801a 0x8825c4c5b30b72 0x2e2e32a825b04c2) (w 0xda61b4837b0479 0x10b40068b8510f1 0x2e364778878970b 0x137a5c7c2c105dd)) (q (w 0x2e4e3788b918aae 0x2e56444890910dd 0x14ec28d4b97882e 0x192c2d9451b8282) (w 0x2e6e1a482ec9733 0x8f25cec2b30601 0x1e5a1b5c36b06fe 0x1a5c2d2437f8f32))) (q (q (w 0x1e6c44488c50996 0xea412e823c8f2f 0xb0418e82ef05da 0x1e6645a88988753) (w 0x6cc106479b906e 0x8f25d0c5fb173f 0x3b42674ba3858e 0x16a25d2c6d10a52)) (q (w 0xefa5d3c1b30c02 0x1be426f4ba9872e 0x13a43b24bab8966 0x2b5a274c7130d42) (w 0x1cb411e4ad78df2 0x2ebe3cd8304975b 0x20145d8c8b510e5 0xf0c1b98aea9767)))) (q (q (q (w 0xd8c1df4bb5878a 0x2ede154823d15d6 0x1c4a5dcc3df0995 0x222c4854bbb8db2) (w 0x1e3c3c6800c9117 0x1e8e3d18b1e8f1f 0x1bc42678af71721 0xa041de490b8966)) (q (w 0xf7c4f84b1f8512 0x2e8c18c4b9193d2 0xfc25dec1a503ee 0xb041754bbf8086) (w 0x201e3d088069783 0x1e8441c4bc38426 0x2f160f6823c9073 0x2f1e24986070839))) (q (q (w 0x8ba3d0c7a1105d 0x124c20b482f970e 0x2036406822e970f 0x10b25e4c601152d) (w 0xd8411e4bcb90f2 0xde41b3823c979b 0xde647288e286cf 0x238e1ef85f9082d)) (q (w 0x21ba327c64f0b69 0xfc1764bcf959e 0x2f4e12e82ec97a3 0x13425eac8e510e1) (w 0x12644934bd7972a 0x19342da49278926 0x2f6e29284ca97b3 0x1e1e3c487870019))))) (q (q (q (q (w 0x1b5437f81b31535 0x256c29484ce8f13 0x200e472880297bb 0x1d9a5efcbaf09c9) (w 0x18dc5d64be18742 0x2f8e3928766975b 0xbfa5f2c4b31725 0xe0c17fc3070d1e)) (q (w 0x6cc3008210860f 0x1f3647e87cc8d1f 0x2f9e4e7855713c1 0x17545f4c6fd0e25) (w 0x242a5f6c6ff17d7 0x124c55d4bef8a52 0x224c489886d082e 0x2b0c1ef860117ca))) (q (q (w 0x29fc52c89df1536 0x1b4c36a876514da 0x1b445f74bf18d42 0x11fc5f8871297df) (w 0x1841e983f30812 0x1cc0644bf189ea 0x17542eb8bf097e7 0x2fba5f8c1f10dfa)) (q (w 0x3fc0964bef81da 0x13ec2808bf097eb 0x2fde48987fe97e3 0x1be45ef48319062) (w 0x41c5be897e97bf 0xc843b38bdf01fe 0x7ec4ef828b0512 0x1841f981a503aa)))) (q (q (q (w 0x2df653f8a190566 0xe341e18bb712fd 0x1e3456483090706 0x3bc216887911de) (w 0x13444ad851f0a4a 0x221c41b8ba50996 0x224c44c8913116a 0x11fc3b28ac317ca)) (q (w 0x296420483df08d2 0x7545be81ed0a02 0xf4c1f986fd034a 0x1a842c185d700c2) (w 0x2ac451f89bb0d7a 0xacc36a8a9b1566 0x2fc450c86f917da 0x1b5c5368a7f0966))) (q (q (w 0x1e3627a8beb0da6 0x1aea43cc0e5099d 0x2ca1a2c347068a 0x1e6c27243478516) (w 0x50a564c6f90612 0x2df60c38185021e 0xbb45dbc36d1799 0x38e07184c4979b)) (q (w 0x1dd45f2c7811579 0x102423f876517d7 0x1c4c35084f50a02 0x175403083d30dfa) (w 0x2a423c6c78d0bae 0x11fc2044bed89fe 0x13a435085010eca 0x1845f683d30e26))))))) (q (q (q (q (q (q (w 0x1e342eb85d50dfa 0x13a6403820c80c3 0x169a2eac9131185 0x2b222ebc2d90d32) (w 0x2d25f8c38d020e 0x9540e840b58516 0x2fee12a83c497f3 0x2ff6176803f03a2)) (q (w 0x2ffe2e586910ec1 0x18d451a80e30d75 0x172a071c637087e 0x2eda600c4e50d2e) (w 0x300e1e183bf054e 0xbaa602c53115b9 0x2b32603c7470b5e 0xdc43a383bf0c9a))) (q (q (w 0xaac5664c098e4a 0xbaa605c3bf078a 0x96c3a386b504aa 0x303e0e58aea981b) (w 0x304617583bf17fa 0x2b9a609c4970839 0x1a7c1608bc1007e 0x305e29884ce982b)) (q (w 0x1bf430585970bb9 0x306e335823c9833 0xa1c60ec257055d 0x107a60fc3c3077e) (w 0xd8c11e4c21972a 0x308e1e183bf04ae 0x2f461608bd11781 0x1b341ef8b0709a1)))) (q (q (q (w 0xf1412a82e8984b 0x30a62b28ac0984f 0x83c615cbf71125 0x2b2c57b84ce985b) (w 0xdc45598bb6985f 0xd8c1b9823c9863 0x30d62b787689867 0x134261bc3d90b75)) (q (w 0x2c042724c398d9a 0x7441754b018ba2 0xbaa61dc2330586 0x24244674bfd97fa) (w 0x30fe2408670987b 0x2c9a620cbcf0835 0x173a330c65f0cc2 0x1d3c20d4c438d2e))) (q (q (w 0x311e2cb85da988b 0xfe456e8af709c9 0x173a624c4b30dea 0x226434c88b511a6) (w 0x106c10385ce9897 0x2314484886f119e 0x1bd42c983df174e 0xd542988b60840f)) (q (w 0xe7461948c581da 0x2b225b0c3c3078a 0x2b2637a84e51896 0x3046575836d1821) (w 0x134c445c88b0e81 0x31365ac85a49897 0x137a627c37117f9 0x23944684c51912e))))) (q (q (q (q (w 0x30f661e888891a3 0x10342598b9109a1 0x23365fb88cc98a7 0x694140811903f9) (w 0x27fa5fbc3170632 0x27c262aca1b0642 0x20ba62bca0d0642 0x4c4097809b013a)) (q (w 0x26e0c4817b02fe 0xc5a04ec3f30bbd 0x4c61d087670ba6 0x29fc561856512fd) (w 0x223441588c482ff 0x316647288c6918b 0x2bac62dc2810785 0x2baa62ec36d176e))) (q (q (w 0x317e1df83c50556 0x2bac15380a90529 0x317c1b68bb718ba 0x2edc15583c4852b) (w 0x318660183a5159a 0x318e3a486b505d9 0x132c268851d01ca 0x319e12d83c498cb)) (q (w 0x1d1c3a484610ca6 0x1a6441682da98d3 0x231c4478ba7116a 0x14c407688e50996) (w 0x223e0d983df118a 0x23c2462cc4309c9 0x31ae27088c78e96 0x72c636c3970479)))) (q (q (q (w 0x1c1c1d0831698df 0x30545c08ae698e3 0x2b9e1608317062a 0xce019803505d1) (w 0x1c1c5c0c771156d 0x2abc1928a13063a 0xf0c1408bb71862 0x31ce62d8bb6982b)) (q (w 0x305402e8adf146a 0x17cc5274c15877e 0x13dc0714c758c12 0xc4c08e8c5b176e) (w 0x8e460143138582 0xd4385807f03fa 0x7fc096831d09fa 0xbbc189812d00a6))) (q (q (w 0x284c63943138582 0x2a62189c3250626 0x2abc6394c778b76 0xc4e1df8c150626) (w 0x4b4160805303f5 0xf7c63b4c1585da 0x2424437841f07b2 0x14c43648add1112)) (q (w 0x2afc303806b092e 0xaac3a38ab91262 0xb8411e83c504b6 0x2edc35a86b70586) (w 0xb2c59180e5155e 0x13c453e80f912b2 0x14c43a48abe98e7 0xc243448add0a3a)))))) (q (q (q (q (q (w 0x244c45a8887106e 0x159456588931132 0x25f45608343020e 0x9545758acd047a) (w 0x1be45578383078a 0x2edc50b8c7305d6 0xb2c59180e5155e 0x13c453e80f912b2)) (q (w 0xe5c5fd823c9133 0x305457988991782 0x2edc0ea81ff0b06 0x7ea44cc289155e) (w 0xc36144830d00ba 0x31a263bc77d1429 0x285263ccc090e4a 0x31e450d8c7b8eee))) (q (q (w 0x284c5db8c771432 0x1d1c5594c7d8512 0x95411e86370c62 0x31fe6188bc1078a) (w 0x28d435d84f10989 0x8f431b843f0c6a 0xf1407a80fd04aa 0x28d61608c151782)) (q (w 0x31fc51a8b81176d 0x29ec1fc8a54946b 0xe5c1878a34982b 0x22641928c7d0742) (w 0x7fc1898289061a 0xc3e1608c70861b 0x29ac5378325140e 0xc941878a088627)))) (q (q (q (w 0xc4c2598a7d1502 0x2edc5fd8bc0861f 0xe5c1ce8899847a 0x1dc453f4a3594f2) (w 0xc5408c8ae706e2 0xc945048a35946a 0x13c41878a7d144e 0x1dc45364c7d89ee)) (q (w 0xc5408c8ae706e2 0x1dc463f4ae79446 0x2b9c640c397073a 0x12cc5358325140e) (w 0x13c427b830f18fa 0xe5c5578898861f 0x226263ecc81073a 0xe5c1ce8c7d156e))) (q (q (w 0x244c46185a89133 0x2a74449859307be 0x1b0c1fc81cd09ca 0xc4c52d8aa716f2) (w 0x3fc1608c7105ea 0x224a189cc750356 0xf7c27285a90baa 0x29622eac59307f2)) (q (w 0x1b042ea8c7d8ee2 0xb0418b86e515ce 0x2a6a573c31501fe 0x1dc45524c818ee2) (w 0x2d743b88a409907 0x320c5738c81039a 0x1b9418a8c750626 0xc4e0d582c1062e))))) (q (q (q (q (w 0x73436485d51531 0x2a8c5a68abf0bea 0x6ac1898af314d6 0x44417682ef06e2) (w 0x1b9407f8119024e 0x160c44c8317062a 0x31c418784fd09ee 0x2f32189c30d0582)) (q (w 0xc6c1ce812701c6 0xb04189870b062e 0x38e27884f7061a 0x2afc189c7731571) (w 0x286a573cac11133 0xc9450c8bcd8ee2 0x284a573cacd15ce 0x322640caaf064a))) (q (q (w 0x2641578441014e 0x163632585350b1a 0x1d2407d812b15be 0xd0c1768bfd0e8e) (w 0xa0c606823d0586 0x31dc50c8371078a 0xa0c5a44bfd9406 0xbcc16183c51693)) (q (w 0xdbc07c8c8385da 0x2ff60ff832517fa 0x39407c8c1712b1 0xe8c6394c858d92) (w 0x322602a85dc990f 0x2b840108627025a 0x321c17981c90396 0x7fc35786b7058a)))) (q (q (q (w 0x321e5758a3d09fa 0xd0c3a4858d0e8d 0xbac1418c0d1692 0x2afc1b88c4f078a) (w 0x224c4898887190a 0x25f408385651596 0x1be427b8a6b1822 0x4ac07d80f9142e)) (q (w 0x16365608a3d15be 0xf141418c87076d 0x7fc2c682c305be 0x95463982ea85bf) (w 0x2b341d2836d078a 0x95417942df85be 0x2b9a179c36d078a 0xb7c1798c8306e2))) (q (q (w 0x32042c18bfd15e6 0x15402f812c85bf 0x1ac42b685df0812 0x13c438187670eda) (w 0x1dcc560405589fa 0x2afc55c805505e7 0xf0c1b88bb7050e 0x61a1dbca3d077e)) (q (w 0x2eac4be858d8aa2 0x21c4472889715ca 0x125c1f98607083a 0x24c40318ab900d6) (w 0xefa608c2a7050a 0xf0c6088c4f976e 0xedc093812b15be 0x28f45798a6b142e)))))))) (q (q (q (q (q (q (q (w 0xb7c64084f70b06 0xede186830f01c6 0xdc450c80551799 0x305a02aca03077e) (w 0x107450c887116ae 0x18c1df83f306e2 0x49c0958adf1282 0x125c02a80e501f2)) (q (w 0xa144928a1500d6 0x280c62782a7050e 0x182427b8a070d86 0xc941e184fd140a) (w 0xc3418782df076e 0x286202ac0e31902 0x1df41df82df86e2 0xede1928bfd142a))) (q (q (w 0x164c1ec85b91531 0x173c26581ab0b22 0x2014469888d041e 0x21cc43888b511ca) (w 0x2ae40358497083a 0x1b2429889310c4a 0x2edc55f8959054e 0x17d40ff837106de)) (q (w 0x83e1df83c31546 0x2262439c773157d 0x2b041b683c5181a 0x41c4be83a715d6) (w 0x77410783831592 0x285c1fc85f50dee 0xedc5798a6b1546 0x160c0718c8100aa)))) (q (q (q (w 0xc3418784fd09ee 0x31c451a8a8080ab 0x289c1928a090582 0xc34278805514fa) (w 0xe5c3978c7e80ab 0x13fc02a40e3873a 0x1a8c35b82ea841f 0xc3e38185dc861b)) (q (w 0xede62e86270bb9 0xefc17481c915d5 0x28d61898ac08393 0x7241b68aeb186a) (w 0x496008800f024a 0x2a8c560866b0ec9 0x2b2c1fc85510aca 0x2224484889515ca))) (q (q (w 0x2edc4ac85310996 0x72625986f906de 0xf1456fcbf905d1 0x28f4570897d0392) (w 0x49407f8a9907be 0x29f450b81ff024e 0x2bcc27b8a6b09e2 0x125c20f41258b06)) (q (w 0x24c40358ab915c3 0x2b2c2b28ac118c2 0x28d25e6c6f9020e 0x22545e6897d074e) (w 0xefc444890910de 0x49409682e5190a 0x12cc54c860107be 0x1a7c35086bd0dc2))))) (q (q (q (q (w 0x1545798a6b14fa 0x32042c184f709e2 0xf0a092c4ff142e 0xa1c3b342e5850e) (w 0x2b345fcc3c3179b 0xf140198ade97fb 0xdfe1bf800c8067 0xedc4be81070391)) (q (w 0x2a8c1f98a9907be 0x2d5c26541c987f2 0x256420d853110e2 0xf7c259836f0392) (w 0x2a6430080331532 0x1a8435186bd0dc2 0x4ac5358a7d0d3e 0x13c427e805515e6))) (q (q (w 0x285c092806509ee 0x13fc64081ff0b06 0x496035841e8067 0xd240e4c383077d) (w 0xcc1928c76876f 0x2ba41928a188067 0xce019820f0dbe 0x83e1ce8c5b062d)) (q (w 0x2edc1df83a11469 0x1a7c55782c1041e 0x21c601984ff00aa 0x2e04350869f17c1) (w 0x17fc54b4adf8c66 0x1df455e4b578c0a 0xefc1d087711703 0xb041078adf176e)))) (q (q (q (w 0x13fc43880550d3e 0x38c1df48718066 0x38e55f8ae906e2 0x2b0a56fc1f90635) (w 0xe8455d8c118eee 0x1b7c1078c31077e 0x38c16080550d3e 0xce27f803310e2)) (q (w 0xf141e1839d176d 0xa5c27f8aaf00ab 0x1dc455940e38066 0x1541b883a1156e) (w 0xcc14b83c50786 0xfe4564405581c6 0x2a0452d84b301c7 0x25ea438ca1b14de))) (q (q (w 0x2b9a627ca15020e 0xf141e1837106da 0xcc14b84ff155e 0x31dc16f4ae780aa) (w 0x2b9c1928297078a 0xeaa019c03300aa 0x73417740558762 0xa3418b42df8dc2)) (q (w 0x1c941d887670757 0xa2418d4ae78e0e 0x8f462ec2c1063a 0x31ce2c985cc98c3) (w 0xbba63bc70b0639 0xa2c0c34bd397a6 0xc521d7c3af062a 0x15418e4c7f8502)))))) (q (q (q (q (q (w 0x321e2c985ce9903 0x2d45f94c8b87f2 0x1da4569856d011a 0x3202046c707062e) (w 0x1bd464540b58e0e 0x320613084e697e7 0x322e1d087070639 0x2c02646c3f90835)) (q (w 0x2c06378865907f2 0xf0a06fc0df0d75 0x17418b4c8f95d6 0x324e35f8c049923) (w 0xdc464ac7711379 0x6940d38c711382 0x2f0436f8c94992f 0x31c44e081a3192e))) (q (q (w 0x26e264ac1a5034e 0x325664a8c9789fe 0x32544c68325192d 0x1ddc4ff40338066) (w 0x325264ccbe3192b 0xa1c4fc8c990e0e 0xd9411e839d0786 0xcc19389f706ea)) (q (w 0x326e1438bac9933 0x32764fe877d13f1 0x326619380331932 0x8f264fc4fd13d1) (w 0x27f2650c37506ca 0x32544fc4ca38ee2 0xcc19383bf0742 0x165c2dd4c959932)))) (q (q (q (w 0xfe42ef8aa29933 0x244c436841d07e6 0x295c56584971126 0x112652c06500ee) (w 0x107c04081ab07b2 0x209c43680c305b6 0x125c44989130f66 0x2bcc0938acb00d6)) (q (w 0x2ae44988189194a 0xc2c14b8287054e 0x3b41e182b10d6e 0x32844ac839d041e) (w 0x2abc2c18abf06ee 0x1b4451e8b5d01fe 0x1594378803313f6 0xd2464a811512fa))) (q (q (w 0x1ece0768c168103 0x8dc1c04ca58da2 0x2bdc6524ca78462 0x202654c4b31596) (w 0x2a8a040cc950626 0xa1c55c85db0bde 0x83c1e186b70616 0x2afa185c5e1073a)) (q (w 0x30cc65089591952 0x27ec55780810616 0x159437880ff0066 0x20664a811512fa) (w 0x1f644898887099d 0x150c4ac80ed0136 0x28ec55684e70a3a 0x21cc25986d1136e))))) (q (q (q (q (w 0x8fc155825b1262 0xe5c1ce8ab9047a 0x2041e283bf0706 0xcc4fd8aaf0aca) (w 0x8c08a897d01fe 0x20664a8a3d16ba 0x26e650828717c5 0xa1c185c6b50ecd)) (q (w 0xc4e1d083c3041e 0x2343b484a715a5 0x8f45d682af058e 0xefc1e182570626) (w 0x7fc0408ac10742 0x2d7408c8115155e 0xf0a040cc95147a 0xe8418983bf183a))) (q (q (w 0xc4e27b8a6a811b 0xf0a040cc950102 0x226235bc39d18fe 0x2abc04086b71942) (w 0xb1c1c047d9992a 0x12cc6174a3d84ae 0x2a6436d8c9895a7 0xfe41ec83df1546)) (q (w 0x2424437841d083e 0x25640768add1112 0x1b44273851d0a86 0x181c035849710e6) (w 0x24c427b8af314d6 0x2ae411e82ab04b6 0xf141df83971692 0x1adc55785830fb2)))) (q (q (q (w 0x325401989fb0102 0x30cc6508a3c8fb3 0xe841df83c30632 0x2abc35b87d91582) (w 0x2060408c950066 0x304a3ecc74f0839 0x2ae44988a3d80d6 0x1ecc55f4b5d854e)) (q (w 0x2d746198ca112b2 0x224c489886d110e 0xc4427283bf0786 0x17d43728aaf01fe) (w 0x1b443858aa307f2 0xe7c18a43118966 0x17444be81d50f67 0x233c26f87550aca))) (q (q (w 0x32944448909112a 0x30cc6508959157e 0x1d5625983f9155e 0x8f45a4825b0b69) (w 0xf141df83970c4a 0x7fc18886b70eaa 0x1b94355869f155e 0x2a8c2fa87071582)) (q (w 0x1b441038a990e16 0x2bcc53585f507f2 0x1c2c55184f709fa 0xcc4fd85830102) (w 0x13c453e4081992a 0x1f72040cc950102 0x13fc040420790aa 0x27ec19289e28103))))))) (q (q (q (q (q (q (w 0xc9c1908a168623 0x20427f83118622 0xc9c64b40818066 0xce01980811312) (w 0x2162040c6eb1689 0x1d561f5842d171a 0x1f76304860514a9 0x222616081151611)) (q (w 0x224e4bf81071431 0x2eb411e83ad0ed1 0x1ad431887469613 0xdc41df82ed1906) (w 0x2d763be8c10968b 0x1dae3b586a90ed9 0x1db64bb8107141d 0x2e366068b470e91))) (q (q (w 0x304652c83df1535 0x304e01d825f03a1 0xd1a379c4870de5 0x68c609434780b2) (w 0x19be319866e9827 0x1662205c3d30815 0xf4c20443d787ae 0xf561ea84c487a7)) (q (w 0xfc21f7c3d107dd 0x6940fd43f187a2 0x7f60d281fc83f7 0x194a204c6330ce1) (w 0x18c432a44c58c62 0x7460d181d08b33 0x74a0e7c1a3039d 0x1c0418e41d38346)))) (q (q (q (w 0x19561e88bbe8ca7 0x2e3a338c6d30f11 0x1c045dd47898db2 0x2d260d18b48971f) (w 0x1a325dfc633187d 0x18a4324468d81f2 0x191e31486468c93 0x78a322c6290c89)) (q (w 0x6740f341e3833a 0x7960ce81e483cf 0xfaa15fc19f057d 0xf2c20143eb8792) (w 0x199631586648807 0x199a1f4c3c907d1 0x18ac33146678c56 0x165631685948cc7))) (q (q (w 0x6f20ddc19b0375 0x1b1458741bd8336 0x47e08f8b3a961f 0x2f6259dc9c116f1) (w 0x179c5f94b798db6 0x2b1637a8ac497b3 0x2e9a563c6f5158d 0x1b2460b4ba78d9e)) (q (w 0xdee1bd8c0c97e7 0x2e2a5dec70b1779 0x8ec61d4b8b8c62 0x2ffe3778bfe8477) (w 0x2c02098c7070261 0x18ac3304b018bda 0x2cfe0d18b3e8cc3 0x30221d4cc5d0751))))) (q (q (q (q (w 0x1b2c4474c098db6 0x303636f8c64911f 0x16f22eac6f50ba9 0x1e4c00645bd8336) (w 0x1e2e3c5800c8f27 0x36a006c7910019 0x1eec06d47918f72 0x1ee6404822e81b7)) (q (w 0x8ba3ddc80b045d 0x2054129422f901e 0x94e40b82529013 0xafa13fc81904fd) (w 0x208c15f480b9042 0xafe41282be901f 0xce240ac83b0671 0x21d42164339907a))) (q (q (w 0x206643b842c902f 0x10b2410c87b0859 0x21fc216482390fa 0x145644e8514885b) (w 0x1652412c8bd0b29 0x22ec2ca483b9182 0x21d645f8594907b 0x1a722cac8b90b29)) (q (w 0x23b434e487791d2 0x1a76475869c90f7 0x1c8a43ec9010e45 0x240c391487f920a) (w 0x205648988148e47 0x21da28ac9130a29 0x239440448779212 0x1ed645a87b49013)))) (q (q (q (w 0x1e423edc8b50fb5 0x21543eb4791916a 0x1ede42a87b68faf 0x94a06dc85501b5) (w 0x215413f425390aa 0xce642a833884ff 0x1fca424c8fd1091 0x23f443047f391fa)) (q (w 0x1ee647e87b890ab 0x165240bc8fd102d 0x23fc3f4459591fa 0x1e2e47f878a8fd3) (w 0x20623ddc8ff0f75 0x23fc41e481991fe 0x1e9e47787a6907b 0x1faa3dfc8ef0f7d))) (q (q (w 0x23bc3fb47eb91de 0x216647788588fef 0x202a430c8ef10c9 0x23bc412480b91de) (w 0x1fb646f87ec904b 0x219a42dc8df10b5 0x237c006486591be 0x8be46f822e801b)) (q (w 0x1f0a410c8df1041 0x22ac3e947c39156 0x2176455885c8fa7 0x1e4a433c8ab10d1) (w 0x22ac41147939156 0x214642988509047 0x1fc23d8c8530f61 0x214c3ea47f190a6)))))) (q (q (q (q (q (w 0x1ff642987fc8fab 0x1f92423c853108d 0x10dc01047e590a6 0xf461e88020886f) (w 0x82429c98f0041 0x10c401043c7878e 0x10f621e80208863 0x82434c9c90041)) (q (w 0x288c010489d943e 0x22d652080209157 0x8245cca450041 0x289c01048bb9472) (w 0x22fe5018020917b 0x82460ca310041 0x279c01048df9456 0x864a2802091cb))) (q (q (w 0x110200fc01f0881 0x5422048e99326 0x6e00d8440802b 0xf5a220c9b111d1) (w 0x66442941a98352 0xf1e4c883c687af 0x20ea429c6d917a1 0x68443a483b8342)) (q (w 0x16560d0859490eb 0x209241ec1a11079 0x261443448258342 0x22764cb889c90d3) (w 0x22d2455c99b1155 0x270445c48b5937a 0x22ee4da88ba9173 0x22fa45ec99f1179)))) (q (q (q (w 0x26ac46048bf931a 0x237e4d188de9183 0x82472c98911c9 0x1b7c1bd40219276) (w 0x23a65de831486f7 0x223a04dc3b90135 0x179c2ea488f86aa 0x175e0d985d68bab)) (q (w 0xb52475c1b30b55 0x2d2c56781b31686 0x7c5a648ed8d9e 0x23be55780150036) (w 0x23f608c81111699 0x23fe0f8870b0bb9 0x1d22480c8390605 0x2416262890384c6))) (q (q (w 0x242610e825503a5 0x244e1c6832315ad 0x29824a2c055166d 0x2c9a4c7c6c30d82) (w 0x16a43148245089a 0xfe44f949938b4e 0xfec3c749b193d2 0x272627184e10976)) (q (w 0x279e2b1855f1045 0x280e54e83df14b5 0xb0450fc1c305dd 0x2af2513c6df1447) (w 0x2932515ca9d0bee 0x2b2a518c5f70c06 0x17dc5504a398dd6 0x24143a24a418bca))))) (q (q (q (q (w 0x46408888e4920b 0x2d0e12b8c9a948b 0xefc3b48bbd8ed6 0x26c1d283c297a3) (w 0xaac636409b9942 0x305e1e283bf054e 0xa9c60ec39d0785 0x30ee60b8ca1185f)) (q (w 0xefa61fc3d909ad 0xa3c0634c658136 0xfc17540c78506 0x8ee11d82c318ff) (w 0xefc1bd8283047a 0xfa2641cb45078a 0x304c0b44c9590ae 0x12d45c24c9785d2))) (q (q (w 0x124c20f4b85896e 0xba40d585a89933 0x133426580e50d2e 0x9842624c9b8d9a) (w 0x2c2c5678c9a9953 0x32a62308ca89937 0x1abc3a3874905d6 0x96c5a34cab8d52)) (q (w 0x20ba5a3c4e70e92 0x1da2656c1d903be 0x1b7c6414caf8e4a 0x9840e84c8386e2) (w 0x1ad417582ed007e 0xbb201fc4e70e92 0x8f211dc2c30476 0x4d2155c2ab054e)))) (q (q (q (w 0x77463940d581aa 0x195c2a887649963 0x6740cd820c9967 0x15cc261851a996b) (w 0x147c21644c38e4e 0x2abc15589308a37 0xaec18145739372 0x18142fd8a988e4f)) (q (w 0x32e63828cae996f 0x259a65dc51d16d5 0x260265eca1b074e 0x32f665e839f0742) (w 0x32e4242857111dd 0x239a65fc70517c6 0x19410a4cc18b3a 0x1ca43a44cc38356))) (q (q (w 0x15ec1d38cb8998b 0x332612a81d0998f 0x1d22665c1dd0b9d 0x2c5c65f8ccd88c2) (w 0x14e44774cbf8e4a 0x1c9458b874908c2 0x33460ed8304999f 0x2adc00a801b1171)) (q (w 0x334e32c85ca9173 0x66c0d085a71349 0x59e0a2816699ab 0x28fc66bc63b0b49) (w 0x33661e483cf145a 0xcac1ca822f109d 0xf341e484ca99b7 0x205c46b864699bb))))))))) (q (q (q (q (q (q (q (q (w 0x18a4122844919bf 0x337e3148cde8893 0x206e15187b91035 0xc02670c02f0b55) (w 0x9143234ce3870e 0x338e15c8ce299cb 0x32ba673c2c105d9 0x18b42d34ce98766)) (q (w 0x9b413582fe99d7 0x33be136830099db 0x33c632083e50f2d 0x31ca679c04f0b9d) (w 0xbc267ac27104d6 0x316447b4cf786e2 0x1ba42c987110b4e 0xdbc4ad4cf98d82))) (q (q (w 0x33f61de8cfb86e2 0x33fe36f837119cd 0xc02679c04d19e5 0xccc1ca4d018706) (w 0x33860da8ce09a07 0x341636f83711781 0x16aa683c3a10779 0x1d22684c44b08a2)) (q (w 0x1b7c1b882f10d6a 0x339440988da9a17 0x2bec55a4d0d8c52 0x11442d24d0f9562) (w 0x344e1d9897e9a23 0x1d12643c6e9190d 0x18a46754d158c72 0x345e016821099d7)))) (q (q (q (w 0x30c61b889bd1861 0x3466314862d0b49 0xc7a68dc23b0479 0x6c45e4d1d83aa) (w 0x347e53c801f002a 0x132a690c1490a29 0xda468d4d23896a 0x349637b8cb09a37)) (q (w 0x90c2d386910e81 0x2b3c36382450482 0x11c42e74d27920e 0x1bdc2c985e91962) (w 0x1ac42ec4cb183ba 0x20e446a4d298eca 0x1e8e3d187fe9a57 0x22e655b801f1171))) (q (q (w 0x1e5a5e4c6071791 0x2c5c3a486390a3a 0xa445db4d2d8e4a 0xa5662f82951806) (w 0x34be31b8765156d 0x34c60d381a305d5 0xbba697c6331a5d 0x1b346964d338d6a)) (q (w 0x24ec1b78d309a5b 0x34de37b8cca9a6b 0x2aac00f801b1175 0x176414681fa9a73) (w 0x18d40d441fb8bba 0x18d663f82ec8353 0x2c5a63fc2910cdd 0x2440b44ccd999a))))) (q (q (q (q (w 0xf7432085a48123 0x337451046418d8e 0x23245b184ca9a77 0x34fe0f083049a7b) (w 0xf2c1e484171439 0x350e0f483169a83 0x176a6a2c6c315a5 0x1bec3a885d900c2)) (q (w 0x516070814480c3 0x15326a3c78113b5 0x42a2a6c54f0866 0xc522a7c00d0f8e) (w 0x2bfa6a4c1d501fe 0xa5c1e14aff8df6 0x118c0b080989a97 0x32406682590072))) (q (q (w 0x3263bb89da8073 0xdec157416193c2 0x35361b883c50506 0x309a6a7c77d13b5) (w 0x277a613cacd06da 0x1b7c5a24d4f9a9e 0x35463838be2968b 0xefa1eac3d50d75)) (q (w 0x4541cf86b71942 0xe843838c649aa7 0x27644c2816118cb 0xe20b0c4ff13ba) (w 0x6c03780a70946 0x3ec1df88691a9a 0x27645a2837101ea 0xe629f8535130a)))) (q (q (q (w 0xc8c053c4ff13b9 0x5844e280391386 0xf141418b8c8073 0x270c36f8371077e) (w 0xe427f89dd0646 0x5844e2898513b2 0x5863858ade8073 0x128e34886971895)) (q (w 0x243426986930e81 0x16944648c5916c6 0x23245b184d2921b 0x128c3a085a50d26) (w 0x1df40534adf8d8e 0xe601c89df13b6 0x29e1d086b71845 0x32225c6c3df0835))) (q (q (w 0x180c4ed4c2380a6 0x32263bd89da9897 0x17dc4ed4d4d93c2 0x1e0c4ed4d5593a6) (w 0x356601c89d11aaf 0x27726adcd4713bd 0xe643a34d5d8ef2 0xe665da8377077e)) (q (w 0x2ff61b98bfd1865 0x28e26afcd5713b9 0x17c44ea4d61820e 0x16c40e84d639396) (w 0x32cc2e540438086 0xfaa2d8c3f9158a 0x742659c78710ae 0x27720e8c2ef17a6)))))) (q (q (q (q (q (w 0x7f26acc5011ab2 0x1d32145c28b0e16 0x1dec4f0474d84b6 0x359e1bb83be9acb) (w 0x27826b4c707195d 0x26144ec877b18ca 0x277a6b5c03913a2 0x27446b58d6d8f02)) (q (w 0x1b8c1764d6b8072 0x310e6218ac49adf 0x27726b5cd6b13b5 0x274437d8d718f06) (w 0x2f4426a4d738072 0x15644b183a71ae6 0xe44e88985139e 0x35c25e8c9db0aa2))) (q (q (w 0x27444ed8bd109ea 0x13d46ae4bd18072 0x27445e889e117ce 0x2640654bd18072) (w 0x50c217847b0022 0x61c0c085190afe 0x32e1538aeb0152 0xe44e883711ab5)) (q (w 0x6060838ad28287 0x1bec6a3809b13bd 0x162a04dc98513b2 0x32c4908495031e) (w 0x3fc08388b112c6 0x3b45d28ad31616 0xd941bb893d0a52 0x1dd44ef83751942)))) (q (q (q (w 0x12cc368809b13c2 0x13ec4e789cd0df2 0x270c19189dd09ea 0x27444c289d90286) (w 0x27146ac89cb0072 0x273a04dcbd11ad6 0xe9c1df40cb89ea 0x277c6048c828287)) (q (w 0x27444c289d91a8e 0xe44e88d4d0072 0xe46a389d088f7 0x276c58b8d648a33) (w 0x2614369823d04b6 0xe6c6a6457f93b2 0xefc1e282830afe 0xc8c4ee851913be))) (q (q (w 0x271404d847b1386 0xe601c89d11ad6 0x26e2ec878d0bb5 0x2bdc23dc6cd1771) (w 0xa441d54519958a 0x15fe37a8aca8757 0xb043808c910ca5 0x2486242866e8f1b)) (q (w 0x2f8c6578ae70ba6 0x174e63887070742 0x7dc335830b18e1 0x276602e81fc8617) (w 0x2b9e1b182ab1769 0x2ee61bb854715e9 0x1bf45e8c60b0e25 0x324615583c497cf))))) (q (q (q (q (w 0x335e2c986c719ad 0x317a6a3c6f115a5 0xa1c6194ae795ce 0x2ed41d383bf0ed6) (w 0x356637d8cae9a9b 0x1dac3b483ab1759 0xf7c5ad43ab80aa 0x357657d89de9ab7)) (q (w 0x30063a58b6f1801 0x31826b2c2870ed5 0x139c354872904c2 0x2d22630cbc10e92) (w 0x10726b5cbc1072e 0x5340bd4d7190da 0x35d65a383c49ae7 0x13326bbcc4d09a1))) (q (q (w 0x178c2d34d7987be 0x14342674d7b8b26 0x67c180450d8a0e 0xd045a44d7d833a) (w 0x23c26bfc3c5077e 0x1b2466e4d818f3e 0x124c51b4cdd8a4e 0xf241e585e1082e)) (q (w 0x2d3c16b4d8397aa 0x28da6c3cba51b0b 0xa4c0c34d898f06 0x180c5c34d8b8ed6) (w 0x2b8a6c6c3c90796 0xba2571c3cd0796 0x15b43b54d8f838a 0x35fe6bf82e89b23)))) (q (q (q (w 0x364e51f877d146d 0x28a26cac0ed05ad 0x363451b4d979b12 0x13e45148a1d1b1b) (w 0xddc2734d9989ee 0x13c46c68a289b37 0x25a42a88d4c9b1b 0x2b8c26f8a431286)) (q (w 0x28a45128b930a52 0x26441e584fd09e6 0x23c43a583cd1466 0x1064244858e9287) (w 0x3fc2a8812d00ca 0x289428184e509be 0x1c3c1e483cd0796 0x23e45d888f10e96))) (q (q (w 0x250c50e8d8d143a 0x288469d84d101ca 0x2c2c37683c9079a 0x366447c8bb111e6) (w 0x332a20cc8f91762 0x1d224a1c3cf0796 0x365a571c6db06ee 0x15bc3b54ccb89e2)) (q (w 0x36662be876a9b1b 0x1b6c39283750e8d 0x240444d4d9d8c9a 0x367e27488ca9203) (w 0xb5a6d0c7a11195 0x4b26d1c8e7104e 0x17d44a14da580f2 0x1b641764da78dee))))))) (q (q (q (q (q (q (w 0x36ae2f68a369b53 0x36b651686c719b1 0x36be14b83830785 0x2e1e1e483cb170d) (w 0x28fa3edc7db106d 0x360c6284db18f02 0xf341e58611143a 0x2f3c66c4c518df2)) (q (w 0xf2c51685f9082e 0x31fc3b44bcf8792 0x336637d8c7f8eca 0x87a69dc51d1a75) (w 0x2bac1dd4d8380e2 0x36d607e8b449b67 0xc0a69dcb0b1a75 0x21da0bdc17b0fb6))) (q (q (w 0xacc16b47db8566 0x36e62b7858e9b6f 0x1b0c4798d3b0831 0xdc463c44199442) (w 0x1ddc4f28a430dbe 0x28dc30187110646 0x28743768a331322 0x106451086c309fa)) (q (w 0x10665008d9309ee 0x17fe19285ff0e21 0x86c63cc2890785 0x17fe37685fe9a77) (w 0x1c426c9c2650b31 0x165c2dc4dbb8d86 0x36fe6c284d09b7b 0x250a5dcc6dd1771)))) (q (q (q (w 0x1c5c47349438dee 0x166613185988e2f 0x2de26d6cdad147d 0x17b46694dc184aa) (w 0x1bec37e8a43145e 0x28ea669c3cf0796 0x28a220cc41909fe 0x2f542f08419170e)) (q (w 0x271c4a18a2e9b87 0x370c50e861d0c22 0x250e2f08a0111a2 0x19ac51083691a59) (w 0x290c6d684fb1706 0x31445c98acf0aa2 0x13d46a08a2510de 0xf2c51686230dfa))) (q (q (w 0xf241e68a331322 0x250c44b85e11402 0x28a42808a1d0926 0x3502628c1ff0832) (w 0x369c4698d2d9762 0x31443058a2f1b4f 0x287424985e11402 0x314620c8a290a02)) (q (w 0x287424985e11b4d 0x280420c8a290a02 0x2e9c69688c89b4f 0x369c517860b145a) (w 0xf3c1e48c5113ca 0x140450e84930bc2 0x16c24f2c4191452 0x2b3c5b78dad0e4a))))) (q (q (q (q (w 0x290c437886d0df6 0x13d45128b931a82 0x184c30c8a2f0dee 0x287424989e5138e) (w 0x17844a188970a02 0x28041e783cd0796 0x1c4a4a1c4191452 0x1be44a18b6f19a6)) (q (w 0x2fa451749e59402 0x27944368d410bda 0x10645148a1d0926 0x28924a1c5011286) (w 0x250e4a189e589ea 0x106451486d31b61 0x1d3c6a049439286 0x28742498ac50bda))) (q (q (w 0x250c51b4a01879a 0x28ec20c8d969287 0x3e40b244199286 0x2e9e0f8821c9287) (w 0x1df45218c65147d 0x106451989910eee 0x28ce51d8991946e 0x16e2628c8f30e21)) (q (w 0x28bc4e38597038e 0x2e1c50085e10c0e 0x28a450e8559146e 0x28ec36a84ff0a02) (w 0x139444b8bd51322 0x289407f83cd0796 0x46408883c7023a 0xf1e20c811512d2)))) (q (q (q (w 0x28bc669c6d517a1 0x1b9437586f51476 0x106408e8a25078e 0x1bd45e88a2e878f) (w 0x1b9436a84f5144a 0x1bac6658a2497a3 0x334a5e8cbd11476 0x4b2665c4190e16)) (q (w 0x332c5194cd381ca 0x2c140ea85ce9997 0x21b4521896916de 0x28045c385570ab2) (w 0x289450e8dab146e 0x13fc27a85011452 0x332c51789911476 0xf3c1e583c717a2))) (q (q (w 0x2b6452143c78832 0x16945c9851d0c72 0x2b3c3a586d308f6 0x21bc4368bcf1616) (w 0xf2c2fc8b870926 0x1b341e783c9079a 0x140450e4969945a 0x13ec510499192d2)) (q (w 0x28ea1e3c3c71322 0x34521e3c3c70f06 0x21da4c8c5a50a3a 0x1b4c3894a01859e) (w 0xf1e1e38a3695b3 0x28ea582c3a10629 0xf1c5128d8909ea 0x2f3e27f8a28878f)))))) (q (q (q (q (q (w 0xc6a1e3ca33078e 0x1b8c1774bd183e2 0x13ec51946e381fa 0x28a45c38a369997) (w 0x28745d88d1589fe 0x28844b48a369a5b 0x16c24b4ca1d1996 0x1c4c3058a2f0dea)) (q (w 0x2c2c66e8a3f0e4a 0x1b5451b8b8710de 0xf2c5c98a4312d2 0x332c51083cf079a) (w 0x234c50e84190e02 0x34524b4cbcf1a5a 0x28744b4889717aa 0x271a4b4c50113ca))) (q (q (w 0x19543008037174e 0xf1c20c8a2d07e2 0x28746d58a2f0bc2 0xde66589690a02) (w 0xdc1e3c6d50e25 0x106438089690bc2 0x1b8417740379466 0xbba32ac2c107e3)) (q (w 0x25a637081c501ea 0x271e1938acf18a1 0xc122b5c56b0ec9 0x7c455476595a2) (w 0x22ae533801b002a 0xbaa4f2c2870811 0x2c6a50ec1c50586 0x1c0c2ec4a2d854a)))) (q (q (q (w 0xfe4101841a8bb3 0x141c2164a2f97b2 0xe2c5934a3388a2 0x9dc0f14a37870e) (w 0x23fa58dc5cb0b9e 0x3bc1bf4b878b2e 0x129400d4ba781d2 0x180c55044a18942)) (q (w 0x1546a844a58be2 0x2aac00a8d38979f 0x15c08a80b098a3 0x140a02bc347062a) (w 0x153a03dc12d00f6 0xb4c15982b70062 0x2e1a058c4c905ae 0xddc3a3454f8c1e))) (q (q (w 0x6ea5c3c6a30d62 0x1e4c3f5810919a2 0x19ba665c811101a 0x83a149c293090e) (w 0xefc6198bfd0d6a 0x13925fec7070742 0x20e43a5830500a2 0x337608488fb11e2)) (q (w 0x2b2a68ac46b0805 0x2b5c08388370f32 0x82c4c14d2d8df2 0xa5c6198065054a) (w 0x6745da83bf025a 0x3940cd89ad0332 0xc1407f80ed1272 0x35f41c1819f033a))))) (q (q (q (q (w 0x12cc2ea420b8df2 0xb7e07d82de8bab 0xb0408c811107ae 0x37408c83d69a73) (w 0x214c36c82c105da 0x6644d6839d06d2 0x6a41a180de81bb 0x7bc0f8823d07ae)) (q (w 0xb044d68199037e 0x346a06fc7010db2 0x37418d80df17f6 0xbac17688530e02) (w 0x6644d6839d06d2 0xbac63782c10db2 0x26b40cc839d06d2 0x33fa06ec6d90582))) (q (q (w 0x37606e8653024e 0x26ca06fc39d1a85 0x13fc4d081a98f02 0x37606e89bb17f7) (w 0x67437a83f90b9d 0x19642e64c6f8342 0x3743b889b69a83 0x48e0918b2a9a87)) (q (w 0x66c595c3df0b51 0x34e46454d518342 0x188269ccd43137e 0x26b40cc8bb703ee) (w 0x26fc1608c7101ba 0x26fc5a08d391a86 0x2edc5a046219a86 0x26fc638862103d2)))) (q (q (q (w 0xb044d681991a86 0x34e63bc89be8c43 0x247c4d982a11969 0xcc4d681991876) (w 0x26fc3bb89b2923f 0x26dc16085d31a87 0x174e31089bb01ba 0xf5a310c0fb144d)) (q (w 0x35aa513c1190222 0xc5410f821d05c6 0x3ec1eb81ef00e2 0x1a7c2e989ad01ea) (w 0x1dc467f89ba9b13 0x3744db8d891b2f 0x287a6c4c707137e 0x1a7c6c48a2701f6))) (q (q (w 0x7a45db4a1f8582 0x70c03a82e9043a 0x26b40cc8a2701f6 0x2edc17445d38ba6) (w 0x174c62e89ad0332 0x6fc6364d89943e 0x31744d681991b12 0x317650f85d3063a)) (q (w 0xf5e07a80fb07ad 0x174c18d81ef18ba 0x26fa2e9c2c1143e 0x3744db87071b2e) (w 0x3176160820e943f 0x3172636c5510ed5 0x15442714a1f943e 0x311e0fb8c4698bb)))))))) (q (q (q (q (q (q (q (w 0x1c2c0fb839d062d 0xe74513831483ef 0xf5a6c4ca1f01f6 0x7d650f8d8903ea) (w 0x260c1ebc6051365 0x287e06e89b70ba6 0x7d44d68199176d 0x36263be89b283eb)) (q (w 0x9844d080b51a71 0x1c546dd87470066 0x221c58588e711e6 0x1b0c259851d099e) (w 0x3f4513899918c2 0xbb4175863501ca 0x67c6c489bb0dbe 0xb040d089ad0332))) (q (q (w 0x7d450f85d31306 0x7d606e89b70dd6 0x26dc2e9c7831365 0x26da06ec0dd143f) (w 0x13c44d04a279b12 0x3760fa899d01ba 0x7d641a88d10b99 0x6742e686591365)) (q (w 0x1d1a630c5e10342 0x26ca69cc53f098a 0x36bc65a4d898bee 0x23ec41c88071afa) (w 0x1bb419286091b76 0x31a26cbc0dd1316 0x28b41df8343143a 0x365c4c18371078a)))) (q (q (q (w 0x26dc36f89ad0332 0x266427e899509fe 0x13ec4cc4c6989ee 0x234c5d888e31b2f) (w 0x26cc5ec83f90926 0x184c4ca89a51352 0x26840ce861d0c32 0x369e27a899d18d2)) (q (w 0x234463785ed1365 0x155c1fc8bab112e 0x26fc4d48999132a 0x1bec37e84fb0a02) (w 0x13d44ce8da71776 0x31a44d080dd1316 0x36ae28089949b4f 0x2baa6d6c1cb16f1))) (q (q (w 0x6641e283bf06f6 0x346a6d7c371135a 0x1bec3b38c09050e 0xef44df837b0e4a) (w 0x26b40cc8383071a 0x36bc4af83710dbe 0x346e6d380dd1316 0x20dc3cc8acb1b2d)) (q (w 0x41c2ac8d1b0612 0x67437c8daf12be 0x268406e898b033e 0x13d44ce40dd98d2) (w 0x2f8a06ec0dd1a37 0x37450f4da78e06 0x31b206ecc691342 0x11741f74a1f8cae))))) (q (q (q (q (w 0x31b61b68acc98d3 0x268406e81a91375 0x6746a041a989fe 0x1bec5dd4d418342) (w 0x36c638187689b5f 0x26dc06e877d1375 0xd8450e40dd8352 0x3744d941a98dc2)) (q (w 0x370e14b83c481bb 0x37162ed848107a5 0x23fa6e3c2970781 0x182c4d44dc99b8a) (w 0x26fc6a089a89b97 0x26826e6c6fb0dfa 0x289a6e7c4ff0f02 0xc8c3884a2797f6))) (q (q (w 0x374627f89a097f7 0x1ddc1f5885b10f9 0x8ac00289b30c06 0x262c1c18d7c800b) (w 0x3b45bd89389ba7 0x1e8465a82d9052e 0xf5c6dd88fb100e 0x289c4dd819b064e)) (q (w 0x3744c386d1033e 0x2dec5d48a2c9bab 0x262c5d4c9ad0332 0x24e41dbc3b71afa) (w 0xb5416c834901da 0x67c6dd88fb0f42 0x1b4451389bb0336 0x350a6ebc0dd130e)))) (q (q (q (w 0x262c4d6819918ca 0x350e06e89870646 0xddc5d48dd3077d 0x14246c480049753) (w 0x3b426784d10896 0x261c3688ba91272 0x375c4dd8d4301ba 0x26ec6ea89831a86)) (q (w 0x67c473879f144e 0x3744c386d10342 0x3b449c40058966 0x1b4428e8543099e) (w 0x13125d4c0dd130e 0x140a6c4c46504ca 0x21fa6e9c12d00fa 0x155c2ac85530f96))) (q (q (w 0x26115800b0012 0x28b2002c005136d 0x260c5bd83bf0682 0x26845d4816507ae) (w 0x3944d681990ba6 0x1c4407683491272 0x23c46a182d905aa 0x66c0cf8005104e)) (q (w 0x1b442598a271376 0x164db80dd130e 0x24e41eb83b71305 0xb5438880ed0692) (w 0x1b440cd819f05b2 0xef2005c0dd130e 0x350c005422b8692 0x2c2c41c87a111e6)))))) (q (q (q (q (q (w 0x26ec4db80051122 0x2e946e84005944e 0x3b416d882d16c6 0x67c1a483771272) (w 0x261c36884b30336 0x35444d2400b81ba 0x26a4308860b132a 0x26fc46788c31a82)) (q (w 0x1c54392887711ce 0x261c36881a1033e 0x33521dbc5e101ba 0x233c4618c6f1b96) (w 0x6840cf887711ce 0x3744c386d10966 0x26821ebc5e1000a 0x247c27284df0012))) (q (q (w 0x235446988070f32 0x26a44c183f918de 0x289c4dd860b0c32 0x178400282f50966) (w 0x1f2e5ac847a8013 0xf5c00489a519aa 0x3744c386d10966 0x18e40028dab0bc2)) (q (w 0xedc3a487470a3a 0x1c0438989b30016 0x26ec00286d30966 0x82c16c4009944e) (w 0x20e440387a112be 0xc845ef88d5020e 0x26a44c183f918de 0x67c0ce860b0c32)))) (q (q (q (w 0x261c36884b30336 0x2e2f0800501ba 0x3b43a483771271 0x2d8c23d84d10a3a) (w 0x1b446a883df1192 0x2692105c0dd130e 0x1784369820b0016 0x12cc00289b3076e)) (q (w 0x8aa005ca271376 0x32d416a8383052e 0x20e440387a11afa 0x261c190819b033e) (w 0xe94650419b81ba 0x26fc32b874717c6 0x31842e68dcd0c72 0x66c46588d519aa))) (q (q (w 0x185c30889831352 0xedc00589950c3a 0x6640ce85e11366 0x1b4425981a1135a) (w 0x1436980dd130e 0x24e2005ca271376 0x2fc45f7895f0732 0x14044d0899507f2)) (q (w 0x1bf44df89a909fe 0x2c38986a90df6 0x26b40cc819f033a 0x1b4c25980dd130e) (w 0x262c51389bb000a 0x150c3a440058012 0x2e0028d968013 0x268206ec349077d))))) (q (q (q (q (w 0x144cc84f70ba6 0x21da002c00b136e 0x1c2c623400b8e3a 0x1c1c1d08be28337) (w 0x2c5c1858ca0833b 0x1c2c4d681990742 0x182c12d84c4833f 0x67c38983bd199a)) (q (w 0x66439286d31942 0x26dc1d0830b135a 0x26fc37c898b0dd6 0x1b9437a89a90de2) (w 0x373c4db4199800a 0x6644dd80050dd6 0x66668d80059366 0x26da0cfc3491975))) (q (q (w 0x13c44d081990f06 0x2dea002c005133a 0x144d94199852e 0x6861a482d4800b) (w 0x2092105c3cf10e9 0xf3c41d422b879e 0xede1e785948733 0x364a1e7c3cf1079)) (q (w 0x1b4c58b43d788ca 0x174e2f28c868b2b 0x36ea04dc6fd0135 0x1b042ff48258dd6) (w 0x20ee37d87688bff 0x250a091c70d0245 0x18a4519483d86de 0x234e3708a1c90eb)))) (q (q (q (w 0x33e246ac6cf11d5 0x19fc22448eb8bca 0x247e3928ccc8893 0x333a49cc69f1955) (w 0x1b343cb49438dba 0x257e3648cf08f2f 0x3512251c6850945 0x1b7c01f49838dd6)) (q (w 0x261e1528d3a807f 0x3002185c70b0615 0x1be466e498b8dea 0x175e36785d6932b) (w 0x1d921d5c7070755 0x10bc25647658df2 0xb144b444ad895e 0x25a62f48d24895f))) (q (q (w 0x257a2eac6cd0ba9 0xec4185495f8a5a 0xec60df8d048617 0x2e145d3851b0995) (w 0x106c247848b00ce 0x146e00280ef082e 0x266628f85250859 0x164c0d986cf0b51)) (q (w 0x268663a8d62933b 0x1ba42f289c71339 0x269650084d08dd3 0x2254350869f0b61) (w 0x67c46a45b1919e 0x2c2c56788ed08f6 0x17f4193871111e6 0x139c6c481689353))))))) (q (q (q (q (q (q (w 0x344679882e935b 0xb6416a826d0656 0x1e845ce8305041a 0x1bdc1598839100e) (w 0xb52417c00503ba 0x1e84417820d0486 0x20be0ee82b3100e 0x33d413d87a30419)) (q (w 0x25a40ee86f70bd2 0x33cc06887928f47 0xb642d48305005e 0x1ffc5a58acf0f3e) (w 0x106415986cf1002 0x6cc37b859305ea 0x26ce00281dd0bd2 0x1e84417802505b1))) (q (q (w 0x20be17a84190566 0xfa438c84b710f5 0x113433b8ce50f26 0x169c4c980290826) (w 0x12c41788cb0b52 0x235c4d98211041a 0x1b3c40887b910ba 0x173c65882f50832)) (q (w 0x164c37b81dd0bd2 0x18ac0d982b30f46 0x21ea3d1c00512d2 0x21ea25ec721097a) (w 0x216438d83e9170a 0x142268bcb19be 0x1e1c25a8c9487d3 0xfa439084bd10f6)))) (q (q (q (w 0x113433b82450f46 0x232c2d485a70826 0xbd420c86cf105e 0x8344b4862b1962) (w 0x17a42e782110096 0x142c986f703ba 0x12f61cc88e687d3 0x132a33bc1b905b1)) (q (w 0x12cc1ef882f9842 0x21ee0028cb290b3 0x16a24d9c7010e25 0x2dbc5ea8c59145e) (w 0x12cc23d8887111a 0x1d924dbc6cd0b26 0x26624ddc79f0e96 0x1b4423d84d1174e))) (q (q (w 0x36842d449bf800a 0x33a24e3c6cf05b2 0xcb41804a018e0e 0x1bd45514a1d8656) (w 0xfe42e54a278dd6 0x2af2519c593145f 0x2d765ae8abb0ee2 0x26b25d4c7251b61)) (q (w 0x2a0c600c3770a86 0x30863be87831536 0x2864561888912fd 0x1e0c55e4c4793fa) (w 0x2064453856698c3 0x31d65218ab518df 0x321e37a83f909c9 0x1a1c1ee863d0b49))))) (q (q (q (q (w 0x148426543dd8d2e 0xdfc43d8c95885a 0xaec1824cab800a 0x9dc3334cb18206) (w 0x1e1c3de80f09967 0x11b420e4cb5800a 0x6f265dc3f51756 0xa7424f4ccd8482)) (q (w 0x231c412449f853e 0x156454048c79472 0x155c4c0455b8ab6 0x2aea2adc55b12e2) (w 0x1e0c55549718f06 0x333e3c08abe9473 0x17f452a4cd59572 0x25c2518ca31152e))) (q (q (w 0x1de45614cdd8efe 0x1bb45044cdf8efe 0x1be453e4ce98dd6 0x2a42678cce9142e) (w 0x1df45454cf98ee2 0x34963bb8a8a9a37 0x2ae269dc771151d 0x63c49b4d418f02)) (q (w 0x63448d491d923a 0x306a48dc91d0316 0x247638185df0c66 0x126624c849514a9) (w 0x306e08181091969 0x31c261ac3a71869 0x18fc5934d4383e2 0x142d485a7089a)))) (q (q (q (w 0x354643584029a8b 0x142ae8561164d 0x198600286609ac7 0x264a656c0051959) (w 0x143c34993800a 0x36002800c8f0f 0x2e123c5c0050f15 0x141bf4b85800a)) (q (w 0x1e3e002878e86ff 0x20423c9c0050f25 0x144094811800a 0x2036002880c9027) (w 0x1eea3dcc0050f71 0x1411747bb800a 0x272600289c8845f 0x206a593c005164d))) (q (q (w 0x14686481b800a 0x336e0028cda9a1b 0x2c251bc005146d 0x145d340b1800a) (w 0x160028cca974f 0x332e27d84ef14f9 0x29a26bec4f514b9 0x3dc5a64d9389f6)) (q (w 0x1fec0f24d9781e6 0x1e4c3fd81e29b57 0x5f20f1c0d119e6 0x332c6be40a18142) (w 0x183c2ed4d7d8e1e 0x24ca6d8c59703e2 0x191a6e5ca59092a 0x164c4ce85a7089a)))))) (q (q (q (q (q (w 0x1e926e6c1b30d9e 0x1e4c3f747a58f0e 0x1bec50d4dcf8376 0x356a6e8c9b30e26) (w 0x1bf45534d5b8b26 0x6c46f4dd58df6 0x375e544801f002a 0x105a6ecc37f0859)) (q (w 0x30cc1e24ddb87ea 0xb6c2cf84a29bbb 0x224444387a111ce 0x1732269c6cb09a6) (w 0x20e45b783050d32 0xb626efc8fb11e2 0x1bb45fd4de18366 0x87c01a821a9bc7))) (q (q (w 0x2dd635a8b74806b 0x98e132826302d1 0x1692132c1a51789 0xfd426f4bc59882) (w 0xe62373c6e70ac2 0x31061fc83fb174e 0x32d23e2c78b0f89 0x154c5e54de581a2)) (q (w 0x7a45d14de78aaa 0x37624a2c315128a 0x3ac0738ba387b6 0x12cc35f8c930996) (w 0x2f4235fc3fb07ea 0x75404e4bd18e16 0x2abc3be8aaa813b 0x294c3018aaa9bd3)))) (q (q (q (w 0x37ae0d9821494a7 0x37b65e588610805 0x17fc19284e911f5 0x18dc36f874689d3) (w 0xe9c2c04def8c62 0x10fc21d8ab71a5e 0x14c431d890c9a5f 0x2e72486c6d106aa)) (q (w 0x1bec6974df183ba 0x13d46eb877b156e 0x10fc21d843509fe 0x10ee3bb8aaa886b) (w 0x1d9a21fc699145d 0x37ce55b8d2f8df6 0x37d619281dd0425 0xb541c3824f0f45))) (q (q (w 0x2d2c37782b31be2 0x169c3ff8b6f0f3e 0x164c0d98801159e 0x276418c46ef8bd2) (w 0x47418a47a3862e 0x367e6cf85a693b3 0x8e45598c311bdd 0x37be1fc84168473)) (q (w 0xacc10a882905a9 0x35426fbc6cf0366 0x10ec5574d5186fe 0x37e608184e28877) (w 0x2f2a6fdc0330071 0x1e3c65a85230a5e 0x18dc36e87449bfb 0x137417f4dff8c62))))) (q (q (q (q (w 0x93c2d34e018ba6 0x1c142b54e03848e 0x26722b5c6330c6e 0x6c410a4e0587be) (w 0x310e1fc8c429c0f 0x23123d2c7a500d9 0x1e72462c4010212 0x1abc1754e09820e)) (q (w 0x2dbc6214e0b8d3e 0x17d44db4c438e96 0x2e7c4668c729c1b 0x10d43bd8df2919b) (w 0x2aac31b84ff1512 0x1d3c47144358c66 0x2aae58182d48e9f 0x2c0e0d986cf05a9))) (q (q (w 0x2f8202dc05b0815 0x102e31986370e0e 0xb52319c34905ad 0x14846914637856a) (w 0xf9c2d44be187be 0x10042e94df3836a 0x158421641df83be 0x20340ed878e9c1f)) (q (w 0x1d960ee87649c23 0x139a29ec53d1bfd 0x133c16b851d0692 0x4de19881369bff) (w 0x366a709c34905d1 0x2c2c6ff4e158a86 0x12cc47d88f30f42 0x2abc362863117f6)))) (q (q (q (w 0x10ea6ffc2b3086a 0x10d46f4443b886a 0x37fa11cc2391bd3 0x14f44aa8a6701da) (w 0xc8c37586311c2a 0x2aca29ec435155e 0x102c509853d1bd2 0x2adc544823913ee)) (q (w 0x15ac53c42398876 0x2a2421d8ab70472 0x294c27e8a888473 0x8e611c8435155e) (w 0x1072205c6910b99 0x4243c7443b80d6 0x8341588d1c8a7b 0x15ae3d0880705aa))) (q (q (w 0x18c65ce820105a9 0x10d45578a390471 0x10d61ef8c9a8473 0x1e3a4aac3df160d) (w 0x14410949f781de 0x3792509c4030096 0x1bac46384df009e 0x2094478874b0966)) (w 0x6d410a4a39806e 0xa53804a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1900382778440186671201445867715959339278727740152667586564),(4,9335178535359395365021),(5,1032480380512733986576573022258),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,15099961385),(26,1044931881915957381),(27,67),(28,11274756136),(31,9335079442970970595496),(33,1049447026616762533),(42,9408893424920318804130),(43,927845989125062799),(45,1035941177416278159),(48,9408961004756541432034),(61,74961665921338909268279441),(64,139654620700759),(70,1148553157191991440),(72,8117490733720443977873),(77,9187550532977523703905),(78,9076870067985173766183),(80,389327891109150983242244042177918917541894),(83,9408893420520862883990),(88,3434472667045966905915179945566127485301743622),(90,77077654900917355112841366),(99,860283745827127432),(100,92367500550184),(101,136900472651816),(106,10404368998033204142103),(109,130869245464505973024653331),(110,1556541),(111,1107986125593895081),(113,2109625640725028683870277619466262),(143,100616656642183),(145,968374537145360519),(146,99135754491495030840434705),(152,9408965505607322230962),(155,10404369016175280226331),(161,17114300575),(162,981886983952621719),(176,1040432131183132807),(179,544759510679549846363074347148),(189,19608019637851744244579809760379093014),(191,9372081014208897974367),(192,2393611563733162671962800928317460),(204,16979828785),(205,8781695141208258961583),(206,140204713033911),(207,139095536541757),(208,93094261502034655320621092),(212,125906632220841),(221,10773348923201055662084),(222,10773348927599370608644),(228,1540159),(231,810742502202318980),(232,73752887527039391577047172),(233,1026919682631049348),(239,108203325431501441642864647),(241,32702415020820246538968495897277609186466591842308),(242,10847144907794660253702),(243,10847144912193109417990),(250,93998336402091954316001318),(251,127005875388591),(253,609136625549358428175966994566),(254,1035923583082487942),(259,3547423),(261,222108194734179),(263,135252212596911),(277,218259904036963),(279,1806001728584532012),(284,235),(285,9003038032051945513128),(297,130870204740245898366582796),(305,1067474069576982676),(306,8634116660276118233255),(319,130870278536229392593764366),(325,9113515823514512384134),(329,16040902799),(330,1053941829479948433),(341,1053944579265675409),(351,14905230450026009223186),(361,11363464596172608667668),(366,136905774579798),(367,125906229543045),(370,16040575151),(372,103366241058964),(377,1144050653183541361),(383,11437260579666835849238),(387,11437841544018766643222),(389,140203236188335),(390,124807187701924),(391,9408884439714182512806),(392,1116992775226073129),(393,136354542321748),(394,104465886920854),(398,1107989974220185750),(412,130870721258093759498174490),(418,9076897086833086128283),(419,113260906021007),(435,8633927506343123763357),(436,9335106447525834768546),(437,9335106447525364908189),(444,3481969),(445,139100369068205),(447,1842008532686258180),(460,224307217989731),(468,4990076947966394960892562672631956),(469,77077655076558840494653602),(471,999899734335545494),(472,1139511323186798761),(475,213861857525859),(483,136905708339429),(487,216060880781411),(488,887298196832829572),(489,963883583378350214),(490,5071211541165059919798140304507026),(491,16913375373),(494,107598567378292547061915721),(500,487333532955966191557898434356806246760452),(501,11953940561512800755716),(503,954875284611965060),(504,1031423832416878740),(513,12027736546106405347334),(516,139654017433774),(517,108203399286036679835312166),(524,1491011),(534,15053020595190753755202),(536,923326993851793540),(538,1032498818955718821412696924233),(539,932334193106534532),(541,99135754491495030974652433),(542,986377388634980484),(543,886400735498763035596462563379),(544,119860593524899),(548,37480722203630075017445425),(573,12544240884268099321929),(588,109957673000977),(591,831924723608170158329017245737),(592,8634089656273023344775),(593,309517654471344368206515503124),(594,126451958227017),(598,123159329702032),(599,125906229469331),(606,8377645362256788207715756328763442),(609,1139531116677685405),(610,130307430383788),(614,1531274456545656852),(617,1393962652311383053320290390642009411860971540),(618,17114202271),(624,1540282755446259734),(627,139104060407996),(628,299612925304862034143996067876),(646,12544308439912179998740),(649,1270082716897075218),(650,124826092304153396034289690),(652,255046176938135870873455444041),(653,254448167103716382031002800743234079864443484514885653),(670,119989097627488584571437060),(678,1135030266232471708),(679,1040457421293019305),(685,1144031963700273247),(693,39554631310571987483499115932639264518339054346276),(697,1116994974048518160),(703,12618036868861838139414),(710,855771350442295391),(714,1148557009912430780),(716,138554371571901),(728,69125028401890842965857731919995355209),(731,1062977070777794724),(734,231981141728482844655400983932343267865469223761395716),(745,13208413748962578186278),(746,31133566489239492302766102),(747,7221300422609028972431230869250068),(748,9408911461862038323398),(767,1693419987123232809),(784,1139511323186765957),(792,3457034753256759033989256753841620892648874025),(793,93094261502034655320621076),(794,1098981675319574661),(795,93091568025199964062130212),(800,107599010100150317097787465),(802,13429734148748914294828),(803,13429788193594314162220),(804,13429788191944442740780),(807,73753035317191154129543332),(809,1121500773102297238),(810,1031424932129833108),(816,314470321470415540720478142508),(817,13503521126143398363182),(818,13503584177088541343790),(819,13503584176538181550126),(823,131407076245678),(824,1121531005711491109),(827,762606126775057607192802918405),(838,134152566751389),(839,732891031327367257607480066056),(846,129359564235807841105625138),(859,12282355862),(863,3791296845040390002765814717956572204096831517),(881,117110136520868),(883,103367843595028905834700873),(884,36574286151893924671037481),(887,6024190124117173855499940625031209),(889,131401304367238),(895,136905640345652),(907,1022576860456714378504642904114),(913,14905536733288342437946),(915,93696104730989123407626259),(933,3383639),(934,76473782561661418051346605),(935,103669558451025407067627590),(938,2150183033198643116711202311913476),(946,6937351638406536455566913639358486),(949,140203706269886),(950,8486322015906839584791),(963,1751936540138848260),(964,1121496924677243028),(965,1769950938648330244),(966,1121500773102297223),(967,1787965337157812228),(968,129660319644891343849947155),(969,1823994134176776196),(970,3318039),(971,126034501659974905484714052),(972,3514711),(973,2810167),(974,255044061059611542803102113814),(975,3383607),(976,3547445),(977,74357424264358147099312296),(978,21763099804354644795244548),(979,3252489),(984,3350799),(985,100616455315606),(986,3514641),(987,3547409),(988,1751958533056086060),(989,1769972931565568044),(991,3252501),(993,3318037),(994,19949268407121976427069444),(996,139104663568468),(997,13171430182774224076873),(998,3186971),(1001,3318043),(1002,3350811),(1003,3547421),(1004,12654934852911363571720),(1005,1032478869355459468289500438581),(1006,109959283810345),(1010,3350817),(1012,3219749),(1013,3252517),(1014,3285285),(1016,3350821),(1017,3186983),(1019,3252519),(1020,3285287),(1022,3350823),(1025,3481897),(1027,3547433),(1028,128452353101016640017170444),(1029,14646976032994075500562),(1030,1783483730447679532),(1031,14757656497436332810258),(1032,1819512527466643500),(1033,1842030525603495980),(1034,124826092160020613624643610),(1035,14352044320389790793794),(1036,14499618272979467206722),(1037,33853833920188962826453008),(1040,14794766178158820032578),(1041,14942340130748496445506),(1042,13872496536164938457144),(1044,2531625),(1047,2353017033360195295243216618029064),(1048,2548009),(1052,3547447),(1053,1148555360644874430),(1054,120958427046042),(1059,3350845),(1060,3187007),(1064,3350847),(1065,1121499673590669445),(1066,3187015),(1068,2353017036080536666313911580565512),(1069,3285317),(1070,3318085),(1072,3252551),(1074,3285319),(1075,3318087),(1076,756685010740740136),(1080,345762445940926792379030900379508436942870),(1081,1135043454063018097),(1082,15053034108739421585474),(1083,126035018231867610875183154),(1084,12544457070244822425682),(1085,247610980104290664207699984388),(1086,14757962780698666025018),(1087,15053110685878018850874),(1092,140200014946463),(1093,103065538357668497993728060),(1095,309515538334606165947242061853),(1097,9297978755151536250903),(1100,138555109138552),(1102,900800198816596040),(1109,981901280825409620),(1113,3514721),(1114,1134987379439861884),(1116,1144034165945630846),(1117,80273342496880),(1118,963850593599782998),(1119,819735405523927094),(1120,1035908187637710950),(1122,7261949424761318277198633268199431),(1123,36573843389496063554945046),(1126,19608344260406572546786495825784938534),(1128,3481959),(1129,1031427681311695017),(1130,107598382910851808959569961),(1135,1008886589873487968),(1137,99136086627470547662479430),(1138,810728206269186100),(1139,124826092412252981700476978),(1140,8634116662475879710870),(1141,4464598511229094789156),(1142,1032473428561865710277509947433),(1143,1117012568181407864),(1146,139646433230920),(1150,1116993323036344440),(1151,8560329705973257527465),(1152,103669742742809814099181590),(1153,9335178535360200933549),(1154,9335178535359596953804),(1155,3416445),(1156,574473093641759578005508784260),(1157,314471832406338143370275766292),(1158,20771479603946580317128939724305834004),(1160,3383679),(1161,93696437038111870624899103),(1165,711654512695975969),(1166,631419243840446821342454792354),(1167,1148557009576632508),(1168,131407076384942),(1171,900799097895395409),(1180,1139546510713127093),(1185,77078356169943726322843768),(1186,631420149206578397316054794390),(1194,881448370657337257603008897060),(1199,15385147564608570695757),(1200,711649014467035166),(1204,13208364209366676987945),(1205,1139511323186667668),(1208,138546787590241),(1217,36573474445607390108893204),(1219,127555094257828),(1221,124825649627337670324174870),(1223,125358553636981),(1224,59155777881102248614636357660047024196),(1225,3969690553638714945877731433676775144420655140),(1226,113944468601473584639393799),(1228,123314344747336099095494722),(1230,107598235332395619655786537),(1232,1035937876733272169),(1234,567647482688692376538747111976438147227685),(1236,344385862291037537726037352149511886512169),(1238,9335079442970970398868),(1240,8486403092793753395252),(1241,136905574121655),(1243,2109625644956638050465994297081897),(1245,124825059254940277282226198),(1247,3791270980257251462960290220463081835398078470),(1251,2109620692288900960889202582781972),(1252,8052963399303364416785811996065796),(1260,118210252169382),(1266,139654017433777),(1267,122407650373614628820762655),(1275,119989023840511190087385094),(1280,1148557008100057247),(1281,9371972920119111884869),(1289,54172044679000361373051270024059551785),(1294,93696104726487173115076646),(1295,140200484135007),(1297,9002835366219214913669),(1299,136354877857879),(1301,1144039658134380649),(1302,1053944579265732770),(1303,886400735498763035597200875593),(1304,125357748330601),(1305,886400735498763035597402202185),(1306,139654620749944),(1307,2576128490155799620174094440783916),(1308,20106683039604657009821004865397235716),(1310,99136086640974748803473425),(1312,126451958227045),(1314,824257697989820468),(1321,732891939054749633958316777477),(1365,93998262389909286474367012),(1378,12618036868861838114889),(1379,12618036870511105556559),(1380,2109625640725028670359478737354774),(1381,12618104422856248696854),(1382,1148546560659128482),(1383,3416421),(1384,1540282755446104086),(1385,292188911588520833979833827348),(1386,93696104730989123407880214),(1387,93694961032856553415680031),(1388,139104933036264),(1389,1148557009039884501),(1390,12544308438262644121620),(1391,63140865368410444705342629295335899156),(1392,99136086640974748669059080),(1393,1139548160047939741),(1394,12617964806318856790047),(1395,1053931383918141585),(1396,134702322122872),(1397,1053947327709200543),(1398,108203214782563847118823494),(1399,8053751880),(1400,16710893640),(1401,8053850184),(1402,1148557009576755388),(1403,2810197),(1404,1148505326489878670),(1405,140204712886453),(1406,6443139144),(1407,1148555360644874399),(1408,314470925933311840535187865622),(1409,93091014622876103306788905),(1410,140200014823574),(1412,631423777607526361175199858847),(1413,3416405),(1414,1967626492090101650069814245589012),(1415,11363739315200122454036),(1416,10404369007379187195922),(1417,968378385771675798),(1418,86867861635102),(1419,1148557009576886460),(1420,8412724170455587283040),(1421,59488916131983744046680402108340305926),(1422,98964100153396),(1423,12617900199),(1424,85768350007324),(1425,1116974629257904180),(1426,81921133150260),(1427,262470492037476332793191841836),(1428,139104663568436),(1429,881448370657337264749968695332),(1430,1148546559652495522),(1431,139104999932085),(1432,1148534465023868958),(1433,3088693),(1434,8117382629735120470044),(1435,1148522370866495638),(1436,855784545856962695),(1437,1143997327339405366),(1438,1148541610709139598),(1439,77078356106875737340190885),(1440,17114300599),(1441,9408970012502665863330),(1442,139100368945300),(1443,626471412987466033258678304930),(1444,1053947328648847525),(1445,3416373),(1446,1116972980930379896),(1447,2793781),(1448,103065206019002957306298388),(1449,2352969988615760595349256127414292),(1450,8053768264),(1451,125352446599209),(1452,2924885),(1453,2353017036080758018233946767392788),(1454,17047715961),(1455,855784546259771542),(1456,1053942929931124893),(1457,3514709),(1458,210474592166826171374978236436),(1459,140204444647656),(1460,127554691555464),(1461,139102986403949),(1462,3088725),(1463,3383655),(1464,1148518522240155798),(1465,1148557008301629628),(1466,139104060407987),(1467,36572293687334791498874900),(1468,9335097462319832473764),(1469,16979984541),(1470,67103426624814251014062222),(1471,93091568128783305247465492),(1472,139646433468537),(1473,1148557009711120606),(1474,262468981064678267941168398340),(1475,139104060465309),(1476,623995532908949338447685451972),(1477,9298226493818341236872),(1478,99135754586077220420763656),(1479,136904768413877),(1480,8412616116498780954676),(1481,12618144956902162448454),(1482,2793801),(1483,12581147876616525365316),(1484,76473561146694288360972484),(1485,1098977826827305021),(1486,93696104730989123407880230),(1487,732891939054749636707565772838),(1488,732894659137843769623208861734),(1489,17614096571487847391846150224063021060),(1490,12544222866021097578525),(1491,15089819494550180372486),(1492,1148557008704356542),(1493,12617996332616766767159),(1494,1148555905367113890),(1495,103669742715787666243502102),(1496,3514697),(1497,2695465),(1498,1053939080700879005),(1499,1053946228801650850),(1500,140204712829085),(1501,136905708339381),(1502,77078282265861195648344226),(1503,139654017376430),(1504,1098981675453816996),(1505,130870057148278909912268808),(1506,2353026940507877404993407586697224),(1507,99136086609449551411879944),(1508,125351372595241),(1509,14610298737421724516418),(1510,9408965512751396298927),(1511,77078356124919273377595554),(1512,1040432131183288470),(1513,1098977826827509908),(1514,3481929),(1515,12138480064792407605268),(1516,13208332683068834390054),(1517,102762974748764479068676164),(1518,6896643234174050055772321172045844),(1519,215426352397754669868924583958),(1520,102763306875734995457712201),(1521,1148557009711120574),(1522,139646433468513),(1523,136905574113509),(1524,136905574121703),(1525,17046675553),(1526,139654687866976),(1527,38386973832974677473402909),(1528,314463067140644518311135330335),(1529,12544348966810663755796),(1530,9933226007),(1531,74357424264358147099336872),(1532,1148555360443285679),(1533,113643491687329514817773621),(1534,1148546560122175645),(1535,7748766872050519959116362566647870),(1536,1139536065151082644),(1537,1053946778557366417),(1538,102763306875727298473205780),(1539,626473226745188906012513837234),(1540,9408979016955825922210),(1541,1148546560457719953),(1542,841875698208940199251429441604),(1543,70730609916528611399319711),(1544,9298185943824139460677),(1545,125355601207437),(1546,963880278937100359),(1547,1053945679179956369),(1548,1121523316177813670),(1549,215421516141055859897210675204),(1550,12282364079),(1551,131404391579792),(1552,8412422444125034258532),(1553,9076843046387410083975),(1554,881516070503235676836121051156),(1555,9408893424920184504468),(1556,9372062948129113825311),(1557,2810153),(1558,103669226170917107970375688),(1559,12282355857),(1560,103915996954748),(1561,1053946228331790493),(1562,1148555360443572383),(1563,9003074083391569952837),(1564,12544240880419607183380),(1565,1139539360867434641),(1566,2941269),(1567,9003002017000365129797),(1568,2028486098790218399601680219283477),(1569,1022574139598789428403421913126),(1570,12654934849062871531528),(1571,9297726534876007923742),(1572,287233222348656069942127542292),(1573,756671264898752552),(1574,103065206253218178899132484),(1575,819742001116930071),(1576,119860593524848),(1577,6896583820305423996690734640431124),(1578,9371765743541136334889),(1579,8412535051706494820393),(1580,3481957),(1581,12752117927),(1582,12618577314011262107670),(1583,1053945677770645649),(1584,139646433435745),(1585,9335151500565008523412),(1586,1148557008905363618),(1587,15906341037),(1588,1067469673342738564),(1589,1697908742404227094),(1590,9408893424920721531042),(1591,2555846082366163931527589801771038),(1592,140200014921894),(1593,108203214782563847118823462),(1594,628911624662493794067850821662),(1595,1040435979809628310),(1596,11812593831),(1597,100064081944630),(1598,1135017065783959624),(1599,9408965512754081022158),(1600,1139531664621674661),(1601,9335106468966311461026),(1602,841874186793267153695102640210),(1603,12618036865013211799574),(1604,92367500353576),(1605,140200014946454),(1606,99135754595085519187116040),(1607,1053939081371992223),(1608,1053945679381282961),(1609,102763306898245296610058260),(1610,555397317540380865882069317964149895495746),(1611,68916889132202542184505492),(1612,99136086640987943144554504),(1613,1032498818955718821412696924228),(1614,138550545686580),(1615,123707138310196),(1616,1139539361270186146),(1617,1135006070667681844),(1618,12544348966810663952413),(1619,1135011022027219100),(1620,130307430523045),(1621,254429624301692745535370697258088378467820620463783940),(1622,2150190453584585897409895756611588),(1623,1148557009710989502),(1624,93696104843579114092019731),(1625,13503584176538181550119),(1626,19949194611137382822494212),(1627,1117018059497611305),(1628,1148557008100319422),(1629,6937396204549923920748881704837128),(1630,105011816611870),(1631,631425893744318622573121732728),(1632,8376937259345317332081841661321266),(1633,89466598694077210393182249),(1634,1139544860908814523),(1635,140204712845471),(1636,1026918033095172228),(1637,14295171158),(1638,10773348927599706152964),(1639,1135043453593198689),(1640,767558489734897463723628347399),(1641,10067443733),(1642,138555109081185),(1643,107599010140684363347304516),(1644,9408965514403348463822),(1645,38085074311364760144543774),(1646,16912425057),(1647,139654889152609),(1648,881448370804924729784841445381),(1649,93696437024585678647124006),(1650,13429788193594314162225),(1651,1098981675453816980),(1652,117659958976631),(1653,13134604256868827963428),(1654,11437233557518913232918),(1655,767558489734897463724165423142),(1656,136353804632183),(1657,108203214755541699262603271),(1658,108203214755541699464142895),(1659,9335151479123860553876),(1660,1144037459044016224),(1661,103915996545052),(1662,855783446814883868),(1663,139100503318676),(1664,93698798207825464135139366),(1665,11732696752056516853790),(1666,139100503318692),(1667,140200350507184),(1668,107598678058756989990314020),(1669,1139531664151838868),(1670,307042983687456031321362907180),(1671,990891432280555627),(1672,881448370657337264750505599044),(1673,9408974489713611079710),(1674,12027736547755672788998),(1675,732891937394475107831146151941),(1676,13134604256868827963460),(1677,123153691910240),(1679,981902380337037398),(1680,8376937252090876889603288491859989),(1681,12544308438262912557124),(1682,123153826127968),(1683,126035128849273411609174061),(1684,77078097870501145153880262),(1685,2941239),(1686,232759024658453856363122958367),(1687,1148555360645005502),(1688,134153036538019),(1689,1130537659036631188),(1690,134152566628380),(1691,108202698242201285109932073),(1692,626473226745166385817568379052),(1693,1135030259923492960),(1694,13171497736768634634308),(1695,767558491468895913001336619015),(1696,136347831435361),(1697,1148544910854865065),(1698,32519705027659348935003224510071125509804759826468),(1699,314471832295657678928018063380),(1700,104465885880343),(1701,1556529),(1702,9408893441961339642013),(1703,138549740380200),(1704,252563344724350999821138575364),(1705,1139539360867434655),(1706,1026913082138239016),(1707,92367097700392),(1708,1148557009912316094),(1709,2353017036685331608505703947599892),(1710,9408830369026970452008),(1711,136350716928040),(1712,103367622112502831582208031),(1713,2576128491667288936085707345477676),(1714,1148539963522293935),(1715,16980099229),(1716,1148557008100114615),(1717,73753108933009770930413745),(1718,1134999472658194472),(1719,959370086871089300),(1720,15200585535083281694728),(1721,5801001907481576369783034735730710),(1722,76473561155696537262997666),(1723,2353026940507877405000005461770260),(1724,12544240884268099248148),(1725,107598678099293235598630948),(1726,16710811732),(1727,1053945679045681300),(1728,3088695),(1729,1044931881915957383),(1730,103065206037019005284663316),(1731,19275773543087426240814591453065093140),(1732,15906668685),(1733,9408839381174497566870),(1734,1148548761964232863),(1735,1031427680908943508),(1736,1148548761964372158),(1737,16711024724),(1738,762606126184779812882075762717),(1739,1116979029250982008),(1740,1148548760756273311),(1741,139104060407965),(1742,140204712960173),(1743,19275996696640531701629421660118761508),(1744,2924853),(1745,20273120547284908781218140492195577876),(1746,92918800089233),(1747,1148557009174192318),(1748,1121499673456427156),(1749,14905428604010761609222),(1750,9335097462319832539309),(1751,140204444549301),(1752,9076870067985376010409),(1753,8633922999994583105695),(1754,139102516584610),(1755,93091568025198314727579668),(1756,1148541614803255455),(1757,13872496543862660702264),(1758,9003056070092773687460),(1759,2352969988615760613365304105779220),(1760,9335097462319832506541),(1761,1540145),(1762,4990047236500344315685013342699654),(1763,12752224305),(1764,40878466961410820634091620507504132230),(1765,9298059812248247607377),(1766,60487094653075555714904357878188310569),(1767,247607956756593339174915981316),(1768,1121530463204130870),(1769,74961665921338910543364244),(1770,136905774579814),(1771,1008926177124515936),(1772,262470492037476332790507159556),(1773,99135754523024077261185092),(1774,1053939081506209949),(1775,7646760607675248525644175455338518),(1776,762606126775057607192803090452),(1777,13872496542763148828725),(1778,19949194611138482535448580),(1779,119687567288493311217205314),(1781,732891939054749636707565772808),(1782,2150187984958800258232302042628102),(1783,99135754595085519656919108),(1784,767558491468922935149192454185),(1785,881448370657337264749968433157),(1786,732897077100375133605813624840),(1787,2109620680803662948188856632287240),(1788,103367511432038389123571731),(1789,15100870713),(1790,17614157418716658088526419101206233092),(1792,487335859470047153388454588490772243734566),(1793,107598678058756990325727277),(1794,881444743842984925567394422825),(1795,732891937394529156525574914053),(1796,255044061059611542803102113823),(1797,135802303979684),(1798,255046176864326375480163336233),(1799,1010197459362780703868869771330),(1800,17613609726801645310645872814238875652),(1801,99516809379901),(1802,139104060448925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1392533c56f1401 0x4241bf4a7988de 0x2abe43d84ca9513 0x10b41f585071a45) (w 0xcd428a4ab390be 0xf9468884ca8a2b 0x8b440788e6956f 0x11c43324b078c5e)) (q (w 0x23ac1008c730ba6 0x33d446d88e119ca 0x217c1f58c948ba7 0x344628488e6992b) (w 0x347641088a30a65 0x14ca691c7031705 0x18b45834de9884e 0x37fe4548566960f))) (q (q (w 0x21ac2168be10805 0x132a70cc37f1c2f 0x38762168e1b87ca 0x18ac6ec4e1f9332) (w 0x38860ee89691962 0x145634a8515057d 0x388e4ae8c8b1281 0x2bd45538c771435)) (q (w 0x31de36f8371197a 0x3896385839f0639 0x50425484a10de5 0x2cf40c1858f0ed6) (w 0x25fa250c2390ade 0x12a65528a191c4a 0x84410a826b03cd 0x139407f8c769c4b)))) (q (q (q (w 0x389e23785610ac6 0x2aa2714c0510421 0xdc401f4e2b8efa 0x2ea61d38ba89c5b) (w 0x38be0de8225057d 0x79a718c1d50bb9 0x33340de82130446 0xdc41e24e339c4a)) (q (w 0x28643d9897e9c6b 0x38de3fe8e248f67 0x239a71cc0d51029 0x1fbc71947238e46) (w 0x38ee3c587930fea 0x7746fa8ccd0421 0x37d63c98d510fde 0x38f650c8afb1435))) (q (q (w 0x38fe1088ccd0425 0x21ea720c27b0729 0x84a721c0290826 0x299c4ff4e4584ee) (w 0x278c4b289fd13de 0xd7411788429c8f 0x210e3c982be845f 0x1aa45a38b1f063d)) (q (w 0x8e436d87490782 0x25b45338a5a863f 0x3d446f4b1f940a 0x13f46084e4983f2) (w 0x3922726ce2d1c97 0x339c385831b0c6a 0x38b45474e498582 0x39462cd8e4d1c9f))))) (q (q (q (q (w 0x27bc729c4fd1721 0x39462cd8e511cab 0x325a250c3a70941 0x2c8464bc0f906de) (w 0x39446498e551caf 0xf7c2cd84cf0a3a 0x20944798b0b09a2 0x239a728c6c30966)) (q (w 0x1fdc7194e558b86 0x396640b8bcb0fce 0x38fa4b5c0f912d5 0x38ca72dc8e705f6) (w 0xedc1cc87e70ffa 0x2c7e27e8b1e8ffb 0x1ff447385091cb1 0x396a72cce3b01ae))) (q (q (w 0x396e1cc87ef0a12 0x8442e38e370731 0x239c433820a9c6f 0x397621385090806) (w 0x77443d80310421 0x376272fce4307f2 0x38fa730c3e107ea 0x217c47387f10b8e)) (q (w 0x1d541f580d70a12 0x398e027844b10f6 0x1ddc1c18cfd13f1 0x1bac28485230ec2) (w 0x30c435b8a1899fb 0x39964fc83c506e2 0xc410a82970eee 0x3fc3618e631ccf)))) (q (q (q (w 0xfe446388fb100e 0x23c43a584df07fe 0x398e25986eb104a 0x6f411282230721) (w 0x33f43b08297041a 0x21243f885c70b86 0x142442b885f11ce 0x1d541f580d70202)) (q (w 0xffc73180291c86 0x23ec40386c307f2 0x137c027844b1222 0x1bac41288f10e96) (w 0x38ca1c8c8c70966 0x215c42f87f30fe2 0x3962424ce6707d6 0x1b0c42483e107ea))) (q (q (w 0x3fc47884b30dd6 0x112c41288fb100e 0x2cbc2544849809e 0x398e64f89ee99fb) (w 0xedc473871519fa 0xfac06b810110ae 0x212401484131c86 0x147407f86c30722)) (q (w 0x1d2c26f804f0896 0x12cc375882511e2 0x2cbc5ae4391918e 0x37b423887610e2a) (w 0x84417e82fb1cba 0x2444375887b0062 0x397c72187510a3a 0x2126225804f0206)))))) (q (q (q (q (q (w 0x39841bf87931cb5 0x397c72184b307c2 0x33f6225804f0206 0x212472dc77713f1) (w 0x201c361839119fa 0x23c43a584df11f6 0x231c25986eb104a 0x2b0c3548b2e8723)) (q (w 0x38f41608c8b0636 0x27fc58289e29093 0xfe463b48499092 0x4041f58c471c8e) (w 0x1f9c3f7878710ba 0x84c1088031199a 0x31de02780ff006e 0x391c57d8b1f1521))) (q (q (w 0x104c7218101188e 0xdc42481d518ee 0x13c225851d01fe 0x2b0c26a897e963f) (w 0x2bec5484c779c6a 0xa5c63b8e629ccf 0x390c43d8031042a 0x2c7c6b0810319fa)) (q (w 0x201c01b86c30722 0x137c027844b11f6 0x1bac41288f10e96 0x35fa1c8c8c70966) (w 0x388c07c883d06de 0x69c0534b1f8472 0x278c49f83a1166e 0x29e11c8b1f13fe)))) (q (q (q (w 0x23d41e28c6d0785 0x165c1874b1f8472 0x34d458f430f8c1a 0x27a259bce570dc2) (w 0x27fc49f89650942 0xa5c250cb3713de 0x33f443d8031042a 0x1dc40538d610206)) (q (w 0x201c07f80370d86 0x13c225851d11f6 0x2094478874b09be 0xe4446384b30dd6) (w 0x40c3b880a698db 0xe446498c6d1c86 0x112c28e80ff006e 0x23cc58584cf09a2))) (q (q (w 0x1d2c26f804f0d86 0x12cc375882511e2 0x2d221c8ce51118e 0x38d417583bf0e52) (w 0x2ac4636c371165e 0xac4346895317e6 0x27d454a88e70dc2 0x39441c8862f0c5a)) (q (w 0x23cc58584cf0a3a 0x1bac41288f10d86 0x2c9a1c8c2390966 0x286a728c3ff03b2) (w 0x25ea72bc95d12d6 0x239a444ca151112 0x33f472c4e63865e 0x2b141f083f50826))))) (q (q (q (q (w 0x13c225874b0966 0x29541878aa099fb 0x325c4ad430f952e 0x39a667d803f1cb3) (w 0x27e2735c3a10631 0x2cd2734c7831cd2 0x166c7344b35992e 0x39a629485270a3a)) (q (w 0x388c71e82c10d19 0x370e6e182149c47 0x40c721887b0062 0x33ec59a86e11c46) (w 0x23ec40380ff006e 0x137c027844b0a3a 0x1bac41288f10e96 0x14a429388c70966))) (q (q (w 0x2b8e3928ae29cdb 0x39be4ff89f1127e 0x33f43bc8e6d13fa 0x231c01b86c31cd2) (w 0x1d2c26f88fb100e 0x12cc375882511e2 0x33f629485270a3a 0x6ac6758e430421)) (q (w 0x35c50882f105f6 0x25ac07c837d0562 0x2ac44a988e70dbe 0x33f4317862d13ea) (w 0x13c1c885270a52 0x133c26884df0896 0x201c5858acf0e96 0x231c47d88f311e2)))) (q (q (q (w 0x12cc37586c3104a 0x14c4727437d806e 0xe4628e8c97129a 0x2a443b88c83151d) (w 0xe444c180ff1916 0x25ae11c89a30b36 0x2bec67ecd251521 0x253428e8531151e)) (q (w 0x393e16086e10d1a 0x260c07f8c8b19f9 0x282c4b58a831c9e 0xc943bc896b93de) (w 0x359a734c37d0066 0x27fc49f83110742 0x14a47348b3513fa 0x25ac387851d0a4e))) (q (q (w 0x166c1be8033064a 0x1b7c6988c829cd3 0x322c50c4e6d8472 0xdc47364e719586) (w 0x3fc4fc8e711cdb 0x260c3bf87790f06 0xc944b5859b1cd2 0x253a734c37d0066)) (q (w 0x4640104e73992e 0x1a3431a80f51ceb 0x1b841608ce71c46 0x33ec3bc8b351c7a) (w 0x25ac29485270a3a 0x18d61be8033064a 0xe5c1ce81a50479 0x388e11c83190636))))))) (q (q (q (q (q (q (w 0xddc57a877913fd 0x27f44f8893f0db6 0x147429385290c6a 0xdf4019832512d6) (w 0x322c55e46359cd2 0x1e0c07f89f9142a 0x25ac31a89830ef2 0xdf61be8033064a)) (q (w 0x3ac291852f1bb1 0x25ae0128d168c6b 0x345e012802d0429 0x239a036c0c100d9) (w 0x3032734c62f0c5a 0x12cc73bc6c306e2 0x325c3708ce69cf3 0x39ee67d895b1432))) (q (q (w 0xdf428e80e50ee2 0x68c6074e7d8596 0x224c1748c970776 0xbd43b88cfb12b6) (w 0x345c14b8e791cfa 0x132428e80e51472 0x201c16588c706fa 0x20944798b0b11f6)) (q (w 0x132473b4c0f8472 0x13f452c4e778966 0x2ac431a83f51cf3 0x303c2988e77151e) (w 0x2c2c3a584df009e 0x231c47988f101a2 0xdc25986eb104a 0xe42607c2cb06fa)))) (q (q (q (w 0xcc1928a0b1c9e 0x1ddc3314391981e 0x303e213871d0ec2 0x2d12727c3db0859) (w 0x39de1b886df1a62 0x4b214cc2991019 0x39fe10a8e7d80ca 0xb2c1be80e51ced)) (q (w 0x38941fc8c7c9d03 0x1dc46084e838402 0x1947418e3f0b36 0x201c07f812d09fa) (w 0x23cc58584cb11f6 0x1d2c26f804f0d86 0x12cc375882511e2 0x3042741cd3b118e))) (q (q (w 0x6ac3b888930caa 0x4b427e8065042a 0x209447d880701fe 0x1f140b58e831a76) (w 0x1b0c58584cb0596 0x1e4c3f7878b0fea 0x1bac3a584df009e 0x23c401b88c70966)) (q (w 0x303a741c82511e6 0x38fc73081d705fa 0x201c1ef83db07f2 0xdfc470891111f6) (w 0x137c02787930fde 0x1bac41288f10e96 0x31f663e88c70966 0x31f2742c7711561))))) (q (q (q (q (w 0x3fc09684fd00ca 0x12cc58584cb118e 0x1b0c41288f31d0a 0xbc7408e831a76) (w 0x23cc0688b0b0996 0x12cc3618825118e 0xb2c1be80e5006e 0x39dc69d43918722)) (q (w 0xdf407283910066 0x90c16943918596 0x91410a4c7d835a 0x8a41c38c0e9a77) (w 0x21ec72f85bd1cc2 0xdfc0d981ad11c2 0x20e41598103161e 0x244447d87a1100e))) (q (q (w 0x23c43a584df009e 0x134422588c70dd6 0x2c2c25986c3099e 0xd72740c82511e6) (w 0x2b3c2d588ed049e 0x310438e88e69d07 0x12cc1ef83db1cc2 0xf7c71d4e8781d2)) (q (w 0x66468b4e89805e 0x132c31a8a39127e 0x27a41fa83f91d12 0x1b0c09684fd00ca) (w 0x23ec40380ff006e 0x137c02788f31616 0x1bac41288f10e96 0x34407289f50966)))) (q (q (q (w 0x11c43314e8b918e 0x1c7c180876103ba 0x3a3611483870572 0x3a3e4f7859b1ca5) (w 0x191a748c3911cb5 0x6cc2eb82d3049e 0x3a060d88e809d27 0x9c47224e95961e)) (q (w 0xad4406838f0ec2 0xe6428481ad11ce 0x390c1fc8e611c4a 0x201c3bb8e9310f6) (w 0x244456788fb0f42 0x1b0c26784d10896 0x236c3c788f31616 0x13c3c587f506fe))) (q (q (w 0x2094478874b09be 0xe3e46384b30dd6 0x1f12722c7771551 0x137c0278037071e) (w 0x1bac41288f10e96 0x388a1c7c8c70966 0x1d2450a86a90d6a 0x139c54b86db0c9a)) (q (w 0x3a661cf83be9d2f 0x3a6e1a487771d2d 0xadc16c82d70366 0x1e8446380ff071e) (w 0x133c28e872f11f6 0x23cc58584b30d86 0xb4a74ec8251c8a 0x3a740d883e71d36)))))) (q (q (q (q (q (w 0x231c47d87a101fe 0x1b0c267851d09a2 0x20944798b0b0966 0x2c3c7348e809d37) (w 0x1bac3618e9b0566 0x1e8447880370966 0x3392740c82511f6 0x389410a88eb0eee)) (q (w 0x201c1f2812d00ca 0x3a6e46d882511f6 0x132c46a819f11d9 0x1b0c0d98e9b033f) (w 0x23cc5678b0b0966 0x3a5a74dc72f104a 0x1ddc4ab83770a86 0x1e2c3fa8e9b01da))) (q (q (w 0x3945d380e901de 0x23c43a584df009e 0x3fc25986eb104a 0xfe47124e97918e) (w 0x3a0274ec4131d37 0x1e9274bc0371d2e 0x3a8610a8e9f8182 0x3a8e01b8243049a)) (q (w 0xd741c3871f0ec1 0x354423884731d46 0xdc3c788411a2a 0x3a941ef89a89d4b) (w 0x1b0c0d983e905aa 0xb52753c2b30e5e 0x203405181ad1d46 0x35446f8838b070e)))) (q (q (q (w 0x3a1c1f58421088a 0x1e3c3d78ba710be 0x39a401b80e901de 0x3a32754c4b30566) (w 0x6b42de4e8d8eee 0x1b6c2624eab8566 0x239c22187150e92 0x77460783990a66)) (q (w 0x88c121820d05fa 0xd241ae84e7047e 0x14747468eab05aa 0x39a47538ea90996) (w 0x3a5c6b082b30326 0x229447087e31082 0x3a45d3878f10d6 0x1b0c74080ed01de))) (q (q (w 0x1e844038839006e 0x23cc58588fb0f6e 0x137c027891116de 0x1bac41288f10e96) (w 0x3a4439788c70966 0x3a060d98eaa981f 0x328a607cc0f1a49 0xe3a651cc0f0722)) (q (w 0x3a644bf438f8ee2 0x39e2748c7711432 0xa5c0ea82130826 0x25fc1cf83bb062a) (w 0xd247484e979432 0x3a4615b810105ae 0x1dc474cc52306b9 0x1fdc41f8e251ca2))))) (q (q (q (q (w 0x9ac63e880d0f72 0xb4c1088215056a 0x201c0d8802905b2 0x137c02788fb0f42) (w 0x231c37588f10e96 0x1b0c26784d10896 0x20944798b0b0966 0x3a9c748838e9d4f)) (q (w 0x1e8446380370d86 0xe3e4128e8511f6 0x239c223871d1795 0x3a1c62084cb083e) (w 0x13f40328a5907ea 0x3942598a8f025a 0xdc07780e90f1e 0x1b0c0d982cf0ee2))) (q (q (w 0x23e45d88b0b01fe 0x137c1c7804f1d0a 0x209447988f10e96 0x3a4637584b3118e) (w 0x13f40328e9b14b1 0x1dc474dca8f025a 0x3a43c587f51d22 0xdc1c780e501de)) (q (w 0x13c47d880701fe 0x231c259874b09be 0xe3e375882511e2 0x209447d87a11d29) (w 0x22d405280629d23 0x5940b4813d0116 0x1ac26589330a3a 0x7540ee8ea50826)))) (q (q (q (w 0x90c10a820d00ca 0x25fc4ad819306ba 0x3a0416a83490ee2 0x23843f188411d1a) (w 0x3bc5d3878f10d6 0x40c74880e501da 0x3a141c78d610566 0xfcc0278c0f1946)) (q (w 0x2c2c3a5891109be 0x20e440387a10f6e 0x23ec47988f101fe 0x1bac3618825118e) (w 0x27ba045c0370966 0xe440458033064e 0x39443fb8e248117 0x1d521c7c211101a))) (q (q (w 0x27f21c8cac7158a 0x1de40454c0f9cf6 0x84c13b86808117 0x20443c28ca38536) (w 0x14844738649056a 0x3984207820b0a12 0x6b4721887b07f2 0x12cc37586c30366)) (q (w 0xde447d880711e2 0x112c193882511ee 0xdfc48c88db0f26 0x54c0a6817c9cf7) (w 0x20441ae827504e6 0x3a4c701867d1742 0xad439e887b0bae 0xb641698e9d0d32)))))))) (q (q (q (q (q (q (q (w 0x236c42087f51cf6 0xdfc3c7878b0f26 0x81c40380370f8a 0x112c56788fb0f42) (w 0x23cc58584cf09a2 0x1d2c26f804f0d86 0x12cc375882511e2 0x25d273dc327118e)) (q (w 0x28345418a9d14ce 0x286c65e831e9d1b 0x1d2435a87251382 0x2a3a18fce8d0db6) (w 0xd2439e831f1d2e 0x40416c82d70366 0x147407f8327056e 0xe3c41f8e98863f))) (q (q (w 0x1cf463e826b0f72 0xb4c1088215056a 0x39ec0d8802905b2 0xc7c027844b006e) (w 0x1bac478874b09be 0x23cc58584cf09a2 0x23ec40387a10966 0x1b0c19388c7104a)) (q (w 0x1c1c1588e6a863f 0xc7c5088ab51cd2 0x231c07f88f10dd6 0x12cc3618327104a) (w 0x39ee3838e6a863f 0x205c42d83f507d5 0x112c299889f1146 0xfe4411820a90b7)))) (q (q (q (w 0xffc1db48a387ea 0x228c1f5875510ae 0x112c42d873911ce 0x228c41187229d1b) (w 0xc7c1be472387ea 0x13f4545431f8116 0x1a0274aca551d23 0x8a420f86670412)) (q (w 0x14cc43f8451088e 0x239c39985090f0a 0x12cc1fa83f91882 0x246447088a501da) (w 0x82a74bc2cf0992 0x1ccc64a88e707fe 0x253a74cc4b30a5a 0xddc4a04c219842))) (q (q (w 0x1da44908be29d4b 0x1c943a48ea50e0e 0x9fc1c188f51243 0x84c34087a50172) (w 0x201c01b82690536 0x2f3c14683148173 0x1d2411882351d4a 0x8e436d87251242)) (q (w 0xe0c19c880c846b 0x1e3c36d82350172 0x39e454740b9806e 0x170c2e380b88673) (w 0x142c72e88e70b7e 0x1c943a286390a12 0x1a0205cc51d0db6 0x8d22e4c2010b92))))) (q (q (q (q (w 0x35442df82358742 0x3a9405c85330842 0xce436d87250e92 0x3a643c28c2111ea) (w 0x6b416782d11d2e 0x39425986eb0d86 0x2c2c47888fb01da 0xde447c8bb111e6)) (q (w 0x1e4c193882511ee 0x246445280ef01d2 0x2e628e8037174e 0x248614f829b1019) (w 0x1a045e7c4510c91 0x8340f38cb30446 0x2f2a72ec7851242 0xb52753c52d0a42))) (q (q (w 0x397415a8eab9cc6 0x310471284151d4e 0x1e3c25983f507f2 0x2e9c48c88e111b6) (w 0x3a4077878b0fea 0x7545b88ea4882b 0x1b6c392820d0e92 0x1e1461083391242)) (q (w 0xe842b54e5d91ea 0xa7414c456b8e0e 0xa642b58a148533 0x32541ff8e250f4a) (w 0xb3472e852d0efa 0x3b425982b1056a 0x24643c788f31616 0x3bc3c587f5174e)))) (q (q (q (w 0x105447a851d01d2 0x1e8447b83790172 0x209447888fb100e 0x1b0c3758037064e) (w 0x1b6c57a42cd81ca 0x1e1461083390ad7 0xb3416a8e990692 0x1b0c05c841511ea)) (q (w 0x23c407680e50dd6 0x2c2c47d87a1100e 0x209447b837911e6 0x3bc0748793064e) (w 0x147401b8ba71232 0x2ad45fe89528173 0xb3611c89af1422 0x1cfc1a484e71d35))) (q (q (w 0x6cc2d588ed0c72 0x147426482cd0172 0x3fc07680e50d86 0x23cc56788fb100e) (w 0x1e2c3fa8327104a 0xdc07480ef009e 0x292c2a189468173 0x1924651880c882b)) (q (w 0x239c38c87210f0a 0x103c62083db1796 0x6b425983f50826 0x39f41094c95859e) (w 0x203465685cd04e2 0x1e143a0871b0d22 0x241c47d880701fe 0x1134166878f16de)))))) (q (q (q (q (q (w 0x132c43d84211aa2 0x13c36188f31616 0x1d2c26f8037118e 0x12cc375882511e2) (w 0x203432e868084e3 0x6747524e5d9242 0x2502756c7250e92 0x674757ca0b0a86)) (q (w 0x3a92756c6db1d5a 0x1c9436d8749046a 0x1d0c6838eae846b 0xa5c2c885bb046a) (w 0x3ab432b86810b9a 0x308419c85c90db6 0x35442df82710efa 0x23d42108445089a))) (q (q (w 0x6b41688c9510f6 0x201c07f80e50356 0x23dc1bc8b6f11f6 0x236c07780e90f1e) (w 0xdc0278ba71232 0x137c05c84cb07b2 0x231c37588f10e96 0xc9c41288f31616)) (q (w 0x3b416686c30966 0x269c5fe894e846b 0x32b22e4c239141a 0x35441668271069a) (w 0x2c2c265887b0842 0x231c02786c311e6 0x23c43a584df006e 0x12cc3758327104a)))) (q (q (q (w 0xd4c12947438f0a 0x113c226820d0e86 0x1e2c3fa8e9d10f6 0x137c02788fb100e) (w 0x231c37588f10e96 0x23cc58584cb006e 0x1b0c2598327104a 0xa643d24d078f0a)) (q (w 0x9c43a1834d0422 0x1fd474e82cd0f1e 0x2c2c26580370f16 0x231c02786c311e6) (w 0x1bac478874b09be 0x209447d88070966 0x9c66838785064e 0x4e41c981970141))) (q (q (w 0x9c41128223053a 0x21343e282071a0e 0x1e3c3f187cf0f5e 0x3a7443d84230842) (w 0x23ec403878b0fea 0x23c43a584df009e 0x2c2c26588c70dd6 0x12cc193882511e6)) (q (w 0x3aaa050c0370d86 0x24843d282b51c6e 0x3ab432b86810542 0x1724050877d0672) (w 0x21ec47a8445089a 0x201c07282351d3a 0x23dc1bc88fb0f42 0x1fd45d389190f1e))))) (q (q (q (q (w 0x3a4077804f0f16 0x137c05c84cb006e 0x231c37588f10e96 0xc9c41288f31616) (w 0x3b416686c30966 0x23ec4038e7e8143 0x3fc05081978366 0xc9c463882501ca)) (q (w 0x84211ac08b063e 0x203414c826b0f4a 0x18da138c0370f1e 0x349c1388637869a) (w 0x3a40778785046a 0x246447d87a1100e 0xb3401b804f174e 0x2841ef81b301da))) (q (q (w 0x1d2c26f80b90996 0xc7c46386eb11e2 0x20944798b0b0116 0x8d636184b3064e) (w 0x231c07f81971049 0x65e18f80e5064e 0x35ec3a1c7a51c49 0x8d40cb867d0542)) (q (w 0x132c05081b307be 0x13c3c587f50172 0x2c2c567874b09be 0x23ec47988f1100e) (w 0x3bc0748825118e 0x12cc37586c3064e 0x28618f808b006e 0x52c31a847302f9)))) (q (q (q (w 0x2c1450a40b982a2 0x354433285cd03aa 0x1afc43d88f50842 0x1e143a086910e32) (w 0xdfc48c88e10dd6 0x1b0c25984cb006e 0xfe42098e888297 0x21fc72a8680832f)) (q (w 0x108421184451aa2 0x52c3be819710f6 0xafc1c980b90996 0x89411182470496) (w 0x1fbc58381bd199a 0x1e3c3c9800d109a 0xb46f287c506fe 0x34407f80370d86))) (q (q (w 0x2c2c47d8207100e 0xde45b788f3120e 0x1d2c26f804f11ee 0x12cc375882511e2) (w 0x3fc05340b9918e 0x27ba11ac51d118e 0x3a6c1c9ce771d16 0x3ac298878b0fea)) (q (w 0x3fc0728037046a 0x13c47d880701a2 0x2094478874b09be 0x2e446384b30dd6) (w 0xe4e1c98338846b 0x8d4265819701ca 0x13c36188f31616 0x137c01b88fb100e))))))) (q (q (q (q (q (q (w 0x1bac41288f10e96 0x341e46380d10966 0x57c1ab834f1019 0x7640c480c102e2) (w 0x1e3c10a820d0f4a 0xd3c3a04171806e 0xd5c0a54d7b8e36 0x1df401b878f101a)) (q (w 0x9c20a5c6c31af6 0x5c46bd814b0446 0x11342278d511a0e 0x21ec5838421088a) (w 0x65c6f287c5001a 0x2e411a84cb005e 0x34407f80370d86 0x23ec3db87d7100e))) (q (q (w 0x2dbc47989071616 0x23c43a584df009e 0x231c25986eb104a 0x18d41fa83928173) (w 0x39401b8de50a62 0x1d2c26f804f01a2 0x231c25986eb11e2 0x23cc56784c91a32)) (q (w 0x52e05c86c3104a 0x1cec0b8c1d51091 0x940168ce10422 0x3fc361851d0296) (w 0x2b3c47d8807118e 0x52e05c882511e6 0xc7c0728e771d1d 0x2c2c0a586c30996)))) (q (q (q (w 0x2e4259882511e6 0x8d6045831f0142 0x1df44fc8c8b1429 0x11ec47a82350672) (w 0x3fc58580b90296 0x12cc41288c711e6 0x2e6050831f0116 0x33fc0a5cd1b151d)) (q (w 0x2e40198a0b13de 0x28618f80e50142 0x5f205cc4211bd1 0x5f211ac27304ea) (w 0x8d4106826f04da 0x84a11ac207100e 0x9c4106426f9d3e 0x2e2139c037195a))) (q (q (w 0x26744768d510e7e 0x3b456784c911aa 0x9d65d388a501de 0x5f2137c03704dd) (w 0x1e9413d827d0312 0x3544656821318e6 0x1e3c40684270266 0x1c844734189806e)) (q (w 0x39841058d1084fb 0x133c26881b30896 0x12cc1598e69161e 0xc7e1fc86c30dd6) (w 0xe4e5ce8203083d 0x267610681d71019 0x133c268844b10f5 0x108405c8aae9a0f))))) (q (q (q (q (w 0x3a5a688cd51155f 0xcbc43f4de98366 0x38c272ac5091c6f 0x2b0c5528a1d0e06) (w 0x166c4d48e830c4e 0x395447385911882 0x13247538de905aa 0x20e447980370e1e)) (q (w 0x23e45d888fb0f42 0x39a41f988f706f2 0xc9441288f10566 0x210436186eb0966) (w 0x3b41fc83f5081a 0x90c197880c8c4f 0x85416a88e703ae 0x104c64a820b0422))) (q (q (w 0xc7c31384cb08f6 0x23ec3d0880707f2 0x23dc1bc88f31616 0x209447882b31cd2) (w 0x1b0c37584b3064a 0x246446d87930f1e 0x341a313c03706fe 0x32563618b0f0366)) (q (w 0x37a62c7856f1629 0x268c5478ca10ad5 0x9a424482391bd2 0x15ae01b80051cba) (w 0x37a45478ae31299 0x239c2e186810912 0x39a447a856b0666 0x37c40d681b30566)))) (q (q (q (w 0x2f3c6a586eb064a 0x30846a88df10706 0x147474c87850172 0x39a447b83791072) (w 0x1b0c37588f10566 0x236c45287930f1e 0x3b4072837f1232 0x23cc5858627192a)) (q (w 0xc9441288fb0f42 0x6b40d984b3006e 0x28c6a5826e8ad7 0x39a43c28e5d0452) (w 0x1ebc1bf89190dd6 0xdc3c787e30326 0x9ec00245c38706 0x1d04348871b0b9a))) (q (q (w 0x35440ee8df10b86 0x1084222844d089e 0xb442b584cb10f6 0x20e408381b3035a) (w 0x2dbc48387b7100e 0xacc73488f706f2 0x3b436186eb11e2 0x23cc5858627192a)) (q (w 0xc9441288fb0f42 0x12cc01b81030212 0x170e490820c8ad7 0x77468847af943a) (w 0x22943c787850f5e 0x82a3d7c37f1232 0xd341a988e704e6 0xacc73487af0e6a)))))) (q (q (q (q (q (w 0x24da39ac0370f26 0x25723d7c97f135a 0x1ebc1d38ac3135a 0x150c49b4c218782) (w 0x150c4ae4d1192fe 0x37a668883a71586 0x37a454883a712e5 0x1a0414b83c11842)) (q (w 0xd7419788e70b3a 0x30862cd83490f0a 0x30841a682711339 0x345423884731d46) (w 0x9d41f484cb1aa2 0x64c2b582d50e6a 0x189c64a80e501da 0x21ac48c87e31082))) (q (q (w 0x40c01b837f0f1e 0x201c41c8109020e 0x2c2c47d87b70f42 0x23dc1bc8b6f11e6) (w 0x209447882b31cd2 0x1b0c37584b3064a 0x3bc0d88b0e84eb 0x111c19983928ad7)) (q (w 0x1324284853310fe 0x84a1c9c0ed114a 0x140eb8b9d04da 0x104c1ed842d0e42) (w 0x12cc0d683930996 0x8521c9c3f50566 0xd7426582430826 0xe4c16a832f1caa)))) (q (q (q (w 0xe4e07682b30966 0x3a9c38c8e4f0995 0x39a462088e70726 0xfd442084b30566) (w 0xdfc4528aae8727 0x9e613c80a28a13 0x2032313c0371d41 0x15ac13a473584da)) (q (w 0xc9441288fb0f42 0x2676340878484eb 0x199c31a84cb081e 0x333411182270496) (w 0x2c2c25986c3037a 0x209447b837911e6 0xdfc48c88e1064a 0x40c3c983f50fde))) (q (q (w 0x18d2113c3f90212 0x104c17d84cb1cd2 0x27d2557c215041a 0x1c842164c2198ee) (w 0x132c15c83db11ce 0xa6c6108635101a 0x24643c781070f0a 0xfe43c9820b06fe)) (q (w 0xfd41138aaf052e 0x22c13a837d1472 0x23cc585874b09be 0x40c08488fb100e) (w 0xc94463882511e2 0x1bac25980370142 0xa7c3c2429b8d86 0x1b0c1138aaf0536))))) (q (q (q (q (w 0x23cc58588fb100e 0x22c13a837d1472 0xdc084837f1232 0x137c1fa88c70206) (w 0xc9441288f10e96 0x89e25986eb0142 0x39a447387190d7d 0x132c2098e3f05f6)) (q (w 0x1b0c10582270a62 0x23cc58588fb100e 0x22c13a837d1472 0xdc08187930fde) (w 0x137c1fc88c70212 0xc9441288f10e96 0x89e25986eb0142 0xf7c23d8d190c69))) (q (q (w 0xdc36183f5044e 0x2b3c58581090206 0x9d41be8a3911e6 0x2094478874b09be) (w 0x22c46384b30dd6 0x2672113c0a1064a 0x345421084710c92 0x6f410681dd1aa2)) (q (w 0xdfc48c88db10d6 0x42408187930fde 0x3fc73e8df48537 0x1d2c26f88fb100e) (w 0x12cc375882511e2 0x231c084810301ca 0x1a02324c037064a 0x1e14324846b08e2)))) (q (q (q (w 0x4241bf89190496 0x1d2c26f829b0206 0x201c47b83790966 0x231c41288f111f6) (w 0x19263758037064a 0x82c213887f11cd 0x8340ee82fb1aa2 0x1b0c14d82250c92)) (q (w 0x23dc1bc88fb100e 0x2094478874b09be 0x1e4c1bf84b30dd6 0x231c08480370206) (w 0xa843c2429b864a 0x1afe3818c348c93 0x26764f7896513e6 0x239c38a8c7713fe))) (q (q (w 0x38fc0ee82fb0416 0xa6c14b86490f4a 0x23ec40381070d86 0x1d2c26f827506fa) (w 0x12cc375882511e2 0x1fbc1bf89190116 0x42401b81030f26 0x89c0508325118e)) (q (w 0x1d04332840a8537 0x8340de82470446 0x35ec0ee87a50532 0x10942268d511bea) (w 0x14c4265887b0842 0x201c361829b0efa 0x23cc4838b0b11f6 0x9d41be8a3916de))))))))) (q (q (q (q (q (q (q (w 0x2094478874b09be 0x1e3c04584b30dd6 0x1e4c3f7837f11c2 0x231c08480370206) (w 0xa6e11380a1064a 0x197440682b904f9 0x2adc0d7842d0f0a 0x25a42c984e90c56)) (q (w 0x2dbc3618d5103ba 0xdc1bf89190f1e 0xbec13f880c84fb 0x30d217cc2b905f2) (w 0x1d144ff89650d3e 0x2a3a205ce79165e 0x192654889ef15f6 0x239c28e87150816))) (q (q (w 0x8542d1859f0996 0x12cc37586c30f4a 0x23ec40388f1006e 0x18e441288f31616) (w 0x55c0a880c08817 0xdf40728bf482a3 0x23c43a584df04ea 0x209404588c70dd6)) (q (w 0x19425980a1064a 0x54426585a3042a 0x1a0431f82f90816 0x11ac23884730f0a) (w 0x41c361827d0852 0x2c2c47d87b7100e 0x23dc1bc88f3159e 0x137c13a837d1472)))) (q (q (q (w 0x1bac41288f10e96 0x24643c7808b0966 0x40c01b810906fe 0x89c0508325118e) (w 0x19944b441518536 0x55e1bf88e11aa2 0xc0413ec33311cd 0x39e471a8e8e85f3)) (q (w 0x23c43a584df04ea 0x231c25986eb104a 0x102e04580a1064a 0x167e4f78e35151d) (w 0x1d2c26f82750816 0x12cc375882511e2 0x28419288c70116 0x27cc39286be8817))) (q (q (w 0x6ac68589ff12ca 0x102c26585ab0a3a 0x19f44b4859f1cf2 0x54414b87850cf6) (w 0x2b3c58581070d86 0xdf40728b6f11e6 0x23c43a584df04ea 0x22c25986eb104a)) (q (w 0xdc084837f1232 0x28419288c70206 0x1d020a8c29b044e 0x13a438c85a31a42) (w 0xc946a881dd1c42 0x1bac3a584df16de 0x75c6bd880c8817 0x85410981af0b46))))) (q (q (q (q (w 0x102c214867b9cfa 0x23ec403883901fe 0x1e3c07288f1120e 0xdc46381090206) (w 0x28e429884cb12be 0xc9441288f31616 0x55a205c6c30966 0x57a35fcd5119ea)) (q (w 0x65404382a31622 0x35ec38d8cc0810f 0xd2404382990572 0x1afc2138429078a) (w 0x132c20582971a4e 0x5443be853112be 0x41c36182270536 0x241c58588fb0fae))) (q (q (w 0xdf451c8b6f11e6 0x23c43a584df04ea 0x22c25986eb104a 0x207c3f187cf0f56) (w 0x231c08481030f1e 0x21e01b80a1064a 0x27d20a8c19502bd 0xcc40af42279a1e)) (q (w 0xa6415c8a1d0602 0x37d40ee87a50176 0x21ec210844f1aa2 0xdc3c783250992) (w 0x27fc6dc89648177 0xa5c083859f18ee 0x147447d88071a2e 0xdf4043802f0996)))) (q (q (q (w 0x23c43a584df04ea 0x2c2c04588c70dd6 0x284192882511e6 0x204a14dc6c30966) (w 0x239c441871b093e 0x1484115842d1032 0x1224223829b1d4e 0x2ec401b83f5083e)) (q (w 0xbc2658d1711f2 0x7740eb88f31616 0x9410882fb1cd2 0x21c01688fb100e) (w 0x1d2c26f827506fa 0x209447888c70116 0x1bac25980a1064a 0x41c07f84a10d86))) (q (q (w 0x201c68b829701d6 0xbc265851d11f6 0x137c13a837d010e 0x231c37588f10e96) (w 0x20944798b0b0116 0x1b0c25980a1064a 0xcc61af88148537 0x112446d850b108e)) (q (w 0x19fc12286471a1a 0x2c9c3ea8e3886bf 0xd7c5f08e170e7e 0x12cc26583f5083e) (w 0x13544b2435f848a 0x102e14b8c7713fe 0x102c31d8b3713f1 0x3384684869106be)))))) (q (q (q (q (q (w 0x1474734829b1be6 0x75c17e81dd05f6 0x3ac10884cb052e 0x94017802d1a2e) (w 0x137c13a837d010e 0x2c2c567874b1762 0x23e40838109100e 0x231c47d88f311e2)) (q (w 0x1b0c0508325104a 0x22c01b84b30dd6 0x2a545718ab0810f 0xb5a050cab512a6) (w 0x398415b87231cc6 0x140a13ac4b31146 0x1c3c26c8583081a 0x390c703429b898e))) (q (q (w 0xe44105435f90f6 0xd741978e6911ce 0x217c42e81ad108e 0xadc1f582d705b2) (w 0x28421c8c74b0006 0x9ac1c78ab516e2 0x84415882b503aa 0x6c42b58c7d05b2)) (q (w 0xe4443d8e4306be 0x3fc01b86c30992 0x2e9447d87a1100e 0x137c02788f31616) (w 0x1bac41288f10e96 0xa6c19388c70966 0x79a1afc5250a3e 0xb3c09c820d046a)))) (q (q (q (w 0x5f209cc807056a 0x239c43f83370666 0x1f142c482070272 0x1e2c3fa878f0f9e) (w 0x318209cc03701a2 0x2f3c0ea8681061e 0x21fc1998225173a 0x82c09c82b311ce)) (q (w 0x2b1c235847108e6 0x1e4c1f98839064e 0x137c02780d111b6 0x4e601b86eb0e96) (w 0xad416782990e85 0xdc3c587f50f1e 0xccc2c4817c846b 0x8d4473887f066e))) (q (q (w 0x3443c9820b0f8a 0xccc318417d806e 0xacc473887f1caa 0x11cc09c820b02fa) (w 0x1e4c0508999158e 0x134406880ef174e 0x1b0c28e851f06be 0x81c4038839006e)) (q (w 0x23dc1bc88fb0f42 0x13c4798b0b174a 0x2094478874b09be 0xc9c46384b30dd6) (w 0x26d463240a18536 0x24ca09cc239142a 0x160c26c870f00f6 0x4e455e407b81fe))))) (q (q (q (q (w 0x131c3e2818d00f6 0x344072804f006e 0x314203dc78301de 0xabc29d82871b32) (w 0x255c1bb83c10e92 0x1b6c3928d9d189e 0x2dc55d8a97157a 0x41c6f881910706)) (q (w 0x23ec41c807b05ea 0x110c3c787e3174a 0x162c3c184211aa2 0x13c077887b088a) (w 0x1bac478874b09be 0x231c26780d10536 0x23cc58584cb006e 0x23e445986c30966))) (q (q (w 0x21c0508327104a 0x2dc450a407b8116 0x21c3bf807a8143 0x4e657d8e5680f7) (w 0xa5c4fc8cfb0789 0x23ec403802d042a 0x1e0c51c8025104a 0x14a4293807b06fa)) (q (w 0x4e4737417d810e 0x14a40be8325181e 0x21c045851d0a4e 0x4e603d837d01ca) (w 0x21ec0c584450b15 0x34401b81970f8a 0x27e20bec04f005e 0xa6c0434191965e)))) (q (q (q (w 0x162c0c787a4846b 0x21ec21084451bea 0x28e40be8235006e 0x132c26f802f009e) (w 0x201c585874b1166 0x23cc47888f901a2 0x1b0c41288c711f6 0xdf404384b30dd6)) (q (w 0x359a09cc13900f6 0x28520becc47197a 0xa6e4fc823599fe 0xc3e4ff8cff1435) (w 0x46408881cd1169 0x2a6c50c8e710caa 0x1e0c14d833793fa 0x39409c83250efe))) (q (q (w 0x21c045807b06fa 0x1e3c420835c80f7 0xf9c12782b7056a 0x175c16c82d30a4e) (w 0xc9c01b84cf09a2 0x4e636181b3174a 0x23b412787830c8d 0x236c29284c911aa)) (q (w 0x13c09c8037174e 0x23c43a584df118e 0x23ec3d08b0b0dd6 0x20944798acf0966) (w 0x174c712429b864e 0x28455e435f842a 0x93c0ea82d50562 0x2f44758dcd173e))))))) (q (q (q (q (q (q (w 0x1e940c6858b1a2a 0x3fc19387c506be 0x21ac0d987a1100e 0x13c3c587f511b6) (w 0x152462840a1806e 0x2aec4ab89ad0a76 0xb546a8834908d2 0x22c05082b307d2)) (q (w 0x23e44598b6f0b36 0xdc5d380e5174a 0x13c09c80ef01d2 0x23c43a584df118e) (w 0x23ec40387a10dd6 0xf9423d81b3159e 0x2c2c043829b0996 0x12cc193882511e6))) (q (q (w 0x21c3c1807b0d86 0xcc2050c0870efe 0x79c08382fd01aa 0x236c3e687f3108e) (w 0x13c6728d0d11ae 0x164c3c1824504d6 0x338410886990d22 0x940168a531be6)) (q (w 0x147c29285291472 0xdf403d80870d86 0x23ec40388c70142 0x1d2c26f88f3159e) (w 0x12cc375882511e2 0x20c701815e817b 0x4cc47387210312 0x12742c985d30a2a)))) (q (q (q (w 0x162c2358d15085a 0x2dbc3e28b070316 0x2214435800d0f26 0x20e01b804f06fe) (w 0x27e406ac37105d1 0x4e60d581339576 0x8e409981a31659 0x27045a28ac28267)) (q (w 0xa8c11f813313fe 0x854108829704d6 0x162c0c787a50272 0xdfc43580e51a2a) (w 0xdc027878f103e 0x11ec26583e71472 0x1d2c26f80bd1616 0x201c47988f91166))) (q (q (w 0x23c41be80d111f6 0x21c03d80a1104a 0x1b0c37584b30116 0x30c41744133918e) (w 0x9a40d589f90273 0x174c0ee815709d2 0x22c0418133158e 0x1f5c103880701ca)) (q (w 0x22cc5b78acf11f6 0xf94043847b11f2 0x132c1f3837f1472 0x1b0c4798b0b017a) (w 0x1d2c26f804f00f6 0x12cc375882511e2 0xdf446380d1006e 0x1dfc04387830142))))) (q (q (q (q (w 0xc3c561404f810e 0x27e411a8aba80f7 0xdf407280870f06 0x1dfc02783250142) (w 0x154657404f810e 0x26d450a864d0e0e 0x8e436d87250e8a 0x21e1fd82748107)) (q (w 0x22e1ed83fb1cc1 0x10b42728105174d 0x3a425983db0116 0x2f62b1855f0143) (w 0x4ce5058a0112e5 0x13940abc04b1c51 0x157c2168ba7020a 0x67a0c4c4b30ac6))) (q (q (w 0x25ea0cfcacf1616 0xf940c48a151402 0x154401b84b3033e 0x1b0c56781b319d6) (w 0x23ec40388f30dd6 0xc9c41288f10e96 0x1340248210833f 0x386a0abc15709ca)) (q (w 0x2af20f3c42d1a12 0x147455d8a970106 0x20e2a884b3099e 0x26d450a8bfd12ad) (w 0x3b411ac239157a 0x354c4bd40838106 0x8fe11c89b5142a 0x2aea122c057030d)))) (q (q (q (w 0x20e0418565047e 0xadc749878f11b1 0x134416c8d0907ce 0x2aea11fc1b3099e) (w 0x55c11f8abd033e 0x201c041874b0366 0x2b3c375804f11e2 0x23ec3d088f31616)) (q (w 0x12cc01b8327104a 0x15840f3419f8d86 0x8fc5d3819f0aba 0x20c0d98ceb02ae) (w 0xdc25986eb0d86 0x23ec3d08807009e 0x1d2c4798acf1616 0x20e193882511e2))) (q (q (w 0x32ba099c1331521 0x79e383819f8742 0x414272423f941a 0xadc3aa837f010e) (w 0x12cc16982d70362 0x1d22127c42d0e96 0x9ae392823f0db6 0x270454e86db1ae9)) (q (w 0x286213ac23904d6 0x9a413a8ac31682 0xd241a58351164e 0xdc2b18d1d049e) (w 0x93e225851d0aa2 0xadc15a8cad0b99 0x283c0d881ad0d32 0x1c0c32b82d305ae)))))) (q (q (q (q (q (w 0x32bc3b583490e0e 0x30ec122427584d6 0x260463a811508d2 0x32f413a89c11436) (w 0x91611c8551006e 0x45461a86b51cd5 0x2a3c4bf82758e0e 0x93c1228ac31432)) (q (w 0x916225851d16de 0x2ad45588c651421 0x912127c239135e 0x12cc26784d10a1a) (w 0x150c1354245849e 0x32bc3838ea51282 0xa6c6b3895c8537 0x282a14dc133197a))) (q (q (w 0x3a944a0826b0a86 0x2f447a826b83ce 0x3b42a880370536 0x69c0d2831685a7) (w 0xe843838bfd061f 0x8e45618a1912b6 0xd7e2e48a9c8663 0x23d461d81251269)) (q (w 0x111c13589c11436 0x158c2af84cb1a3a 0x3b4198829b05a6 0xdc259824f048a) (w 0x91611c874b0aa2 0x912135c0650425 0x13c37586c30f06 0x2c2c47d87a111e2)))) (q (q (q (w 0x209447c8bb111e6 0x1072122c083064e 0x1ddc122429b80ce 0xadc1bf42458106) (w 0x175c16c83e710ea 0xb4e0d984cf09a2 0x11bc2b187c509c9 0xb6416983e7056e)) (q (w 0x6cc01b84b309a2 0x18fc15a827285a7 0x164c475850f11ce 0x13942378d51085a) (w 0xf7c1f281890f8a 0x2e9c07480ef19d6 0x23cc5858acf05a6 0x55c01b86c30f42))) (q (q (w 0x201c478874b0366 0x12cc193882511f6 0x379c29941898dd6 0x6242658d090a0e) (w 0x3a45d3878f114a 0x55c16980ed01de 0x20c12281b319d6 0xdc25986eb0d86)) (q (w 0x23ec3d08807009e 0x1d2c4798acf1616 0x20e193882511e2 0x227c27281030f0d) (w 0x626225853310b6 0x82a122c1030f21 0x75c47384750ba2 0x1443e831f085a))))) (q (q (q (q (w 0x1e4c683837f1d02 0xd2c0a68245001a 0x15ac5b7883911f2 0x265437588f11cd2) (w 0x112c15982d70a1a 0x12cc36184cf09a2 0x2c3c0d688f31616 0xc9c41288fb0f42)) (q (w 0xad608184e484e7 0x379c3aa878f010e 0x9cc0c485550aae 0x133c268850d0896) (w 0x15ac3a588f31616 0x23c473488fb0f42 0xacc4ca86c30dd6 0x21e19384b3104a))) (q (q (w 0xc14139c1dd1aa1 0x158c05e84e505a7 0x3a415984b3020e 0x174413d8664863f) (w 0x310410581dd1be2 0x108c2878ab311ce 0xacc7348b6f084e 0x21fa1bec8e10966)) (q (w 0x17441cc88e70666 0xe3e1598b6f173a 0xe6416a8e3711cd 0x10741c781dd0406) (w 0x11bc23684750a12 0xe3e45682b30ace 0x1dac54e86db0b71 0xe443b58ac28723)))) (q (q (q (w 0xe5450e82d50356 0x17441c186570cba 0x16fc0ee8df10c4a 0x103462085910416) (w 0x143c1be8ab311ce 0x15441c784270846 0x1e4c5d380ed16de 0xf64074800d109e)) (q (w 0x12cc1598e69063e 0x1c7c40a43918e96 0x6b416885bd070e 0x1d7c2e8440b8566) (w 0x3a8a213c1dd1be2 0xcbc1ae82230146 0x88e213839911ce 0xf6c222840b05aa))) (q (w 0x15742b08135085a 0xc7c0c983911d52 0xacc7348b6f0e96 0x1f7c5d380ed0966) (w 0x343e88787107e 0xdc074878b0f5a 0x723 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1900382778440186671201445867715959339278727740152667586564),(4,9335178535359395365021),(5,1032480380512733986576573022258),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,15099961385),(26,1044931881915957381),(27,67),(28,11274756136),(31,9335079442970970595496),(33,1049447026616762533),(39,50779349004306307181355049),(42,9408893424920318804130),(43,927845989125062799),(45,1035941177416278159),(48,9408961004756541432034),(54,370271081356612996638038617247378606964740),(61,9371612591466857545780),(64,139654620700759),(65,3407751859117066763501077770182697),(67,1382810916256480790390707058048712659498770452),(69,2150158273491421285300415744196626),(70,1148553157191991440),(72,8117490733720443977873),(77,9187550532977523703905),(78,9076870067985173766183),(80,31240913386209442337579711619850496613808230096917),(83,8117243001649165139996),(88,3434472667045966905915179945566127485301743622),(90,77077654900917355112841366),(92,12839492374438441771036),(93,574395712759470320421520514411744966729641622133740592985260337387282281386786820),(94,3813588059840121228647103964961694275439157269),(99,860283745827127432),(100,92367500550184),(101,136900472651816),(106,139100368961684),(109,130869245464505973024653331),(110,1556541),(111,1107986125593895081),(113,2109625640725028683870277619466262),(143,100616656642183),(145,968374537145360519),(146,99135754491495030840434705),(152,9408965505607322230962),(153,76472823231838710130982942),(155,10404369016175280226331),(156,815247201072742524),(161,17114300575),(162,981886983952621719),(165,138553498476640),(168,47857968290296703549326017219738599436),(171,56830500705233119013845760232084766727),(176,1040432131183132807),(179,544759510679549846363074347148),(184,66496454669548443868233767),(189,19608019637851744244579809760379093014),(190,5792845160871193116702),(191,9372081014208897974367),(192,2393611563733162671962800928317460),(196,17174910554113994535227557349578444870298702913998161532993540),(200,1139548159443075124),(203,1814552550372260038246842998198300219746487515378998198278),(204,16979828785),(205,8781695141208258961583),(206,140204713033911),(207,1148557009710989495),(208,93094261502034655320621092),(212,125906632220841),(221,10773348923201055662084),(222,10773348927599370608644),(228,1540159),(231,810742502202318980),(232,73752887527039391577047172),(233,1026919682631049348),(239,108203325431501441642864647),(241,32702415020820246538968495897277609186466591842308),(242,10847144907794660253702),(243,140204712902839),(250,93998336402091954316001318),(251,127005875388591),(253,609136625549358428175966994566),(254,1035923583082487942),(259,3547423),(261,222108194734179),(263,135252212596911),(273,69900554834733530864341509250136303508342943309756952001364349653680765921934745643783526796553568975945402297523895972913004548),(275,990861195576434740),(277,218259904036963),(279,37480611392548597035008028),(282,69276749185052),(284,235),(285,9003038032051945513128),(287,9408979013656820613174),(290,1062178850868946647605405974547),(295,69277554925622),(297,130870204740245898366582796),(305,1067474069576982676),(306,8634116660276118233255),(309,89465565527763906139070502),(311,1814678264449886429629721034218077748269536200645098389508),(312,27038962371686654977385556949101292786752914767876),(313,12961433468201827564956800591341862916),(314,140202833535135),(316,9961593115210722435078),(318,1022574140041488761575633805362),(319,130870278536229392593764366),(325,9113515823514512384134),(329,16040902799),(330,1053941829479948433),(332,14610298719827592028177),(333,99135754491495030974652423),(341,1053944579265675409),(346,103367511400510442147602451),(351,14905230450026009223186),(358,69276413640732),(361,231980319321563302448915381912618545097913193642115076),(366,136905774579798),(367,125906229543045),(370,16040575151),(372,103366241058964),(377,1144050653183541361),(380,562197980131838572073289304580090375847974),(383,11437260579666835849238),(387,11437841544018766643222),(389,140203236188335),(390,124807187701924),(391,135252682399907),(392,1116992775226073129),(393,136354542321748),(394,104465886920854),(398,1107989974220185750),(399,140706207586684098156741111550582412688380688177983286092463390724),(408,1134976383651856412),(411,76167787439489185514700852),(412,138546787385416),(418,9076897086833086128283),(419,113260906021007),(431,1026889990984351772),(435,8633927506343123763357),(436,9335106447525834768546),(437,9335106447525364908189),(444,3481969),(445,139100369068205),(446,6268898579707202989113519670225898550780252563230138816829252949499114923950285692932),(447,1842008532686258180),(455,231281534913791162671894826016405334663678067275564148386786179492367050863683947832549528191691405705220),(456,28232041858625277452408739143915454517983827975859501047869684434168832628805534026989942951383187460),(457,28232609299444647367362935635715068992175449876106785908349847955338603299965683042862642816872497156),(460,224307217989731),(468,4990076947966394960892562672631956),(469,77077655076558840494653602),(471,999899734335545494),(472,1139511323186798761),(475,213861857525859),(483,136905708339429),(487,216060880781411),(488,887298196832829572),(489,963883583378350214),(490,5071211541165059919798140304507026),(491,16913375373),(494,107598567378292547061915721),(500,487333532955966191557898434356806246760452),(501,11953940561512800755716),(503,954875284611965060),(504,1031423832416878740),(513,12027736546106405347334),(516,139654017433774),(517,20741444523230632975176864966811217284539417876405518061322244),(522,9335047906772287815708),(524,1491011),(531,3992255361775851520971020051186065608769183785),(534,15053020595190753755202),(536,923326993851793540),(538,1032498818955718821412696924233),(539,932334193106534532),(541,99135754491495030974652433),(542,986377388634980484),(543,886400735498763035596462563379),(544,119860593524899),(573,12544240884268099321929),(588,109957673000977),(591,831924723608170158329017245737),(593,309517654471344368206515503124),(594,126451958227017),(596,76169005032684441536217118),(598,123159329702032),(599,125906229469331),(606,8377645362256788207715756328763442),(609,1139531116677685405),(610,130307430383788),(614,1531274456545656852),(617,1393962652311383053320290390642009411860971540),(618,17114202271),(624,1540282755446259734),(627,139104060407996),(628,299612925304862034143996067876),(646,12544308439912179998740),(649,1270082716897075218),(652,255046176938135870873455444041),(653,254448167103716382031002800743234079864443484514885653),(670,119989097627488584571437060),(678,1135030266232471708),(679,1040457421293019305),(685,1144031963700273247),(693,93091752605228492617228293),(697,1116994974048518160),(703,12618036868861838139414),(710,855771350442295391),(714,1148557009912430780),(716,138554371571901),(728,69125028401890842965857731919995355209),(731,1062977070777794724),(734,231981141728482844655400983932343267865469223761395716),(737,65802789664402505853083674569641082916),(746,31133566489239492302766102),(747,7221300422609028972431230869250068),(748,9408911461862038323398),(767,1693419987123232809),(784,1139511323186765957),(787,1814678264449886429629721034218077143806626393330511036420),(793,93094261502034655320621076),(794,2150165700526935801809428260470790),(795,93091900318794869966807076),(800,107599010100150317097787465),(802,13429734148748914294828),(804,8265132206217455468596),(807,73753035317191154129543332),(809,1121500773102297238),(810,1031424932129833108),(816,314470321470415540720478142508),(817,13503521126143398363182),(818,13503584177088541343790),(819,13503584176538181550126),(823,131407076245678),(824,1121531005711491109),(827,762606126775057607192802918405),(829,162924035378661950914107531307817963651032828687348976227398787101),(838,134152566751389),(839,732891031327367257607480066056),(846,129359564235807841105625138),(859,12282355862),(881,117110136520868),(883,103367843595028905834700873),(884,36574286151893924671037481),(887,6024190124117173855499940625031209),(889,131401304367238),(895,136905640345652),(907,1022576860456714378504642904114),(913,20740316604268785470725258596643308149473196647280845817069618),(915,93696104730989123407626259),(922,14610298722576975142956),(933,3383639),(934,76473782561661418051346605),(935,103669558451025407067627590),(938,2150183033198643116711202311913476),(946,6937351638406536455566913639358486),(949,140203706269886),(950,8486322015906839584791),(963,1751936540138848260),(964,1121496924677243028),(965,1769950938648330244),(966,1121500773102297223),(967,1787965337157812228),(968,129660319644891343849947155),(969,1823994134176776196),(970,3318039),(971,126034501659974905484714052),(972,3514711),(973,2810167),(974,255044061059611542803102113814),(975,3383607),(976,3547445),(977,74357424264358147099312296),(978,21763099804354644795244548),(979,3252489),(983,564567155770899631786707632156),(984,3350799),(985,9297906693159451541534),(986,3514641),(987,3547409),(988,1751958533056086060),(989,1769972931565568044),(991,3252501),(993,3318037),(994,19949268407121976427069444),(996,139104663568468),(997,13171430182774224076873),(1001,3318043),(1002,3350811),(1003,3547421),(1004,12654934852911363571720),(1005,1032478869355459468289500438581),(1006,109959283810345),(1010,3350817),(1012,3219749),(1013,3252517),(1014,3285285),(1016,3350821),(1019,3252519),(1020,3285287),(1022,3300651863796856767695184347217052782416674820),(1025,3481897),(1027,3547433),(1028,128452353101016640017170444),(1029,14646976032994075500562),(1030,1783483730447679532),(1031,14757656497436332810258),(1032,1819512527466643500),(1033,1842030525603495980),(1035,14352044320389790793794),(1036,14499618272979467206722),(1037,33853833920188962826453008),(1040,14794766178158820032578),(1041,14942340130748496445506),(1042,13872496536164938457144),(1044,2531625),(1047,2353017033360195295243216618029064),(1048,2548009),(1052,3547447),(1053,1148555360644874430),(1054,120958427046042),(1057,163425616602537183589726994436),(1059,3350845),(1060,66497045073446297840042036),(1064,3350847),(1065,1121499673590669445),(1066,3187015),(1068,2353017036080536666313911580565512),(1070,3318085),(1072,3252551),(1074,3285319),(1075,3318087),(1076,756685010740740136),(1080,345762445940926792379030900379508436942870),(1081,1135043454063018097),(1083,126035018231867610875183154),(1084,12544457070244822425682),(1085,247610980104290664207699984388),(1087,15053110685878018850874),(1092,1148517418298425374),(1093,103065538357668497993728060),(1095,309515538334606165947242061853),(1097,9297978755151536250903),(1100,138555109138552),(1102,900800198816596040),(1105,2150183035919168982243682177048642),(1109,981901280825409620),(1114,1134987379439861884),(1116,1144034165945630846),(1117,80273342496880),(1118,963850593599782998),(1119,819735405523927094),(1120,1035908187637710950),(1122,7261949424761318277198633268199431),(1123,36573843389496063554945046),(1126,19608344260406572546786495825784938534),(1128,3481959),(1129,1031427681311695017),(1130,107598382910851808959569961),(1135,1008886589873487968),(1137,99136086627470547662479430),(1138,810728206269186100),(1139,124826092412252981700476978),(1140,8634116662475879710870),(1141,4464598511229094789156),(1143,1117012568181407864),(1146,139646433230920),(1150,1116993323036344440),(1151,8560329705973257527465),(1152,103669742742809814099181590),(1153,9335178535360200933549),(1154,9335178535359596953804),(1155,3416445),(1156,574473093641759578005508784260),(1157,314471832406338143370275766292),(1158,20771479603946580317128939724305834004),(1160,3383679),(1161,93696437038111870624899103),(1165,711654512695975969),(1166,631419243840446821342454792354),(1167,1148557009576632508),(1168,14610330271413866733609),(1171,900799097895395409),(1180,1139546510713127093),(1185,77078356169943726322843768),(1186,631420149206578397316054794390),(1194,881448370657337257603008897060),(1199,15385147564608570695757),(1200,711649014467035166),(1204,13208364209366676987945),(1205,89464347826474012186419205),(1208,138546787590241),(1217,36573474445607390108893204),(1219,127555094257828),(1221,124825649627337670324174870),(1223,125358553636981),(1224,59155777881102248614636357660047024196),(1225,3969690553638714945877731433676775144420655140),(1226,113944468601473584639393799),(1228,123314344747336099095494722),(1230,77078245183173479125909534),(1232,1035937876733272169),(1234,567647482688692376538747111976438147227685),(1236,344385862291037537726037352149511886512169),(1238,9335079442970970398868),(1240,8486403092793753395252),(1241,136905574121655),(1243,2109625644956638050465994297081897),(1245,124825059254940277282226198),(1247,3791270980257251462960290220463081835398078470),(1251,2109620692288900960889202582781972),(1252,8052963399303364416785811996065796),(1260,118210252169382),(1266,139654017433777),(1267,122407650373614628820762655),(1275,119989023840511190087385094),(1280,1148557008100057247),(1281,9371972920119111884869),(1289,54172044679000361373051270024059551785),(1295,140200484135007),(1297,9002835366219214913669),(1299,136354877857879),(1301,1144039658134380649),(1302,1053944579265732770),(1303,886400735498763035597200875593),(1304,125357748330601),(1305,886400735498763035597402202185),(1306,139654620749944),(1307,2576128490155799620174094440783916),(1310,99136086640974748803473425),(1312,126451958227045),(1314,824257697989820468),(1331,1148557008301383839),(1340,103367511436541988751138838),(1348,123615875086332472095555588),(1365,93998262389909286474367012),(1369,4549814823795215719099586932846231245245923332),(1378,12618036868861838114889),(1379,12618036870511105556559),(1380,2109625640725028670359478737354774),(1381,12618104422856248696854),(1382,1148546560659128482),(1383,3416421),(1384,1540282755446104086),(1385,292188911588520833979833827348),(1386,93696104730989123407880214),(1387,93694961032856553415680031),(1388,139104933036264),(1389,1148557009039884501),(1390,12544308438262644121620),(1391,63140865368410444705342629295335899156),(1392,99136086640974748669059080),(1394,12617964806318856790047),(1395,1053931383918141585),(1396,134702322122872),(1397,1053947327709200543),(1398,108203214782563847118823494),(1399,8053751880),(1400,16710893640),(1401,8053850184),(1402,1148557009576755388),(1403,2810197),(1404,1148505326489878670),(1405,140204712886453),(1406,6443139144),(1407,1148555360644874399),(1408,314470925933311840535187865622),(1409,93091014622876103306788905),(1410,140200014823574),(1412,631423777607526361175199858847),(1413,3416405),(1414,1967626492090101650069814245589012),(1415,11363739315200122454036),(1417,968378385771675798),(1418,86867861635102),(1419,1148557009576886460),(1420,8412724170455587283040),(1421,59488916131983744046680402108340305926),(1422,98964100153396),(1423,6678514077286173245512),(1424,85768350007324),(1425,1116974629257904180),(1426,81921133150260),(1427,262470492037476332793191841836),(1428,139104663568436),(1429,881448370657337264749968695332),(1431,139104999932085),(1432,1148534465023868958),(1433,3088693),(1434,68916889100670195148488732),(1436,855784545856962695),(1437,1143997327339405366),(1438,1148541610709139598),(1439,77078356106875737340190885),(1440,17114300599),(1441,9408970012502665863330),(1442,139100368945300),(1443,626471412987466033258678304930),(1444,1053947328648847525),(1445,3416373),(1446,1116972980930379896),(1447,2793781),(1448,103065206019002957306298388),(1449,2352969988615760595349256127414292),(1450,8053768264),(1451,125352446599209),(1452,2924885),(1453,2353017036080758018233946767392788),(1454,17047715961),(1455,855784546259771542),(1456,1053942929931124893),(1457,3514709),(1458,210474592166826171374978236436),(1459,140204444647656),(1460,127554691555464),(1461,139102986403949),(1462,3088725),(1463,3383655),(1464,1148518522240155798),(1465,1148557008301629628),(1466,139104060407987),(1467,36572293687334791498874900),(1468,9335097462319832473764),(1469,16979984541),(1470,67103426624814251014062222),(1471,93091568128783305247465492),(1472,139646433468537),(1473,1148557009711120606),(1474,262468981064678267941168398340),(1475,139104060465309),(1476,623995532908949338447685451972),(1477,9298226493818341236872),(1478,99135754586077220420763656),(1479,136904768413877),(1480,8412616116498780954676),(1481,12618144956902162448454),(1482,2793801),(1483,12581147876616525365316),(1484,76473561146694288360972484),(1485,1098977826827305021),(1486,93696104730989123407880230),(1487,732891939054749636707565772838),(1488,732894659137843769623208861734),(1489,17614096571487847391846150224063021060),(1490,12544222866021097578525),(1491,15089819494550180372486),(1492,1148557008704356511),(1493,12617996332616766767159),(1494,1148555905367113890),(1495,103669742715787666243502102),(1496,3514697),(1497,2695465),(1498,1053939080700879005),(1499,1053946228801650850),(1500,140204712829085),(1501,136905708339381),(1502,77078282265861195648344226),(1503,139654017376430),(1504,1098981675453816996),(1505,130870057148278909912268808),(1506,2353026940507877404993407586697224),(1507,99136086609449551411879944),(1508,125351372595241),(1509,14610298737421724516418),(1510,9408965512751396298927),(1512,1040432131183288470),(1513,1098977826827509908),(1514,3481929),(1515,12138480064792407605268),(1516,13208332683068834390054),(1517,102762974748764479068676164),(1518,6896643234174050055772321172045844),(1519,215426352397754669868924583958),(1520,102763306875734995457712201),(1521,1148557009711120574),(1522,139646433468513),(1523,136905574113509),(1524,136905574121703),(1525,17046675553),(1526,139654687866976),(1527,38386973832974677473402909),(1528,314463067140644518311135330335),(1529,12544348966810663755796),(1530,9933226007),(1531,74357424264358147099336872),(1532,1148555360443285679),(1533,113643491687329514817773621),(1534,1148546560122175645),(1535,7748766872050519959116362566647870),(1536,1139536065151082644),(1537,1053946778557366417),(1538,102763306875727298473205780),(1539,626473226745188906012513837234),(1540,9408979016955825922210),(1541,1148546560457719953),(1542,841875698208940199251429441604),(1544,9298185943824139460677),(1545,125355601207437),(1546,963880278937100359),(1547,1053945679179956369),(1548,1121523316177813670),(1549,215421516141055859897210675204),(1550,12282364079),(1551,131404391579792),(1553,9076843046387410083975),(1554,881516070503235676836121051156),(1555,9408893424920184504468),(1556,9372062948129113825311),(1557,2810153),(1558,103669226170917107970375688),(1559,12282355857),(1560,103915996954748),(1561,1053946228331790493),(1562,1148555360443572383),(1563,9003074083391569952837),(1564,12544240880419607183380),(1565,1139539360867434641),(1566,2941269),(1567,9003002017000365129797),(1568,2028486098790218399601680219283477),(1569,1022574139598789428403421913126),(1570,12654934849062871531528),(1571,9297726534876007923742),(1572,287233222348656069942127542292),(1573,756671264898752552),(1574,103065206253218178899132484),(1575,819742001116930071),(1576,119860593524848),(1577,6896583820305423996690734640431124),(1578,9371765743541136334889),(1579,8412535051706494820393),(1580,3481957),(1581,12752117927),(1582,12618577314011262107670),(1583,1053945677770645649),(1584,139646433435745),(1585,9335151500565008523412),(1586,1148557008905363618),(1587,15906341037),(1588,1067469673342738564),(1589,1697908742404227094),(1590,9335151508263737401522),(1591,2555846082366163931527589801771038),(1592,140200014921894),(1593,108203214782563847118823462),(1594,628911624662493794067850821662),(1595,815248298034036766),(1596,11812593831),(1597,100064081944630),(1599,9408965512754081022158),(1600,1139531664621674661),(1601,9335106468966311461026),(1602,841874186793267153695102640210),(1603,12618036865013211799574),(1604,92367500353576),(1605,140200014946454),(1606,99135754595085519187116040),(1607,1053939081371992223),(1608,1053945679381282961),(1609,102763306898245296610058260),(1611,1026941673467609245),(1612,99136086640987943144554504),(1613,1032498818955718821412696924228),(1614,138550545686580),(1615,123707138310196),(1616,1139539361270186146),(1617,61150491679155904760929236365452058632),(1618,12544348966810663952413),(1619,1135011022027219100),(1620,130307430523045),(1621,254429624301692745535370697258088378467820620463783940),(1623,1148557009710989502),(1624,93696104843579114092019731),(1625,13503584176538181550119),(1626,19949194611137382822494212),(1627,1117018059497611305),(1628,1148557008100319422),(1629,6937396204549923920748881704837128),(1630,105011816611870),(1631,631425893744318622573121732728),(1633,89466598694077210393182249),(1634,1139544860908814523),(1635,140204712845471),(1636,1026918033095172228),(1637,14295171158),(1638,10773348927599706152964),(1639,1135043453593198689),(1640,767558489734897463723628347399),(1641,10067443733),(1642,138555109081185),(1643,107599010140684363347304516),(1644,9408965514403348463822),(1645,38085074311364760144543774),(1646,16912425057),(1647,139654889152609),(1649,93696437024585678647124006),(1651,1098981675453816980),(1652,117659958976631),(1653,13134604256868827963428),(1654,11437233557518913232918),(1655,767558489734897463724165423142),(1656,136353804632183),(1657,108203214755541699262603271),(1659,9335151479123860553876),(1660,1144037459044016224),(1661,103915996545052),(1662,139653010104416),(1663,139100503318676),(1664,93698798207825464135139366),(1665,11732696752056516853790),(1666,139100503318692),(1667,462803294846866626547828058846120799944708),(1668,107598678058756989990314020),(1672,8302030215556687446044),(1673,9408974489713611079710),(1675,89464347826477860678443013),(1677,123153691910240),(1678,2515281263158786803703400460992540),(1679,981902380337037398),(1681,1148557009174192350),(1682,123153826127968),(1684,77078097870501145153880262),(1685,2941239),(1686,232759024658453856363122958367),(1687,1148555360645005502),(1688,134153036538019),(1689,1130537659036631188),(1690,134152566628380),(1691,108202698242201285109932073),(1692,626473226745166385817568379052),(1693,732893450322704615037775151112),(1694,13171497736768634634308),(1695,767558491468895913001336619015),(1696,136347831435361),(1697,1148544910854865065),(1698,32519705027659348935003224510071125509804759826468),(1699,314471832295657678928018063380),(1700,104465885880343),(1701,1556529),(1702,9408893441961339642013),(1703,138549740380200),(1704,252563344724350999821138575364),(1706,1026913082138239016),(1707,92367097700392),(1708,1148557009912316094),(1709,2353017036685331608505703947599892),(1710,9408830369026970452008),(1711,136350716928040),(1712,103367622112502831582208031),(1713,2576128491667288936085707345477676),(1714,1148539963522293935),(1716,1148557008100114615),(1717,73753108933009770930413745),(1718,1134999472658194472),(1719,959370086871089300),(1720,15200585535083281694728),(1721,5801001907481576369783034735730710),(1723,2353026940507877405000005461770260),(1724,12544240884268099248148),(1725,114852565071885135562367005),(1726,16710811732),(1727,1053945679045681300),(1728,3088695),(1729,1044931881915957383),(1730,103065206037019005284663316),(1731,19275773543087426240814591453065093140),(1732,15906668685),(1733,9408839381174497566870),(1734,1148548761964232863),(1735,1031427680908943508),(1736,1148548761964372158),(1737,16711024724),(1738,762606126184779812882075762717),(1739,1116979029250982008),(1741,139104060407965),(1742,140204712960173),(1743,19275996696640531701629421660118761508),(1744,2924853),(1745,20273120547284908781218140492195577876),(1746,92918800089233),(1747,1148557009174192318),(1748,1121499673456427156),(1749,14905428604010761609222),(1750,9335097462319832539309),(1751,140204444549301),(1752,9076870067985376010409),(1753,8633922999994583105695),(1754,139102516584610),(1755,93091568025198314727579668),(1757,13872496543862660702264),(1758,9003056070092773687460),(1759,2352969988615760613365304105779220),(1760,9335097462319832506541),(1761,89467447095659424043532296),(1762,4990047236500344315685013342699654),(1763,12752224305),(1764,40878466961410820634091620507504132230),(1765,9298059812248247607377),(1767,247607956756593339174915981316),(1768,1121530463204130870),(1769,74961665921338910543364244),(1770,136905774579814),(1771,1008926177124515936),(1772,262470492037476332790507159556),(1773,99135754523024077261185092),(1774,1053939081506209949),(1775,7646760607675248525644175455338518),(1776,762606126775057607192803090452),(1777,13872496542763148828725),(1778,19949194611138482535448580),(1779,119687567288493311217205314),(1781,732891939054749636707565772808),(1782,2150187984958800258232302042628102),(1783,99135754595085519656919108),(1784,767558491468922935149192454185),(1785,881448370657337264749968433157),(1787,2109620680803662948188856632287240),(1788,103367511432038389123571731),(1789,15100870713),(1790,17614157418716658088526419101206233092),(1791,120897230973367289347948574),(1792,487335859470047153388454588490772243734566),(1794,881444743842984925567394422825),(1796,255044061059611542803102113823),(1797,135802303979684),(1798,255046176864326375480163336233),(1799,1010197459362780703868869771330),(1800,17613609726801645310645872814238875652),(1801,99516809379901),(1802,139104060448925),(1803,37272083048782234036724125601820501739902952030214),(1804,254429624301692745868002222185616009128333591321821188),(1805,102762974766782726070222925),(1806,555397317357814419137519592474517829173314),(1807,555397317357814419137704059915254924689474),(1808,2194765594839553207262495396354352888779693438820270784516),(1809,1107986125593870486),(1810,49187399129987718734583325122975825926),(1811,465548319245788798747041089105245307002934),(1813,8389599339),(1814,1139536064815734952),(1815,8194816467083355486296141260275716),(1817,27041058897632974585024688894688022616954728660996),(1818,16980025520),(1821,27038940068223849971639433251896972408795800059908),(1822,8117387147078643187766),(1823,49187358565167906968323662714765377540),(1824,11732696745459447185438),(1825,247610980067397176060280905734),(1826,8523817067),(1827,54406311020664021645164574),(1828,604184562902336441354898554976),(1829,9298185957568034807877),(1830,564568668108869364577133568069),(1832,144296839210555928168030771995941166981159),(1833,8412728706489465217076),(1834,15053110685878018875453),(1836,76170739341910684661153820),(1837,98964570316852),(1839,221502997050040155056564727992885249834809685857943558),(1841,1022574140041488761575499587634),(1842,6493929522067105300532),(1843,9335061428571990900832),(1844,15237542093418975084594),(1845,1148553157192073366),(1846,139103523217576),(1849,8412706189046654468124),(1850,6752210975542492561436),(1851,16980025492),(1852,138553565610056),(1853,140200014921878),(1854,10067542025),(1856,28318010464897041616727438137292993056726893772804),(1858,138546988916843),(1859,2531777676972782361470447016266904513563188129192325849094),(1862,169904271838609987593231077813380501655740694078097564099236036612),(1864,13489799264),(1866,7516979272),(1874,1139514621787815964),(1875,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1394182839304e5 0x1d2c259838f020e 0x1e3c5d380ed0566 0x1d7425e427381d2) (w 0xe3e182830303ba 0xe3c26e84170445 0x64c09a840b05aa 0x2e422382730aca)) (q (w 0xe4426585070a66 0x1edc40388390e1e 0x2ec45b788f31616 0x1bac4788e6911f2) (w 0x2e9c45280ed0d86 0x1f443c3883f0fbe 0x3a43c587ad001a 0x1e842b5804f010e))) (q (q (w 0x2094159899511f6 0xdc04183270966 0x88e26e82d2826b 0x313c55e8ba91541) (w 0x2e7410086811576 0xcbc199866705aa 0xe64473887f0452 0x80647082b305ea)) (q (w 0x174413d87830cc9 0x139410081dd1be2 0xf6c222844d0446 0x154c6f389990996) (w 0x238409a85550aae 0x21c0748ba70f1e 0x20e40278551006e 0x2dbc3a588f31616)))) (q (q (q (w 0x1e842b588f706f2 0x1bac4788e6911f6 0x209415989950d86 0x21e04183270966) (w 0xe9c4b98d110f5d 0x25442a18a84826b 0x1da434f87030e92 0x392c54742018e4a)) (q (w 0x166c47a81350402 0x2dbc15981b307d2 0xc7c2a883df0692 0x12cc1598e690e96) (w 0x4d601b80ed01ca 0x8a668485070a65 0xf9409a855d1c1d 0xacc73482290996))) (q (q (w 0x229407681b30966 0x386a09ac037174e 0x4d42aa8de71332 0xb540748ba70f1e) (w 0x265404381b3161e 0x20c159856b1cd2 0xdc25986eb0d86 0x201c41c88f1009e)) (q (w 0x2b3c58588fb0f42 0x20e193882511e6 0x7642b386610ba1 0xdfc11588a70202) (w 0x10b45e58819164e 0x1744101841c810f 0x2dbc42f839907d6 0x4d647c8bb111e2))))) (q (q (q (q (w 0x8a638383a10ed1 0x1dc4139c77d0469 0x23cc5858ca505a7 0x20c2598327104a) (w 0xe4608584e48667 0xe4e1fd80670835 0x11b423a837f0269 0x239c27280870206)) (q (w 0x6b41a687391d1a 0x143416b85270a5a 0x1d2c26784d1161e 0x23cc5858ca516de) (w 0x39a447d87a10ad6 0x265436186eb11e2 0xc9c25988250566 0x4d60ee85d0810f))) (q (q (w 0x75c5ce826d04dd 0xacc0d68089000a 0x22601b87870f52 0x1c6c044873905a9) (w 0x64c09a839911ce 0x11dc23a8563082e 0x14b4753846f08da 0x201c41c85270992)) (q (w 0x23e45d88b6f0f6e 0x39a44798b0b194a 0x2e9c36186eb11e2 0x3a43c387df0f1e) (w 0x12cc1598995010e 0x23ec3d0856b006e 0xdf2044c327104a 0x1e4c58588390efa)))) (q (q (q (w 0x23ec3d0856b01d2 0x26540438ba70ee2 0x1bac25988f10566 0xc9c41288f30d86) (w 0x22b43bf856686fb 0x1da43818aa08817 0x9fc1c1877d157a 0x6b41048203000a)) (q (w 0x154401b86eb05aa 0xacc3d08839064e 0x832002c47508ee 0x20440eb8b9d04da) (w 0x1c6c00282d106a6 0x4d41cc88e70e2a 0x11b423a83eb083a 0xdf4205842108de))) (q (q (w 0x1dc404484cb063e 0x3a45d3879310be 0x20e40278037010e 0x2ec45b7874b100e) (w 0x23cc585808311f2 0x39a447d87a10ad6 0x265436186eb11e2 0xc9c25988250566)) (q (w 0x9b45ce40058666 0x1e4c40881d7173e 0xb54074834d06a6 0x265400281b3161e) (w 0xccc159856b1cd2 0x20e440387a10106 0xc9c41288fb11e2 0xdc25986eb0d86)))))) (q (q (q (q (q (w 0x321c2098e32800b 0xdfc06b808389ca 0x38f44f1408787d6 0x2264248b3b18e2) (w 0x4640888e351169 0x38d44f14209948a 0x1ddc73282091432 0x14740448215052e)) (q (w 0xc4014821103aa 0x1fec42b80870046 0x208c40b842d0fde 0x1d2c15880370dd6) (w 0x112c28688fb100e 0x23cc58584cf09a2 0x21e25986c3104a 0xc401487f91c49))) (q (q (w 0x35c08587c50f8e 0x11d42b184e50b96 0xdc375808708de 0x201c5b7874b0d32) (w 0x23cc58584d111f6 0x21e36184b3104a 0xa6a085c7ef1c5d 0x208c1f5846f08da)) (q (w 0x40ab810b10ba 0x14342258087000e 0x2c2c5d884cf09a2 0x23ec47988f9100e) (w 0x12cc37586c3104a 0x27ba043c74b006e 0x8265478a0b1a0a 0x237a13fc585009d)))) (q (q (q (w 0xdc4724829b8232 0x2a144f782df0db6 0x9fc5478a0b1506 0xdfc06780d7190e) (w 0x141c225842d0eaa 0x1402780370966 0x33f2067c0330562 0x27bc10481cb0756)) (q (w 0x8e45058a831346 0x2af46b4894085a3 0xcd4227815a863f 0xdfc3c982bf085a) (w 0x208c42283588667 0x56c0ae844f049a 0xc7c19982bd01b2 0x161c623817d197a))) (q (q (w 0x15642ab85530f06 0x133c44887d705a2 0xdc25986c3019e 0xac4002804f0aa2) (w 0xcb40ae40cf8066 0x3740ae42bd866a 0xc7c15e884301b2 0x161c623817d197a)) (q (w 0x15642ab85850f06 0x134444887d705a2 0xdc25986c3019e 0xac4002804f0aa2) (w 0x2bc02b40cf8066 0x25cc1cf8187014a 0x2a4446f85650232 0x27bc67f8afb01ea))))) (q (q (q (q (w 0x147413f8a8f1416 0xcc002804f0aa2 0x4ec042815a80af 0xaf415f87d31046) (w 0x311c0be8cbd063e 0x155c2a987830b0e 0x224416887d70ab2 0x8c0018057099e)) (q (w 0xdc25986c3019e 0xac4002804f0aa2 0x4cc54740578066 0x15442aa85610ac6) (w 0x13c2a882d0810b 0xd62057c033000a 0x4ec0ad815d049a 0xafc40587d31082))) (q (q (w 0x5f465e831f057a 0x22443c185870fae 0x154c13f8c47099e 0x1c05785590aae) (w 0x21c019808500ae 0x13c2a884b30d86 0x15e3a582b1000a 0x2165548777049d)) (q (w 0x133c412827f015d 0x21402b888711e2 0x15e25986c30562 0x21609781010f21) (w 0x1fba043c24b0429 0x107471f83eb10ba 0x11b42728049009a 0x1392067c00108de)))) (q (q (q (w 0xfec0338e3f009a 0x33c41187550fde 0x67c4f140d98002 0x1ad43578b2f13fe) (w 0x27f41608a1881bb 0x8440ea808901ba 0xdfc01180310052 0x154401b8567010a)) (q (w 0xefc6b583c48047 0x285411c86df06e2 0x229c011877713f2 0x3642168d1d1032) (w 0x1d2c7348bb10896 0x1474375803711e2 0x2c2c268850d099e 0x23ec40386c311e6))) (q (q (w 0x226259882511f2 0x1ecc18e80590515 0x25fc1cf8115030e 0x2244fe80599432) (w 0x347445380230aca 0x14742a88819085a 0x1434267844b01b2 0x2ec44798b0b09a2)) (q (w 0x1b0c02b8e6911f2 0x23ec40388f10e96 0xdc0278005104a 0x1742011c6eb0966) (w 0x311c07f8e2702e2 0x15842b184e51c8e 0x1474011846f08ea 0x2c2c3a58b6f099e))))))) (q (q (q (q (q (q (w 0x1b0c41288f311e2 0x1402784b30dd6 0x282c16089ee8047 0x140118033015e) (w 0x15e2c284ce8047 0x22641288f31616 0x27e4057c371077d 0x155c6238783197a)) (q (w 0x1402780230ab2 0x13942008a128047 0x55c1c98105199a 0x218c07380eb0c6a) (w 0x208c40c8d1d0fde 0x376206ec4c90966 0x4062af856301b2 0x3443f787fb0105))) (q (q (w 0x279c06c87550107 0x157c2b1802f0202 0x1f140cb84e48267 0x4ee01780370966) (w 0x45432a8cc30259 0x278a0adca1b1302 0x39dc0aec9ff03ce 0x3942a8833702e3)) (q (w 0x208c041813a82fb 0x12cc01783db01b2 0xdc3aa8083806e 0x6ac0ab4197805e) (w 0x2a5406988430caa 0x39401b822d1cd2 0x39c31a419f8e96 0x27d40418c9e845b)))) (q (q (q (w 0x9360728e7713de 0xf0c062847d068d 0x4b42c78315030e 0x278c4b2839f022a) (w 0x132c28e8e7713de 0x12cc37586c3049a 0x23ec40380e50aa2 0x23c43a588f31616)) (q (w 0x159441288f91762 0x3160be85610aba 0x1c2c0418c8d1549 0x19427e83a914b2) (w 0x45432a812d0346 0x2864547897f0dc2 0x31455889fd1536 0x5f42b2855d0ac2))) (q (q (w 0x23e4403874b1762 0x1bac41288fb11e2 0x27ba041c23901ca 0xcc5478a0b19fe) (w 0x394002804f0106 0x28044b240238046 0x15642a889ff13c6 0x32f405740838aae)) (q (w 0x311c2ab85590106 0x8c041c5590aae 0x212011c005009e 0x2165d881010576) (w 0x27cc4d886570269 0x30d41d387030ed6 0x1d7447340c58e4a 0x139418188a302fb))))) (q (q (q (q (w 0x10b41bf81030576 0x259406289ff0ac2 0x27a41f08189010a 0x27bc4fa80d909fa) (w 0x20e42a880370dd6 0x2dbc3a588fb100e 0x143447c8bb111e2 0x1b0c26784d10896)) (q (w 0x20944798b0b0966 0x397c2014189864a 0x214431800307c2 0x89c06c8d1d1032) (w 0x41c2b2856309ca 0x1d2c47d88070dd6 0x143447c8bb111e2 0x133c268844b0a3a))) (q (q (w 0x23cc58584b30d86 0x2e0a042c325104a 0x2a841b487030cd6 0x1b7c3928749136a) (w 0x1c9a126cabd0472 0x192c255427f8206 0x163c2738c5f09fa 0x270454e898106e2)) (q (w 0x11a4733823915f6 0x154401b822718de 0xaec0be827e8517 0x100c17d84e482fb) (w 0xc41f080290422 0x82c0be88e706fe 0xaf62b0874b0966 0xdfc01880290421)))) (q (q (q (w 0x1c5459742bf9962 0x218c15f81dd057a 0x3644118819085a 0x15843a580370966) (w 0x39a41588c6c85a3 0x62436f828b05a2 0x23ec40388390dd6 0x143447c8bb111e2)) (q (w 0x133c268844b0a3a 0x23cc58584b30d86 0xdc0428325104a 0xa1461841898472) (w 0x31dc1d38b3d077e 0x31bc23784e501fe 0x23c43a586eb1586 0xa2e547897f1562))) (q (q (w 0x90c14e819502b1 0xc4014802b042a 0x1c7c289837f1ac6 0x77410582bd02fa) (w 0x218c3e882bf03ae 0x2064410842d0fc2 0xa2c2b08d1d1046 0x62455889fd01b2)) (q (w 0x1344286844b010a 0x12cc37586c3099e 0x1f5c4038839006e 0x1d2c4798b0b11f6) (w 0x209447c8bb111e2 0x22c6a84029864a 0x9420f402b805e 0x27a4073808a810b)))))) (q (q (q (q (q (w 0xddc0acc4fd127e 0x5620c4c9f50e92 0x5664fa81890a86 0x1d242978377127d) (w 0x564265851d01ba 0x27c44ff86db0e4a 0xdc25989ef13ea 0x6264e08b4482b3)) (q (w 0x34c13f83850e45 0x158c2b281010eaa 0x1d2c08384e50abe 0x309c1df429d805e) (w 0xdc469882bd8472 0x32ba168c1890dbe 0xdc456682ed0d5e 0x1b7c54189a31b3a))) (q (q (w 0xb440ac431d8472 0x2ec4259810709ca 0x2c2c478874b11f2 0x209447d880711e6) (w 0x157c36186eb064a 0xa407285650ac6 0xb461b882bc82b3 0x1b0c14e83db1cf1)) (q (w 0x2ec447d88071072 0xc9441288f111f2 0xa7655884b30dd6 0x14bc67d8d350579) (w 0x1b8414e84cb01ba 0x27f454d8a8f02fe 0x158c2af81591562 0x1bac26c86c302d6)))) (q (q (q (w 0x23ec40380370966 0x23c43a588f31616 0xc9441288f91762 0x38fa06ec02901ca) (w 0x5ae0ed81598096 0x4240ed815909c9 0x73a0acc7e90f16 0x77420141cf8c9a)) (q (w 0x215c0b582bf10aa 0x10ac55983eb0fe2 0x34043b5429d8846 0x4d42e786570d32) (w 0xf6c201431f83ba 0xcce3348c50865b 0xb4219ac7031706 0x14fc19ac3351356))) (q (q (w 0x27e41268189063a 0x24840438680849b 0x75c659880d049a 0x1f9c4738e3f0572) (w 0xdfc3c787870732 0xa741fd840f0826 0x159c21585050a1e 0x12cc0ac88a711ba)) (q (w 0x21e3a58551006e 0x804381837113e5 0x6244ff4201995e 0x9fc1c182008313) (w 0xbc2a8808701ce 0x37fa043c0e50312 0x321c658800d053a 0x137404381dd0802))))) (q (q (q (q (w 0xbc3a580370966 0x14fc19a89f8810f 0x57a100c7250322 0x8340de8249048e) (w 0x140c0ca82011242 0xae417d8e3f00d6 0x144443d88e7081a 0x10ac21185050a1e)) (q (w 0x229c1cc87e70ace 0xdfc3c787870fc2 0x3440848c1b02b2 0x131c04384e5063e) (w 0x154401b84b309b2 0xbc2648b6f0e96 0x2592043c0e50312 0x110416840c5818a))) (q (q (w 0x31457d85350a7e 0x34443d840d0a06 0x108423780cf09ca 0x131c0c4808708d2) (w 0x154401b84b309b2 0xbc0728b6f0e96 0x80611c8acc810f 0x2baa11ec2390479)) (q (w 0x8e459f42498472 0xb4611c88e8849b 0x2ed218ec2390751 0x8e41b543358472) (w 0xd1e11c8366866f 0x2eda1a6c2391711 0x8e461943598472 0xdae11c8c0886cf)))) (q (q (q (w 0x2d221bec23916c1 0x8e402a43a98472 0xeae11c8c5e80ab 0x3282205c239191d) (w 0x8e41b4440f8472 0x110611c8b0886d3 0x300a05ac2390169 0x8e400a44498472)) (q (w 0x11c611c8c82802b 0x302a239c239182d 0x8e45a344758472 0xaae11c82aa88fb) (w 0x7a00dc2390035 0x8e4613401f8472 0xa5611c8294893b 0x35fa250c23918c9))) (q (q (w 0x8e457344bd8472 0x142e11c8d4c8a13 0x35aa288c2391875 0x8e464845158472) (w 0x15ae11c8bfc8a67 0x36ca2c3c2391459 0x8e46ee45898472 0x99611c82648b23)) (q (w 0x2d1211cc2391289 0x90440d459f935e 0xae43f58ced0532 0x26540ab816b1426) (w 0x564431802b0116 0x23ec40388390966 0x172601788f10e96 0x82c433832d1045)))))))) (q (q (q (q (q (q (q (w 0x167c2e4800702fa 0x23c401b84b313f2 0x157407288fb1072 0x2482196c4dd0ac2) (w 0x5ac50982b90fd6 0x22c2e5c863132a 0x201c25981590056 0xbc478874b11f6)) (q (w 0x21c3bb832c8ba7 0x23dc1bc802901ba 0x23cc58588f91762 0x23ec41c88070fae) (w 0x1bac192882511e2 0x2672196c70f0d86 0x3940c4872515f6 0x37404384cb0a3a))) (q (q (w 0x2ec447b83790052 0x20e440387d711f2 0x13c00288f111f6 0x23cc585870f0dd6) (w 0x1cbc0118325104a 0x18c636184b303fe 0x944288ca30729 0x114422388ad0572)) (q (w 0x159c17f8305196a 0x11bc26e863518de 0x77418f8cb1118a 0x141c11381910c62) (w 0x21c39284cb0a3a 0x1b0c38784b30312 0x20e42a880370dd6 0x2c2c47d87d7100e)))) (q (q (q (w 0x23c45b7874b11e6 0x23dc1bc88f91762 0x39406e8325104a 0x1439780230052) (w 0x212043c1ff009e 0x306c4f48085888e 0x27d431a84fd1a3a 0x344397803713de)) (q (w 0xdc463141918212 0x1bac27281910dbe 0x23e45d888f10e96 0x1574002802901ca) (w 0x147402780870ac2 0x20944798b0b0996 0x7fc3978023064a 0x239a0c8c6c30966))) (q (q (w 0xf3c38f82278572 0xa7c43188671022 0x468b840319da 0x5642e58d50853f) (w 0x23ec4038839053e 0x32d214fc8f10e96 0xe4c1168d1d010a 0x17745504085806e)) (q (w 0x1ad417884e70b5e 0x75459786a90d62 0xb41088371152e 0xfcc0728325004a) (w 0x90440645cb8dbe 0x284c15c87eb19da 0x218c4ca815702d6 0xa7c2e581591aa2))))) (q (q (q (q (w 0x20e401b86eb010a 0x23c43a588fb100e 0x15842ae88f91762 0x2c2c265851d010e) (w 0x12cc192882511e6 0x167c0c884dd0d86 0x1cbc011802901ca 0x5ae0ff804f000a)) (q (w 0x107c10282031011 0x204c433835b0806 0x114c2288447108e 0xe3c0eb83870416) (w 0x32c413f817d1a3a 0x5ac00380e701a6 0x23c401b86eb0b3e 0x2ec447d883911ee))) (q (q (w 0x1401480e511f2 0x132c04385610aba 0xc9441288f31616 0x1b0c259872f0046) (w 0x7fc027819109ba 0x2143ac827e82d7 0x27bc4fa84fd13d2 0x1b0c25984cb02d6)) (q (w 0x2c2c47d88390dd6 0x209447c8bb111e6 0x140118029064a 0x21c2b0855d0e5e) (w 0xa620b5c1ff009e 0x1e3c3d2820519c6 0x90c0a84191806e 0x1c7c28982710532)))) (q (q (q (w 0x64471f82fb11ce 0x343e8878f199a 0x54601b87870fce 0x2044313814f04a5) (w 0xc040eb82030146 0x20e4473871f0eba 0xdc3c987b7100e 0x8340d58cf6840b)) (q (w 0x82e36f82b105f6 0x28c0af80bf0329 0x84c2de81d7048e 0x81438f8513042a) (w 0x113c0a8820b11ce 0x10b422283db089a 0x20e419286c30b3e 0x3943db87d7100e))) (q (q (w 0x343e8837f0992 0x396c01b802f01a2 0xdfc3d687e10732 0x3440848c1b02b2) (w 0x5ac017832d09ca 0x201c01b86eb0966 0x2094478874b11f6 0x8c06e8029064a)) (q (w 0x15842ae872f000a 0x2fe0ff804f010e 0x88c180875f0269 0x6ac1b882f10562) (w 0x10b41ed8191041a 0x157407286df0b3e 0x38fc15f80870ac2 0x2dbc46287870fce)))))) (q (q (q (q (q (w 0x32c401b88f10e96 0x2fc0ee86eb1072 0x13c0028029005e 0xc9441288fb100e) (w 0x396c0ff872f0046 0x5460ff8087000a 0x32d4116859f13e9 0x23140a884cb12d6)) (q (w 0x158405f81dd1962 0x12cc01480e5010e 0x1402786eb0d86 0x23ec4038839006e) (w 0x2dbc3a588f31616 0x8c192882511e2 0xbe2043c1ff0e5e 0x82c47340bf8572))) (q (q (w 0x1e9405f887f0532 0x1e3c1bf872f1c7e 0x54601b87870fce 0x63c3d282a30429) (w 0x89419781bd02be 0xbec473887f0a26 0xdfc397815103ae 0x1e1c3f3800d0fa2)) (q (w 0xf6c2278783006e 0xac1cc842d09ca 0x20e43618cb506fe 0x155c2aa85590fae) (w 0x39402780870aa6 0xbc0ac881d0992 0x23ec40388f10e96 0x1cbc0118325104a)))) (q (q (q (w 0x12cc0ff8037000a 0x174c2e441518dd6 0x12cc0a8810909ca 0x1d2c01b80050dd6) (w 0x8c192882511e2 0x21c2a985550e5e 0x2ad20a8c1ff009e 0x5444d78a9506d6)) (q (w 0x7fc02780870aae 0x27fc5d489f282a3 0x340c473415f92ca 0x21ac1e7885102d7) (w 0x9f4391419190c6 0x64420183db1146 0x9fc2728e6903ae 0x1c08180d31962))) (q (q (w 0x1b0c259815f02a2 0x154401b80050dd6 0x23c43a588fb1072 0x1cbc0118325104a) (w 0x154c2ab85550ab2 0x5460ff804f010e 0x199434c827b0601 0x6460ee81350b9e)) (q (w 0x2ec17f827904dd 0x63c3c1819109ba 0x11141ed844f0f4a 0x15643db87d7085a) (w 0x21c2a985570aaa 0xafc4708cb5009e 0x38fc25981590f5a 0x2dbc46287870fce))))) (q (q (q (q (w 0x20e465888f10e96 0x77400280370dd6 0x209447d8807005e 0x7fc3978023064a) (w 0x18ac72f81348323 0x32c44628191084a 0xdc375815103ba 0x1d2c47d88071072)) (q (w 0xc9441288f116de 0x5460ff872f0046 0x646658896b01e1 0x5440cac5850995) (w 0x23cc58586c30966 0x1cbc0118325104a 0x15c0ff804f010e 0x23cc58586c30966))) (q (q (w 0x1cbc0118325104a 0x15e0ff804f010e 0xd32043c2b91cc5 0x110c1ed8a590c1a) (w 0x5462cb86e107b2 0x75c069816b04fd 0x214401782bf06fe 0x379c11580d902d7)) (q (w 0x155c2aa8559085a 0x2a920dec74b0aa6 0x1dfc4fe8a9b02a2 0x5460ff8057000a) (w 0x6f2102c77f1561 0x13c37584b302a2 0x23c40ff8037000a 0x2ec447d88071072)))) (q (q (q (w 0x15c412820511f2 0x1dfc01141518d86 0x5460ff8151037b 0x5440dec3250379) (w 0x2c2c0ca415183fe 0x8c192882511e6 0x1b0c25981510efe 0xa6a0a8c1ff009e)) (q (w 0x2f4c71181958222 0xb04370870b05be 0x282c54189ef150a 0x35ec40742058066) (w 0x236c47380f10c8a 0x1fb412083b70f86 0x84c3f387ef0fe2 0x19c272804d1c7e))) (q (q (w 0x1d2c0ab800707f6 0xedc08588e68417 0x82c1f5885710ba 0x1d2c0ab8007005e) (w 0x18bc28781968217 0x12cc067877d0216 0x1402786eb0d86 0x23ec40381ff0046)) (q (w 0x23c43a588f3120e 0x132441288f91762 0x239c20987fc8217 0x4ec06880d309ca) (w 0x1437586c30966 0x1d2c47d880703fe 0x4ee017882511e2 0x34c42b83b711cd))))))) (q (q (q (q (q (q (w 0x143c09d8cab07d6 0x1bac36184b3032e 0x8c01b8005009e 0x2c2c47d880703fe) (w 0x2ec4478874b11e6 0x42c017882511f2 0xdc06887c48277 0x27d40cf8a10832f)) (q (w 0x4ec0cb8a78833f 0x67c3a5804f0216 0x23c447d8807005e 0x1bac0ff8005104a) (w 0x38fa085c4b30d86 0x4ee272804d0092 0x82e0ab8ccd1426 0x65c111c40309c9))) (q (q (w 0x22a43f488650416 0xf6c3b88567114e 0x12cc08584210846 0x8c002804f0dd6) (w 0x1d2c47d880703fe 0x42e017882511e2 0x5e60a4814f02f1 0x26d44fc835905d1)) (q (w 0x35ec3dc892104d2 0x1fac12087c301e2 0x38fc10987e70fde 0x6ac272804b00a2) (w 0x8140038157020a 0xa64060405181ca 0x38ec3c78d7b0f4a 0x3440b681751bca)))) (q (q (q (w 0x39c139416d806e 0x1440b684e50056 0x11141ed844d089e 0x15942b1855f0266) (w 0x1324017819f0216 0xdc37586c30966 0x1edc4038023009e 0x1d2c479890711f6)) (q (w 0x209447c8bb111e2 0x140728151040a 0x11bc09d402b83fe 0x1ef43e088170fda) (w 0x1c00080f1033e 0x31ba000c74b006e 0x11bc6f688a30e2e 0x65c65a84e501a6))) (q (q (w 0xe42028c74b006e 0x1fec40c879508de 0x940168e250fea 0x1d2c01b80510006) (w 0x1c2c18e40038002 0x25e454f86e1022a 0x26bc4fa8a951422 0xe07282050006)) (q (w 0x32d4069873311cd 0xb47124051806e 0x1fdc1158051004a 0x15942b182cd1d4e) (w 0x141c29680010006 0x2c2c01584cb0a62 0x23ec47988f1100e 0x12cc0118205104a))))) (q (q (q (q (w 0xdc00286eb0d86 0x54407281ff009e 0x13941fd829c8003 0x1b0c259810901b2) (w 0xdc002804f0dd6 0x23ec403883903fe 0x23c43a588f31616 0xc9441288f91762)) (q (w 0xbec73e8e3e8007 0x23ec403800501fe 0xae0ff8325104a 0xd5c3a0824b1a75) (w 0x390c71f81d71022 0x239c15c802b09ca 0xe6421687e70a1e 0xc1bf87870f26))) (q (q (w 0x23cc483804f0d86 0x23ec40388f10e96 0xdc0028325104a 0xae37584b303fe) (w 0x21ec07f8e7d1975 0xac23780cf09ca 0x1437584b301ce 0x3940ff804f006e)) (q (w 0x23c43a588fb100e 0xc9441288f91762 0xae01784c90002 0xcac3a0877d0c89) (w 0x214446c8395044a 0x143c47383990456 0x9fc0eb877118de 0xc65a80d31962)))) (q (q (q (w 0xac60d84e508de 0x13c37586c30966 0x5440ff8037000a 0x23cc48388fb1072) (w 0xc9441288f10e96 0xe01784c90002 0x1d0463a83490579 0x10a421589f51d0a)) (q (w 0xc31489af0c5e 0x7fc002804f0d86 0x241c0a880e500ae 0x4192882511e6) (w 0x19ac61840038992 0xae1d3876b077e 0x2f2c1bf822b02f9 0x15742b080d9085a))) (q (q (w 0x2a944bf802b1586 0x12cc0018ab113fa 0xdc00286eb0d86 0x15c0ff804f0aa2) (w 0x1d2c47d88071072 0x209447c8bb111e2 0xe0178001064a 0xf3c432820b02d5)) (q (w 0x229c45488ad0fd2 0xb6017874b0ace 0xf6c01687710671 0x12cc00184210846) (w 0x1402786eb0d86 0x54402b81ff006e 0x23ec403883911e2 0xe0008325104a)))))) (q (q (q (q (q (w 0xaf41e1828706b1 0xefa017c76b005b 0x26d4017895d06de 0xac43708b9a80a3) (w 0x27d47348a950e82 0x241c47886290c5e 0xe0c02840cf91e6 0x1724073805184fe)) (q (w 0x23ec41c8551006e 0x33c2af85630aca 0x394264804f01ba 0xc08384e50d86) (w 0xc9441288f10e96 0x54425986eb0002 0x372085c1ff000a 0x13c0a880030efa))) (q (q (w 0xe0ff80050002 0x14001810b13f1 0xac561400383fe 0x27f4015caa512fe) (w 0x154401b8c6f0a5a 0x214105410b8a0e 0x218407380eb045a 0x10b45e58d1d0fe2)) (q (w 0x201c01b80050dd6 0x2ec4478874b11f6 0x2c2c265850711f2 0x1b0c259882511e6) (w 0x162209dc1ff009e 0xec12f80950556 0x20f40b482e9027e 0x27f43708cfb1a6a)))) (q (q (q (w 0x4ec221852f12b6 0x42c3b88a9b12fe 0x15c0ff8005009e 0x132c28e815101ca) (w 0x20944798b0b0006 0x1b0c2598001064a 0x27e44da8b1e8077 0x306c68b82970efa)) (q (w 0x54401b80050a62 0x2c2c26588fb100e 0x105c2b086c311e6 0x23e45d8846d0006) (w 0x13c01d846f09ca 0x2094478874b03fe 0x12cc3758001064a 0x42c14589fc8217))) (q (q (w 0x1401d84210ac2 0x141c0a88057006e 0x23cc58580030996 0x12cc0008325104a) (w 0xee0ff804f0d86 0x89a028c0e500a1 0x127c20f410b8e36 0x27e209dc0251a2e)) (q (w 0x4ec078877d00a2 0x75c6f6810b1022 0x8ac440819103b6 0x3a9c4f388170f7e) (w 0x37427285310a5a 0xec08385650ac6 0x154401b80050dd6 0x23ec403883902a2))))) (q (q (q (q (w 0x23e45d888f10e96 0x2c2c00184cb0a0e 0x4192882511e6 0x7fc02786c30966) (w 0x14c434689528077 0x2ac4028c2b10dc2 0xec4fa8e69152a 0x23c458580030996)) (q (w 0x4192882511e6 0x1437586c30966 0x6f2000c05703fe 0xa5c106400383fe) (w 0xee17483bb0356 0x2aec0c782a10181 0xf6c22780a30f4a 0x10b41348e3f088a))) (q (q (w 0x30c43d687e70996 0x32d43c3863506fe 0x23144b5803b02b2 0x2b0c0ee83a71962) (w 0x8c55889fd12fe 0x2c2c3a58b6f0efe 0x23c441c88070f6e 0xc41288fb11e6)) (q (w 0x15642aa85570aa6 0x13c37586c30966 0x15c0ff8037000a 0x322a001c00101ca) (w 0xb7c3b88a91032a 0x2a0c4f78a0b0582 0x7fc0028033064a 0x22240ad403b8006)))) (q (q (q (w 0x201c54b83c3052e 0x39465e882511f6 0x65c27240c18efa 0x30601d80c081bb) (w 0x4ee3b58293030d 0x25944ff81150766 0x154400280c113c6 0x42df81ff009e)) (q (w 0x54610787a28183 0x56e16087070742 0x27e40b6c8f5142a 0x30409983db0efa) (w 0x13c01b80050dd6 0xc00085bf03fe 0x23c43a588fb100e 0x14c426588f91762))) (q (q (w 0xec41288f31616 0x3063b886c30966 0x286c4ae836f19cd 0x5d624e802e8267) (w 0xd7c3708d350266 0xf0c35a8bf68267 0x27fc38383a10452 0x3043b8813313c6)) (q (w 0x7fc0278551000a 0x30600085bf01ca 0x159a0bec551063d 0x5f423783f9053a) (w 0x1dc40ac88a70006 0x32d429884cb009e 0x1401b880712d6 0x1d2c5b788c503fe))))))))) (q (q (q (q (q (q (q (w 0x40ee8cb111e2 0x1bac06088fb1072 0xec41288f31616 0x9ba0acc6c30966) (w 0x113c0b781770176 0xbfc64384e5088a 0x13c25981070202 0x23e45d887b70fae)) (q (w 0xdc403896b196a 0x2dbc46281ff000a 0x77465888f10e96 0x1bac41288fb1072) (w 0x3fc64388f48177 0x19405d8159025a 0x14c43b88e3f0996 0x25ac3c38cb50fce))) (q (q (w 0x3040ee8cb1118a 0x1437586c30966 0x407281ff006e 0x23ec40388390006) (w 0x2dbc3a588f31616 0x2ee01d882511e2 0x39a454a8051019d 0x209447880bb13ea)) (q (w 0x1bac36184b30076 0xee07281ff000a 0x13f407f8c8714b1 0x1f9c71f8065025a) (w 0x32c44b588c50f0e 0x20e4403874b16de 0x77441288fb11e2 0xec0118a8f064a)))) (q (q (q (w 0x12cc07280010006 0x7fc01b80050dd6 0x37ec412400180ae 0xee3bf8d1a8007) (w 0x3ec07a8e751281 0x14609980a701f2 0x29c2b580131489 0x1444f189ff127e)) (q (w 0x2c2c2678c930a3a 0xec6fd882511e6 0x154400286c30966 0x14600081ff009e) (w 0xdbc1d38dc70429 0x2c8447a8b150062 0x4b4032841d1a0e 0xdb4157405789a2))) (q (q (w 0x135414a83bf015a 0x257401083a7167a 0x3ec07a894d126e 0x3fc081805701f2) (w 0x31bc237846d09ca 0xdc00286eb01b2 0x23c43a588fb100e 0x143426888f91762)) (q (w 0x34d43bf852d009e 0x133c28e8e730dc2 0x324c0ff84b30d86 0xc9441288f31616) (w 0x25e202bc00100a2 0x15c55a89530a16 0x1b8469a804f0aa2 0x1b0c267851d1ce6))))) (q (q (q (q (w 0x2c2c64981ff0966 0x144192882511e6 0x5cc13f40578002 0x37b2053c2bb048a) (w 0x12cc06c808b1cbe 0xdc002804f0dd6 0x1d2c47d880703fe 0x209447c8bb111e2)) (q (w 0x3e40ba40ad864a 0x29c0568ab512a6 0x15c083856309ca 0x1bac73986e11a6a) (w 0x23ec41c88f90aa2 0x143426888f10e96 0x147464981ff009e 0x23cc58584cf0a5a))) (q (q (w 0x1b0c0288325104a 0x239202bc0010966 0x2940a0813d002a 0x248c59e8183094e) (w 0xe9c272806b01fe 0x2594234846f1976 0xdc37584b318de 0x23c43a5804f0aa2)) (q (w 0xc9441288f91762 0x144ff89f513de 0x29c08040a583fe 0x13f44f483e1014a) (w 0x27bc4fa893f0b1e 0x324c28e852d00ae 0x2ec426784d10a1a 0x20e44038b0b0e96)))) (q (q (q (w 0x23ec47988f111f2 0x1dfc0288325104a 0x1437586c30966 0x7fc0278551006e) (w 0x22401440518002 0x12cc0288023064a 0x7fc002804f0d86 0x1b8434640518002)) (q (w 0x2263b8805080af 0x155c04480290045 0x14027800100a2 0x31c445f400183fe) (w 0x13941368a128047 0x27c0ef810502f2 0x31bc59388610f1e 0xefa014c6eb1796))) (q (q (w 0xd3c014855f197a 0x14601b834906ae 0x2af438a82291429 0x1e3c0ab85a30e82) (w 0x201c01b86eb1796 0x1d2c4af890711f6 0x23cc58584cb11e2 0x1b0c2598dfb104a)) (q (w 0x13c2a880011516 0x386406e408983fe 0x5b42d185bf02ae 0x2242af850f0e82) (w 0x39c01b86eb00a2 0x23ec103880701d6 0x2dbc3a5895f120e 0x132c4fc847b11e2)))))) (q (q (q (q (q (w 0x37ec41288f31616 0x1dc454586c30966 0x13c000877f0efa 0x84a028c1ff000a) (w 0x1340248cbd1a96 0x11bc2b184e5032e 0x23c4403874b00a2 0x2a2c6fd882511f6)) (q (w 0x3ac3bf87710efa 0x7fc02786eb0966 0xc545404985a6 0x1dfc585877d11e6) (w 0x1b0c2598049099e 0x14c4169400383fe 0x12f40b140038006 0x3e41b782e91826))) (q (q (w 0x38ac00140498b36 0x167419587408007 0x1574428816b072a 0x37b470b855f0a1e) (w 0x32c413f81d703ba 0xc9401b86eb000e 0x23ec403883911e2 0x11ec267895f120e)) (q (w 0x17fc4798b0b0996 0x1b0c25980010006 0x1360ff804f08de 0xbfc0d787350425) (w 0x76c0ab804b0572 0x3c465a87bf132a 0xf9c60d84e5009a 0x1b0c25984cf0996)))) (q (q (q (w 0x7fc01b80050dd6 0x23ec4038839064a 0x23c43a588f31616 0x13600080030bfe) (w 0x28dc593838518dd 0x27e464b895680a3 0x142cd851d0efa 0x136000804d03fe)) (q (w 0x9c440681d709d1 0x1674321810b0113 0x23ec40388f1064a 0x27e01b878f0bfe) (w 0x23ec40383250111 0x22601b878f0bfe 0x22434883570e81 0x55c04f8d7b0b4e))) (q (q (w 0x23ec40383250dd6 0x1d2c4798907159e 0x27e2044c5ff11e2 0x1df41a4809f85d2) (w 0x145e5850f0e82 0x241c2d181ab01ca 0xdc3c7804f12be 0x2fcc07380eb0112)) (q (w 0x23cc585847b0996 0x7fc02685310bfe 0xc00084b30d86 0xc04136867a814b) (w 0x14c419287410d2a 0x27a053c1d70d86 0x53c0aa826f1242 0x139407f80a70692))))) (q (q (q (q (w 0x294237846d08ee 0x143c7880d03ae 0x20e4192804f006e 0x1d2c47d87b7100e) (w 0x42c0d781ab01ca 0x168c37588f10b42 0x2fcc07380eb0112 0x2c2c26581ff08f6)) (q (w 0x241c02685310966 0x400185ff11e6 0x157c66d409f8d86 0x84c3bf8ced0052) (w 0x1a54237804b0e82 0x26540ed84e505fe 0x42c3b8809f0212 0x2240d785a10b46))) (q (q (w 0x11ec26580e701d6 0x12cc026853117e6 0xdc02786eb0d86 0x201c41c832503fe) (w 0x241c58588fb040e 0x2dbc3a588f312be 0x400185ff11e2 0x1d040728e128053)) (q (w 0x1244a9853117e6 0x18bc4fa8ceb0356 0x1b0c25980290c52 0x2b3c58581ff000a) (w 0xc2ff88f3120e 0xdc449c40038002 0x311c657815d0053 0x11c44f74049997a)))) (q (q (q (w 0xcc0418a8f1346 0x166c0ff8005009e 0x1ea026c0030002 0x15442ac85570092) (w 0x20e0b883308093 0x94424d806d0429 0x6bc4758d451326 0x31cc0ec8e510146)) (q (w 0x64c43b875b0e3e 0x1ec43f288810b26 0x10b440b8ded0f4e 0x20c2b2855d1796) (w 0x344272846f0092 0x133c07280e701a6 0x2c2c567874b16de 0x23cc47888070f6e))) (q (q (w 0x1c026882511f6 0x1437586c30966 0x7fc0278551006e 0xf7c1f380030b36) (w 0x352024c00107ca 0x1e3c0ae81570356 0x15642ab8de7188e 0x391a036c551006e)) (q (w 0x2a92041cc471cee 0x39dc09c8a190616 0x27e0ae89fc8113 0x77c0d5807b0112) (w 0x157c5e5878f02ae 0x154401b80830ac6 0x12a203dc6eb00da 0x39dc50c817f022a))))))) (q (q (q (q (q (q (w 0x77c0d582091ca6 0x15845e5878f02ae 0x1ec3a885650aba 0xf9c1f2804900da) (w 0x1402786eb09b2 0x42cd81ff006e 0x1d2c47d88070006 0x133c07288f116de)) (q (w 0x13441288f31616 0x2c2c26584b30d86 0x12cc026882511e6 0x388411140498d86) (w 0x2042026c0070206 0xbfc0d78a1304da 0x55c0ef84e50572 0x1e3c084899503b6))) (q (q (w 0x379c4118861009a 0xc9437585550aa6 0x1d2c47d88071072 0x1362ff88f116de) (w 0x27f2036ccfb077d 0x1574036808382be 0xe0c2378ded0abe 0x9fc07384e503ba)) (q (w 0x12cc00381031962 0xc942a880370dd6 0x2fc7208e00800f 0x1bac2c9896903ba) (w 0x11c2036cb6f064a 0x39b401540899a62 0x1b0c259806d0106 0x23c42cd855103fe)))) (q (q (q (w 0xae2ff88fb1072 0xac2b1855f1795 0x28e1f28037109a 0x1eec2af884b0055) (w 0x11bc509826d00a2 0x139415c82ff035e 0x26540ed815703be 0x28c430878f0212)) (q (w 0x2dbc40383250dd6 0xdc1f3804d000e 0x133c23d84cb07ca 0x12cc36188f31616) (w 0x23ec41c88f10e96 0xc02480010bfe 0xae0ff804f000a 0xbfc0d7838b1ac5))) (q (q (w 0x26540ed81570572 0x2f2c3c7804d8212 0x1c015855d0ac2 0x11ec26583e707ca) (w 0x201c585874b099e 0x23ec47988f11072 0x12cc02483250bfe 0x1402786eb0d86)) (q (w 0xc00081ff006e 0x311c59a815c800f 0x15442ac85570a52 0x3ac03d402b8a3a) (w 0x14bc26880e501ce 0x2dbc04f8b351c9a 0x23c44038b0b0e96 0x37ec41288fb11e6))))) (q (q (q (q (w 0x154436184b30c92 0xc003802b0a3a 0x13c00280010b36 0x38b402c402b83fe) (w 0xc540d2840e8093 0x4541cf86b7077e 0x1244fe89e312ca 0x1544002802b0aca)) (q (w 0x42cd81ff009e 0xae003851d0006 0x21440368b350105 0x15542ab85291332) (w 0x1436184b30ab2 0xc2cd8551006e 0x7fc02780070a3a 0x17fc47d883911e2))) (q (q (w 0x1342024c0010056 0x30441fd8051845a 0x158c27284fd14b2 0x14bc716828b020e) (w 0x1bac36184b3166a 0x13c283859b006e 0x23c43a588f31616 0x1924000802b0bfe)) (q (w 0xc003851d0092 0x26b202cc1ff000a 0x394116893f06ee 0x2e441c98c530ac6) (w 0x27fc27e89e9018a 0x1bac361805913fa 0x166c0278551006e 0x23c45b788f31616)))) (q (q (q (w 0xac2ff88f91762 0x147402486490002 0x7fc0028003000e 0x1344026822c80b3) (w 0x325c4ad852f1c9a 0x1bac36184b3151e 0x1474001859b006e 0x201c41c8325000e)) (q (w 0x1d2c4798b0b11f6 0x401585ff11e2 0x12402780590ac2 0x42cd8e2d03fe) (w 0x1360ff80070a3a 0x32c468e82031a11 0x107c6298085045a 0x12244f48b910726))) (q (q (w 0x1344f7858f09fa 0xdc00286eb0d86 0x1474001859b0aa2 0x20e419280070a0e) (w 0x23cc5678b0b11f6 0xac2ff88f91762 0x1642b080490002 0x22d2003c1ff009e)) (q (w 0x26bc238402b803e 0x144fa80010b36 0xc0038ab103fe 0xe1ac83be8003) (w 0x161df82a51861 0x36a003c3610b0d 0x1cb42c34049825e 0x5d2026c2290786)))))) (q (q (q (q (q (w 0xe9c017404f930a 0x12017c97b136a 0x1df44bf8c77074e 0xbe027802f000b) (w 0xe9c26a8007077d 0x14003c97b136a 0x2c2c47988250072 0x12cc01780e5099e)) (q (w 0x162a880010d86 0xbe15983231329 0x26d4076850b12ad 0xce202cc9f912f6) (w 0x23cc585847b0efa 0x3b45fd833080db 0x164036877d13fa 0x154437586c30966))) (q (q (w 0x1102036ccdd000a 0x25ec4da8a150e0e 0x32f41e182a50552 0x1bac36189f917f6) (w 0x1ee00088250072 0x45408f86f31679 0x135450c876b055a 0x25fc5478bfb074e)) (q (w 0xe403d877d13fa 0x133c58588f3104a 0x12cc0028cdd00da 0x154400086eb0d86) (w 0x11bc2368416800b 0x20e0178ba680db 0x21e2002c00516b9 0x2094479804f1616)))) (q (q (q (w 0x436184b30072 0x4c00c88b4810b 0x28e1b68200813f 0xefa052c3c3078a) (w 0xaa41ac80a78402 0x26d4052c0a5054a 0x2ee4de80a4815b 0x21604280ad0efa)) (q (w 0x2e9c2b5802f1389 0x133c652842d127a 0x20944798b0b12be 0xe44c289df1386) (w 0xdc00086c30966 0xf141b982008183 0xe841e140c58786 0x2c2c4798de2819f))) (q (q (w 0x3b423d823501a3 0x34e36189f914aa 0x11ea06acaf7190d 0x36644e80d181a2) (w 0x13f43be84b301a5 0xe8402640d39a36 0x26d45fd8a15009b 0x36e37586c313f2)) (q (w 0x133c585877d11e6 0x154436184b301a6 0x34452c40d38ab2 0x1b0c07684fd0662) (w 0xaa41c040d1951e 0x51c1e183bf0e5a 0x286419883a10452 0x133c58588f317f6))))) (q (q (w 0x12cc06989fd01a2 0x21406086eb0d86 0x15642b1855f0aa2 0x2e045614005800a) (w 0x160028b5c810b 0x802060c1e906b1 0x3461df83c50552 0x353a069cad712c5)) (w 0x8043b440dd8002 0x68c1f889a681d7 0x15440728175034e 0x1e3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,544992735355641897),(1,104465752768674),(2,41873237750448439985602837078138871893),(3,1148517422124105758),(4,9335178535359395365021),(5,1032480380512733986576573022258),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,77075588789000661973893174),(20,139104798671029),(21,76170370343991457789018236),(22,9408915942368565543060),(23,113945723002602888676941831),(25,15099961385),(26,1044931881915957381),(27,67),(28,11274756136),(29,15033409657),(31,9335079442970970595496),(33,1049447026616762533),(36,1072080858845255452864521863187),(38,1148539963052466338),(39,9408839376226225389608),(40,462803294968580892117430001136235794636806),(42,1148522920622260386),(43,125906229543069),(44,77077212165510848210780181),(45,1035941177416278159),(48,9408961004756541432034),(54,12101532538946816909380),(61,511827053494597721752805723829674720272414),(64,139654620700759),(65,67964428052532187461911432768348659733),(66,139654889193593),(67,1022574140041488761575499587639),(68,9335151504963055034536),(69,2150158273491421285300415744196626),(70,1148553157191991440),(72,8117490733720443977873),(77,9187550532977523703905),(78,9076870067985173766183),(79,138549405040764),(80,31240913386209442337579711619850496613808230096917),(81,1148522921024987298),(82,140199880630434),(83,140200350417058),(86,140199880630384),(87,16980099253),(88,3434472667045966905915179945566127485301743622),(90,9408663735841026490518),(92,12839492374438441771036),(93,1148556455592665212),(94,3813588059840121228647103964961694275439157269),(95,68627683121562325692540198312999313446),(96,6973693518111164391586),(98,140199545028765),(99,860283745827127432),(100,92367500550184),(101,136900472651816),(103,17114259632),(104,140200350392482),(105,6287962972740997606696658781249576),(106,12581143376865792696342),(108,18270398603449062599047655611423439658553820241973),(109,62478888366039762542573032798698528853),(110,9297915684414445772885),(111,1107986125593895081),(113,2109625640725028683870277619466262),(117,9408965512753543741602),(120,1148517417493454869),(145,968374537145360519),(146,99135754491495030840434705),(152,9408965505607322230962),(154,886400735498763035595321565225),(155,10404369016175280226331),(156,815247201072742524),(157,9408875427564709208214),(161,17114300575),(162,981886983952621719),(165,138553498476640),(168,9076834016645281628328),(171,56830500705233119013845760232084766727),(173,1148544361099075752),(176,1040432131183132807),(179,544759510679549846363074347148),(189,19608019637851744244579809760379093014),(192,2393611563733162671962800928317460),(196,1144053403506163764),(204,16979828785),(205,8781695141208258961583),(206,140204713033911),(208,93094261502034655320621092),(212,125906632220841),(221,10773348923201055662084),(228,1540159),(231,76473302878739515617616004),(232,73752887527039391577047172),(233,1026919682631049348),(241,32702415020820246538968495897277609186466591842308),(242,10847144907794660253702),(243,140204712902839),(250,93998336402091954316001318),(251,127005875388591),(253,609136625549358428175966994566),(254,1035923583082487942),(256,140200551743650),(259,3547423),(263,135252212596911),(276,140204511576247),(279,37480611392548597035008028),(284,77076031587433920668647574),(285,9003038032051945513128),(286,102266259734690),(287,9408979013656820613174),(290,1062178850868946647605405974547),(292,105014904504479),(294,9408978987815210918053),(295,69277554925622),(305,1067474069576982676),(306,1040433780048076967),(309,89465565527763906139070502),(313,567522280646033436),(314,140202833535135),(319,93696104843582412694151187),(329,16040902799),(330,99516675252369),(341,102266460979345),(346,103367511400510442147602451),(350,1148521271220519060),(360,1040435979809554582),(366,136905774579798),(367,125906229543045),(370,16040575151),(372,103366241058964),(377,1144050653183541361),(383,11437260579666835849238),(387,11437841544018766643222),(389,140203236188335),(390,124807187701924),(391,135252682399907),(392,1116992775226073129),(393,136354542321748),(394,104465886920854),(408,1134976383651856412),(409,9408915964911037284464),(410,96767896182941),(411,1139514621251829917),(418,9076897086833086128283),(419,851279847053607069),(422,76171329691790631067287748),(428,103915996954786),(435,103915527094429),(436,1139514621721690274),(437,1148557008569802914),(444,3481969),(445,139100369068205),(446,100617126428829),(447,1842008532686258180),(457,99135754523020228232028167),(460,224307217989731),(468,105015844151461),(469,103364965949585),(471,999899734335545494),(472,1139511323186798761),(483,136905708339429),(488,887298196832829572),(489,963883583378350214),(490,5071211541165059919798140304507026),(491,16913375373),(494,107598567378292547061915721),(500,487333532955966191557898434356806246760452),(503,954875284611965060),(516,139654017433774),(517,96768567296159),(519,139100905914530),(522,9335047906772287815708),(524,1491011),(531,3992255361775851520971020051186065608769183785),(534,15053020595190753755202),(536,923326993851793540),(538,1032498818955718821412696924233),(539,932334193106534532),(541,99135754491495030974652433),(542,986377388634980484),(543,886400735498763035596462563379),(544,77078097798411661318832287),(548,104465752670353),(568,1139536062198382754),(569,103366375260305),(570,140200350335121),(573,12544240884268099321929),(574,76473561092628549555568802),(588,109957673000977),(592,140204712583330),(593,309517654471344368206515503124),(594,126451958227017),(598,123159329702032),(599,125906229469331),(606,103366240985236),(609,1139531116677685405),(610,130307430383788),(614,1531274456545656852),(617,1393962652311383053320290390642009411860971540),(618,17114202271),(624,1540282755446259734),(627,139104060407996),(644,89071113445521),(645,1148539961643098269),(648,139100503163025),(650,9002871398865464369329),(652,255046176938135870873455444041),(653,254448167103716382031002800743234079864443484514885653),(665,103366576586897),(670,119989097627488584571437060),(678,1135030266232471708),(679,1040457421293019305),(685,1144031963700273247),(693,140200014790813),(697,1116994974048518160),(703,12618036868861838139414),(707,102266461036706),(710,855771350442295391),(712,96768701513885),(714,1148557009912430780),(716,138554371571901),(728,69125028401890842965857731919995355209),(731,1062977070777794724),(737,65802789664402505853083674569641082916),(746,31133566489239492302766102),(747,7221300422609028972431230869250068),(748,9408911461862038323398),(784,1139511323186765957),(793,93094261502034655320621076),(795,93091900318794869966807076),(800,107599010100150317097787465),(804,8265132206217455468596),(807,73753035317191154129543332),(809,1121500773102297238),(817,13503521126143398363182),(823,131407076245678),(824,1121531005711491109),(827,762606126775057607192802918405),(838,134152566751389),(839,732891031327367257607480066056),(846,129359564235807841105625138),(859,12282355862),(881,117110136520868),(883,103367843595028905834700873),(884,36574286151893924671037481),(887,6024190124117173855499940625031209),(889,131401304367238),(895,136905640345652),(933,3383639),(934,76473782561661418051346605),(935,103669558451025407067627590),(946,6937351638406536455566913639358486),(949,140203706269886),(950,8486322015906839584791),(963,1751936540138848260),(964,1121496924677243028),(965,1769950938648330244),(966,1121500773102297223),(967,1787965337157812228),(969,1823994134176776196),(971,126034501659974905484714052),(972,3514711),(973,2810167),(974,255044061059611542803102113814),(975,3383607),(976,3547445),(986,3514641),(996,139104663568468),(997,13171430182774224076873),(1002,3350811),(1004,12654934852911363571720),(1005,1032478869355459468289500438581),(1006,109959283810345),(1019,3252519),(1025,3481897),(1027,3547433),(1030,1783483730447679532),(1032,1819512527466643500),(1042,13872496536164938457144),(1044,2531625),(1047,2353017033360195295243216618029064),(1048,2548009),(1052,3547447),(1053,1148555360644874430),(1054,120958427046042),(1065,1121499673590669445),(1068,2353017036080536666313911580565512),(1076,756685010740740136),(1080,345762445940926792379030900379508436942870),(1081,1135043454063018097),(1083,126035018231867610875183154),(1085,247610980104290664207699984388),(1087,15053110685878018850874),(1093,103065538357668497993728060),(1095,309515538334606165947242061853),(1097,9297978755151536250903),(1100,138555109138552),(1109,981901280825409620),(1114,1134987379439861884),(1116,1144034165945630846),(1117,80273342496880),(1118,963850593599782998),(1120,1035908187637710950),(1123,36573843389496063554945046),(1126,19608344260406572546786495825784938534),(1128,3481959),(1129,1031427681311695017),(1130,107598382910851808959569961),(1135,1008886589873487968),(1137,99136086627470547662479430),(1139,124826092412252981700476978),(1141,4464598511229094789156),(1143,1117012568181407864),(1146,139646433230920),(1150,1116993323036344440),(1151,8560329705973257527465),(1152,103669742742809814099181590),(1153,9335178535360200933549),(1154,9335178535359596953804),(1156,574473093641759578005508784260),(1157,314471832406338143370275766292),(1158,20771479603946580317128939724305834004),(1160,3383679),(1161,93696437038111870624899103),(1165,711654512695975969),(1166,631419243840446821342454792354),(1167,1148557009576632508),(1168,14610330271413866733609),(1171,900799097895395409),(1180,1139546510713127093),(1185,77078356169943726322843768),(1194,881448370657337257603008897060),(1200,711649014467035166),(1205,89464347826474012186419205),(1208,138546787590241),(1217,36573474445607390108893204),(1219,127555094257828),(1221,124825649627337670324174870),(1223,125358553636981),(1224,59155777881102248614636357660047024196),(1228,123314344747336099095494722),(1232,1035937876733272169),(1234,567647482688692376538747111976438147227685),(1236,344385862291037537726037352149511886512169),(1238,9335079442970970398868),(1240,8486403092793753395252),(1241,136905574121655),(1243,2109625644956638050465994297081897),(1245,124825059254940277282226198),(1247,3791270980257251462960290220463081835398078470),(1251,2109620692288900960889202582781972),(1252,8052963399303364416785811996065796),(1260,118210252169382),(1266,139654017433777),(1267,122407650373614628820762655),(1275,119989023840511190087385094),(1280,1148557008100057247),(1281,9371972920119111884869),(1295,140200484135007),(1297,9002835366219214913669),(1299,136354877857879),(1301,1144039658134380649),(1303,886400735498763035597200875593),(1304,125357748330601),(1305,886400735498763035597402202185),(1306,139654620749944),(1310,99136086640974748803473425),(1312,126451958227045),(1331,1148557008301383839),(1348,123615875086332472095555588),(1365,93998262389909286474367012),(1378,12618036868861838114889),(1379,12618036870511105556559),(1380,2109625640725028670359478737354774),(1381,12618104422856248696854),(1383,3416421),(1384,1540282755446104086),(1385,292188911588520833979833827348),(1386,93696104730989123407880214),(1387,93694961032856553415680031),(1388,139104933036264),(1389,1148557009039884501),(1390,12544308438262644121620),(1391,63140865368410444705342629295335899156),(1392,99136086640974748669059080),(1394,12617964806318856790047),(1396,134702322122872),(1398,108203214782563847118823494),(1399,8053751880),(1400,16710893640),(1401,8053850184),(1402,1148557009576755388),(1403,2810197),(1404,1148505326489878670),(1405,140204712886453),(1406,6443139144),(1407,1148555360644874399),(1408,314470925933311840535187865622),(1409,93091014622876103306788905),(1410,140200014823574),(1413,3416405),(1414,1967626492090101650069814245589012),(1415,11363739315200122454036),(1417,968378385771675798),(1418,86867861635102),(1419,1148557009576886460),(1420,8412724170455587283040),(1421,59488916131983744046680402108340305926),(1422,98964100153396),(1425,1116974629257904180),(1426,81921133150260),(1428,139104663568436),(1429,881448370657337264749968695332),(1431,139104999932085),(1432,1148534465023868958),(1433,3088693),(1436,855784545856962695),(1438,1148541610709139598),(1440,17114300599),(1441,9408970012502665863330),(1442,139100368945300),(1445,3416373),(1446,1116972980930379896),(1447,2793781),(1448,103065206019002957306298388),(1449,2352969988615760595349256127414292),(1450,8053768264),(1451,125352446599209),(1452,2924885),(1453,2353017036080758018233946767392788),(1454,17047715961),(1455,855784546259771542),(1457,3514709),(1458,210474592166826171374978236436),(1459,140204444647656),(1460,127554691555464),(1461,139102986403949),(1462,3088725),(1463,3383655),(1464,1148518522240155798),(1465,1148557008301629628),(1466,139104060407987),(1467,36572293687334791498874900),(1468,9335097462319832473764),(1469,16979984541),(1470,67103426624814251014062222),(1471,93091568128783305247465492),(1472,139646433468537),(1473,1148557009711120606),(1474,262468981064678267941168398340),(1475,139104060465309),(1477,9298226493818341236872),(1478,99135754586077220420763656),(1479,136904768413877),(1480,8412616116498780954676),(1481,12618144956902162448454),(1482,2793801),(1483,12581147876616525365316),(1484,76473561146694288360972484),(1486,93696104730989123407880230),(1487,732891939054749636707565772838),(1488,732894659137843769623208861734),(1489,17614096571487847391846150224063021060),(1490,12544222866021097578525),(1491,15089819494550180372486),(1493,12617996332616766767159),(1494,1148555905367113890),(1495,103669742715787666243502102),(1496,3514697),(1497,2695465),(1500,140204712829085),(1501,136905708339381),(1502,77078282265861195648344226),(1503,139654017376430),(1504,1098981675453816996),(1505,130870057148278909912268808),(1506,2353026940507877404993407586697224),(1507,99136086609449551411879944),(1508,125351372595241),(1509,14610298737421724516418),(1510,9408965512751396298927),(1512,1040432131183288470),(1513,1098977826827509908),(1514,3481929),(1515,12138480064792407605268),(1516,13208332683068834390054),(1517,102762974748764479068676164),(1518,6896643234174050055772321172045844),(1519,215426352397754669868924583958),(1520,102763306875734995457712201),(1521,1148557009711120574),(1522,139646433468513),(1523,136905574113509),(1524,136905574121703),(1525,17046675553),(1526,139654687866976),(1527,38386973832974677473402909),(1528,314463067140644518311135330335),(1529,12544348966810663755796),(1530,9933226007),(1532,1148555360443285679),(1533,113643491687329514817773621),(1535,7748766872050519959116362566647870),(1536,1139536065151082644),(1538,102763306875727298473205780),(1539,626473226745188906012513837234),(1542,841875698208940199251429441604),(1544,9298185943824139460677),(1546,963880278937100359),(1548,1121523316177813670),(1550,12282364079),(1551,131404391579792),(1553,9076843046387410083975),(1554,881516070503235676836121051156),(1556,9372062948129113825311),(1557,2810153),(1558,103669226170917107970375688),(1559,12282355857),(1560,103915996954748),(1562,1148555360443572383),(1563,9003074083391569952837),(1564,12544240880419607183380),(1566,2941269),(1567,9003002017000365129797),(1568,2028486098790218399601680219283477),(1569,1022574139598789428403421913126),(1570,12654934849062871531528),(1572,287233222348656069942127542292),(1573,756671264898752552),(1574,103065206253218178899132484),(1575,819742001116930071),(1576,119860593524848),(1578,9371765743541136334889),(1579,8412535051706494820393),(1580,3481957),(1581,12752117927),(1582,12618577314011262107670),(1584,139646433435745),(1587,15906341037),(1588,1067469673342738564),(1589,1697908742404227094),(1591,2555846082366163931527589801771038),(1592,140200014921894),(1596,11812593831),(1597,100064081944630),(1599,9408965512754081022158),(1600,1139531664621674661),(1602,841874186793267153695102640210),(1603,12618036865013211799574),(1604,92367500353576),(1605,140200014946454),(1612,99136086640987943144554504),(1613,1032498818955718821412696924228),(1614,138550545686580),(1618,12544348966810663952413),(1619,1135011022027219100),(1620,130307430523045),(1623,1148557009710989502),(1624,93696104843579114092019731),(1627,1117018059497611305),(1628,1148557008100319422),(1629,6937396204549923920748881704837128),(1630,105011816611870),(1631,631425893744318622573121732728),(1634,1139544860908814523),(1635,140204712845471),(1636,1026918033095172228),(1637,14295171158),(1639,1135043453593198689),(1640,767558489734897463723628347399),(1641,10067443733),(1642,138555109081185),(1643,107599010140684363347304516),(1644,9408965514403348463822),(1646,16912425057),(1647,139654889152609),(1652,117659958976631),(1655,767558489734897463724165423142),(1656,136353804632183),(1657,108203214755541699262603271),(1660,1144037459044016224),(1662,139653010104416),(1663,139100503318676),(1666,139100503318692),(1667,462803294846866626547828058846120799944708),(1673,9408974489713611079710),(1677,123153691910240),(1678,2515281263158786803703400460992540),(1679,981902380337037398),(1681,1148557009174192350),(1682,123153826127968),(1684,77078097870501145153880262),(1685,2941239),(1686,232759024658453856363122958367),(1687,1148555360645005502),(1688,134153036538019),(1689,1130537659036631188),(1690,134152566628380),(1691,108202698242201285109932073),(1692,626473226745166385817568379052),(1694,13171497736768634634308),(1695,767558491468895913001336619015),(1696,136347831435361),(1697,1148544910854865065),(1699,314471832295657678928018063380),(1700,104465885880343),(1706,1026913082138239016),(1707,92367097700392),(1708,1148557009912316094),(1709,2353017036685331608505703947599892),(1710,9408830369026970452008),(1711,136350716928040),(1712,103367622112502831582208031),(1714,1148539963522293935),(1718,1134999472658194472),(1719,959370086871089300),(1720,15200585535083281694728),(1721,5801001907481576369783034735730710),(1723,2353026940507877405000005461770260),(1724,12544240884268099248148),(1726,16710811732),(1728,3088695),(1729,1044931881915957383),(1730,103065206037019005284663316),(1731,19275773543087426240814591453065093140),(1732,15906668685),(1733,9408839381174497566870),(1734,1148548761964232863),(1735,1031427680908943508),(1736,1148548761964372158),(1737,16711024724),(1738,762606126184779812882075762717),(1739,1116979029250982008),(1741,139104060407965),(1742,140204712960173),(1743,19275996696640531701629421660118761508),(1744,2924853),(1745,20273120547284908781218140492195577876),(1746,92918800089233),(1747,1148557009174192318),(1748,1121499673456427156),(1749,14905428604010761609222),(1750,9335097462319832539309),(1751,140204444549301),(1752,9076870067985376010409),(1754,139102516584610),(1755,93091568025198314727579668),(1757,13872496543862660702264),(1758,9003056070092773687460),(1759,2352969988615760613365304105779220),(1760,9335097462319832506541),(1761,89467447095659424043532296),(1762,4990047236500344315685013342699654),(1764,40878466961410820634091620507504132230),(1765,9298059812248247607377),(1767,247607956756593339174915981316),(1768,1121530463204130870),(1769,74961665921338910543364244),(1770,136905774579814),(1771,1008926177124515936),(1772,262470492037476332790507159556),(1773,99135754523024077261185092),(1775,7646760607675248525644175455338518),(1776,762606126775057607192803090452),(1777,13872496542763148828725),(1779,119687567288493311217205314),(1781,732891939054749636707565772808),(1782,2150187984958800258232302042628102),(1783,99135754595085519656919108),(1784,767558491468922935149192454185),(1785,881448370657337264749968433157),(1787,2109620680803662948188856632287240),(1788,103367511432038389123571731),(1789,15100870713),(1790,17614157418716658088526419101206233092),(1794,881444743842984925567394422825),(1796,255044061059611542803102113823),(1797,135802303979684),(1798,255046176864326375480163336233),(1800,17613609726801645310645872814238875652),(1802,139104060448925),(1806,555397317357814419137519592474517829173314),(1807,555397317357814419137704059915254924689474),(1809,1107986125593870486),(1810,49187399129987718734583325122975825926),(1818,16980025520),(1825,247610980067397176060280905734),(1826,8523817067),(1834,15053110685878018875453),(1836,76170739341910684661153820),(1837,98964570316852),(1839,221502997050040155056564727992885249834809685857943558),(1844,15237542093418975084594),(1845,1148553157192073366),(1851,16980025492),(1853,140200014921878),(1856,28318010464897041616727438137292993056726893772804),(1859,2531777676972782361470447016266904513563188129192325849094),(1862,169904271838609987593231077813380501655740694078097564099236036612),(1864,13489799264),(1866,7516979272),(1874,1139514621787815964),(1875,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2c3a580bd0995 0x13f447988f114aa 0x3374545805901b6 0x1bac36184b313f2) (w 0x37407880370aa2 0x2f63c18059800a 0x256a080c77d13f9 0x15443be897f0a16)) (q (w 0x1d2c05084ca8217 0x296447988f11616 0x2a3c19884fd1bc6 0x42c2b1855f0efa) (w 0xdc37586c30966 0x16405e810101da 0x22d2050c00501e2 0x7400980190efa))) (q (q (w 0x16602c80a1017b 0x2860e2898706b1 0x3c647d883915ad 0x29202cc0590109) (w 0x1df454d84af013e 0x1df406d4085815a 0x8a04fc08513fa 0x69c0098019034a)) (q (w 0x21406d4023803a 0x133c58588f30aa2 0x2862042c6c30966 0x8c042877d009a) (w 0x1544375809f17f6 0x1b0c2678b0b11e6 0x37402c8b5d0966 0x3a941df4005800a)))) (q (q (q (w 0x2c2c70e404d997a 0x378c01788f3174e 0x1b7c69a8b4480b3 0x1e3c5d380e71386) (w 0xf942008de7085a 0x132c4ea8aed07ce 0x2c2c5b787030cae 0x23cc4788caf0ed6)) (q (w 0xe44b18825074e 0x437586c30966 0x15542ac80370aa2 0x161a042c0e50aa6) (w 0xba4176824d0586 0x27e36f83711a62 0x135406883650b0d 0x132056c98912ca))) (q (q (w 0x27c05680ed00b2 0x1b0c25980e5010a 0x143928229006e 0x154c2aa85590aa2) (w 0xe4003807a809b 0x2c2c3c188f3104a 0x12cc2ac804d099e 0x1362a880010d86)) (q (w 0x2c2c23d84fd1395 0xe44e8882511e6 0xf0a02cc0010966 0xd94042c2010b0e) (w 0x36206dc0d106ea 0x268c4c4802309fa 0x36c00e80130032 0x36636180e5013e))))) (q (q (q (q (w 0x1b7c1b88d3101a1 0x39e4c480da81bb 0x4065fd802301b5 0x2c2c47980dd01ce) (w 0x13402c80d9099e 0x1437586c30966 0x1660008d56809b 0x50a06cc783000d)) (q (w 0x64010896106ee 0x42e06d801d0026 0x2c2c3c188f300f5 0x364056810b174a) (w 0x14259855900b2 0x150c57a407b8aa2 0x3b449e80ad86ee 0x133c072802d1386))) (q (q (w 0x23cc1008b0b0ed6 0x274441286db1b3a 0x12cc01c898513a6 0x2b206cc0010d86) (w 0x268c4d380210db6 0x36c00e80130032 0x402010c0e701da 0x842678b0b11e6)) (q (w 0x1ec06c80dd01ce 0x1bac36184b3009a 0x161a010c0050aa2 0x2dec1df81650682) (w 0x3b44ae83770a86 0x2a444e080e50312 0x6a43948d38809b 0xa941bd858708fa)))) (q (q (q (w 0x1ee36f83711c6a 0xf141df83970b0d 0x103c2c38c1c815b 0x40605680d986ca) (w 0x1ec4ff8bfb1436 0x1342678b0b11e6 0x27844e08c611522 0x1bac36184b30042)) (q (w 0x169a002c0050002 0x12cc04140218b26 0x47e6798b1a8107 0xaa097c60f1b79) (w 0x792015c0150036 0xfec27241338b8e 0x5662c985a8827b 0x8f438183ad0275))) (q (q (w 0xed46c5413b8882 0x4f209dc13b02bb 0x30f4519415f8212 0x5b62c2800482d7) (w 0x3e441e836f0979 0x24ec052416f8a3a 0x1de03b886882e3 0x449e80f9009d)) (q (w 0x16aa027c5310aa2 0x71409741738c76 0x5bc00241758dc2 0x14298804f02e2) (w 0x14740008d5c809f 0x2bec05d416f800a 0x1428e804f02de 0x2ee0f78b70809f)))))) (q (q (q (q (q (w 0x3441b183730109 0x262400089c3010b 0x13c0028531127e 0x5bc07389fc82df) (w 0x13e02780011386 0x346a0b7c1191671 0x9120b8c0050a4e 0xc43c7827f026e)) (q (w 0xacc04182d909a2 0x1b0c2598323005e 0x1e8441c88f90dd6 0x1f544798b0b11f6) (w 0x5de01184a0826f 0x594047813f0479 0x256a047c33702d2 0x2e9c26841798216))) (q (q (w 0x31bc2b3844b115a 0x4dc450417d8a0e 0x1b0c0be80b9114a 0x2c2c259802f0a0e) (w 0x268c06d40b991e6 0x5b44e88a8f026f 0x2120b8c00102e2 0x5fe1d08707061e)) (q (w 0x25020c4c7e70375 0x6464c689c5010a 0x64e4c2856b1279 0x5fe000819102fe) (w 0xf0c65382a91759 0x6561d080ad0452 0xb2c397817f1276 0x6440c98551009e)))) (q (q (q (w 0x79c198417f8002 0x1544000819102fe 0x105c025817c82ff 0x23cc585806d083e) (w 0x4f20c9c8f91762 0x36c50c4105820a 0x79c4e2413d931a 0x26f40ca419793be)) (q (w 0x65c09e81e7032b 0x51c16585510002 0x140bf8531009e 0x132439e82d682ff) (w 0x67e47d87a10326 0xc1464383891b55 0x67c0838ad713ce 0x163c27e84891396))) (q (q (w 0x160c28e80010dd6 0xacc259802f0646 0x23c43a588fb1072 0x106429686c31bc6) (w 0x14027817f05ea 0x1bca0cfc1710aa2 0x2143b582ad0032 0x25b459e83a709aa)) (q (w 0x1e1c1a98188835f 0xf7c1f080b1161e 0x1e8419181930992 0x11b43618de311f6) (w 0x141c17a841918de 0x6bc4a340b18a5a 0x3fc08184fd0162 0x1bac637846f09ca))))) (q (q (q (q (w 0xbc2c185070002 0x378c478874b0966 0xbd420c852d0d86 0x1544002804f02fe) (w 0xb5a058c19f02e2 0x158c216873d0106 0x106415983230a0e 0x378c47d87a105ea)) (q (w 0x14058852d0d86 0x239a058c04f02fe 0x1e2c43f87f50266 0x134407780e90106) (w 0x13941c483850896 0x41c56b8d1d060a 0x1bac05880b90ac6 0x160c00285070002))) (q (q (w 0x12cc017832302e2 0x20e417a84190566 0x1d2c4798b0b11f6 0x1b0c0bf8de311e2) (w 0x16840dd40b1809e 0x1e1c43f87e711ce 0x5341a8824506fe 0xb5c26880310696)) (q (w 0x2c40768531161e 0x23c447c87a11616 0xacc20c88fb11e6 0xbd46f18323005e) (w 0x1b0c259804f02fe 0x1428380010dd6 0x1b840e28bc0809f 0x4ce0278b808163)))) (q (q (q (w 0x53650d89c10201 0x27820b8cb9709a1 0x4cc5618001029a 0x119404a414d809e) (w 0x2a444e0807a812b 0x2b0c00089e102ff 0x6260b6804f0266 0xe0c0268633077d)) (q (w 0x12aa0c9c2b315ae 0xeac27384fd08ae 0x11a416b83490b1e 0x260405c817d01da) (w 0x20e43d08b0b0326 0xbc15988fb11e6 0x6244ff8de30646 0x2b0c0a6816d1522))) (q (q (w 0x278452189c10266 0x1544002851d009e 0x1600086c30966 0x322a027cd430cdd) (w 0x270c4e288c701fe 0x337205cc0010072 0xe4099c02301b6 0x140a0a6c001118e)) (q (w 0x394096805300ee 0xc541648b0b099e 0x1c1c1d08e6b11e6 0x131c01c89c5104a) (w 0x1b0c38784b309b2 0x160203bc0010b06 0x5b66578be3090a 0x1da02ac0550471))))))) (q (q (q (q (q (q (w 0x1de0a680ff0266 0x26144e284a113bd 0x149c0008133029b 0x27c073407780ee) (w 0x260c19180e519ba 0x2db45d24133918e 0x1c08589f91bc6 0x1e0c099810719ba)) (q (w 0x239a099c6c30966 0x5f61bf85a11caa 0x6264de80a513f9 0x6260c48afb01cd) (w 0x231c083810b19b9 0x149c29481890646 0x1403b81330a3a 0x19dc0be405980b2))) (q (q (w 0x1de26882d905ae 0x3272099c0230149 0x4cc05c80e781ce 0x57400140b98172) (w 0x41c4b1856f074e 0x27444e188c701fe 0xe0008039130a 0x2944da80dd0179)) (q (w 0x6264d180a482fb 0x16405c817d0005 0x2e400180e7000a 0x2632001c059000a) (w 0x2e60d381a516e2 0x12cc1fa808b00a1 0x122028c5230d86 0x5dc5474049856e)))) (q (q (q (w 0x231c1918a0b1a36 0xdd41de40e781fe 0x1541548d1b151e 0x44e889a30742) (w 0x1684746417d81ce 0xc439c852111ce 0x329426784d109be 0x3940c9cb0f05ae)) (q (w 0x1e84585874b151e 0x23cc47880db1ba6 0xc8c1598de311f6 0x131c073817d1416) (w 0x1b0c38784b309b2 0x44e88a290dd6 0x6dc16a40e79346 0x16400280e682fb))) (q (q (w 0x3b413940e78006 0x150400d419f8006 0xaac12c80b302d2 0x4fc0a083c1047a) (w 0x60c3b5848706ce 0x15bc1d38b3d02ba 0x4fe4c28963127a 0x251c4b6856f035d)) (q (w 0x310438c8876835f 0x3a9c265847b0116 0x4fc27e81af07ea 0x3fc083874b09be) (w 0x231c47988f10f1e 0xc8c1598de3005e 0x1bac36184b3033e 0x39401b80050002))))) (q (q (q (q (w 0xc07680ef01d2 0x2fec139419f81ce 0x1b0c0cf8b0b11e6 0x67e00180ed0dd6) (w 0x6460c881770661 0x5e408589bd0109 0x231c07f8107027e 0x3b40cf81910646)) (q (w 0xc002800101ca 0xaa41e1410b81ce 0x285402a813f8742 0x3fc41280390172) (w 0x1df4585898311e6 0x12cc1398ca50a62 0x42c00180050002 0x2c2c3a5819280ab))) (q (q (w 0x23ec47988f10f42 0x15419182b31bc6 0x1437586c30966 0x42c01b800300b2) (w 0x192c326809680ab 0x13c3b34045808a 0xe045d6856d058e 0xe8409f8195194e)) (q (w 0x1c1c011817701a2 0x51c000814d027a 0x373a027c0010322 0x1344018824700ee) (w 0x2c2c58782d7099e 0x23cc47881030f42 0x378c01788c711f6 0x15402783230566)))) (q (q (q (w 0x1bac36184b30216 0xc16580050002 0x59a001c03701ce 0xe5c11e404f81e6) (w 0x2a440018c6080ab 0x5fc5ae40598006 0x27844ff80590b06 0x2b0a03bc0030002)) (q (w 0x286c0568b8101b2 0x44f088c70646 0xc5c040979382 0x2b435b840e8173) (w 0x91c1ef8dce81cf 0x2c3c16b84d10062 0x23ec47987a11616 0xacc6f1802f0206))) (q (q (w 0x1340738a1b0646 0x3fc47a80b91586 0x1dc02c8583012e 0x278400286c30966) (w 0xc4e08a430002 0xc00080c88007 0x68c68289bc800b 0x1663b88002809b)) (q (w 0x88203bc07b16b9 0x7140d4861b0b0e 0x2e61548248812f 0x102a085c3bf078a) (w 0x42c1ba83650b0e 0x1561ce8054827b 0xa0a6c3b102de 0x2d14547416f8ef2)))))) (q (q (q (q (q (w 0x1de17481a300ee 0x16403b837116b9 0x140b780030ea2 0x5bc692800280ef) (w 0x1b7c698807a82df 0xc3a8816f16ba 0x7ac038821882df 0xb8c4de88b50b0e)) (q (w 0x5bc1b883611862 0x1dc07a80fb00b2 0x2c2c6064005800a 0xc0028e5a80b3) (w 0x1de13b81e4800b 0xf8426880250835 0x5e61f08ba282df 0x5fe50584fd1409))) (q (q (w 0x2ec44798b0b02dd 0xe64005416f91f2 0x153c5df8db08017 0x103c1df41918e16) (w 0x137a0c9c3af073e 0xa0cac3f9188a 0x3645ae419f98f6 0x1ddc3a889b5015a)) (q (w 0x74c10d40d98006 0x3640cf41af806a 0x67e3fb8bca81b3 0xc00080d90191) (w 0x5e41bf800a8193 0x252005c3e107be 0x369413181690026 0x105470a8377027a)))) (q (q (q (w 0x13f44a3896d14b2 0x25607284c71ba6 0x105c1bf84470859 0x23e45d8817902de) (w 0xc42d0887a81b3 0x5be26882d90896 0x6de076809513b5 0x1c3c26c80d902de)) (q (w 0xbd420c802f0002 0x1dc44898b0b0f42 0x15842ae87790eee 0x23cc259875310ee) (w 0xc0c26e80ff04fe 0xacc19180030eb2 0x378c47d88390dd6 0x36600286c30192))) (q (q (w 0x2544e584fd13a1 0x132c267817901da 0x9fc18180ff01b2 0x13642ae85610eb2) (w 0xc8c00086eb0e1e 0x1064259802f0566 0x244c4798b0b05ea 0x1b0c6f188fb1072)) (q (w 0x1de43b880c9000a 0x1dc3b040958006 0xd240be4077973a 0xe2c1c383bf101a) (w 0x21dc03b83990706 0x107c2238d1d0e3a 0x1e2c3fa8cd300ca 0x3bc04184c90f1e))))) (q (q (q (q (w 0x1e8415980010dd6 0x1dc447c8bb11222 0x1441fc86e701fe 0x1d2c5d588f31616) (w 0x40c259802f11e2 0x10641918095118e 0x23ec41c877905ea 0x1400186c31bc6)) (q (w 0xfe400584d10192 0xbc15986eb0dce 0x2c2c17a84190966 0x1d2c5d5800311e6) (w 0x40c3618de311e2 0x141918095118e 0x1de43bb8e950192 0x3a1c0db40518006))) (q (q (w 0x3fc02884cb099e 0x1de404a8bab118e 0x1d2c48987710eee 0x23cc47888391616) (w 0x378c017841911f6 0x32417a83230566 0x12cc26c8003000a 0x437586c30e1e)) (q (w 0x2ac403d8a868007 0x275c4d787710ef2 0xc4fa80010006 0x275c4d780a4800b) (w 0x1455a89f50002 0xa941b340058006 0x146056837d005f 0xacc6f18e6911e1)))) (q (q (q (w 0x14c41aa888a80ef 0x254c1278083994a 0x18bc4d78629010a 0x1bac03b8e45156a) (w 0x44eb80050966 0x26e2000c0030d86 0xe0d189890f12 0x163098dc50bb9)) (q (w 0x388a03bc8fd0169 0xd6204ac2c117a6 0x70c03b40b581be 0x2d3203bc9b9037e) (w 0x3ec07a88fd0176 0x3260bc84d08177 0x61205ac2c10169 0x2c2c06440d98526))) (q (q (w 0x2ee16080ba8193 0x2de20b7c61317d1 0x44c5a6417d8382 0x3945ad410f821e) (w 0x44e17582ed0356 0x2b2a0dbc0650835 0x15d447741bb8e96 0x12cc06a847a837b)) (q (w 0x70e326823c81ab 0x2afa0eccb790479 0xc340ec41df80f6 0x884140836911a6) (w 0x71403e861b043a 0x796081817883b3 0x7ae309866b00c1 0xba20f7cc690b69)))))))) (q (q (q (q (q (q (q (w 0xf12102c0f9068e 0x34c417582c30b0e 0x792104c6d906e2 0x2b1c64384170aa6) (w 0x1be40af83f9158a 0x946fe41e58966 0x2eac20d847b00da 0x23243a58bb116c6)) (q (w 0x16a408181091186 0x164c1fc8d5b0baa 0x1b61ef86cd0966 0x82e48f84c50b29) (w 0x88e3668d3d0b51 0x31a2112c6cd1aed 0x1062dc85b50082 0x89e35586af05de))) (q (q (w 0x8ae20081e11591 0x8b600084ff13f5 0x954002800f03a5 0x1a8c34f821d043e) (w 0x14dc2a0801e846b 0x90662684ca8473 0x2592121c909043d 0x1b4c5b3424595fe)) (q (w 0x1b344c884ca8497 0x11ec57b815e849b 0x245c5ff415f8966 0x137c44b879911a2) (w 0x93e1ff85610cbe 0x44dc80a51469 0x44dc8a8d03be 0x94627f8a8a83bf)))) (q (q (q (w 0x9443b9813317d9 0x2a3c1b880ac8267 0x2862129c4ff1346 0x94c4c68a0b00f6) (w 0x351a099c1df0266 0xf7c08942538aca 0x2a5c52a80b50b26 0x2a5a089c2c11542)) (q (w 0x2eea089c1130d9a 0x89e30c81c5044e 0x2ec03b80b505d1 0x26e43ba8ac10e0e) (w 0x53407a8b4c80ef 0x1dc55f862119fe 0x1de0008a171372 0x2ee3c089b50225))) (q (q (w 0x2ec02680b50159 0x2e3c38086190c3a 0x1dc36c816f0966 0x1de3bd8a14809b) (w 0x263403b80a51435 0x2b02026c133009a 0x19a469140b5814a 0x44e28e82528177)) (q (w 0x2ae2099c57d0379 0x145c2a5414d8ef6 0x26e40a680b4837b 0x1b341ef8c0c816b) (w 0x363c186804084a7 0x405a81de84b3 0x77e37d8bec816b 0x89a12fc73b0b49))))) (q (q (q (q (w 0x13fc05a42278db2 0x2a3c3b98a8a84c7 0x902136c26304d3 0x624548424187be) (w 0x2d4136818989fe 0x2a0c0b5825284db 0x12cc26382271496 0xdc436c816f150a)) (q (w 0x98c5428a8b0cb2 0x1b640b7804d0df2 0x62405a850104da 0x1dec55d416b816a) (w 0x94e0b587750313 0x2a5c003810701a9 0x149c3c08abd1542 0x26f40528ac2800f))) (q (q (w 0x1e0452a4007800e 0x89c0038a5904c7 0x1b640b784c70a02 0x5ac05a804d04a6) (w 0xdc402c8894800f 0x2a5c56286cd07be 0x14041138aa114aa 0x1b640b784b3098e)) (q (w 0x82202cc77b0aae 0x2a9c52d806d0356 0x1b640b782f50832 0x1404026816b00b2) (w 0x29454e8007016a 0x140411383711a62 0x1c02c86d9098e 0x912003c0b502d6)))) (q (q (q (w 0x27e2026c5510ab2 0x27f411689ef0f02 0x10fc1814059800e 0x226c44b883911a2) (w 0x2b12036c6f9190e 0x27a44d884930e9e 0x1c94125804d0c3a 0x8b44f7877b13fe)) (q (w 0x12cc4f8816f13e6 0x27e400089fb0da6 0xe0c32b806c809b 0x2d637d8d591706) (w 0x1d1c1df864d0491 0x82627f89ee82d7 0x92c4ff822d8ef6 0x1644fc804d0c32))) (q (q (w 0x1e000800713f6 0x175444a8b0b1349 0xf7c36884b3190e 0xb3c2d4404d8b26) (w 0x2c2c567887709a2 0xa4c3b740598da2 0x7c40024245830e 0x9b62c684de84a7)) (q (w 0x1462137caf71589 0xfe40b842718966 0x5c625983df0926 0x1d622e80751715) (w 0x132a139c1d50609 0x2f540f242779332 0x796443888d0e96 0x19641fc898b1ae1)))))) (q (q (q (q (q (w 0x35439b85a484f3 0x1b442c983df009a 0x12cc6438895159e 0x9f63688dbe84f7) (w 0x1d9c6a1856d0cdd 0xe045d682c70452 0x2b0438383a1027e 0x1440568ca70ee6)) (q (w 0x2ae455f89b90596 0xcfc38180d8827f 0xaa42c384410ed6 0x34426a83a70ade) (w 0xee45d6876881b3 0x2b84498427f8552 0x75410c806500f2 0x9fc1e183830612))) (q (q (w 0x15442af87030116 0x31240248ad31546 0x3644be810715ca 0x1d2c5ea82db0356) (w 0x221c44688390f42 0x3b465285311122 0x3444ac8ca70692 0xacc3b98ac1010a)) (q (w 0x136409f8a1719e2 0x28ec36882cb0966 0x1c55f8ab91372 0x1e0454640d98002) (w 0x455f8ab901b2 0x3643c08af281b3 0x3660008abf1572 0x26ca09fc70104a5)))) (q (q (q (w 0x334a129c6190daa 0xa2e1128bc500ca 0x7c409f8c230469 0x184c0b786a30e02) (w 0x19040cf429984a6 0x67e2aa8553023e 0x1e3a14dc619078d 0x88c0818de70372)) (q (w 0x164c13d82710c82 0x316437c815f07be 0x12cc293847b111a 0xa7627f8a8482bf) (w 0x243214fc36701a1 0x3b429883550946 0x2a2c31d829f129a 0x268c1348a9103d6))) (q (q (w 0x5bc35183df09fe 0xa8e0008af3053a 0xa2e1ef86d10515 0x13fc145863b1515) (w 0x12cc1fc827b01fe 0x2bcc15185930dea 0xa2e06c80070002 0xa8e26c82991541)) (q (w 0x134a15bc6131541 0x3b41aa8adf0e62 0x2af40f5829f12ae 0x1be415987750d46) (w 0x2a8450a89b502de 0x36400382cb0546 0x11ec5b1890f081a 0xa2c3c083df0a4e))))) (q (q (q (q (w 0x1fdc6f3429f8966 0x9ec0cf82708547 0x1bd42c9815f07f2 0x221c5b7800703fe) (w 0x12cc23d888d18b2 0xa2c01b829f0a4e 0x67e280826282bf 0x57e06c828b02be)) (q (w 0x253a002c6fd0009 0x13fc541426380a2 0x9a2145c25304f7 0x9ea14fc0d909fe) (w 0x77c38942b98c32 0x77e15c827b0daa 0xa7e0af80d9053e 0x98e50689a704c5))) (q (q (w 0x2a5a15cc775053d 0x57e14f815f0f02 0x1b5438986fb17c9 0xa7c06c815f0c32) (w 0x1945fa415f8572 0x624547429f81ca 0x6260af80d909fe 0x256c07681711575)) (q (w 0x136414c8aa500a2 0x29644de86d10596 0xa6627f8a8f0a02 0x24cc2a8818f1619) (w 0x6ac11082ad04fe 0x26f4368834905b6 0x7b4068852901da 0x194309816f046a)))) (q (q (q (w 0x124c0b88c99154a 0xa6450c82b31576 0xb2c26c859b07be 0x140452c86fb0da2) (w 0x2f5444887a101da 0x2144ad8ba5111a 0x12cc27f8a8f137a 0x20ec1d3897e82e3)) (q (w 0x2a6a0f6c5510ab2 0x2b0c37d829b02e2 0x364003815f0312 0x10041ff8dd881b3) (w 0x5c65eb8c9882bf 0xb64683803109a1 0x6263688b4b1616 0x2b2a11ac51f0115))) (q (q (w 0x1a6416d427f9202 0x25f214cc6d116b6 0x26e409e80db1852 0x13445a782988573) (w 0x415c80d88577 0x7842008bde857f 0x3b460089588593 0xf7c57942cd81ca)) (q (w 0x225458582cd09a2 0x12cc06d80811596 0x26e406c80070da2 0x454682bf0b36) (w 0x25f40838a16857f 0xafc07f813d01ce 0x39e00089b901b2 0x2b0215fcba71331))))))) (q (q (q (q (q (q (w 0x36406d82cf829a 0x39e07380011372 0x11f2169c0ed12b1 0xb8e5bd8377054a) (w 0x2ffa0a9c1531ae5 0x4bc551865902be 0x54c16d81ab0062 0x112c29183d91572)) (q (w 0x3b40248d4709a2 0x1b4425982e312b2 0x39c54c86db1476 0x2b041c680070566) (w 0x2c2c44d87a1040e 0x245c44b88d1112a 0x285c0838acb0f32 0x20409e897d0202))) (q (q (w 0x36415c89b901b6 0xb4c6a340318002 0x41c018851d0a86 0x25f45608101142e) (w 0x2a3415c813d01b6 0x26e406c80070da2 0x26e408040318002 0x26e404282ce81cf)) (q (w 0x6062ac818082bf 0x3b4294813d12fa 0x285c678815f12b2 0x1b4426c803101ce) (w 0x44dc80d9000e 0x366123822e8063 0x105a073c71d02f1 0x5bc14e415f87f6)))) (q (q (q (w 0x283a169c6d3045f 0x26fa15bc2b71366 0x225c5858bd502be 0x57e1ef84b3112a) (w 0xf841ef837f0731 0xbc6368827d1b46 0x93217cc5011409 0x225438a8b0b159e)) (q (w 0x1bd42598c87009a 0x932026c59307be 0x2c2c56780590e2a 0x2bb432e81e280b3) (w 0x13402c88cf17b2 0x1bd425983df0b26 0x282a0f1c0ef07f2 0xa2e145824d89fe))) (q (q (w 0xdc36981ff03c6 0x2bb20f1c25105a6 0x21bc46788e30cea 0xf7c2c9822500b2) (w 0xfe412881e30516 0x1b4c25982d30dea 0x154432b8b8283c7 0x22544678bab1466)) (q (w 0x12cc2c983df00b2 0xfe437d86f90da6 0x21bc0db812c8517 0xf7c026805901fe) (w 0x6de1fc84b30b26 0x78e00081e315e5 0x1662c983df00b1 0x164131825300ed))))) (q (q (q (q (w 0xfe45628bef112a 0x1bc42ab86d30966 0x94c3bd82b684a7 0xa8a129c6d302de) (w 0x105c562811f091e 0x1644378895119e 0x12cc2c9804d07be 0xfe437a800703fe)) (q (w 0x2e942a8826e823f 0x47c54e8263047e 0x128208fc0070966 0x47c5078aa71356) (w 0xdc1298dd10c32 0x1c0f186d302de 0x18744cb8100823f 0x1b4c08f82f91366))) (q (q (w 0x78e3bd8a96823f 0x266443b80e70995 0x2ffc1278ba70b8a 0x1b445f8838d03c2) (w 0x2c2c2ab82b30df2 0x245c44b88d1112a 0xfe42598b930f32 0x1474171425381d2)) (q (w 0x25ec083825315a6 0x155c01b86d1027a 0x1c37c877b136a 0x1dec4ab86d3023e) (w 0x94e1fc800717de 0x124c49a818d0b15 0xb8c55e82ad0a3a 0x22bc5d2895d16f6)))) (q (q (q (w 0x2b9444a874b1616 0x270409e89810ab6 0x12cc26c829b0df6 0x269c04242638da6) (w 0x4f44c0426f953a 0x13414581071382 0x3b40c0404d8da6 0x4f44a789750a52)) (q (w 0x98c02689a704de 0x1c36883f904a6 0x2a820c0c11f0df2 0x21455382538ef6) (w 0x22545858ba512a2 0x1db44bb855909c6 0x12cc0c089ab027a 0xbd4369816f000e))) (q (q (w 0x296a0c0c11f0df2 0x251c52a80850ef6 0x138c44a8b0b174a 0x4f44b681070ab2) (w 0x1be42598501132e 0x9be12483be84c7 0x47c003818104c5 0x148c02480c88303)) (q (w 0x8ac127889b112a 0x41c1c68ae51892 0xf1439485868093 0x1b4c004c3770012) (w 0x3b402489728193 0x13fc4d1894d027a 0xdc00386d10966 0x60457883f90df2)))))) (q (q (q (q (q (w 0xde43404049823e 0x19643a388970c72 0x2a2c3948ae5092e 0x3242c389731256) (w 0xddc1fc86d3027a 0x3265bd82ad052e 0x324115c4ff1345 0x47c0c08af10092)) (q (w 0x1260c086d3045e 0x8bc578804d03bd 0x1b4c08f81810092 0x2e41df4049800e) (w 0x2dbc1f4404d866a 0x271c41383e70173 0x6cc2c986ef05b2 0x32619082b30da2))) (q (q (w 0x397c5b18525099d 0x12cc16b827d105a 0x47e19082b30da2 0x8340c0c1b11d01) (w 0x47c1a483bd052e 0x37c45c98383070e 0x6244198801112a 0x1bc425981030212)) (q (w 0x32419081dd0566 0x47e5d784e28193 0x37c20c4c501128d 0x1941c182131062) (w 0x2dec0968297077e 0x394076818906ee 0xc8408f80ff0192 0x12cc2ab8c8903ba)))) (q (q (q (w 0x32615986f1006e 0x2bca0efc1090591 0x326024870f0192 0xc8409a87571be1) (w 0x225c41c88d113b6 0x12cc3bd8b931136 0x2742117c3f90de2 0x109c26f424f89fe)) (q (w 0x1bc43cf874b16de 0x8ac23e428b8642 0x14741e283bf0506 0x1b4c16b84cf0692) (w 0x66410942a38da2 0x334c27f8065129a 0xa0c23e419981da 0x221c0cc82a2856f))) (q (q (w 0x3fc14587ff104e 0x93c0ee832117be 0x12cc06483f9045e 0x2d4a064c2b30092) (w 0x66636881b307be 0x8be5428be71505 0x1b4c259819909fe 0xa8e12783210566)) (q (w 0x201c181829f0429 0xe0c26588911072 0x26b41df82970a3a 0x6cc1ef837716f6) (w 0x13fc117894d0b36 0xacc36886d30966 0xa8c07680e50642 0x22c5c9429f849e))))) (q (q (q (q (w 0xbc4413871d0e96 0x1b4425982d704fa 0x8d426842a38de2 0x1d2c5b18b93099e) (w 0x8d62598827105a 0x221c41c80870301 0x137a043c3211122 0x22c34e82c98f32)) (q (w 0x13441ae851f0e3e 0x20fc0438ba5099e 0x6c41bf87870732 0xa8c11a82d9048e) (w 0x1bc436881030212 0xacc19081990aae 0x36416c40878966 0xe2c44d87a105ae))) (q (q (w 0x9fc5658529070e 0x1bc4368808715a6 0x21e19085570566 0x2e4c65d8e8704ed) (w 0x20b43a58bd516c6 0x1b4425988271056 0x3665d382b30de2 0x3a1c216848f083d)) (q (w 0x2f545c98cbb0e3a 0x221c446874b11ce 0xacc37886d10966 0x2f9c4a74235974e) (w 0x75c331424792a2 0x1c7418087610ef6 0x2c0bc8833122a 0x2e47089990996)))) (q (q (q (w 0xfd424587d909bd 0x8d41df83830016 0x1b44259812d00ca 0xc842ab82b30de2) (w 0x2e9c07f80e901ca 0xe6412383770212 0x4245d380ed0da6 0x32ec4df400b806e)) (q (w 0x2014585874b1762 0xa5c10a88010ffe 0x36416a8349078a 0x1b44259812d00ca) (w 0x6cc07283210566 0x3fc084800b07be 0x6040d0400b806e 0x76c41c87a1077e))) (q (q (w 0x47c1c183871136 0x3a4005827f1596 0x155c6448321010e 0x12439784b3053e) (w 0xacc37886d1006e 0x14044e5400b8192 0x3265b18ba4810f 0x140406cc77b14a9)) (q (w 0x2e0058af10303 0x6860ed83fb17bd 0x76e23f84790b1d 0x8d636881b31ab5) (w 0x1c4c5f48701141d 0x1254035885884ef 0x26b4239851d125e 0x1dec4ab89b506ee))))))))) (q (q (q (q (q (q (q (q (w 0x394368859b00ee 0x283203bc0ed0302 0x20ba14fca0f0c16 0xb4e2dd82a387b2) (w 0x193428e806b170e 0x15423e8493125a 0x182c4d58aa108e6 0xa7c1cb83a903c6)) (q (w 0xddc5bd83bf0506 0x9dc3688077048e 0x2c07681810da6 0x1de0248c890966) (w 0x24ac035849710b1 0x26b454584730a3a 0x140430583771496 0x25344d18a0b045e))) (q (q (w 0x13fc03b824f150a 0x9dc36880e501da 0x1de369800b0092 0x285414fc06b15c1) (w 0xbc64c68533124a 0x24ba092c4950249 0xc6c3bd81a50a66 0x1ca435a86a905e2)) (q (w 0x18e41a48747024a 0x1b4c0d988d50532 0x31645ea88910f42 0x1b441ef84d1111a) (w 0x1d2c2718c8901fe 0x12cc1ef84d1110e 0x6042ab86f10da2 0x2a5c3058aa0834b)))) (q (q (q (w 0x1b4c13b81a50ef6 0xa7c239892a834b 0x1e845ea82db0692 0x2d6c448888d0d32) (w 0x282c1ef81b309a2 0x292c5418a8b1346 0xa74280860b09fe 0x9dc03b81a5049e)) (q (w 0x2c36886d30966 0x1c0450240778092 0x188a0d2c7130a02 0x93e36981a50a02) (w 0x93c56280591129 0x16fc36984b30b36 0x93c30b80d880b3 0x6962df86d3034a))) (q (q (w 0xea43268b870b75 0x2dec1df839700aa 0x2a5c4ab89b506ee 0x2f5428d83d9142a) (w 0x276c44a88971616 0x6941fc877b158a 0x1b4c259855700b2 0x2c37886d1006e)) (q (w 0x16607680770092 0x15945c38c370329 0xea44b9864d00d6 0xe5c1cf80551256) (w 0x2a0c0cac3bf08e6 0x25340db837716f6 0x2bcc4d18a0b13a2 0x394076805909fe))))) (q (q (q (q (w 0x1bc4369870f0966 0x16603b80490016 0x2dec23e839d077d 0x28544ab89b506ee) (w 0x1dec5f7890b0a3a 0x1b44369818107f2 0x60602c80770016 0x25341bb819516f5)) (q (w 0x1120cac9a30de2 0x237c1e182ab0b5e 0x44409382c716ea 0xc5418b81290232) (w 0x14741ec81d50706 0x133c26885d117fe 0x1e6458588d1122e 0x12cc26f8895112e))) (q (q (w 0x64a022c9a30de2 0x15442b28973022a 0x19640ca8147008a 0x1c4c11a8a831516) (w 0x13fc38089a313a2 0x60457883f9049a 0x1b4c259807700b2 0x2e00586d10092)) (q (w 0x232c46188070171 0xacc2c981b30b4e 0x1666ce8200808b 0xddc57a40778ed2) (w 0x80412d8b168173 0x14041df899714b6 0x1b4c0c4837716f6 0x1bec2808a5a824f)))) (q (q (q (w 0x3fc6f38aca8253 0x16ac096878f0c7a 0x3164345806500ce 0x2234111885902be) (w 0x2af423d81b30926 0x12cc3058a9d1406 0xb220afc40d0da2 0x1e3c41b83db1bce)) (q (w 0x7940ef8b9d0996 0x12cc15981dd0642 0x6061fc86f50da2 0x225c0358bd5178d) (w 0x156423984df126a 0x124c0c08cbd1436 0x2a9c37a83f9157a 0x152445c846902be))) (q (q (w 0xa0c23e851d0a76 0xddc5bd83bf0706 0x27844e0895d1522 0x3a407780e50966) (w 0x1b4c38980ed024e 0x1f2c46a415f89fe 0x2c5c57a86390a3a 0x19ac3b3418187be)) (q (w 0x24ec0c4c40f0402 0x1c941ba837712a2 0x2dec12d820a8327 0x1b4c58b893d032b) (w 0x6040ca8246834b 0x6563698b17034a 0x193430589ab014d 0x1c4c0c98b17032a)))))) (q (q (q (q (q (w 0x69c1ea40a78da6 0x14ec1df8201003a 0x32ba0c9caf50e4a 0x24ec2a582010a2e) (w 0x188c6ce85ad0326 0x1c4c58b891f15ea 0x2f1a0c9c4ff0da6 0x8045fc419580d6)) (q (w 0x6de49d81a5881e 0x16fc0c9837506ee 0x131c0af8725014e 0x49c20684b309b2) (w 0x26020afc04901da 0xefc5ef8249020e 0xacc0ee874704b6 0x31541fc837716f6))) (q (q (w 0x27844e0895d1436 0x1aa437d87011baa 0x12cc076812702be 0x57e16580490da6) (w 0x145c190822905f1 0x2bd431c854b0bae 0x1c943698b17123e 0x88c1ba81888447)) (q (w 0x1c4c527860b149a 0x14044cb84ff0da6 0x145c66c42238e4a 0x247c57a854b0872) (w 0x692123c7250da6 0x88c2df824706ea 0x224444687a118b2 0x265c52d8ba50e4a)))) (q (q (q (w 0x13fc2808af31396 0x51c38784b3098e 0x11ca093c129024e 0x66416d8c550692) (w 0x1ac34c87a1126a 0x13440b88b5b1122 0x2a745018abd0366 0x103436882cb0c16)) (q (w 0x156456241299382 0x221c0f2874b197a 0xa0c23e851d099e 0x5c62598b7b077e) (w 0x6542ad83ab1269 0x22343a58bd5158a 0x5c44ae8ba5110e 0x270436884b309b2))) (q (q (w 0x1ada0b8c49307f2 0x7946248a1b01fe 0x103c4ae8ba50a52 0x2af4249817106ee) (w 0x27045488129154e 0x49c36884b313c2 0x4a627f86d30e26 0x315c11f8ad712e9)) (q (w 0x8a416584b30302 0x34c0cb41718e4a 0xe9c41c81710072 0x133c3b488910706) (w 0x152c28e860b0a2e 0x131c48f8af5048e 0x1b44369872f0966 0x6cc15d40d38e4a))))) (q (q (q (q (w 0x6220b8c6d107be 0xdd43928a93134e 0x182c4d581a4832f 0x1c943698713032e) (w 0x26140c4419786ea 0xdd40cb817113aa 0x29c0a380d30692 0x13fc36987130966)) (q (w 0x51c0c940a78e4a 0x6da069c4ff048e 0x51e1bb83750e4a 0x6261ba87250349) (w 0x26d45d2849303c9 0x51c0c489a30046 0x16fc06984ff0966 0x29c26384d9081a))) (q (q (w 0x1240af81270252 0x1d2c142826c8047 0xb5c12488270786 0x5ac1a48375081e) (w 0x2f7c07f81071302 0x8d415981dd153a 0x270450d8c5507f2 0x1bec3808dd513c2)) (q (w 0x49c01186a90dca 0x12436984b302be 0x2c36882cb006e 0x8e3cf80be8017) (w 0x32ba05fcb5911a9 0x49e3928767090a 0x296a094cc670989 0x1c3c2808af301b2)))) (q (q (q (w 0x51e3bd8af281b3 0x27fc4f7877b13f1 0x27e20c4c37102bf 0x64e1b889ff045a) (w 0x65e369808902bd 0x8f439482c3180d 0x65c0af8d3106f6 0x1c4c1df83c50506)) (q (w 0x57e27f81890da6 0x2e444e189b713e5 0x626206893913e2 0x2c040b5810712c9) (w 0x27cc4f189f903ba 0x65e4e189ff1312 0x2b220dbc253045d 0x276c50a8c4f03ba))) (q (q (w 0x7740838b0083cb 0x1dec50589d112e6 0x6de0db83f903ca 0x26040ee810710e1) (w 0x6dc4f08dd51436 0x13fc0b583bf0706 0x6242cd81971a62 0x136426387490a3a)) (q (w 0x1aa420686d30966 0x57e0af87010dfa 0x2c02480d90326 0x182c633820a81b3) (w 0x1b4c26c8b1701a6 0x131c12586fb0a02 0xdc44c481a481a7 0x1c9437d80d306ea))))))) (q (q (q (q (q (q (w 0x2e005804901b2 0x1b440768b511749 0x66434c8b5a8093 0x8543fb892081b3) (w 0x195c340416b9c4a 0x6cc1ef80d88313 0xf240bc40d98da2 0x15941c6827e82f3)) (q (w 0x65e3bd8aa88327 0x2c5c1df825b0401 0x34a0ccc37716f6 0x34e4fa8371014a) (w 0x2a0d2c3df0449 0x1bd45174197832e 0x2a5414d80a7036f 0x2e944438b6f034a))) (q (q (w 0x664528895301da 0x18a436984b30a02 0x2c316862b135e 0x696146866e814f) (w 0x65c55a80a701a5 0x2a1a053c00b135e 0x2c05380d389fe 0x173417e8760814f)) (q (w 0x2254467891509c6 0x79636887da832f 0x14040e2815f14a1 0x39426786cd152a) (w 0x1bec3578da91c16 0x2cbc28e83711616 0x1c0450881e513ea 0x12cc317862d0dca)))) (q (q (q (w 0x12cc2ab81970d52 0x1b94316862b0c5e 0x1bf454f86fb156a 0x29c06987011422) (w 0x178456c400b8016 0x17e455040a78016 0x34e37e8501149e 0x17a4043826305f1)) (q (w 0x1c0400580d30bce 0xa458e415f814e 0x1c3c06985e702be 0xa62cd80a70016) (w 0xa414e85e715e5 0x29c37e800b0e1e 0x1bf41298dd48053 0x57e2808a5481a7))) (q (q (w 0x276a0cbc5ef0bea 0x2a72043c0870bda 0x2c720f1c6fb03c6 0x82e38782f904c6) (w 0x11a40f280e901cd 0x7842e0890b0996 0x14ec5f8851d18a2 0x25ec58582e30a92)) (q (w 0x2fbc09e889512ae 0x28545c986d10566 0xfe44fc89b5157a 0x78c113820b0bda) (w 0x34c0cb80870a02 0x2c36984b3098e 0x1c0420c86fb0dca 0x942014c029014e))))) (q (q (q (q (w 0xa414e8af30bda 0x29c37e800b0e1e 0x29442f68aa88053 0x1b4c5f48a9f0a02) (w 0x2e00580290bc2 0x2e0c1c1855104fd 0x1dec5608669024e 0x14ec2a488ef1546)) (q (w 0x6cc159804912b2 0xa6000800b0966 0x2bd4230851711dd 0x49c335840f162e) (w 0x36741008caf1b4e 0x64a043c6db1372 0x1d6456540a7820e 0x2c0a640d38606))) (q (q (w 0x366c083802881cf 0xe9c55c825b12fa 0x39c56087030402 0x25641bb8b7b077e) (w 0x1be415983210092 0x455189b90966 0x2b02014c1b30016 0xa450b814d02ee)) (q (w 0x2c000803113ba 0xa423889fa8053 0x2c00089b90062 0x457940298b36) (w 0x12416680d88093 0x2a34019847113f6 0x26e4259859b0052 0x2c000803113ba)))) (q (q (q (w 0x12638180868053 0xb3a043cdc100a9 0x2a8c0148a990092 0x29a06cc00b0002) (w 0x21c1e241938566 0xb940cd4087877e 0x21c1ba840f00aa 0x147415140878b2e)) (q (w 0x11f42dd806b092e 0xa0c32682551262 0xefc1e2826f0756 0x22a0cbc6db1372) (w 0x2b7429180d30206 0x1d2c5ea8b63083a 0x209c415882d0f3e 0x125c07682d704fa))) (q (q (w 0x102c2b9895900d6 0xd241ba836506ee 0x64c159897d032e 0xcc54c89b90966) (w 0x1b44000803113ba 0x95428e82d28117 0xa0c02a847d0c9a 0x34e36d83bf078a)) (q (w 0x25f441385650375 0x3fc08a82b105ae 0x256435b820f01da 0x34c1a48377081e) (w 0x1c2c498806b092e 0x2ae40458a170a22 0x165c4dc84b30da2 0x2a6402480811582)))))) (q (q (q (q (q (w 0x401889dd0066 0x29c3448d468117 0x25f428e8565020e 0xa0c1378a1708fa) (w 0xefc1bd80e50a2a 0x27ec1b88e35168a 0x2a340198af30116 0x124560808101b2)) (q (w 0xdc0148a990db6 0xc44ee8aa31372 0x16e2014c00b0002 0x20636d85b3039e) (w 0x2772045c0e715e5 0x12455c8cb701b6 0x26e4014808b1582 0x4ba045c00b1546))) (q (q (w 0x54c1ec82db0356 0x25640768ad309a2 0x81c3d08b0b0012 0xacc565889b112a) (w 0x25f450b8107071a 0x4f408082b90db6 0x181c2fc89dd1532 0x12cc0a68a8d1572)) (q (w 0x1bc4368800b1372 0x2a642fc8ab88013 0x245608049014f 0x2c55180290116) (w 0x34e0a38ab88013 0x165c6c781c50081 0x181c2fc89dd1532 0x22c55c840d0bc2)))) (q (q (q (w 0x2459489fb06e2 0xa400584c71546 0x1bac19181928013 0x15415283bc8083) (w 0xc9c01c408b8322 0x39e5ab8d5481b3 0x3a42097c7dd1395 0x2409787790eee)) (q (w 0x4f458a41538052 0x6462f0807d16d2 0x2b40c8804102fd 0x5fe2f0807d16d2) (w 0x25b405680411409 0x1de40bf8997027a 0x2b6014800902a6 0x6465b48587043d))) (q (q (w 0x25b402080871409 0x1f45188997027a 0xdd41b282650322 0xa42f08153015a) (w 0x1de454240ad8012 0x64e3028aa082a7 0x404507419793aa 0x65c09e89770082)) (q (w 0x2401480ad1356 0x27843028abc815b 0x261430289b48337 0x541e880808377) (w 0x49c28b801b003e 0x11840dd8059195e 0x66c3818af5162e 0x178407386db0b2e))))) (q (q (q (q (w 0x73e3358da68103 0x66c0dd8059081e 0x2a0a040c08101ce 0x28aa0ddca8b0bee) (w 0x145c0b641e181b6 0x1c0c02c8af5195e 0x160c63081e38db6 0x2af20f2c13d09b2)) (q (w 0x36c47a420781b6 0x2da20f0c1e103ca 0x176a0f2c99700fa 0x165c52d87030cd6) (w 0x86c10f81d300fa 0x103c2c38265006a 0x7940f0837506ca 0x74e16585e10102))) (q (q (w 0x26ac0c980db13a9 0xa405681d3154e 0x18144e140ad8012 0x44c23e41d393f2) (w 0xa0c4bd80e5189e 0x9bc5a283bf010e 0x165c6d686db1c6a 0x39c2f086c30eee)) (q (w 0x39c36d81d31a62 0x21e05680090052 0xa4043837103a5 0x86a043c0ad0012) (w 0x7140be858704ca 0x6ea089c5970352 0x396c089807b0ef2 0x79405680090bc2)))) (q (q (q (w 0x21e01485e1010e 0x64c4ea807b02a5 0xa404389ab13e6 0x66a043c0ad0012) (w 0x1b7c69880e706d6 0x65c04083710102 0x39e06d89fe8103 0x39c08980dd1455)) (q (w 0x290454940dd8bc2 0x37452789f303b2 0x2b4043808103ca 0x20600480290bc2) (w 0x25ec020808b1429 0x26d42cb813d02fa 0x21e3a885e11462 0x27e451889b50225))) (q (q (w 0x81a043c5e1010e 0x276c2528087136a 0x21e20686090c06 0x22e02a811105a1) (w 0x22c50a8041040d 0xd44bd8d831176 0x26d44fc813d0b0e 0xdc41b2837504ca)) (q (w 0x180c4ed8087094a 0xa42f080810c12 0x9940c840098012 0xd63028aa88053) (w 0x2ad44fa877902fd 0x17dc54a80db0226 0x26bc01a89d71552 0x2ab400085e1153e)))))))) (q (q (q (q (q (w 0x2060048a510016 0x275a014c07d0051 0xdd41b28029006a 0x178454f8a510102) (w 0x2c0048aad0002 0xd43018aa8806b 0x2c0048aad0002 0x23446f983e88013)) (q (w 0x20cc41a8acf1006 0xacc0d985930d9a 0xd40e48df0806b 0xefa040c6f50642) (w 0x2a640a38ac100b2 0xc44ee89b90102 0x2a32040cab9155a 0xa1c337408789fa))) (q (q (w 0xef40938be30117 0x34c56083a10e0e 0x2062df8081142e 0x34c560836b0111) (w 0xc40408b2913f6 0x2ae2040c9b9155a 0x34456040898bde 0x2244ee89b901a6)) (q (w 0x20600580090102 0x27e402081011429 0x295454b897b03b2 0x276c0f28207027a) (w 0x17ac2f280010bc2 0x204020c0010be6 0x32457940818012 0xc8415982d7105a)))) (q (q (q (w 0x2b636880ed0966 0x2b0405684a1142d 0xd2401889dd01a6 0xddc4ac89b9155a) (w 0x2c040837113f6 0x1f463c8190815b 0x26e404489dd0b0e 0x2405685e114ae)) (q (w 0x2044dc840f06ca 0x10600480410016 0x25f450b85651a59 0xe0c4dc824900aa) (w 0xf642db8a988103 0x125c28e882f10b2 0x96c2b984e700d6 0x37ec040823304aa))) (q (q (w 0x2ae4312877b151a 0x16fc25983bf078a 0x17d40ff86d1081a 0x60456785b08113) (w 0x1bd425985931c0a 0x16454c40ad8bea 0x22456080ad077e 0x17b455c40899372)) (q (w 0x3264ee8031015b 0x2ab402080090112 0x14744db40898016 0x7fc2cd83df007e) (w 0x41c036403f8bea 0xe0c1248a1712fa 0x37ec1df837b0a2a 0x19643bd8a8d1c6a))))) (q (q (q (w 0x7fc4dc84b31572 0xdac560406d8bea 0x26e401f8a9900da 0x27740568006807f) (w 0x22459489fb007e 0x2c55680410012 0x1adc1458a16807f 0x9e420e80ff10da)) (q (w 0x15cc55c806b092e 0x2a346fd80810786 0x7fc1fc84b317de 0x20a416b406d8bea) (w 0x774159806b0426 0x285c18882970ae6 0x2b0402c84a10786 0x17d40b88a9900da))) (q (w 0x1b4407689b90966 0x103c4ac80c913f6 0xdd41b2837706e2 0x104004803f0692) (w 0x2e00589b9155a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,824248351939559476),(2,616563963369094323334083297414),(3,6235476935654773530676),(4,139095066730581),(5,139096274690133),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,107598678076773038438522916),(17,8376927355219875934825392908984358),(20,8560329692228556783785),(21,1135026966690889852),(22,9408915942368565543060),(23,851277647694807197),(24,9150346227178059522133),(25,15099961385),(26,6308086909397407341161123089391657),(27,67),(28,11274756136),(29,15033409657),(32,139094060081224),(33,1049447026616762533),(34,19275996696641136275219697266059452420),(36,9408979024652541927544),(38,846769649551138973),(39,544759510679549846363074371724),(40,100616656666781),(42,105015642783906),(43,125906229543069),(44,1148557008569884834),(45,1035941177416278159),(48,9408961004756541432034),(58,9298226493817871474821),(59,77078356178969069063225506),(61,1139534412930949282),(65,309521886338974375509729124381),(66,140199075266717),(67,136352931709024),(69,131407076245681),(70,1148553157191991440),(71,626464157218677831915835392145),(72,8117490733720443977873),(74,9076897063191639670932),(75,8449514108801221148808),(77,9187550532977523703905),(78,9076870067985173766183),(79,1148557005348479124),(80,8560320678431896707234),(81,1148522921024987298),(82,140199880630434),(83,1117018059967373385),(87,16980099253),(88,1031427681043259561),(90,2843689419944702761531007451147476093559562262),(92,1148557009576755357),(93,1148557008704356559),(94,138549404835953),(95,103064911087296949554421801),(96,6973693518111164391586),(98,140199545028765),(99,860283745827127432),(101,136900472651816),(103,17114259632),(104,140200350392482),(106,31133566511758590756855830),(108,92367097372725),(109,140204712468642),(111,1107986125593895081),(113,2109625640725028683870277619466262),(117,9408965512753543741602),(120,113944468511401592092008479),(128,139100503220386),(130,103367511400510442348732423),(133,103365435736223),(135,1116980128896811128),(143,2393557092255444856395548661694486),(145,968374537145360519),(146,99135754568056224505733137),(147,1148557009710866622),(148,130307430383804),(151,900812292571865160),(152,9408965505607322230962),(153,9408956492908697215096),(154,886400735498763035595321565225),(155,1148557008234160224),(156,815247201072742524),(157,9408839371278020501654),(158,139099563638943),(159,616563963369094323335022846086),(161,17114300575),(162,981886983952621719),(165,138553498476640),(166,136347965653089),(168,9076834016645281628328),(171,56830500705233119013845760232084766727),(172,107598678058758090038738980),(173,1148544361099075752),(174,1148539962515513494),(175,16711024712),(176,1040432131183132807),(179,544759510679549846363074347148),(181,3300664114626761056438986344254592105171714054),(182,631425893670441575936614187166),(183,136905574113449),(185,881451091183207301929778053156),(186,1040457421158785193),(187,140204712583222),(188,262470492295739760873408970758),(189,19608019637851744244579809760379093014),(196,111229993457179255739383856),(202,99136086609449551411879953),(204,1148557009576280221),(206,140204713033911),(207,136897587060808),(208,1764772679749100620277202274140167),(210,131407076245671),(212,125906632220841),(215,70126110063690805182537894),(219,108202919607636519910301769),(221,1026943868463816800),(222,8265145769249046364316),(225,9335119980315284979874),(231,1148557008704094383),(232,73752887527039391577047172),(237,123709823770823),(239,31133049957871486172020743),(241,5172640916414970060980218741670046),(243,140204712902839),(245,9408961000907847622825),(246,631425591586673163174782165079),(247,4949482416688578056022604863799428),(250,93998336402091954316001318),(251,127005875388591),(253,609136625549358428175966994566),(254,1035923583082487942),(256,140200551743650),(258,815247201072857245),(260,136901278040116),(263,135252212596911),(276,140204511576247),(277,16711442528),(279,9187577550168583340128),(284,1013431426018943123),(285,9003038032051945513128),(286,102266259734690),(288,2353026940507877405003853953908809),(289,70126110063686956488917124),(290,631424986976103888759909769366),(292,105014904504479),(293,140204713124072),(294,136901412257846),(296,16711024736),(300,4949482416688061493138747324440740),(303,881451091183166767883663155268),(308,138553498525792),(309,89465565527763906139070502),(312,31133566520768538924982345),(313,93697912764109926076661782),(314,140202833535135),(317,136904499298400),(329,16040902799),(330,99516675252369),(333,136905708314793),(334,136904633532512),(335,99136086640974748669255697),(341,102266460979345),(346,103367511400510442147602451),(347,76473561092630199561232546),(350,1148521271220519060),(351,2150175606465360032561456377667590),(359,139654620708961),(360,1040435979809554582),(366,136905774579798),(367,125906229543045),(372,103366241058964),(377,1144050653183541361),(383,11437260579666835849238),(387,11437841544018766643222),(389,140203236188335),(390,124807187701924),(392,1116992775226073129),(393,136354542321748),(394,104465886920854),(409,9408915964911037284464),(410,96767896182941),(411,1139514621251829917),(418,9076897086833086128283),(422,76171329691790631067287748),(428,103915996954786),(435,103915527094429),(436,1139514621721690274),(444,3481969),(445,139100369068205),(446,100617126428829),(447,1842008532686258180),(457,99135754523020228232028167),(460,224307217989731),(468,105015844151461),(469,103364965949585),(489,963883583378350214),(491,16913375373),(494,107598567378292547061915721),(500,487333532955966191557898434356806246760452),(503,954875284611965060),(516,139654017433774),(517,96768567296159),(519,139100905914530),(524,1491011),(534,15053020595190753755202),(536,923326993851793540),(538,1032498818955718821412696924233),(539,932334193106534532),(541,99135754491495030974652433),(542,986377388634980484),(548,104465752670353),(569,103366375260305),(570,140200350335121),(573,12544240884268099321929),(588,109957673000977),(592,140204712583330),(594,126451958227017),(598,123159329702032),(609,1139531116677685405),(610,130307430383788),(614,1531274456545656852),(618,17114202271),(624,1540282755446259734),(627,139104060407996),(644,89071113445521),(645,1148539961643098269),(665,103366576586897),(670,119989097627488584571437060),(678,1135030266232471708),(679,1040457421293019305),(693,140200014790813),(697,1116994974048518160),(703,12618036868861838139414),(707,102266461036706),(712,96768701513885),(716,138554371571901),(731,1062977070777794724),(737,65802789664402505853083674569641082916),(748,9408911461862038323398),(795,93091900318794869966807076),(804,8265132206217455468596),(807,73753035317191154129543332),(809,1121500773102297238),(823,131407076245678),(824,1121531005711491109),(838,134152566751389),(839,732891031327367257607480066056),(859,12282355862),(881,117110136520868),(884,36574286151893924671037481),(895,136905640345652),(933,3383639),(934,76473782561661418051346605),(946,6937351638406536455566913639358486),(949,140203706269886),(964,1121496924677243028),(966,1121500773102297223),(967,1787965337157812228),(969,1823994134176776196),(971,126034501659974905484714052),(973,2810167),(974,255044061059611542803102113814),(975,3383607),(976,3547445),(986,3514641),(996,139104663568468),(1006,109959283810345),(1025,3481897),(1027,3547433),(1030,1783483730447679532),(1032,1819512527466643500),(1052,3547447),(1053,1148555360644874430),(1065,1121499673590669445),(1068,2353017036080536666313911580565512),(1081,1135043454063018097),(1095,309515538334606165947242061853),(1097,9297978755151536250903),(1100,138555109138552),(1109,981901280825409620),(1114,1134987379439861884),(1117,80273342496880),(1118,963850593599782998),(1120,1035908187637710950),(1126,19608344260406572546786495825784938534),(1128,3481959),(1130,107598382910851808959569961),(1135,1008886589873487968),(1137,99136086627470547662479430),(1141,4464598511229094789156),(1143,1117012568181407864),(1150,1116993323036344440),(1151,8560329705973257527465),(1153,9335178535360200933549),(1154,9335178535359596953804),(1157,314471832406338143370275766292),(1165,711654512695975969),(1166,631419243840446821342454792354),(1167,1148557009576632508),(1168,14610330271413866733609),(1171,900799097895395409),(1180,1139546510713127093),(1185,77078356169943726322843768),(1194,881448370657337257603008897060),(1205,89464347826474012186419205),(1208,138546787590241),(1217,36573474445607390108893204),(1223,125358553636981),(1228,123314344747336099095494722),(1232,1035937876733272169),(1236,344385862291037537726037352149511886512169),(1238,9335079442970970398868),(1241,136905574121655),(1245,124825059254940277282226198),(1251,2109620692288900960889202582781972),(1252,8052963399303364416785811996065796),(1260,118210252169382),(1266,139654017433777),(1275,119989023840511190087385094),(1280,1148557008100057247),(1295,140200484135007),(1297,9002835366219214913669),(1299,136354877857879),(1304,125357748330601),(1305,886400735498763035597402202185),(1306,139654620749944),(1310,99136086640974748803473425),(1312,126451958227045),(1331,1148557008301383839),(1348,123615875086332472095555588),(1365,93998262389909286474367012),(1378,12618036868861838114889),(1381,12618104422856248696854),(1383,3416421),(1384,1540282755446104086),(1385,292188911588520833979833827348),(1386,93696104730989123407880214),(1387,93694961032856553415680031),(1389,1148557009039884501),(1394,12617964806318856790047),(1396,134702322122872),(1398,108203214782563847118823494),(1399,8053751880),(1400,16710893640),(1401,8053850184),(1402,1148557009576755388),(1404,1148505326489878670),(1405,140204712886453),(1406,6443139144),(1407,1148555360644874399),(1409,93091014622876103306788905),(1410,140200014823574),(1413,3416405),(1414,1967626492090101650069814245589012),(1415,11363739315200122454036),(1417,968378385771675798),(1419,1148557009576886460),(1420,8412724170455587283040),(1425,1116974629257904180),(1426,81921133150260),(1429,881448370657337264749968695332),(1432,1148534465023868958),(1433,3088693),(1440,17114300599),(1441,9408970012502665863330),(1442,139100368945300),(1445,3416373),(1446,1116972980930379896),(1449,2352969988615760595349256127414292),(1450,8053768264),(1453,2353017036080758018233946767392788),(1454,17047715961),(1455,855784546259771542),(1457,3514709),(1458,210474592166826171374978236436),(1461,139102986403949),(1463,3383655),(1465,1148557008301629628),(1467,36572293687334791498874900),(1469,16979984541),(1470,67103426624814251014062222),(1471,93091568128783305247465492),(1473,1148557009711120606),(1474,262468981064678267941168398340),(1478,99135754586077220420763656),(1479,136904768413877),(1482,2793801),(1484,76473561146694288360972484),(1487,732891939054749636707565772838),(1488,732894659137843769623208861734),(1490,12544222866021097578525),(1491,15089819494550180372486),(1493,12617996332616766767159),(1494,1148555905367113890),(1496,3514697),(1497,2695465),(1500,140204712829085),(1501,136905708339381),(1502,77078282265861195648344226),(1504,1098981675453816996),(1505,130870057148278909912268808),(1507,99136086609449551411879944),(1508,125351372595241),(1509,14610298737421724516418),(1510,9408965512751396298927),(1512,1040432131183288470),(1514,3481929),(1516,13208332683068834390054),(1517,102762974748764479068676164),(1518,6896643234174050055772321172045844),(1519,215426352397754669868924583958),(1520,102763306875734995457712201),(1521,1148557009711120574),(1522,139646433468513),(1523,136905574113509),(1524,136905574121703),(1525,17046675553),(1529,12544348966810663755796),(1538,102763306875727298473205780),(1544,9298185943824139460677),(1546,963880278937100359),(1548,1121523316177813670),(1551,131404391579792),(1553,9076843046387410083975),(1554,881516070503235676836121051156),(1557,2810153),(1558,103669226170917107970375688),(1559,12282355857),(1560,103915996954748),(1562,1148555360443572383),(1564,12544240880419607183380),(1567,9003002017000365129797),(1569,1022574139598789428403421913126),(1572,287233222348656069942127542292),(1573,756671264898752552),(1575,819742001116930071),(1576,119860593524848),(1580,3481957),(1581,12752117927),(1582,12618577314011262107670),(1584,139646433435745),(1589,1697908742404227094),(1592,140200014921894),(1599,9408965512754081022158),(1600,1139531664621674661),(1602,841874186793267153695102640210),(1605,140200014946454),(1612,99136086640987943144554504),(1613,1032498818955718821412696924228),(1614,138550545686580),(1618,12544348966810663952413),(1620,130307430523045),(1623,1148557009710989502),(1624,93696104843579114092019731),(1627,1117018059497611305),(1628,1148557008100319422),(1630,105011816611870),(1631,631425893744318622573121732728),(1634,1139544860908814523),(1635,140204712845471),(1636,1026918033095172228),(1637,14295171158),(1639,1135043453593198689),(1640,767558489734897463723628347399),(1641,10067443733),(1642,138555109081185),(1643,107599010140684363347304516),(1646,16912425057),(1647,139654889152609),(1652,117659958976631),(1655,767558489734897463724165423142),(1656,136353804632183),(1657,108203214755541699262603271),(1660,1144037459044016224),(1662,139653010104416),(1663,139100503318676),(1666,139100503318692),(1673,9408974489713611079710),(1677,123153691910240),(1679,981902380337037398),(1684,77078097870501145153880262),(1685,2941239),(1686,232759024658453856363122958367),(1687,1148555360645005502),(1688,134153036538019),(1689,1130537659036631188),(1691,108202698242201285109932073),(1695,767558491468895913001336619015),(1696,136347831435361),(1700,104465885880343),(1711,136350716928040),(1712,103367622112502831582208031),(1714,1148539963522293935),(1718,1134999472658194472),(1719,959370086871089300),(1724,12544240884268099248148),(1726,16710811732),(1728,3088695),(1730,103065206037019005284663316),(1731,19275773543087426240814591453065093140),(1732,15906668685),(1734,1148548761964232863),(1736,1148548761964372158),(1737,16711024724),(1738,762606126184779812882075762717),(1739,1116979029250982008),(1741,139104060407965),(1742,140204712960173),(1743,19275996696640531701629421660118761508),(1744,2924853),(1748,1121499673456427156),(1751,140204444549301),(1754,139102516584610),(1755,93091568025198314727579668),(1757,13872496543862660702264),(1761,89467447095659424043532296),(1764,40878466961410820634091620507504132230),(1765,9298059812248247607377),(1771,1008926177124515936),(1772,262470492037476332790507159556),(1773,99135754523024077261185092),(1775,7646760607675248525644175455338518),(1776,762606126775057607192803090452),(1777,13872496542763148828725),(1779,119687567288493311217205314),(1781,732891939054749636707565772808),(1782,2150187984958800258232302042628102),(1783,99135754595085519656919108),(1784,767558491468922935149192454185),(1787,2109620680803662948188856632287240),(1788,103367511432038389123571731),(1789,15100870713),(1794,881444743842984925567394422825),(1796,255044061059611542803102113823),(1798,255046176864326375480163336233),(1800,17613609726801645310645872814238875652),(1807,555397317357814419137704059915254924689474),(1809,1107986125593870486),(1825,247610980067397176060280905734),(1836,76170739341910684661153820),(1851,16980025492),(1853,140200014921878),(1864,13489799264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c01fc5f10001 0x73a004c0090082 0x2e20783750402 0x1a2434281f50609) (w 0x1b60f481ae8083 0x20654b85eb1525 0x36da044c1c504b1 0xfb45cc40ad8646)) (q (w 0xd601a8df08193 0x2f8a010c5e90041 0x22540ab40d38cde 0x15f462840dd9002) (w 0x70a073ca010aea 0x15243a241138e52 0x44c27341478c96 0x34a089c3370e92))) (q (q (w 0x19c5e340d3824e 0x55e5d98c9882a7 0x6820b8c1ad05a9 0x1b4c48f417d8212) (w 0x60616082de82ff 0x32c20c8c5f907b9 0x1b146f141938df2 0x2b636280ac832f)) (q (w 0x2e120a3c6db028d 0x1b04374419b879a 0x6be37a8a328343 0x37c20e1c6011c09) (w 0xf2c72141c98dee 0x4d637b8134839f 0x5ca0e9c6cd17c1 0xbd40bb41738d8e)))) (q (q (q (w 0x766303829e82ef 0x44a014c6150051 0x1b3442c41138db6 0x79637a8c4283c3) (w 0x20a0f4c3cb1bd9 0x1bdc02040838d96 0x22637080888083 0x23320fac6cd16b5)) (q (w 0x17a402242078bd2 0x47e37c811e808b 0x26a2105c1b307d1 0x179c0d742238d82) (w 0x72619081c8835f 0x38320e7c04b039d 0x1b3c022422587be 0x82e190820a808b))) (q (q (w 0x30e2111c3df0445 0x1a46ec422787be 0x17d4550422d8922 0x200c10542358c0e) (w 0x4a43a3420b96de 0x8fe69585ce8253 0x181c20b822d0835 0x91e0a08182845b)) (q (w 0x1820abc1570429 0x1862cb860b0cd2 0x38e0ee85f501c5 0x2a12127cbd51479) (w 0x276a129c9d10be6 0x2a2a12ac5eb0be6 0x4ba12cc9d10c0a 0x2a12097c7dd1896))))) (q (q (q (q (w 0x331411e425b9632 0x202131c6df06d2 0x15a462840819482 0x29542f58a4e84cb) (w 0x9be1d0812684db 0x2b6a13bc00b15e9 0x9e636e87251206 0x61a13ec9b504ed)) (q (w 0x14fc45540ab8156 0xadc1e2427f8a6a 0x17c47f428b877e 0x23ba09fc613027e) (w 0x8f214cc5390a8a 0x1c2c6e4429f8506 0x6445e542a383e2 0x64627189c90972))) (q (q (w 0xa6215bc6cf1bc1 0xae63818277024e 0x293215dc6131365 0xb265e48a550bf6) (w 0xb3621784330b01 0x18a169c4bb1bf1 0x18e20285df090e 0x334216fc06b0425)) (q (w 0x15416841098212 0x5245a582b685a3 0xc4456b817b1066 0x52608382b30596) (w 0x820bdc70704dd 0x26e406d42e3959e 0x5b429c890485cb 0x1c1c0f383a1059a)))) (q (q (q (w 0x2aaa166c7250dba 0x25f40c58ad70292 0xe0c1d382b30aa2 0x33c450b83111706) (w 0x250c1378669024e 0xb2c26c87030016 0x1b3c5dc89591372 0x19f4010426f8366)) (q (w 0x26ec3ff88c31742 0x285c18881dd020e 0x13644be82cd0ab2 0x1b3c55c82cb0b06) (w 0x2a641378aa30366 0x81c3398d9e84df 0x81e2c981b30d9e 0xbc650a8c4f0ec9))) (q (q (w 0x318217cc64b15b5 0xb3e16782fb8ef2 0x8760d580650439 0x81c467867d05c5) (w 0x285c18881dd17b2 0x2a6436781b302ee 0x2ae430382cf0596 0x34a171ca271546)) (q (w 0xa6417c42fd851a 0x36a099c57d0266 0x287c0f24299936a 0x7744dd42f9826a) (w 0xc3e0d988ea8607 0x3c619180f1032d 0x3822181c1070605 0x2bbc0bb8a170622)))))) (q (q (q (q (q (w 0x2a8c4ee82cb0012 0x25f413785590092 0x572024c2e513ba 0xc44099879d01fe) (w 0x2bbc0bb82e3142e 0xb944ee82cb0012 0x26e42078aa30092 0x1dac14384d48267)) (q (w 0x26e420781330aa2 0xe9c1df8049074e 0x1b7415c41338092 0x1241d381331372) (w 0x13841d08d488093 0x276c2ac82f103ca 0x25ec5508a55182a 0x23c441c874b09b2))) (q (q (w 0x13e44d0871111f6 0x1b14375829901b2 0x3c427c8a308267 0x5b41668383142a) (w 0x9dc005853903c6 0x4cc38189b512f6 0x4ce2c186dd09b2 0xbe20aec1dd03c9)) (q (w 0x1c440ee88f116de 0x95452a8c15142a 0x13e40bb80d913b6 0x13644da8aa1027a) (w 0x4f61d386c50dd6 0x49c29c854518a1 0xe9c09e870304fa 0x1b7402487830266)))) (q (q (q (w 0x41c63581968093 0x12602482ce8267 0x1c443448687023d 0x9540ee830311e2) (w 0x4e208fc3250dd6 0x5b426283a504c2 0x47c550870303c6 0x27c50a8c4f13b6)) (q (w 0x160c26c872f19fe 0x15644fc8371136a 0x151407e878312f6 0xdc457d8b170a72) (w 0x1e0c02486dd13f2 0x166c49c409f859e 0x3fc09d411f86e2 0x1046ef8710827b))) (q (q (w 0xc940ee813d0083 0x8f40d489db04aa 0x2a8408f8a971b3a 0x1dac38186570cda) (w 0x39c2be8127142a 0x2bec29c854518a2 0x1bac1d389f9136a 0x27c3c18049059e)) (q (w 0x27ec4dc8db4813f 0x12627d8049013e 0xada01cc3210071 0x232c40387a112d6) (w 0x17a40d980450042 0x860ee82b30d9e 0x774010867d040d 0xc1434b823e8043))))) (q (q (q (q (w 0x9cc2ee404597be 0x154434d80b4813f 0x7743ce85f5008a 0x2a1205ac3f90df2) (w 0x2a344e88a83061e 0x53c0a440e793de 0x4f60ee8bd8823f 0x375a0a4c0fd05d9)) (q (w 0x36420a7c5390a8a 0x18e4073416d874a 0x9dc56d8afb01b2 0x268c36e872f0c92) (w 0x2f8a073ca91151a 0x39432b84d70d5a 0x1e845b782d715da 0xacc0cb88fb11e2))) (q (q (w 0xfe40368a0b0646 0x6ec3758a4b0c3e 0x2bec5468a830d82 0xd241008277150a) (w 0x1b7457a840f054a 0x117407384f91346 0x24143248adb04f2 0x2a4439286dd0e5e)) (q (w 0x2d2c08f8b0280db 0x2b5c083883316ee 0xe0c1d3855112e6 0x1c0c33481271706) (w 0x6cc1598021150a 0x5ec50583250dd6 0x39e54687771522 0x8c413080fd0271)))) (q (q (q (w 0x27bc1b88b17098a 0x253436e872f01ce 0x151454181bb1772 0x1ddc548806d029e) (w 0x1b60248a8d1516 0x75420e821d11d5 0x6bc5ec86790ce6 0x47e09b8a9081cf)) (q (w 0x27440248a8b0eee 0x1b60248a8d00da 0x39432d8c3f0459 0x42405681350326) (w 0x1e8441c82b303ba 0x2ec44788b6f11f6 0x1b14375871111f2 0x1a5c0db410987f2))) (q (q (w 0x6742a88657158a 0x28a40848a0b03ce 0x268c13b8a85150e 0x1d2c36e8af50692) (w 0x1bac38888f116de 0x14140048afd0d8a 0x3643258dd70982 0x1cbc0a7864915b6)) (q (w 0x4ea06cc9d11522 0x3fc08389730afa 0x65c47d8839060a 0xc9437589a30566) (w 0xdc40a4410983ba 0x96436e810913de 0x49c3818a850d5e 0x3640bd8a0b13a2))))))) (q (q (q (q (q (q (w 0x268c02c8a8b04b2 0x1b408f8a911b3a 0x1245468a8b0eee 0x19b40b6404989ee) (w 0x366252826c80db 0x9aa024c4fb0091 0x1e0c5344109852e 0x4d60048049023f)) (q (w 0x5fc39287c90251 0x2c004804914d6 0x29a43bd8a6f026a 0x24024899b14be) (w 0x1dec537824b0c46 0x297c09a8a6b14d2 0x29ba09bc0090092 0x29a43bd813981b6))) (q (q (w 0x1244cd8a5f026e 0x15b405d41378012 0x1a5c62e87688177 0x6cc07885a70706) (w 0x2bec27389eb0c72 0x25bc08380bb04fe 0x298c381800b186a 0x24024899b027a)) (q (w 0x4f639285fd0dd6 0x41426f841302d5 0x169c11e86970652 0x139c31c865111aa) (w 0x6cc531800b0cd6 0x22ac32b89eb035e 0x15a45f1896f15f6 0xe84533827f0aa2)))) (q (q (q (w 0x281c383817b03ce 0x29a43bb8a6f027a 0x201c567874b16de 0x1c4447d88f311e2) (w 0x266c53289cd1bf6 0x291c2fe86eb026e 0x24535898f14c2 0x2ec407341058092)) (q (w 0x65c47888f916de 0x298453485fd0646 0x39e1fc80490012 0x1ee004899b00f5) (w 0x27ac2df861f01cd 0x29ac523810500f6 0x39e0048049026e 0x1a5c0c881b90b4d))) (q (q (w 0x154409984e307ea 0x3c431c83830ed2 0x9fc4b784e7020e 0x1c0c00580bb186a) (w 0x2b3c3a580e714c6 0x27ac0cb88f311e2 0x266c5328a2100f6 0x29bc39285fd0dd6)) (q (w 0x263c0828a690eee 0x29ac5238a61026e 0x281a03dc0490012 0x266c082807b0202) (w 0x9da03dc0090092 0x26b2073c0bb04fe 0x13fc03d40f181ca 0x41c598407b826e))))) (q (q (q (q (w 0x2d60248009016a 0x29bc4cd84a1140d 0x12452f8a690ef6 0xdc44f541018012) (w 0x40405a8321077a 0x182c337828714c6 0x1641258d2f024e 0x1dec53787250df6)) (q (w 0x273409a8a6b14d2 0x291c52f807b1336 0x29a205ac0090092 0x18641258a6f0ef6) (w 0x12452f811f14d6 0x2d605a807b0012 0x41c4b7856f0275 0x1e72080c99b01fe))) (q (q (w 0x7740808041143e 0x273430486eb1bf6 0x39e4cd80e68083 0x15a43a2864b1155) (w 0x281c0bd81e704fe 0x1640738a630082 0x1ddc53787251b3a 0x1b6c523899b14d2)) (q (w 0x2453580b500f6 0x10605a84ff0092 0x266c53487770271 0x10602480410012) (w 0x2d402084ff14d5 0x297a020c0490012 0x1ee0048049023e 0x862fd80390041)))) (q (q (q (w 0x1ec53585010081 0x2bf2024c0090092 0x1240208583081a 0x1ddc53440418012) (w 0xf3426f404994de 0x34c44c4407b8796 0x1a41f18c98816b 0x1ec1698a8880d3)) (q (w 0x16dc2cb862480f7 0x75418340e78b76 0x416081853c8203 0x27e1f984dd013d) (w 0x47e50a86031409 0x4ce4a3860312ad 0x98a09ac56d04c9 0x7d209bc3691902))) (q (q (w 0x18041ef89c70d36 0x2dfc26741398366 0x4f60eb8e108277 0xf7c23d860104bd) (w 0x2444c41498d92 0x3b46c28ca4829f 0x15bc285416b8d92 0x6c41f08b5282db)) (q (w 0x64e1448c5a8323 0x139a0d7c5fb0b55 0x243e441b786ea 0x13fc53e41b994fa) (w 0x2a043bb8a7a83c7 0x29aa103c00914fa 0x22aa024c2070092 0x122103cd1f0012)))))) (q (q (q (q (q (w 0x13dc0bb84ff09e2 0x8762f68dee8093 0x8b618d82c70b0d 0x2c4a11fc7630811) (w 0x8dc157424b873e 0xd4c0b842338466 0x8de0208a6c82e3 0x4c212ac60b0b71)) (q (w 0x95c11e8bad067a 0xe8418583c3077e 0x34bc24281a48263 0x39ec18a86b51076) (w 0x13fc52f41a58742 0x97e3c0823684b3 0xefa130c2c70555 0x1a5c113426386ce))) (q (q (w 0x1044f642658272 0x68c0d386e284d7 0x742f588ba834f 0x27da136c0190026) (w 0x1e0c4da426f81d2 0x9cc27a89b884e7 0x7445e84f11346 0x268a139c0130032)) (q (w 0x1044de84f70efe 0x9f602089bc84f3 0x9cc13c84fb1371 0x26f43c089b484f3) (w 0x266c27f89a30012 0x213fc27304f2 0x9fc4dc426d84da 0x9cc13c899b04da)))) (q (q (q (w 0x9ce27a88bc84db 0x9e627887831345 0x26241b886df0169 0x9fe13688c0816b) (w 0x26e4139878104f9 0x64009801d0f06 0x4c00e827e84e7 0xc8c56a427d8032)) (q (w 0x209c105882a84ff 0x9cc115420b8566 0x2d3402080bc8457 0x6400e80130456) (w 0x76e0ed83d2817b 0x22f411582791699 0x6400e8013017a 0x14745b585a48027))) (q (q (w 0xf1200ec4cd0d2e 0x375a05ec3bf0752 0x13d45a6878309e2 0x4c2188437087a) (w 0x8a435a83188457 0xefa139c6fb0742 0x1dac1e182799686 0x1e0427f8dd68513)) (q (w 0x10445a877d11de 0x10c421b822b1a3e 0x2afa115c013087a 0x2afa14cc0090d92) (w 0x1e6c17f42b98082 0xb4e3038ab8859b 0x12cc2658b950439 0x1a44341824085c7))))) (q (q (q (q (w 0x17463842418d26 0x22f202ec2c11916 0x35ba172c1110232 0x1bc45e42f181fa) (w 0x54115406f80e6 0xd540b5401598a2 0x2b3c4aa84ca80e7 0xd9a0b5c6cd1616)) (q (w 0xfe402242a7854e 0x922022c6f903ba 0xeac15683c304ba 0xcd4017804c84bb) (w 0x388c163823c805f 0x6cc2c989c6809b 0x1b542cb825485f3 0x286050808884ab))) (q (q (w 0x11d2181cc1f0ecd 0x16409343078692 0xc4634d847a861f 0x27b218ac04113f9) (w 0x16e218ac31509ea 0x1d60e385b500ea 0x379a0e3c7810629 0x22c1de4317820a)) (q (w 0x8244fd408b8ece 0x71e4fd89f9038e 0x11ca104c6d517cd 0x27e2153c37d054e) (w 0x27e218cc9e90c06 0x33cc69f431b8f06 0xc3e382830e863b 0x39ea03bc70500ed)))) (q (q (q (w 0xf6c5ed431f823a 0xc6e18d81c6864f 0x87a135c26b1939 0x153c611805f045a) (w 0x31fa116c70b0b2e 0x2dfc5d243298e56 0x2c2c45b87a101da 0x117c1f7432b9162)) (q (w 0x95c14f403d807a 0x1c4121429f8676 0x2eec3518005001e 0x140427a86fd17d2) (w 0x1a5c4e340058c26 0x4e00989b48487 0x2f02196c22b1175 0x1b8402a83590396))) (q (q (w 0x58608c8160865f 0xcc64e68009139d 0x29ec19bc4b300e5 0xce65348abb12ae) (w 0x17e0fc805f1609 0x4bc4ee82d314ad 0x29ac0048a7c825f 0xabc1428b7c83f3)) (q (w 0x19440db42858466 0xabe0098200836f 0xa620dcc6d30371 0x1b4c0b742998d86) (w 0x8fe148823e85a7 0x2d7a148c11d05c9 0x1b6c06442e5873a 0x4de0d181368193)))))))) (q (q (q (q (q (q (q (w 0xcba090c1210495 0x17f45c6424b873a 0xcee3668b2a865f 0x9720b8c6cb02e1) (w 0xc846fb425d8346 0x860ff8020867b 0x1ea034c60100d1 0xf7c0b5407b8df2)) (q (w 0xbe62f482f882d7 0x11201ac6f70069 0x1bdc18e40458bea 0x6460778190863b) (w 0x28c204fc4db013d 0x8b4151434189fa 0xc64191811f03e2 0x178400980d90b2e))) (q (q (w 0x4c05083411bf6 0x13f41a08dfb0bc2 0x7c600084c709b2 0xa8a0c2c33f0309) (w 0x165c02fc54f00be 0x1cc3018a58845b 0xa8e26381330672 0xce652c86031575)) (q (w 0xc6415980850545 0x4c0f884b302ea 0x364116811f0012 0x1784387812f1462) (w 0xa8e00084fd09b2 0xa8c22d84550b1d 0x3b405083188547 0x14c43be8c4f1306)))) (q (q (q (w 0x2419c8013098e 0x4bc51880d9045a 0x42f084fd0e1e 0xa8c2b7855109b2) (w 0x25b4301897a8143 0x4ce04281328547 0x1c3c09780130142 0x176a050c00109fa)) (q (w 0x406381876b0202 0x2b5c18c83590111 0x1cac3b483830633 0x404334866b18a2) (w 0x226c41c877d026a 0x178426381071ac2 0x1c3c097801303e2 0x3643818a310b2e))) (q (q (w 0x400484fd0672 0x136402f41018142 0x1cac19941358b2e 0x1df41d38c350ed6) (w 0x47c08082a30ade 0x1c3c09785e1026a 0xce406c87031462 0x284000800909fa)) (q (w 0x132c29881328203 0x75417f88331616 0x2b941f984110bba 0x4c2f084b30532) (w 0x1c0c5188597025e 0x1df452a870f01b2 0x4ce00080090672 0x4cc44d88390631))))) (q (q (q (q (w 0x8c41518c4f0706 0x1cac0758c350ed2 0x4c0f885e1098e 0x3643818a31025e) (w 0x1df438781010aa2 0x400484fd0672 0xb3457240eb85ea 0xfcc0ea82a3189e)) (q (w 0x17642ed8383074e 0x3ac62886690ed6 0x165c0f885e105ea 0x28406c87031462) (w 0xce43be81010aa2 0x28627e80010012 0x1364050805f023d 0x165c387812f0bc2))) (q (q (w 0x13f400080d91462 0x5d40e281ee80bf 0x2d72050c5970dc2 0x83202fc05f0012) (w 0x15d412340eb99de 0x47e25982268203 0x31c2099c6011bd5 0x464098820f03fa)) (q (w 0x4d634b833a8233 0x5d65858acf1849 0x7be5b2869903e9 0x7140d485870435) (w 0x156468987688353 0x17c55f41c58aa2 0x337454741f189fe 0x7f655f81f103eb)))) (q (q (q (w 0x7f4107c50114b1 0x2aec303820e848f 0x2a3a107c9df03fa 0xfba14cc1f10ef6) (w 0x7ec123800f081a 0xbd42638bab07e6 0x165c0fe860b0dfa 0x39428e81688547)) (q (w 0x2e9426884cb12b6 0xf5c15188951616 0x16d41ec845d0b32 0x2a6c305859704aa) (w 0x7f40d586710366 0x2a3c4ef84b30da2 0x2b5c4bf416983e2 0xd241df8383074e))) (q (q (w 0x226c41c87a105aa 0x5a401c82b30da2 0x50a151caa51586 0xcf20a1cac30692) (w 0x314096829700ca 0x3fc56189bd0286 0xb3607280ed12b6 0xb345b285011821)) (q (w 0x170a166c2b30b36 0x209c41580231006 0x8c66982d88047 0x14c03d81050732) (w 0x91c0fd81d50322 0x2a6c30585971832 0xfcc07f8893059a 0x5a41518bab1596)))))) (q (q (q (q (q (w 0x277c2598a3f1562 0x1b4437c82f5041e 0x2a9437e82b30072 0xf40b1402383fa) (w 0x110c015834d0282 0x2e9c076842d12b6 0xb5416c834901ca 0x1b442638a3f1562)) (q (w 0xc9c18b84e48057 0x1e7c3a58b63013e 0x1be42598827105a 0x3c1e981fa807b) (w 0x9542da845d07de 0x64401e802b0356 0x165c123840d02fa 0x2ac436a80610c16))) (q (q (w 0x12cc26384d9147e 0xe436882f513be 0x15540fe86fd0566 0x2a3c2ac897f0aa6) (w 0x50c581402b83e2 0x15644bf82b30072 0xac54d81f1151e 0x277c5528ac30046)) (q (w 0x11ec15f8264807b 0xdfc0f482b480a7 0x2e9c5b283e707ca 0x387c15986f90966) (w 0x1d2c5b180dd00a6 0xf4413882d1696 0x154c0158a9b0366 0xa6456180230aaa)))) (q (q (q (w 0x12cc51f8ab1154a 0x83c4ef81f1151e 0x27f401c86d10df2 0xae1f3820a8047) (w 0x379a01ec50103f9 0x1ffc58581e5064e 0x1352029c4b31002 0x14c1068061852e)) (q (w 0x2b0c08188930f1e 0x91c3bd80450322 0xbd41078a3f1562 0x77c4ef81dd0da2) (w 0x27f415980390046 0x1ee25981f1151e 0x361a030c0611585 0xefc072895b0692))) (q (q (w 0x26f41d3812d0a12 0x19403589330da2 0x41402980610426 0x11456180ff1126) (w 0x83c51f8ab10ef6 0x277c0ee86d105ea 0x7c454782b30072 0x277c0d882470966)) (q (w 0x2aec4fe802300f6 0x14742948e588047 0x11d41d28c3080a7 0x24cc3bd8ac30892) (w 0x124c02981e100d6 0x8243088a9b14b2 0x7c454789bd1776 0x1bf4011820f13be))))) (q (q (q (q (w 0x14e55d81fd154a 0x18607280f917b9 0x372a03dc77b1585 0x4b4032841d052a) (w 0x23442e7868500c2 0x2b144368887112e 0xf452c83f903ca 0x12cc4de80ff1126)) (q (w 0xbd410781f1151e 0x277c02981dd0df2 0x1124499403d8046 0xe0c4de8abb032a) (w 0x12cc52c83f901c6 0x225c5ea802313be 0x2a3c029803d0afe 0xf60fe850103e2))) (q (q (w 0xefc39582570509 0x20ec14a84d50a16 0x155c4bf8ac3074e 0x8c01e85510ab2) (w 0x7f40f88a8f137a 0xb0408c8c8a8047 0x2b4201ec701171e 0x1c4c33882db038a)) (q (w 0x3fc08c87a10e96 0x3b473d8891110e 0x2eb44ad82c7174a 0x23461782a70556) (w 0xf0c1df834904ae 0x26f401e89fd0da2 0x277c0f88a8f0966 0x28641d081fd0e02)))) (q (q (q (w 0x2a3c55d807b0046 0x7b4586402383e2 0x2144ad852901da 0x1a84608877b1586) (w 0x124c4de816f0412 0x8c0fe850114b2 0xb8a01ec1f1151e 0xa6c4ad8c110a52)) (q (w 0x1dec56186fb010a 0x140452c8493137a 0x7c4547802303fa 0x14c01e8aa480a7) (w 0x87201ecabb0da2 0x2aec5528c110926 0x7c454786130c32 0x18652c802303fa))) (q (q (w 0xab4030825d0441 0x25fc4998bd500f2 0x2e940c5818f111a 0x8c01e85010966) (w 0x1860f88a8f03fa 0xab410f81930b21 0xba03dc023137a 0x1ea017c023137a)) (q (w 0x25fc0c6893300f2 0x7c45478023005e 0xbe030895b007a 0x184c55d80531549) (w 0x1b4401181fd005e 0x165c03a80a0805f 0x17b42fc8aa51536 0x140455d85e114b2))))))) (q (q (q (q (q (q (w 0x7f418a86ff098e 0x2ac4011802f000e 0x25c427b8a8e8047 0x34ca017c4fb157e) (w 0x13d455f403d8d42 0x12d425b817880a7 0x7d2030c4cd099e 0x29b40118a7f09e2)) (q (w 0x8c53f8053005e 0x462017c02f14da 0x6941e1808d04c2 0x1b5414d82090e26) (w 0x29c2029c3a10e0e 0x46203ac4ff0f02 0x1c1c38983c3042e 0x1e673d8c710742))) (q (q (w 0x267c03a84a114fd 0x1ee34b847a80eb 0x23204fc70f038d 0xc6c4f740dd854e) (w 0x27c13589fa81c7 0xca204fc0e309e2 0x120c02d40e38872 0x33422c809880b7)) (q (w 0xdb414f828f018e 0x1dec53d409986b2 0x1bc04c84751502 0x29c407d899f01ea) (w 0x267c22484ff01f2 0x20e440380ea80df 0x13f4538409983ae 0xc041888a72818f)))) (q (q (q (w 0xefc4cf838300b2 0x14fc68f806d081e 0x7746fd851d0a6a 0x28244cf80db139e) (w 0x3b4056406d8092 0x2e457a894b0692 0x27c0108a730db6 0x1e84585806d15f6)) (q (w 0x36ec47d88f31072 0x273c0248ce91412 0x292430180db1bf6 0x29fc3bb8a81018e) (w 0x1e0c538899f0efa 0x13dc52e406d94f6 0x29ec3c18a7100da 0x29cc1ef88d480db))) (q (q (w 0x16404f80ad8c72 0x14d46578afb09ce 0x2dcc52e87030ad2 0x3364cf8a750016) (w 0x139c04f86db0159 0x81c29f8afb04ee 0x36ec4798acf019a 0x12467489cf1bf6)) (q (w 0x2c5b98a5d0176 0x1b406d899f14ea 0x2a040638a490c06 0x1df43bb8a7114fe) (w 0x1264cf8a7b0f06 0x27a036c359013d 0x1cac3b440ad86e2 0x29a2063c7030177))))) (q (q (q (q (w 0x1e0453d40cd84be 0x2a2a081c4f501d7 0x3d419641058eea 0x8c536411983a2) (w 0x15c4071414194fe 0xadc01582f881c7 0x149c267402b8566 0x58e195858a8287)) (q (w 0x5a60af8cdd1571 0x10453d84f314a9 0x2954748816982d2 0x2bec65482e882f3) (w 0x25a0c6c371162e 0x3040d4407d80fa 0x3060b48a8a812f 0x5a6540805f14dd))) (q (q (w 0x252204bc0970161 0x122058c5270a56 0x10453841918082 0x6563c08a908327) (w 0x18ec1ef85f9017d 0x29c454189d1023e 0x13fc54740bf9496 0x6960048a70823f)) (q (w 0x23fc5e884eb027d 0xaec30986a30d4e 0x1e0450c413f8a02 0xb4c09f8a151416) (w 0x1ac0ab413f89fe 0x243c0802282af 0x28220d4ca15049a 0x281a0d4c1a909ea)))) (q (q (q (w 0x259a0d4c1a909f6 0x155c2ac8a1b15fe 0x244a541b18aa2 0x149c0b541c59292) (w 0x24565802f112a 0x2a5c55e8d930de2 0x1e240d589db0592 0x15642808a5501fe)) (q (w 0x25ec545811d14f6 0x46407d8095022a 0x1bf436c82c102c2 0xb0436c801300f2) (w 0x456153892e812b 0x156455e8aff12f5 0x364a0e3c5510aae 0x49408a41d1898e))) (q (q (w 0x223c0b5895710de 0x4c0bc860107be 0x29a429384b30366 0x2a5c0208abb03a2) (w 0x25404f89db1516 0x82409f81a909fe 0x149c03d833a812b 0x20b45b1882b18b2)) (q (w 0x25427a8a7a80f7 0x214c0fb8358812b 0x1e040a041158582 0x4e434b81ee83a3) (w 0x13d427d81408273 0x75e04a87810082 0x1d40efc77b1501 0x2540d484f503ae)))))) (q (q (q (q (q (w 0x58408a811880eb 0x45616086d90026 0x14b4216848d1bb5 0xe4c26581d3174e) (w 0x13d453880bf0966 0x5cc4648bb116c6 0x2a1c514840d07be 0x274436781b30bf6)) (q (w 0x45404f8af11506 0x2427a8a70817f 0x297a05fc0bf151e 0x25405f811589f6) (w 0x13fc104813f0352 0x1b1c530407580ea 0x6cc09c40958d92 0x8a05fc3df0c02))) (q (q (w 0x13fc548800917ca 0x12cc0a141199502 0x4e600480230d92 0x22440b880991019) (w 0x6cc23d807b0c6e 0x1ee15986c90c02 0x46204cc78102f1 0x13ec537411989ea)) (q (w 0x36840b941198232 0x2be209fc1b3056e 0xab42c380b3067e 0x3fc627810b09aa) (w 0x7cc4ab80ed15a6 0x29a400280850a4e 0x7ac3348781038e 0x1b5c36a809f0136)))) (q (q (q (w 0x36bc35086a30d7a 0x184c00982f502de 0x462002c0750df2 0x2974002809b8eea) (w 0x13fc52f82d314da 0x742059c4fb09ea 0x42e05984c705a6 0xb4c0a0800514f5)) (q (w 0x26c08580b3098e 0x2cc26382d30282 0x26e27f8a70800b 0x42e08c877304a1) (w 0x2cc26382d30282 0x9040414143800a 0x20e2fc863b0a62 0x4c27f80851299))) (q (q (w 0x584041825082c3 0x1b5404f827b15e6 0x12cc0a1816f1b5e 0xb4c0a080050136) (w 0x2cc26386130e1e 0x26e2fc8434800b 0x2482002c4f50009 0x1a3c5cf806704de)) (q (w 0x1e840b88637027a 0x3a407788cb100e 0x106431d813f035e 0xf7c15986c905ea) (w 0xe4033c6010366 0x8ec05e82e88167 0x3be4a6836f01f2 0x7643a083071255))))) (q (q (q (q (w 0x1dcc437890f0232 0x11ec3cb824116c6 0x268c36480ef0a62 0x18ec1ef86010b36) (w 0x2744059809f0db2 0x145458075150e 0x2bcc27a8a710966 0x82454140b38e1e)) (q (w 0x452059c4ff0166 0x297a059c0b309fe 0x13ec27f84f5034a 0x3642059c0b3023e) (w 0x9bc03d40ef8cd2 0xbd420c80bf02fa 0x149c25986f90566 0x4940b5886e80f7))) (q (q (w 0x13ec11b8d7c822b 0xe40d98156823f 0x1a34299809f1252 0x152409486b50e52) (w 0x2dec1bb82970516 0x4f653d8a73133e 0x4fe01c80ed017d 0x7640c6806f1251)) (q (w 0x26c3bd886f0232 0x4fc04f83710a52 0xb241ef813d038a 0x8245aa8a7314f6) (w 0x1b4c00485010662 0x1c3c08f84c70282 0x13d4059800500ea 0x40e08180b28137)))) (q (q (q (w 0x112203dc03900f5 0x1ec04f80a38146 0x2f54092892f08ea 0xf7c08c84cb111a) (w 0x149c3ba84b30592 0x364c55489db152e 0x1404059800500ea 0x4c27d80950206)) (q (w 0x1d60518474800b 0x26c05987810009 0x26c059819f0412 0x1ee6d4809e800b) (w 0x14dc00ac01b0029 0x5200dc5410472 0x15dc5c14015803e 0x1264497401f8cd2))) (q (q (w 0x1d2428b8014812b 0x26e39286d302fe 0x28e29d85490029 0x99a059c24316c9) (w 0x3014011410388c6 0xdbc04f41198012 0x49627d89cc823f 0x4f61d3827909a9)) (q (w 0x27444ed80091ad9 0x58a092c12509fe 0x494065413f8da2 0x4962f18cd68197) (w 0x27420a1c0cb1abd 0x27320abc14309e2 0x55c4e7805f09ee 0x50c4e880cb13ba))))))))) (q (q (q (q (q (q (q (q (w 0x1d603a809e8197 0x27a07cc0f9013d 0xb1404f41438ca6 0x226307808882af) (w 0x27a0b0c1bf013d 0xbbc04f416385d6 0x5be176809e82d7 0x27a0b8c361013d)) (q (w 0x3f404f417386da 0x5f6174809e81fb 0x27a07ac0f5013d 0x1b6404f40fb81f6) (w 0x67e36f809e82ff 0x27a0d2c6e1013d 0xb0404f41a985ce 0x6fe1658380835f))) (q (q (w 0x27a0e2c2e1013d 0x72c04f41c78586 0x7360e6809e8397 0x27a0e8cae9013d) (w 0xdec04f41d39916 0x786642809e83af 0x27a0f2c449013d 0x2d1404f41e9861a)) (q (w 0x7b664d809e83d7 0x27a0f7cd05013d 0x1e3404f41f195f6 0x7ee73b809e83eb) (w 0x27a0fecdaf013d 0xaf404f41818302 0xb6016809e840f 0x27a0adc15b013d)))) (q (q (q (w 0x29404f405780ae 0x816102809e814b 0x27a104c2f1013d 0x69c04f4137826e) (w 0x17602e809e834f 0x27a105c24b013d 0xf404f40a18142 0x83e511809e807b)) (q (w 0x27a04bc097013d 0x2bc04f406f80de 0x1f603e809e815f 0x27a0c6c18d013d) (w 0x1453140898112 0x53c560409f94d6 0x365210bca7d029f 0x424096421d8566))) (q (q (w 0xe2440841098786 0x1e4c3e3810d070a 0x794046400d801a 0x1072046c7070742) (w 0x1da204ec213013a 0x1c9402c81270136 0x26e4cf8a8105ba 0x43604f800914e9)) (q (w 0x2dbc18086991a6d 0x79647d88f11072 0x87e2788191013d 0x5aa011c0090045) (w 0x320b5c69f0d5e 0x12dc1828301063a 0x1bdc0f2400d8d36 0x1dfc01141e583ba))))) (q (q (q (q (w 0x4301805f1516 0x8de6a080228443 0x26e4011856b1469 0x3fc56880728473) (w 0x95c116804d1bf6 0x4c418583c3077e 0x2a8c385814f0742 0x26e426c840d158a)) (q (w 0x12cc65288870e96 0x8e44ac8237151a 0xa2411440738046 0x15442b28ac10742) (w 0xbca039c9b900e6 0x60455c88fd1cf6 0x1ce0118073035e 0x1dcc046c08d1581))) (q (q (w 0x8c55c85f90062 0xc654c89b9155a 0x15ac4ac80831571 0x2a640188a351372) (w 0x285c01184b300e6 0x365c09640318442 0x4c61678a8c80e7 0x8865468751059d)) (q (w 0x1364dc86b70099 0x2afc3ba80cf1581 0xb3a067c37504ae 0x2a3402680cf1682) (w 0x13608e870d09e2 0x1b445a58b0b0275 0x285c0268a7c819f 0x45c0a240318062)))) (q (q (q (w 0x74a026c34509da 0x2f341de411d8522 0x56209dc201047a 0x1e0453f414598b2) (w 0x74e0d5833a82b3 0x8b60f180eb14e1 0x29fc53d80db03bd 0x78c538899f045a)) (q (w 0x78c3bd8a7081b7 0xa0c119823c83bf 0x2b403783c503ae 0x36c4cf81fb015e) (w 0x3ac53f406f94fa 0x78c538806f015f 0x2f60e380bc80df 0x32075cd7d14f9))) (q (q (w 0x133c01381ad0d2e 0x233c5b18213041a 0x33c41688331002 0xefc14b834905ae) (w 0x1b445128a770786 0x17bc0f18a710a52 0xe415981dd0dee 0x36c4e7806f01da)) (q (w 0x29f40028a7501d6 0x29fc3bd809a801b 0x2d2c16b834906aa 0x341c181c91066) (w 0xacc01c802b14e6 0x3b436881e314e2 0x36c4e7806f01d6 0x3653e800514ea)))))) (q (q (q (q (q (w 0x77c54084a1015d 0x29c44cf800d1412 0x29ea006ca7b03c6 0x6e40cc402783be) (w 0x267c0138a8102b2 0x344a581e314e2 0x1c0406e400d94f6 0x1be024800c804f)) (q (w 0xf601e816b0605 0x3204dcd411519 0x33e454740af8082 0x1e0415c40db99be) (w 0x12e025837e81bb 0x3ae20f846b065d 0x5660cb8b33161d 0x2ba0b5c4f10321))) (q (q (w 0x2232057c16b09e2 0x35e41ef85e7028a 0x10cc25541458d9a 0x9402541ad8872) (w 0x6f2012c41f082e 0x1dc13b830f0146 0x12e36d8a8b059e 0x6e64ab80ed0999)) (q (w 0x71e21784390a95 0x33e07680cf11e5 0x2a320ebc4ef00dd 0x67c0c641df89ea) (w 0xbc68d8a8c831b 0x7340be41e389ea 0x3ec0f180ad031a 0x36c07d81fa831b)))) (q (q (q (w 0x1bc27a8a8d031a 0x78e3b88a6a831b 0x63603784f10319 0x52c0cf80ad02dd) (w 0x13c446f80f502ae 0x2ea0abc06f031a 0x55c0ef40bb8e0a 0x2c5a0abc06f09e2)) (q (w 0x67c05681f108c2 0xc940f28dba831b 0x2a0a0efc5f10dda 0x17f454280cb0112) (w 0xba044c5f10c12 0x2b40a541e58efa 0x52e27a8a8d077e 0x33f20fdc7771521))) (q (q (w 0x13d4546801901a2 0x84429781ce841b 0x6ac030822709a2 0x1860b7816301ca) (w 0x69401781491505 0x1b0c5438061033e 0x2b3c58588fb100e 0x2a0a030cdbb11e6)) (q (w 0x253402b820503a6 0xac434c869b00c2 0x2b3c17f830101ae 0xfdc47d88f31072) (w 0xc940ee81df1b76 0x11c00c820d0196 0x1bb41c184f31496 0x164202bc4f5151a))))) (q (q (q (q (w 0x6ac0328215052e 0x6407c8205025a 0x1946e140618236 0xba032c11b025a) (w 0x133c5f9851d026e 0x8f41a186bb0962 0x5d454185970396 0x19407281a9038a)) (q (w 0x1c2436180190356 0x1844a688f31616 0x292c6dd88fb100e 0x19627a8a8d09e6) (w 0x4ac2ef8063047d 0x1ae418084ed03aa 0x46c0d281630562 0x7a420387090706))) (q (q (w 0x66c10180ea81af 0x1a6c0da852f0602 0xf7c113817503da 0x5f407280d71506) (w 0x2ec4030894d00ca 0x23e441c88071616 0xc946dd88fb11e6 0x1bb41c18a87008e)) (q (w 0x292c0448057150a 0x52c27a8a8d09e6 0x3444f2404794be 0x7a410c85df00c6) (w 0x7ea030c1f30032 0x2a2c03081610402 0x101c02380cb00e2 0x6402b8a850e12)))) (q (q (q (w 0x292c044814b0236 0x297c27a8a8d09e6 0x11c14183c4808f 0x7bc06d40478296) (w 0x15c66483c480af 0x6bc08e820b0246 0x3c00c80471416 0x55c0a584f5151a)) (q (w 0x33e2007c06f03ae 0x2b40b9802f0402 0x13d4546814b001e 0x13c40ab801900de) (w 0x663bf800f80de 0x3a023c9270129 0x1dc094405785f6 0x1c940c68199037a))) (q (q (w 0x2d4277805703e2 0x64017819f015a 0x66007858300de 0x3c03784f5059d) (w 0x18041ef811480af 0x3c0568cd480c3 0x18e00c806f09ea 0x744392818d0251)) (q (w 0x19655c8781005e 0x6403784f51a81 0x16465f4071801e 0x1940d28071005e) (w 0x15c03184f51372 0x3e037800f0032 0x660be81a3040d 0xba02bc0dd1519))))))) (q (q (q (q (q (q (w 0x104007403b8076 0x41455e4063805e 0x1943b9819480cb 0x5a2031c0630032) (w 0x29aa037c4d90ee2 0x1be26c806f042e 0x6403d8209001e 0x5f40d181eb005e)) (q (w 0x660be8063017a 0x85a020c041005d 0x136402f89b900ea 0x1d40b44063801e) (w 0x18c4cd8a6b03c6 0xbc00784d909ee 0x18e27f8019015a 0x29ac038c77d14d1))) (q (q (w 0x64056802f00f7 0x30ac565408989fe 0x6ac14b8551042a 0x1ac1e1876b025e) (w 0x41c1d2802d007a 0x285c10b893100da 0x17c4dc897d14ae 0x37ec06580190112)) (q (w 0x3c26c84ff19e2 0xb627e806309ee 0x2ae41438d8d05e5 0x26e403682490816) (w 0xb403d817300be 0x64056802f09ee 0x1ba016c00f09fe 0x2b4017800f09ee)))) (q (q (q (w 0x292031c4ff0032 0xb601680630026 0x131c00784d90a06 0x1be04c8a4a80c7) (w 0x22bc50a815d1541 0x11c48d858b0f02 0x15fa03dc4c70162 0x41c03581dd185a)) (q (w 0x25cc505892b045e 0x542be806f00f6 0x16bc2a8809308ce 0x734021872b0b36) (w 0x12b4311876b0356 0xaac143803d0606 0x131c2a68171052e 0x5fc002811f015a))) (q (q (w 0x1b40fe85e10df6 0xf606581730402 0xf0a021c7811541 0x2b4017800f007a) (w 0x1413e8201005a 0xf600c817300c6 0x1c54387811551 0x18c0fe85e1007a)) (q (w 0x64056802f001e 0x204000403d805a 0x3c03e802900ae 0x4c280817102e6) (w 0x15a014c40d02f2 0x15a031c00f0c0a 0x32c031806f8002 0x140420681790052))))) (q (q (q (q (w 0xb400c803d001e 0xf60d3899a8053 0xbc52f878114d1 0x2b401d4063815a) (w 0x26c016803b8032 0x2b4017806309f6 0xa600c8029005a 0x18e0568781005d)) (q (w 0x2b403182691521 0x18e00c802d0052 0x640568065005d 0xa60318029005a) (w 0x1e0008aad000d 0x1784129809704b5 0x57a016c9a30002 0x604541877301aa))) (q (q (w 0x2a4407f811111be 0x5fc03c814303ea 0x7dc542802d151a 0x297c03680550a62) (w 0x47c00789a3129a 0x64056802f02e6 0x542016c029035e 0x7dc0b980550e02)) (q (w 0x6401481af00da 0xbc3ba808c80ab 0x640148003015a 0xa4001802d00aa) (w 0x1c0410788fc80ab 0x15406f82e50d3e 0x6bc00c800300da 0x2b466e40558052)))) (q (q (q (w 0x13ec01680550032 0x15606e8ab8805b 0x2a3401d802d001e 0x56a016c03b005a) (w 0x1dcc017403b814a 0x2b0455c80ad00c7 0x6403681f70076 0xb427f8003035e)) (q (w 0xec5ae40038052 0xf40d7806d03ee 0xb4014800f00be 0xe00c80ad0006) (w 0x17c0578071005d 0x66007800301fa 0x2f0a014c4ff1645 0x1ac44881dd0542))) (q (q (w 0x2bcc0f08a171262 0x32c6fd85ef09fe 0x9b402e80a500ea 0x12cc01180190b06) (w 0x3ec07a822b001e 0x13fc560402d8006 0xc00c8029005a 0xa41288ab88053)) (q (w 0x2ae2014c0190b06 0x18a016c01909fe 0x3f400784d903f2 0xc01680290032) (w 0x1bc007401989fe 0xa628085ef0032 0x1404014877d1645 0x32c00780410006)))))) (q (q (q (q (q (w 0xb620681788053 0x17ac00040298052 0x3c28080068077 0x178c2808a98807b) (w 0x1f4007803b007a 0xa6016826d0052 0xa401dc25f14bd 0x3c00180fd005a)) (q (w 0x33452f40298032 0x6400180fd001e 0x2234127892a805b 0x1d41fc85ed0196) (w 0x2a445258119014a 0x3e40728781129a 0x8c364826d0006 0x640078029005a))) (q (q (w 0x3c01680230ee6 0x1b24058890a807b 0x3e40728a8b0046 0x64016800301fa) (w 0x3c01e815f07f2 0x17601e82508083 0x32c49780470875 0x7f405280750bc2)) (q (w 0x22345ea83f904da 0x57c00180e50272 0x3c014802d007a 0xf40208abd00ba) (w 0x295c06c8000807b 0xb401485bf001e 0x17c46a04029807a 0xb40118029007a)))) (q (q (q (w 0x46a04041801e 0x3c01680230082 0xfc5464041807a 0xb401e80290082) (w 0x28c200cc00f0032 0x182406580d90142 0xc07e80fb081a 0x1df401140298bc2)) (q (w 0x3c02f80c1001e 0x3740bc40298052 0x2bcc014840d001e 0x4ba016c029081a) (w 0x295c2f080a70142 0x3ec0148aa3005a 0xa600c800301fa 0x3c0148001046d))) (q (q (w 0xa4000814e805b 0x18e40c4403d801e 0x6942cb80e7013a 0xf7c10a8a990356) (w 0x125c0ec806b07b2 0x1d455c89310542 0x2a346fd803d0e06 0x201c5ea8379005a)) (q (w 0x295c08c8891111a 0x32c01186c901ca 0x3e44ac89b9000e 0xa40008aa30006) (w 0x13f4003c019001e 0x3c014800100ae 0x6003840d02f2 0x3f404f821f03c9))))) (q (q (q (q (w 0xea003c0190006 0xc07e800f0002 0x45928001000e 0x1e27f80018006) (w 0xbc00380431509 0x4002870f021a 0x136400180fd0032 0x140214001801e)) (q (w 0x2bc2001c005053a 0x1daa003c15f0f02 0x6c44b38cbd027a 0x66144883a801f) (w 0xa63c083a712f5 0x1d2c56285510031 0x9f40768bf3110e 0x1c00184b3000a))) (q (q (w 0xa6c54b402d8002 0x3fc022402f8df6 0xe42fa81dd0212 0x4e4072802f0196) (w 0x226c44a88071616 0x642a88ac504e2 0x12cc002827d0052 0x1e0429380070006)) (q (w 0x112014c0010566 0xbe15980cb0072 0xee14d8085129d 0x9c462480ed005e) (w 0x9f40148559020e 0x1bec00086d1000a 0xa629380070006 0x1bec002827d0075)))) (q (q (q (w 0x9f40298a148077 0x9cc4a0403d800a 0x32c2a880ff010a 0x2a5c112827101aa) (w 0xf601e800504fa 0x15442ac8273001d 0x221c07f874b158a 0xf40768bf31892)) (q (w 0x9f429387810052 0x12cc00086d1000a 0x3e00380030ea2 0xe9c14d8bd912e9) (w 0x874016803905ee 0x1544139824d020e 0x1e843a58b6f158a 0x3124448888701fe))) (q (q (w 0xd54076853117e6 0x1bec25980010da2 0xa600780070006 0x25340838085005d) (w 0x13fc016c00112e6 0x1413e8019074e 0xf7c09289568033 0x72406580850076)) (q (w 0x1413e80010706 0x2254567889b1072 0xa400c8551158a 0x1c2598003001e) (w 0x8d40ee82de805f 0x142406580391256 0x13fc4a6802d010a 0x201c01783c3052e)))))))) (q (q (q (q (q (q (w 0x642a88ac51136 0x12cc002827d0002 0x3c01480070006 0x253402880268007) (w 0x13fc002827d1416 0xe00780290006 0xc5f540058216 0x13d40064003800a)) (q (w 0xe3878003000b 0x1c3c00180230009 0xc12f8a690007 0x96438784f5001a) (w 0x9fa001c4fb0006 0x1c1407140058dda 0x36381801e800f 0x1da007c6f70041))) (q (q (w 0xc8401540198e4a 0x861908034803f 0x19a013c2010175 0xaa406540298642) (w 0xb615280ca8057 0x32a017c60f0195 0x86c06540358382 0xee0ff807e8073)) (q (w 0xf60c781550185 0x1845358547199d 0x26b455f403f8a3a 0xf44ac803f0f02) (w 0x2d2c3da82b701ca 0xcf440088050692 0xc8415982a10266 0x6cc2cd849500d6)))) (q (q (q (w 0x16c026403d8c02 0x60c35086b10d66 0x15ec0808245030e 0x26b201fc1170e0a) (w 0xf0405182870226 0x1061bb8be3024e 0x375a021c5790155 0x32413b80190a2e)) (q (w 0x180c2cb86db1496 0x64c0068a8b0376 0x17844d18d1b151e 0x17ac3bb8a851522) (w 0x15c46eb40479516 0x3436d8019123e 0x65a026c9a30016 0x282c07f80051b02))) (q (q (w 0x32e411484ed0706 0x160c987050e4a 0x1df454784f30325 0x28c4d640519516) (w 0x14e07280ed129a 0xf7c029801d044d 0x13bc52f401d9506 0x2c006801d00af)) (q (w 0x2c2c567804d1346 0x2a0c360819711e6 0x5dc5058193009a 0x11c0288a4b0002) (w 0x1df454787771522 0x6640e3401d9516 0x1435284bf15ea 0xabc5c183750902))))) (q (q (q (q (w 0x1c144d181270aee 0x1ddc54881930002 0x11c545877d151e 0x19440158102800b) (w 0x6ac04582af036e 0x2a0c029800f02b2 0x247c36e86db14be 0x2a1400087050e4a)) (q (w 0x1c0028dd7008e 0x1df45478193003a 0x1654587771522 0xb5c4a680ed00ad) (w 0x1e84002834906ee 0xc8c159819711f6 0x2a3c0c980010d8a 0x160238a8b0efa))) (q (q (w 0xe840ce82fd13b1 0x64c38280051416 0x1ddc548877d151e 0x88a002c01d1516) (w 0x12a007c1b3026a 0x2c39286db123e 0x11e01583c4803b 0x65c4798acf001e)) (q (w 0x79c0138a150dda 0x400385710016 0x9e2068a31152e 0xac2c8851d0371) (w 0x12e0008231036e 0x3c02582af077d 0x65c4798b0b159e 0x3e1ef80010dda)))) (q (q (q (w 0x1a9c007831f1429 0x6ac01c400f923e 0x3b41468287028a 0x255c5f181a10a52) (w 0xddc1d28aa10c3e 0x54007840f0016 0x2a5c51883df004e 0x4382840d0e1e)) (q (w 0x65c28e80ce801f 0x1d144ab83490646 0x192c0a3891f142a 0x364146801513b2) (w 0x745f180d30ae2 0x3c36d80590032 0x5e420680130e1e 0x33740c887050e4a))) (q (q (w 0x42638779157a 0x11a007c0050f06 0x2854010801d86ea 0x3641c182af152e) (w 0x49c187817b1542 0x4c000800f001a 0x6443828179081a 0x1e0c3bc8abd19ba)) (q (w 0x13bc534400f800a 0x1e0c66e8191001e 0x3e0b58005800a 0x1240a0805f00e1) (w 0x12007c00f000a 0x8f2007c00f09e2 0xf04396866b0056 0x193a013c7690ed6)))))) (q (q (q (q (q (w 0x54335823d006a 0x31c3b586a10e5a 0xd62cb80130ed2 0x1600784f70009) (w 0x92007c3830069 0xfa012c0e90992 0x51c00a4035874e 0x4c392830f000e)) (q (w 0x1c48f80148073 0xfe009830f0db6 0x11e1e1802d04c5 0x247c2b880a30a95) (w 0x2c36d801904ee 0x34a2024c00d0026 0x2ef4013404b8e06 0x15bc1d38c3509aa))) (q (q (w 0xff40a940278e06 0xfe024803e809b 0xeec35a86a70e99 0x4c1cf82d10242) (w 0x542bc818680a3 0x23c05481170122 0x28a00ac0130986 0x5608b80150086)) (q (w 0x26b200fc01f1531 0x10e2738d89009e 0x13e4018bd50139 0x14e26c8ccb14d5) (w 0x256436d80b9059d 0x147455f80530a52 0x331c1674057951a 0xe6c045405b951a)))) (q (q (q (w 0x10c01584c5085e 0x3143928d9b000e 0x16c3bd8ac10e0a 0x14a44ac83771572) (w 0x2a3428e8abf00a6 0xefa003c01300ae 0x1c94015813b0736 0x5345608043818a)) (q (w 0x25641bb80070e12 0x2a3455f80530a52 0x1c1402140078026 0x4c55f83771582) (w 0x66c01282268087 0x13447183f71332 0x23245d88b6300d2 0xdc5aa84930386))) (q (q (w 0x9655684d90a4a 0x39400a83a3011d 0xc8401e80b31262 0xddc55c851d0566) (w 0xf7c0d9852912b2 0x5600984d916aa 0x45c00a8051142d 0x14a44ac83770a3a)) (q (w 0x5655c80251546 0xacc19080f10165 0xf7c00a897d0062 0xddc28e84d916aa) (w 0x6cc2948959157e 0x14c02b8a99196e 0x1e5468ab9000e 0x1a00ac0f1017d))))) (q (q (q (w 0x13c455c8a8d0f02 0x4c12440078006 0xde0098334804b 0x11d201ec01306cd) (w 0x4c48e404d8026 0x2e009800a80a3 0x5b202bc01300b1 0x4c06240598026)) (q (w 0x66009801880b7 0x11a02ec013053d 0x4c13140478026 0x106009804080bf) (w 0xf0a009c013004d 0x15c02480d3005a 0x131c1108ac10e0a 0x74157402780a6))) (q (w 0x62c2c58551195e 0x2b043828cc712fa 0x35e458588b1029a 0x14c07680271532) (w 0x295c2498959000e 0xeca8d1572 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,52),(1,249),(2,121),(3,118205553811509),(4,16979255381),(5,140204712976573),(6,1148557008704299215),(7,5172623585556725330058719676325928),(9,1148544913673281576),(10,344403642784465220839516702497113469526057),(12,1148557008570138839),(13,123709890871453),(14,5132063715691137065051628866281512),(15,5030602118635103399098540181757972),(16,257522661737839316826474324009),(17,8322211925),(18,12819202207),(20,2535581006945598143872200264294441),(21,11879686184),(22,11879702568),(23,128108608659496),(24,9150125539249365631007),(25,15099961385),(26,9408875423717089599645),(27,11812462749),(28,9408979014756802945181),(29,7379346223155702169641),(30,12685000861),(31,77078356084381381320933564),(32,9408979023550278246548),(33,74961333623193122991177768),(34,255041944922841821394422276118),(35,12751970344),(36,77078356093391329958748372),(37,9408911461862038290630),(38,17114300561),(39,4739243232086026291824411628417391507148185608),(40,77077544414117043620905126),(42,136347495702615),(44,140202833338525),(45,17114202269),(46,12819341489),(47,12752109725),(57,9150292208173934755960),(65,309519165702374335941498544157),(67,136352931709024),(81,139103053660317),(87,2072801),(95,30528513220555479965835284),(119,1148544913673674942),(135,1116980128896811128),(152,139654621560952),(159,16118796223201508069904591659974524957),(167,1144050652847726677),(179,544759510679549846363074347148),(194,8191210156572640796814),(214,120410550632592),(223,9298010295745312423989),(237,8302025742748487311494),(272,136354475270264),(314,140202833535135),(329,16040902799),(343,17114325164),(377,1144050653183541361),(393,136354542321748),(411,37782141979262745380798493),(618,17114202271),(697,1116994974048518160),(933,3383639),(949,140203706269886),(1052,3547447),(1081,1135043454063018097),(1381,12618104422856248696854),(1385,292188911588520833979833827348),(1387,93694961032856553415680031),(1394,12617964806318856790047),(1572,287233222348656069942127542292),(1618,12544348966810663952413),(1635,140204712845471),(1637,14295171158),(1639,1135043453593198689),(1656,136353804632183),(1686,232759024658453856363122958367),(1714,1148539963522293935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2570404 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x4fa013c4d91995 0x6401f85510692 0xc419080bf1532 0x62c0138a6b01da) (w 0x8845608cc712fa 0x124c4ac8007003a 0x333c5468ab914ae 0x13c42798a8d1572)) (q (w 0x6601283be800f 0x1c00ec7810085 0x9655c8a8d0ea2 0x10454c83830041) (w 0x1c145518abf0072 0x39400f4021800e 0x1e0455f80210072 0x1c2778a6b0062))) (q (q (w 0x945518ab90bda 0x2a34003803512fa 0x13c4279813114ae 0x4c43a8801c803f) (w 0x7655c8a8d000e 0x2ae45468cc7199d 0x28c00a40218262 0x2c024800d1532)) (q (w 0x333c5358007003e 0x844be80310642 0x295c2778a6b0262 0x13c455c801d151a) (w 0xac00c400789e6 0xc003400b806e 0x2c016803c800f 0x6140df400b806e)))) (q (q (q (w 0x2c1df82930056 0x2e1d3876b09aa 0x36003805514f9 0x2e009856f0015) (w 0x16c023802b055d 0x19a400783088027 0xfcc2ee804b03aa 0x1c0c2cb802f15ca)) (q (w 0x2a8c2a888390e96 0x2b4c54c8891110e 0x14c40418ca51892 0x13dc53584b301da) (w 0xacc678800d151a 0x285c0838ab90d96 0x25f452b800714fa 0x2afc3b98ac10016))) (q (q (w 0x3454680af1572 0x3454684fd12b2 0x2ae43b98ac10026 0x3454680af157e) (w 0x341898a8c801f 0x25f400582f28027 0xbd40068a8d0062 0x2452b8ab9001e)) (q (w 0x1c53e80130046 0x3427b8a8c8013 0x2c0a78a6a8017 0x21a007c00714fa) (w 0x21ca004c009001a 0x560068a8d015e 0xe0c027883515ad 0x1c0c01980ef0cd2))))) (q (q (q (q (w 0x766b2805e8033 0x741cd805d02cd 0x163c0d684ab08b2 0x13a00ec01b00b2) (w 0xe0c44b805f050e 0x742a88d2d1596 0x2dc03584970032 0x41c14b86070066)) (q (w 0xd8c026401d8e06 0x1ca00fc9310ae6 0x7400880170076 0x2a8c2cb801f016e) (w 0x16c4be8107008a 0x2a640078cf100b2 0x256455c8aad0052 0x240198a57066e))) (q (q (w 0x29ac0118a170566 0x2a340038a7d0016 0x744be4011801a 0x3dc079810f00b6) (w 0x165c19b895919e2 0xcc15980451546 0xa454c800714fa 0x54560800b14d6)) (q (w 0x285c52b801101fe 0x2a340578abf155a 0x860048ab9001a 0xf41b9828100a1) (w 0x3840ed816506c6 0x6c02d801d002e 0xa8424b80210032 0x181c678893100d6)))) (q (q (q (w 0x2a640228aa30b2e 0x1644be8aad0052 0x24019833712b2 0x29ac0038a7d0566) (w 0x2afc50b80ff0016 0x2ae400a8ac1015e 0x34546801114ae 0x2dc00f805a8023)) (q (w 0x29ac19b89590022 0x2afc00a8ac10016 0xcc0038a7d015e 0xacc0068a8d0012) (w 0x25f2003cab9142e 0x34546803104ea 0x4c00382f514ae 0x3454684fd001e))) (w 0x80050006 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h64 h76 h80 h92 h96 h108 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,Z4051,Z990,Z990⟩,Z1785,Z2663⟩,⟨⟨Z247,Z3689,Z247,Z247⟩,⟨(R u85 Z1156 85),Z4132,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1996 101),Z2882⟩,⟨⟨Z525,Z3870,Z525,Z525⟩,Z1363,(R u108 (R u76 Z2269 76) 108),(R u121 Z3029 121)⟩,⟨⟨(R Z771 u80 80),Z3980,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1551,Z2430,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3557,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1041 u92 92),Z4081,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 Z1873 37),(R Z2695 u120 120)⟩,⟨⟨(R Z323 u5 5),Z3745,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1201,(R Z4150 u120 120),Z1201,Z1201⟩,Z2042,(R u121 Z2931 121)⟩,⟨⟨Z557,Z3900,Z557,Z557⟩,Z1396,Z2335,(R u57 Z3124 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z3999,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u96 Z1586 96),Z2551,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3601,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1077 21),Z4100,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2770⟩,⟨⟨Z377,Z3774,Z377,Z377⟩,⟨(R u121 Z1265 121),Z4166,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2096 121),(R u57 Z2948 57)⟩,⟨⟨Z648,Z3945,Z648,Z648⟩,(R u85 Z1487 85),Z2370,Z3183⟩,⟨⟨Z922,Z4016,Z922,Z922⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2598,Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1109 85),Z4116,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1939 101),Z2824⟩,⟨⟨(R u65 Z443 65),Z3825,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1322,(R Z2192 u44 44),(R u121 Z2981 121)⟩,⟨⟨Z715,Z3962,Z715,Z715⟩,(R u96 Z1527 96),Z2399,Z3237⟩,⟨⟨Z956,Z4033,Z956,Z956⟩,Z1727,Z2647,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3517,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1001,Z4055,Z1001,Z1001⟩,Z1813,Z2667⟩,⟨⟨(R Z272 u5 5),Z3708,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u85 Z1166 85),Z4136,(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z2011,(R u57 Z2918 57)⟩,⟨⟨Z532,Z3875,Z532,Z532⟩,Z1367,(R u37 Z2284 37),(R u121 Z3039 121)⟩,⟨⟨Z779,Z3984,Z779,Z779⟩,Z1570,(R u64 Z2451 64),Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1050 21),Z4085,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1880 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z334,Z3754,Z334,Z334⟩,⟨(R u96 Z1219 96),(R Z4154 u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2055,(R u121 Z2935 121)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z3908,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1447,Z2342,(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4003,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1591,Z2565,Z3372⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3606,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1082 21),Z4104,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u37 Z1908 37),Z2778⟩,⟨⟨(R Z401 u80 80),Z3782,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1277 121),Z2135,(R u57 Z2952 57)⟩,⟨⟨Z677,Z3950,Z677,Z677⟩,Z1500,Z2375,(R Z3207 u128 128)⟩,⟨⟨Z926,Z4021,Z926,Z926⟩,(R u37 (R u1 Z1666 1) 37),Z2613,Z3428⟩⟩,⟨⟨⟨Z157,Z3649,Z157,Z157⟩,⟨Z1129,(R Z4120 u120 120),Z1129,Z1129⟩,Z1958,Z2849⟩,⟨⟨Z469,Z3835,Z469,Z469⟩,(R Z1335 u92 92),(R u108 Z2201 108),(R u57 Z3001 57)⟩,⟨⟨(R Z723 u80 80),Z3967,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1533,Z2411,(R Z3260 u128 128)⟩,⟨⟨Z967,Z4038,Z967,Z967⟩,Z1734,Z2651,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1013,Z4059,Z1013,Z1013⟩,Z1821,Z2681⟩,⟨⟨Z288,Z3715,Z288,Z288⟩,⟨(R u85 Z1170 85),Z4140,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2023,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z541 76),Z3880,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1386,(R u37 Z2291 37),(R Z3076 u44 44)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z3991,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,(R Z1574 u32 32),Z2488,Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1060 85),Z4090,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z348 u69 69),Z3759,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1235,Z4158,Z1235,Z1235⟩,Z2064,(R u121 Z2939 121)⟩,⟨⟨Z621,Z3915,Z621,Z621⟩,(R u21 Z1461 21),Z2348,(R u64 Z3160 64)⟩,⟨⟨Z897,Z4008,Z897,Z897⟩,Z1597,Z2583,Z3390⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3612,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1086 21),Z4108,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u37 Z1913 37),Z2799⟩,⟨⟨(R u1 Z408 1),Z3789,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1305,(R Z2141 u44 44),(R u57 Z2956 57)⟩,⟨⟨Z684,Z3954,Z684,Z684⟩,Z1517,Z2382,Z3211⟩,⟨⟨Z932,Z4025,Z932,Z932⟩,(R u101 (R u65 Z1692 65) 101),Z2619,Z3446⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3656,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u21 Z1133 21),Z4124,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1970 37),(R Z2856 u120 120)⟩,⟨⟨(R Z480 u12 12),Z3858,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1339,(R u108 (R u76 Z2256 76) 108),(R u57 Z3011 57)⟩,⟨⟨Z735,Z3971,Z735,Z735⟩,(R u96 Z1539 96),Z2420,(R u64 Z3265 64)⟩,⟨⟨Z971,Z4042,Z971,Z971⟩,Z1762,Z2655,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u92 92),Z4063,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R Z1840 u44 44),Z2688⟩,⟨⟨(R Z298 u69 69),Z3722,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1188,Z4145,Z1188,Z1188⟩,Z2031,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z546 76),Z3892,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1390 u92 92),(R u101 Z2317 101),(R u57 Z3111 57)⟩,⟨⟨Z830,Z3995,Z830,Z830⟩,(R u96 Z1582 96),Z2537,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1068 85),(R Z4096 u120 120),(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1895 101),Z2753⟩,⟨⟨Z360,Z3765,Z360,Z360⟩,⟨(R u57 Z1248 57),(R Z4162 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨(R Z643 u5 5),Z3941,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1470,Z2361,Z3168⟩,⟨⟨Z903,Z4012,Z903,Z903⟩,(R u96 Z1634 96),Z2591,Z3408⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1105 85),Z4112,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 Z1935 101),Z2811⟩,⟨⟨(R u1 Z423 1),Z3813,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1312,Z2170,(R u121 Z2976 121)⟩,⟨⟨Z692,Z3958,Z692,Z692⟩,(R Z1522 u32 32),Z2389,(R u64 Z3221 64)⟩,⟨⟨Z943,Z4029,Z943,Z943⟩,Z1712,Z2641,Z3460⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3665,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u21 Z1143 21),Z4128,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u101 Z1985 101),(R u64 Z2867 64)⟩,⟨⟨(R u76 Z497 76),Z3863,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1353,(R u108 (R u76 Z2264 76) 108),(R u57 Z3015 57)⟩,⟨⟨Z745,Z3975,Z745,Z745⟩,Z1543,Z2426,(R u64 Z3270 64)⟩,⟨⟨Z982,(R Z4046 u120 120),Z982,Z982⟩,Z1773,Z2659,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z992,Z4052,Z992,Z992⟩,Z1788,Z2664⟩,⟨⟨Z261,Z3690,Z261,Z261⟩,⟨(R u85 Z1157 85),Z4133,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1997 101),(R u57 Z2915 57)⟩,⟨⟨Z528,Z3871,Z528,Z528⟩,Z1364,(R u108 Z2270 108),(R u121 Z3036 121)⟩,⟨⟨(R Z773 u80 80),Z3981,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1553,Z2435,(R u64 Z3281 64)⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨(R u21 Z1044 21),Z4082,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1875 37),(R Z2696 u120 120)⟩,⟨⟨(R Z326 u5 5),Z3746,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1206 u32 32),Z4151,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2046,(R u121 Z2932 121)⟩,⟨⟨Z558,Z3901,Z558,Z558⟩,Z1398,Z2336,Z3129⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4000,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u96 Z1587 96),Z2560,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3602,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1078 21),Z4101,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1905,Z2771⟩,⟨⟨Z379,Z3775,Z379,Z379⟩,⟨(R u121 Z1268 121),Z4167,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2102 121),(R u57 Z2949 57)⟩,⟨⟨(R Z669 u69 69),Z3947,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1488 85),Z2371,Z3204⟩,⟨⟨Z923,Z4017,Z923,Z923⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2606,Z3418⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨(R u85 Z1111 85),Z4117,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1940 101),Z2829⟩,⟨⟨(R u65 Z447 65),Z3829,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1331,(R Z2193 u44 44),(R u121 Z2982 121)⟩,⟨⟨(R Z718 u80 80),Z3963,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u96 Z1529 96),Z2400,Z3257⟩,⟨⟨Z957,Z4034,Z957,Z957⟩,Z1728,Z2648,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1010,Z4056,Z1010,Z1010⟩,Z1814,Z2675⟩,⟨⟨Z284,Z3710,Z284,Z284⟩,⟨(R u85 Z1167 85),(R Z4137 u120 120),(R u85 Z1167 85),(R u85 Z1167 85)⟩,Z2016,(R u57 Z2920 57)⟩,⟨⟨(R Z533 u12 12),Z3876,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1381,(R u37 Z2285 37),(R u121 Z3040 121)⟩,⟨⟨Z781,Z3985,Z781,Z781⟩,Z1571,(R Z2457 u44 44),Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1053 21),Z4086,(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u37 Z1885 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,⟨(R u96 Z1222 96),(R Z4155 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R Z2060 u120 120),(R u121 Z2936 121)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z3909,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u21 Z1449 21),Z2345,(R u121 Z3143 121)⟩,⟨⟨Z883,Z4004,Z883,Z883⟩,Z1592,Z2567,Z3375⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3608,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1083 21),Z4105,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1910 37),Z2796⟩,⟨⟨(R Z403 u80 80),Z3783,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1288,(R Z2138 u44 44),(R u57 Z2953 57)⟩,⟨⟨Z678,Z3951,Z678,Z678⟩,Z1506,Z2377,(R Z3208 u128 128)⟩,⟨⟨Z927,Z4022,Z927,Z927⟩,(R u37 (R u1 Z1672 1) 37),Z2615,Z3430⟩⟩,⟨⟨⟨Z160,Z3651,Z160,Z160⟩,⟨(R u21 Z1130 21),Z4121,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1959 37),Z2850⟩,⟨⟨Z477,Z3840,Z477,Z477⟩,(R Z1336 u92 92),(R u108 Z2205 108),(R u57 Z3002 57)⟩,⟨⟨Z724,Z3968,Z724,Z724⟩,Z1536,Z2414,(R Z3261 u128 128)⟩,⟨⟨Z968,Z4039,Z968,Z968⟩,Z1735,Z2652,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1014,Z4060,Z1014,Z1014⟩,Z1822,Z2682⟩,⟨⟨(R Z294 u69 69),Z3716,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1171 85),Z4141,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2028,(R u57 Z2924 57)⟩,⟨⟨(R u76 Z543 76),Z3881,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1387,(R u37 Z2296 37),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z3992,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,(R Z1575 u32 32),(R u57 Z2490 57),Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1062 85),Z4092,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3762,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 Z1239 57),Z4159,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨Z622,Z3916,Z622,Z622⟩,(R u21 Z1462 21),Z2353,(R u64 Z3161 64)⟩,⟨⟨Z898,(R Z4009 u120 120),Z898,Z898⟩,Z1598,Z2588,Z3392⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z4109,Z1102,Z1102⟩,(R u37 Z1914 37),(R Z2802 u120 120)⟩,⟨⟨(R u1 Z414 1),Z3791,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1309,Z2142,(R u121 Z2973 121)⟩,⟨⟨Z687,Z3955,Z687,Z687⟩,Z1518,Z2383,(R u64 Z3214 64)⟩,⟨⟨Z934,Z4026,Z934,Z934⟩,(R u101 (R u65 Z1698 65) 101),Z2627,Z3447⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3658,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u21 Z1140 21),Z4125,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1971 37),(R u64 Z2861 64)⟩,⟨⟨(R u76 Z486 76),Z3859,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1340 u92 92),(R u108 (R u76 Z2258 76) 108),(R u57 Z3012 57)⟩,⟨⟨Z740,Z3972,Z740,Z740⟩,(R u96 Z1540 96),Z2421,(R u64 Z3266 64)⟩,⟨⟨Z972,Z4043,Z972,Z972⟩,Z1765,Z2656,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u92 92),Z4064,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R Z1842 u44 44),Z2689⟩,⟨⟨Z305,Z3724,Z305,Z305⟩,⟨Z1189,Z4146,Z1189,Z1189⟩,Z2032,(R u57 Z2928 57)⟩,⟨⟨(R u76 Z547 76),Z3896,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1391 u92 92),Z2325,(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3996,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u96 Z1583 96),Z2541,Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1069 85),Z4097,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1896 101),Z2764⟩,⟨⟨Z370,Z3767,Z370,Z370⟩,⟨(R u57 Z1251 57),(R Z4163 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u57 Z2080 57),(R u121 Z2945 121)⟩,⟨⟨(R Z644 u5 5),Z3942,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1475 85),Z2365,(R u64 Z3172 64)⟩,⟨⟨Z906,Z4013,Z906,Z906⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2592,Z3410⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1106 85),Z4113,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1936 101),Z2812⟩,⟨⟨Z429,Z3817,Z429,Z429⟩,Z1313,Z2187,(R u121 Z2977 121)⟩,⟨⟨Z693,Z3959,Z693,Z693⟩,(R Z1523 u32 32),Z2392,Z3225⟩,⟨⟨Z944,(R Z4030 u120 120),Z944,Z944⟩,Z1723,Z2642,Z3465⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3666,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u21 Z1144 21),(R Z4129 u120 120),(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u101 Z1986 101),(R u64 Z2868 64)⟩,⟨⟨(R u76 Z499 76),Z3864,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1355,(R u108 (R u76 Z2265 76) 108),(R u121 Z3026 121)⟩,⟨⟨Z747,(R Z3977 u120 120),Z747,Z747⟩,Z1544,Z2427,(R u64 Z3272 64)⟩,⟨⟨Z983,Z4047,Z983,Z983⟩,Z1774,Z2660,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3514,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z995,Z4053,Z995,Z995⟩,Z1810,Z2665⟩,⟨⟨Z265,Z3696,Z265,Z265⟩,⟨(R u85 Z1158 85),Z4134,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1998 101),(R u57 Z2916 57)⟩,⟨⟨Z530,Z3872,Z530,Z530⟩,Z1365,Z2276,(R u121 Z3037 121)⟩,⟨⟨(R Z774 u80 80),Z3982,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1565,(R u64 Z2438 64),(R u64 (R Z3288 u32 32) 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1046 21),Z4083,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1876 37),(R Z2698 u120 120)⟩,⟨⟨Z331,Z3749,Z331,Z331⟩,⟨(R u96 Z1213 96),Z4152,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2048,(R u121 Z2933 121)⟩,⟨⟨Z564,Z3902,Z564,Z564⟩,Z1403,Z2340,(R u121 Z3132 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4001,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u96 Z1588 96),Z2562,Z3351⟩⟩,⟨⟨⟨Z87,Z3603,Z87,Z87⟩,⟨(R u21 Z1080 21),Z4102,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1906 37),Z2776⟩,⟨⟨Z398,Z3776,Z398,Z398⟩,(R u121 Z1271 121),Z2112,(R u57 Z2950 57)⟩,⟨⟨(R Z670 u69 69),Z3948,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1490 85),Z2372,(R Z3205 u128 128)⟩,⟨⟨Z924,Z4018,Z924,Z924⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2607,Z3424⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u85 Z1112 85),Z4118,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1941 101),Z2830⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,Z1333,(R Z2194 u44 44),Z2999⟩,⟨⟨(R Z720 u80 80),Z3964,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u96 Z1530 96),Z2401,(R Z3258 u128 128)⟩,⟨⟨Z959,Z4036,Z959,Z959⟩,Z1729,Z2649,Z3475⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1011,Z4057,Z1011,Z1011⟩,Z1818,Z2676⟩,⟨⟨Z286,Z3712,Z286,Z286⟩,⟨(R u85 Z1168 85),Z4138,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z2017,(R u57 Z2921 57)⟩,⟨⟨(R Z534 u12 12),Z3877,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1384,(R u37 Z2287 37),(R u121 Z3041 121)⟩,⟨⟨Z786,Z3986,Z786,Z786⟩,Z1572,(R u108 Z2472 108),Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1057 21),Z4087,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z343,Z3757,Z343,Z343⟩,⟨(R u96 Z1225 96),Z4156,(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R Z2062 u120 120),(R u121 Z2937 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3911,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u21 Z1452 21),Z2346,(R u121 Z3144 121)⟩,⟨⟨Z894,Z4006,Z894,Z894⟩,Z1595,Z2568,Z3384⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3609,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1084 21),Z4106,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R u37 Z1911 37),Z2797⟩,⟨⟨(R Z404 u80 80),Z3784,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1294,(R Z2139 u44 44),(R u57 Z2954 57)⟩,⟨⟨Z681,Z3952,Z681,Z681⟩,Z1507,Z2378,Z3209⟩,⟨⟨Z929,Z4023,Z929,Z929⟩,(R u37 (R u1 Z1677 1) 37),Z2616,Z3441⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3652,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u21 Z1131 21),Z4122,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1960 37),Z2852⟩,⟨⟨Z478,Z3841,Z478,Z478⟩,(R Z1337 u92 92),Z2222,(R u57 Z3003 57)⟩,⟨⟨Z731,Z3969,Z731,Z731⟩,(R u96 Z1537 96),Z2416,(R Z3262 u128 128)⟩,⟨⟨Z969,Z4040,Z969,Z969⟩,Z1750,Z2653,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1015,(R Z4061 u120 120),Z1015,Z1015⟩,Z1825,Z2683⟩,⟨⟨(R Z296 u69 69),Z3718,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1180,Z4142,Z1180,Z1180⟩,Z2029,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z544 76),Z3882,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1388 u92 92),Z2299,Z3105⟩,⟨⟨(R (R Z802 u12 12) u32 32),Z3993,(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,(R Z1577 u32 32),Z2511,Z3326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1065 85),Z4094,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3763,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 Z1242 57),Z4160,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨(R Z640 u5 5),Z3917,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1464 21),Z2358,(R u64 Z3162 64)⟩,⟨⟨Z899,(R Z4010 u120 120),Z899,Z899⟩,Z1599,Z2589,Z3397⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1103 85),(R Z4110 u120 120),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1932 101),(R Z2803 u120 120)⟩,⟨⟨(R u1 Z417 1),Z3792,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1310,(R Z2143 u44 44),(R u121 Z2974 121)⟩,⟨⟨Z688,Z3956,Z688,Z688⟩,Z1519,Z2387,(R u64 Z3219 64)⟩,⟨⟨Z936,Z4027,Z936,Z936⟩,(R u101 (R u65 Z1703 65) 101),Z2630,Z3449⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3661,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u21 Z1141 21),Z4126,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1972 37),Z2862⟩,⟨⟨(R u76 Z488 76),Z3861,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1341,(R u108 (R u76 Z2259 76) 108),(R u57 Z3013 57)⟩,⟨⟨Z742,Z3973,Z742,Z742⟩,(R u96 Z1541 96),Z2424,(R u64 Z3267 64)⟩,⟨⟨Z979,Z4044,Z979,Z979⟩,Z1770,Z2657,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1039 u92 92),Z4079,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R Z1843 u44 44),Z2693⟩,⟨⟨Z308,Z3733,Z308,Z308⟩,⟨Z1194,Z4147,Z1194,Z1194⟩,Z2034,(R u57 Z2929 57)⟩,⟨⟨(R u76 Z548 76),Z3897,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1392 u92 92),Z2329,(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3997,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u96 Z1584 96),Z2547,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4098,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1898 101),Z2765⟩,⟨⟨Z372,Z3769,Z372,Z372⟩,⟨(R u57 Z1254 57),(R Z4164 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u57 Z2083 57),Z2946⟩,⟨⟨Z645,Z3943,Z645,Z645⟩,(R u85 Z1478 85),Z2367,(R u64 Z3174 64)⟩,⟨⟨Z908,Z4014,Z908,Z908⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2593,Z3412⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1107 85),Z4114,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1937 101),Z2813⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1314,Z2188,(R u121 Z2978 121)⟩,⟨⟨Z694,Z3960,Z694,Z694⟩,(R Z1524 u32 32),Z2394,Z3227⟩,⟨⟨Z945,Z4031,Z945,Z945⟩,Z1724,Z2644,Z3467⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3668,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u21 Z1145 21),Z4130,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u101 Z1988 101),(R u64 Z2874 64)⟩,⟨⟨(R u76 Z501 76),Z3866,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1358,(R u108 (R u76 Z2267 76) 108),(R u121 Z3027 121)⟩,⟨⟨Z748,Z3978,Z748,Z748⟩,Z1545,Z2428,(R u64 Z3275 64)⟩,⟨⟨Z985,Z4048,Z985,Z985⟩,Z1775,Z2661,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3515,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z997,Z4054,Z997,Z997⟩,Z1811,Z2666⟩,⟨⟨(R Z270 u5 5),Z3707,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1159 85),Z4135,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z2000 101),(R u57 Z2917 57)⟩,⟨⟨Z531,Z3874,Z531,Z531⟩,Z1366,(R u37 Z2278 37),(R u121 Z3038 121)⟩,⟨⟨(R Z775 u80 80),Z3983,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1566,(R u64 Z2445 64),Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1048 21),Z4084,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u37 Z1879 37),(R Z2699 u120 120)⟩,⟨⟨Z333,Z3752,Z333,Z333⟩,⟨(R u96 Z1216 96),Z4153,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2052,(R u121 Z2934 121)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z3906,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1409,Z2341,(R u121 Z3137 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4002,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u96 Z1589 96),Z2563,Z3353⟩⟩,⟨⟨⟨Z88,Z3604,Z88,Z88⟩,⟨(R u21 Z1081 21),Z4103,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1907 37),Z2777⟩,⟨⟨(R Z400 u80 80),Z3780,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1274 121),Z2117,(R u57 Z2951 57)⟩,⟨⟨Z671,Z3949,Z671,Z671⟩,(R u85 Z1493 85),Z2374,(R Z3206 u128 128)⟩,⟨⟨Z925,Z4020,Z925,Z925⟩,Z1659,Z2610,Z3427⟩⟩,⟨⟨⟨Z151,Z3647,Z151,Z151⟩,⟨Z1128,Z4119,Z1128,Z1128⟩,Z1957,Z2832⟩,⟨⟨Z466,Z3833,Z466,Z466⟩,Z1334,(R Z2195 u44 44),(R u57 Z3000 57)⟩,⟨⟨(R Z721 u80 80),Z3965,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1532,Z2406,(R Z3259 u128 128)⟩,⟨⟨Z962,Z4037,Z962,Z962⟩,Z1732,Z2650,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1012,Z4058,Z1012,Z1012⟩,Z1819,Z2677⟩,⟨⟨Z287,Z3713,Z287,Z287⟩,⟨(R u85 Z1169 85),Z4139,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z2022,(R u57 Z2922 57)⟩,⟨⟨(R u76 Z539 76),Z3878,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1385,(R u37 Z2290 37),Z3052⟩,⟨⟨Z792,Z3990,Z792,Z792⟩,Z1573,(R (R Z2485 u80 80) u128 128),Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4089,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z344,Z3758,Z344,Z344⟩,⟨(R Z1231 u120 120),Z4157,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R Z2063 u120 120),(R u121 Z2938 121)⟩,⟨⟨Z619,(R Z3914 u120 120),Z619,Z619⟩,(R u21 Z1456 21),Z2347,Z3158⟩,⟨⟨Z896,Z4007,Z896,Z896⟩,Z1596,Z2580,Z3385⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3610,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1085 21),Z4107,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1912 37),Z2798⟩,⟨⟨Z406,Z3786,Z406,Z406⟩,Z1296,(R Z2140 u44 44),(R u57 Z2955 57)⟩,⟨⟨Z683,Z3953,Z683,Z683⟩,Z1510,Z2381,(R Z3210 u128 128)⟩,⟨⟨Z930,Z4024,Z930,Z930⟩,(R u37 (R u1 Z1678 1) 37),Z2618,Z3445⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3653,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u21 Z1132 21),Z4123,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R u37 Z1969 37),(R Z2855 u120 120)⟩,⟨⟨Z479,Z3854,Z479,Z479⟩,(R Z1338 u92 92),(R u108 (R u76 Z2253 76) 108),(R u57 Z3010 57)⟩,⟨⟨Z734,Z3970,Z734,Z734⟩,(R u96 Z1538 96),Z2418,Z3263⟩,⟨⟨Z970,Z4041,Z970,Z970⟩,Z1760,Z2654,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z4062,Z1022,Z1022⟩,(R Z1839 u44 44),Z2687⟩,⟨⟨(R Z297 u69 69),Z3721,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1182,(R Z4144 u120 120),Z1182,Z1182⟩,Z2030,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z545 76),Z3885,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1389 u92 92),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨(R (R Z803 u12 12) u32 32),Z3994,(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,(R u96 Z1580 96),(R u121 Z2516 121),Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1066 85),(R Z4095 u120 120),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨(R u57 Z1245 57),Z4161,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨(R Z642 u5 5),Z3940,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1467 21),Z2359,Z3166⟩,⟨⟨Z901,Z4011,Z901,Z901⟩,Z1605,Z2590,Z3399⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1104 85),Z4111,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1934 101),Z2806⟩,⟨⟨(R u1 Z420 1),Z3810,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1311,Z2168,(R u121 Z2975 121)⟩,⟨⟨Z689,(R Z3957 u120 120),Z689,Z689⟩,Z1520,Z2388,(R u64 Z3220 64)⟩,⟨⟨Z941,Z4028,Z941,Z941⟩,(R u101 (R u65 Z1704 65) 101),Z2639,Z3458⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3663,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u21 Z1142 21),Z4127,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1973 37),Z2863⟩,⟨⟨(R u76 Z496 76),Z3862,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1349,(R u108 (R u76 Z2262 76) 108),(R u57 Z3014 57)⟩,⟨⟨Z744,Z3974,Z744,Z744⟩,(R u96 Z1542 96),Z2425,(R u64 Z3269 64)⟩,⟨⟨Z980,Z4045,Z980,Z980⟩,Z1771,Z2658,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1040 u92 92),Z4080,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R Z1844 u44 44),(R Z2694 u120 120)⟩,⟨⟨Z317,Z3742,Z317,Z317⟩,⟨Z1195,Z4148,Z1195,Z1195⟩,Z2035,(R u121 Z2930 121)⟩,⟨⟨Z555,Z3898,Z555,Z555⟩,Z1393,Z2330,(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z3998,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u96 Z1585 96),Z2548,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3598,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z4099,Z1076,Z1076⟩,(R u101 Z1901 101),Z2766⟩,⟨⟨Z376,Z3773,Z376,Z376⟩,⟨Z1256,Z4165,Z1256,Z1256⟩,(R u121 Z2093 121),(R u57 Z2947 57)⟩,⟨⟨Z647,Z3944,Z647,Z647⟩,(R u85 Z1481 85),Z2369,Z3178⟩,⟨⟨Z920,Z4015,Z920,Z920⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2594,Z3415⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1108 85),Z4115,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1938 101),Z2823⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1320,(R Z2191 u44 44),(R u121 Z2979 121)⟩,⟨⟨Z695,Z3961,Z695,Z695⟩,(R Z1526 u32 32),Z2395,Z3231⟩,⟨⟨Z946,Z4032,Z946,Z946⟩,Z1726,Z2646,Z3469⟩⟩,⟨⟨⟨Z190,Z3670,Z190,Z190⟩,⟨Z1154,Z4131,Z1154,Z1154⟩,(R u101 Z1995 101),Z2875⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,Z1362,(R u108 (R u76 Z2268 76) 108),(R u121 Z3028 121)⟩,⟨⟨Z749,Z3979,Z749,Z749⟩,Z1546,Z2429,(R u64 Z3276 64)⟩,⟨⟨Z989,Z4049,Z989,Z989⟩,Z1782,Z2662,Z3508⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
