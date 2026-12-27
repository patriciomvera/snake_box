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
private def s1877090 : Store4 := (node (node (node (node (node (lf 57349) (lf 16980091061) (lf 123709958095064) (lf 3326251)) (node (lf 1237015) (lf 745549) (lf 68726792429613) (lf 3359067)) (node (lf 1297089471455658000) (lf 102762089264516544363790356) (lf 8523800663) (lf 98966515908636)) (node (lf 1450153) (lf 104576584825608357357961242) (lf 8523817057) (lf 138553498501216))) (node (node (lf 4764917767) (lf 17114325175) (lf 134156258181349) (lf 3522871)) (node (lf 118757323341960) (lf 14832771277) (lf 16040960209) (lf 3342691)) (node (lf 56628540203047) (lf 103366625961301253300994070) (lf 113643491687329514818043960) (lf 139648580960286)) (node (lf 93091568025198314593337364) (lf 123709890977949) (lf 3178761) (lf 93091568025198314593337364))) (node (node (lf 25840603750407) (lf 125907840344261) (lf 135255904018630) (lf 3293509)) (node (lf 51131384569883) (lf 13893165199) (lf 2056437) (lf 3482023)) (node (lf 11812544648) (lf 53332287348809) (lf 16980599003) (lf 123156577386536)) (node (lf 93696104730989123407855638) (lf 53332690034775) (lf 3293463) (lf 93696104730989123407855638))) (node (node (lf 1812127763) (lf 117661570236615) (lf 16712016103) (lf 3293515)) (node (lf 52231030431759) (lf 15101206729) (lf 16980582645) (lf 3342715)) (node (lf 3288719399) (lf 136904298930389) (lf 2089087) (lf 123157516910646)) (node (lf 8254906427) (lf 123710025162911) (lf 3326245) (lf 8254906427)))) (node (node (node (lf 1409359877) (lf 34638576148511) (lf 6913040483) (lf 3244337)) (node (lf 30238650327047) (lf 1794255) (lf 15906676941) (lf 3277149)) (node (lf 55528894308389) (lf 102762974726248130400518164) (lf 7986667575) (lf 125354795368476)) (node (lf 3557187603) (lf 53332555817045) (lf 3187075) (lf 139653278580836))) (node (node (lf 40134925950983) (lf 1556668) (lf 1892455) (lf 3277117)) (node (lf 14496727176) (lf 15906480269) (lf 129757943038128) (lf 3506533)) (node (lf 10847144912193109417990) (lf 103367511432038389123694614) (lf 1121531563521933528) (lf 1638472)) (node (lf 12617949332) (lf 139103322218709) (lf 3244301) (lf 12617949332))) (node (node (lf 13825605775) (lf 125358017413317) (lf 57731273498665) (lf 3227975)) (node (lf 85835946946058649289785356) (lf 1712209) (lf 2056403) (lf 3506547)) (node (lf 483373) (lf 66526963769429) (lf 8389615709) (lf 139649252048936)) (node (lf 12752183446) (lf 69825364451415) (lf 3326235) (lf 12752183446))) (node (node (lf 29139004465171) (lf 48933166948361) (lf 136904835915945) (lf 3244369)) (node (lf 86441664369572614550765582) (lf 6107603027) (lf 16980549861) (lf 3383707)) (node (lf 4228243495) (lf 16711885013) (lf 69827243663455) (lf 138550679928886)) (node (lf 1548349) (lf 140202699612375) (lf 3309863) (lf 1548349)))) (node (node (node (lf 2483200005) (lf 69823216672799) (lf 55531981545509) (lf 3391797)) (node (lf 10256632915856606773254) (lf 6241787981) (lf 69826438291535) (lf 3318163)) (node (lf 10773348923201055662084) (lf 9003002018649834406036) (lf 16712130743) (lf 1294366)) (node (lf 1482805) (lf 68725987057749) (lf 3260675) (lf 1482805))) (node (node (lf 11342585993) (lf 1613893) (lf 108203214782563847118798918) (lf 3244351)) (node (lf 10404368998033204142098) (lf 6375989319) (lf 974899) (lf 3457383)) (node (lf 26940786663433) (lf 9076798002144061571222) (lf 8523849851) (lf 1867876)) (node (lf 134153036538004) (lf 139103322218653) (lf 3326223) (lf 134153036538004))) (node (node (lf 26940249612297) (lf 56630151028807) (lf 66527500738633) (lf 3375433)) (node (lf 846763051944411276) (lf 12396644407632502292552) (lf 8121131109) (lf 3408249)) (node (lf 4094042157) (lf 119311441764553) (lf 8389369917) (lf 117659824472116)) (node (lf 31339772813353) (lf 69825364418591) (lf 3211553) (lf 31339772813353))) (node (node (lf 46731190509573) (lf 99135754527527676485877768) (lf 136904835899593) (lf 3473749)) (node (lf 999903581552459926) (lf 14698586323) (lf 16443547829) (lf 3342721)) (node (lf 7449600047) (lf 16711885001) (lf 1148555360443678942) (lf 126457259802696)) (node (lf 33538661785629) (lf 122609976598687) (lf 3457321) (lf 33538661785629)))) (node (node (node (lf 1543577607) (lf 11732696719070832541726) (lf 107598678058756990325784612) (lf 3359031)) (node (lf 14429905047) (lf 5167947789) (lf 17114718439) (lf 3162467)) (node (lf 56628003282983) (lf 1761367) (lf 16577781975) (lf 123155906297886)) (node (lf 31339638464533) (lf 68725718556701) (lf 3350935) (lf 31339638464533))) (node (node (lf 24740957921293) (lf 55531042086981) (lf 1108016365787996358) (lf 3547567)) (node (lf 14631010459) (lf 6375989263) (lf 811059) (lf 3309933)) (node (lf 89464347826474012186542088) (lf 1777753) (lf 8523833403) (lf 2080894)) (node (lf 30239992635415) (lf 139103053652125) (lf 3227925) (lf 30239992635415))) (node (node (lf 97316511015049) (lf 56630687883271) (lf 15638257893) (lf 3162443)) (node (lf 52231030448159) (lf 15101206735) (lf 8389566549) (lf 3187075)) (node (lf 4094009357) (lf 136904298930391) (lf 1139548161054703804) (lf 136351522422836)) (node (lf 4228358203) (lf 140202833862875) (lf 3195173) (lf 4228358203))) (node (node (lf 12147990677) (lf 8560262142083443769540) (lf 15638012073) (lf 3408215)) (node (lf 53328528793617) (lf 51132995624981) (lf 8121147495) (lf 138548129792016)) (node (lf 26941189333009) (lf 6241869851) (lf 1148553160883421374) (lf 138552827412566)) (node (lf 11658900734477227950108) (lf 6510338141) (lf 3195179) (lf 11658900734477227950108))))) (node (node (node (node (lf 155653) (lf 16980091037) (lf 123709958095056) (lf 3457325)) (node (lf 30238650327059) (lf 745551) (lf 1639370194458083372) (lf 3391835)) (node (lf 29140078370853) (lf 102762974726248130400632852) (lf 8523800631) (lf 100066027552796)) (node (lf 1450129) (lf 14967087323) (lf 8389599329) (lf 139653010145376))) (node (node (lf 4765048839) (lf 17114325151) (lf 129757943210180) (lf 3359035)) (node (lf 14496743572) (lf 14832738501) (lf 16040960177) (lf 3375461)) (node (lf 56628540137479) (lf 103367511432038939215151126) (lf 1121531563521933528) (lf 1376296)) (node (lf 93091568007182266614972436) (lf 139103053766869) (lf 3211529) (lf 93091568007182266614972436))) (node (node (lf 9961593105863934074886) (lf 125908377215173) (lf 1908841) (lf 3342661)) (node (lf 33537319477269) (lf 16040845519) (lf 2007251) (lf 3359091)) (node (lf 15570698409) (lf 66526963769431) (lf 17114816731) (lf 125355600674856)) (node (lf 93696104703966975552176150) (lf 53332690001999) (lf 3162395) (lf 93696104703966975552176150))) (node (node (lf 3422740499) (lf 126457663258823) (lf 15638257865) (lf 3342667)) (node (lf 86440483642843358226989070) (lf 123709085524113) (lf 16712114405) (lf 3391869)) (node (lf 4228259887) (lf 15101272277) (lf 8523833439) (lf 125356540198966)) (node (lf 3959840795) (lf 140202833862863) (lf 3162407) (lf 3959840795)))) (node (node (node (lf 2483101701) (lf 69823216705591) (lf 194620404039779) (lf 3277107)) (node (lf 47830836371463) (lf 14631420108) (lf 16980484301) (lf 3342685)) (node (lf 55528088969221) (lf 121510599237829) (lf 17114800375) (lf 126454307012636)) (node (lf 3959873587) (lf 68725718605909) (lf 3195139) (lf 138553901154406))) (node (node (lf 40134926016521) (lf 12752224432) (lf 61029808365639) (lf 3326269)) (node (lf 1269787) (lf 1695823) (lf 958547) (lf 3539301)) (node (lf 1384489) (lf 135804653068487) (lf 136905708339416) (lf 1736788)) (node (lf 16376103093) (lf 123709890928797) (lf 3260685) (lf 16376103093))) (node (node (lf 13825720463) (lf 125358554284229) (lf 66527500755017) (lf 3260743)) (node (lf 85837127663781805736280076) (lf 53331750412361) (lf 137455464251602) (lf 3539315)) (node (lf 483375) (lf 66526426865737) (lf 8389615677) (lf 100067638165556)) (node (lf 16510337207) (lf 52232909938719) (lf 3522845) (lf 16510337207))) (node (node (lf 46731190509587) (lf 99135754527527676485877828) (lf 16712016101) (lf 3342673)) (node (lf 122608365592731) (lf 5704933395) (lf 16980549845) (lf 3408255)) (node (lf 3154436111) (lf 136904298930377) (lf 69827243532351) (lf 139650191573046)) (node (lf 33539064504349) (lf 122610245099679) (lf 3326247) (lf 33539064504349)))) (node (node (node (lf 4630683653) (lf 69823216607263) (lf 59930162274341) (lf 3473717)) (node (lf 10256777031044682629126) (lf 7315529805) (lf 69826438291503) (lf 3342687)) (node (lf 10773348927599370608644) (lf 9002984002601856041108) (lf 17114783975) (lf 98966650126366)) (node (lf 31339638579221) (lf 53332555767837) (lf 3293443) (lf 31339638579221))) (node (node (lf 13490069641) (lf 46734412161093) (lf 108203214782563847118798886) (lf 3277119)) (node (lf 10404369013426501156891) (lf 7449731143) (lf 1007715) (lf 3539303)) (node (lf 31338833174537) (lf 9076770979996205891734) (lf 8389615707) (lf 1884262)) (node (lf 134153036538004) (lf 139103053717709) (lf 3522833) (lf 134153036538004))) (node (node (lf 44532435656713) (lf 56630687899719) (lf 66527500738601) (lf 3408201)) (node (lf 990895282651824268) (lf 12396576851988690042896) (lf 8121131093) (lf 3473785)) (node (lf 7315267629) (lf 136903762043093) (lf 68726792364093) (lf 123157382692916)) (node (lf 66524279136309) (lf 69825364353055) (lf 3244321) (lf 66524279136309))) (node (node (lf 46732801187861) (lf 99135754527527676485861384) (lf 136904835899561) (lf 3490133)) (node (lf 999903581552427150) (lf 14698602707) (lf 16443416757) (lf 1179664)) (node (lf 7449468943) (lf 9150593986187843240136) (lf 1148555360443678910) (lf 136352864600136)) (node (lf 68723570810925) (lf 140202699579551) (lf 3506473) (lf 68723570810925)))) (node (node (node (lf 4764803079) (lf 11732696719070832476190) (lf 107598678076773038304034852) (lf 3408183)) (node (lf 117659959279767) (lf 7315628109) (lf 16040911055) (lf 3195235)) (node (lf 30239321546759) (lf 48934106488855) (lf 16577781943) (lf 125354929586206)) (node (lf 33538661720085) (lf 105181121531399715726917660) (lf 3416479) (lf 33538661720085))) (node (node (lf 9887797121270329483268) (lf 55531042021381) (lf 135255904026855) (lf 3178821)) (node (lf 1286173) (lf 14027448519) (lf 679987) (lf 3342701)) (node (lf 89464347826477860678582280) (lf 53332287348821) (lf 8255135803) (lf 98967321215016)) (node (lf 34638307581975) (lf 8265136760400524181660) (lf 3277077) (lf 34638307581975))) (node (node (lf 936845489248256136) (lf 12027736546106405347334) (lf 136904835916005) (lf 3195211)) (node (lf 17044242358287) (lf 123709085556937) (lf 7852564565) (lf 3219847)) (node (lf 7315365933) (lf 15101272279) (lf 1139548161054572732) (lf 138550545711156)) (node (lf 4094124083) (lf 123710025195679) (lf 3227941) (lf 4094124083))) (node (node (lf 14295474325) (lf 8560262142083443769480) (lf 136904835670185) (lf 3473751)) (node (lf 53328528777233) (lf 64327403610133) (lf 8121147479) (lf 86871887822876)) (node (lf 26941055115281) (lf 6376087635) (lf 9408965512754617893054) (lf 125359358771296)) (node (lf 11658900734477227884572) (lf 6510321697) (lf 3244331) (lf 11658900734477227884572))))) (node (node (node (node (lf 155655) (lf 138551150149788) (lf 123709958062288) (lf 3522861)) (node (lf 47830836371475) (lf 181425459019852) (lf 1639378441399271468) (lf 3178845)) (node (lf 55528357437477) (lf 102762974708232082422267924) (lf 7986798679) (lf 109961632350236)) (node (lf 3691421747) (lf 16846151899) (lf 211114689265760) (lf 126459138850916))) (node (node (lf 1122313) (lf 140200551833759) (lf 134155989721284) (lf 3178813)) (node (lf 118757323341960) (lf 15906480325) (lf 15906709681) (lf 3391845)) (node (lf 10846928735012546469894) (lf 103367511405016791359471638) (lf 136905708437736) (lf 1474612)) (node (lf 93091568025196665124454420) (lf 139103053766813) (lf 3227913) (lf 93091568025196665124454420))) (node (node (lf 9961593105864873598982) (lf 125908377247941) (lf 66527500755045) (lf 3162439)) (node (lf 51129505521685) (lf 14966972559) (lf 2056439) (lf 3391859)) (node (lf 15570641032) (lf 66526426882121) (lf 139654890217690) (lf 126455112319016)) (node (lf 93696104730989123407757334) (lf 69825498701911) (lf 3244315) (lf 93696104730989123407757334))) (node (node (lf 82814444134824463330082835) (lf 1646665) (lf 15638257833) (lf 3178833)) (node (lf 86441664234464075638292494) (lf 15101206673) (lf 16712114389) (lf 3416479)) (node (lf 3288719375) (lf 136903762026697) (lf 8523735103) (lf 126456051843126)) (node (lf 8254873627) (lf 123710025097375) (lf 3211559) (lf 8254873627)))) (node (node (node (lf 4630585349) (lf 34638307647519) (lf 1876069) (lf 3309875)) (node (lf 47832447049751) (lf 1679437) (lf 139104127590605) (lf 3211615)) (node (lf 55528894341157) (lf 9003002018649834406084) (lf 16712130791) (lf 138548935098396)) (node (lf 3691405331) (lf 51133398294557) (lf 3227907) (lf 139653412798566))) (node (node (lf 9740061023700435124228) (lf 1556656) (lf 56631493189671) (lf 3162431)) (node (lf 17044376608787) (lf 5436465223) (lf 958515) (lf 3359079)) (node (lf 26940786663461) (lf 9076798002144061571270) (lf 136905574121688) (lf 1753174)) (node (lf 134153036538004) (lf 139103322218701) (lf 3211535) (lf 134153036538004))) (node (node (lf 1187857) (lf 1630279) (lf 66527500754985) (lf 3293511)) (node (lf 103914386186389) (lf 53331750395977) (lf 2007157) (lf 3252619)) (node (lf 163831125229612) (lf 66526963769417) (lf 68727731888189) (lf 109963242962996)) (node (lf 135252682399894) (lf 69825364418639) (lf 3522847) (lf 135252682399894))) (node (node (lf 46732801122323) (lf 99135164195684672269221896) (lf 15638241481) (lf 3375445)) (node (lf 855771350710796430) (lf 6107586579) (lf 16980549813) (lf 3473791)) (node (lf 7449468967) (lf 15101272265) (lf 69826438225983) (lf 123158724870216)) (node (lf 68723570860085) (lf 140202699612319) (lf 3375401) (lf 68723570860085)))) (node (node (node (lf 4630814725) (lf 11732412989545260630046) (lf 107598678076773038304280644) (lf 3506485)) (node (lf 12282224791) (lf 6241755205) (lf 1648378493358686254) (lf 3490145)) (node (lf 30239724216359) (lf 9003002017000365523092) (lf 17114783959) (lf 100066161770526)) (node (lf 33538661834773) (lf 68725718556749) (lf 3318163) (lf 33538661834773))) (node (node (lf 13490266249) (lf 55531042054213) (lf 108203214755541699262988326) (lf 3326271)) (node (lf 10404369013426366930962) (lf 5302181903) (lf 1007667) (lf 3178861)) (node (lf 26940786647049) (lf 9076798002144061472918) (lf 8389615675) (lf 2031736)) (node (lf 1499191) (lf 121510330736797) (lf 3490067) (lf 1499191))) (node (node (lf 82209907356971112272592904) (lf 47833655336967) (lf 57731139051561) (lf 3457353)) (node (lf 1302559) (lf 12396644407632502292496) (lf 8121131061) (lf 3506553)) (node (lf 4094009381) (lf 14564384981) (lf 114852565098911132447113276) (lf 125356405981236)) (node (lf 66524279136297) (lf 105785658228184424664121374) (lf 3326241) (lf 66524279136297))) (node (node (lf 46732801122309) (lf 114912455614661) (lf 16712016073) (lf 3539285)) (node (lf 18144022470673) (lf 119861130461395) (lf 2023543) (lf 98965710602256)) (node (lf 91277957943850287122137102) (lf 6376104027) (lf 1148555360443547838) (lf 138551887888456)) (node (lf 68723570810909) (lf 140202699514015) (lf 3522857) (lf 68723570810909)))) (node (node (node (lf 4764852231) (lf 11732696719070564040734) (lf 130307766132933) (lf 3473719)) (node (lf 14563844233) (lf 6241755149) (lf 17114718415) (lf 3228003)) (node (lf 56628540153895) (lf 52232641372183) (lf 16577650871) (lf 126454441230366)) (node (lf 93089501971846011145191444) (lf 123709890978005) (lf 3547567) (lf 93089501971846011145191444))) (node (node (lf 9887797121271134789636) (lf 11953868503918762827780) (lf 130857454854342) (lf 3227973)) (node (lf 33537051025429) (lf 14966989007) (lf 111830139851395718072385586) (lf 3285391)) (node (lf 89464347826477860678565896) (lf 48934106603593) (lf 13946306041455445753914) (lf 100066832859176)) (node (lf 93694038668630720082395158) (lf 9298154428528259072156) (lf 3293461) (lf 93694038668630720082395158))) (node (node (lf 1543675923) (lf 127008023060679) (lf 128108608659657) (lf 3244363)) (node (lf 34636696870935) (lf 15101206733) (lf 7852564533) (lf 3277179)) (node (lf 7315234829) (lf 14564384969) (lf 1139548160517701820) (lf 139650057355316)) (node (lf 8254890043) (lf 123710025162959) (lf 3260709) (lf 8254890043))) (node (node (lf 14295670933) (lf 8560262142083443753096) (lf 1941613) (lf 3490135)) (node (lf 1297089471455674396) (lf 51132995510293) (lf 8121147447) (lf 1277980)) (node (lf 1369121227842879504) (lf 8255168603) (lf 8523849849) (lf 126458870415456)) (node (lf 11658900734476825231388) (lf 106389051217826615441096736) (lf 3260715) (lf 11658900734476825231388))))) (node (node (node (node (lf 141838207991812) (lf 1564735) (lf 123709823844560) (lf 3522863)) (node (lf 47832446984211) (lf 1794253) (lf 16980484325) (lf 3244381)) (node (lf 29139809902597) (lf 102762974726246480931749908) (lf 7986798647) (lf 123155772080156)) (node (lf 3959857203) (lf 1810525) (lf 3162371) (lf 138553766936676))) (node (node (lf 40133315338247) (lf 12752224432) (lf 134156258156740) (lf 3244349)) (node (lf 14496743560) (lf 13758931085) (lf 130857723298000) (lf 3457381)) (node (lf 10847144907794660253702) (lf 103367511432038939215052822) (lf 136905708437720) (lf 1490998)) (node (lf 93091568025198314593222676) (lf 123709890928845) (lf 3178765) (lf 93091568025198314593222676))) (node (node (lf 113260302041231) (lf 116561924391109) (lf 57731273498697) (lf 3211591)) (node (lf 33537050976269) (lf 16040714383) (lf 2023635) (lf 3473779)) (node (lf 385069) (lf 53332287332425) (lf 2072701) (lf 138549740404776)) (node (lf 93696104730988573316399126) (lf 53332690001951) (lf 3277083) (lf 93696104730988573316399126))) (node (node (lf 1220629) (lf 40136939708425) (lf 136904835915977) (lf 3211601)) (node (lf 86441664369572614550798350) (lf 5839167571) (lf 16712114357) (lf 3359103)) (node (lf 7449485359) (lf 14564368585) (lf 8523604031) (lf 136351656640566)) (node (lf 94905178124558541550665754) (lf 140202833862815) (lf 3227943) (lf 94905178124558541550665754)))) (node (node (node (lf 4630618117) (lf 69823216672815) (lf 59930162520133) (lf 3375413)) (node (lf 47832446984199) (lf 5436448837) (lf 1957999) (lf 3277151)) (node (lf 55528894275589) (lf 8117540287063797563540) (lf 16712130775) (lf 139648446742556)) (node (lf 11289668611578937106450) (lf 53332555767885) (lf 3252619) (lf 139654889193596))) (node (node (lf 9740205138888510980100) (lf 1540272) (lf 61029808136231) (lf 3211583)) (node (lf 50029859676187) (lf 6376005711) (lf 974931) (lf 3408231)) (node (lf 22542605918217) (lf 8191327264458147414166) (lf 2056315) (lf 1835104)) (node (lf 16376045716) (lf 123709890863261) (lf 3244303) (lf 16376045716))) (node (node (lf 44531361898505) (lf 47834058006599) (lf 57731273269289) (lf 3342663)) (node (lf 121506572230805) (lf 53331750363153) (lf 8389599349) (lf 3375481)) (node (lf 3288703013) (lf 123709622509781) (lf 8389501021) (lf 116560312827956)) (node (lf 16510279830) (lf 52232641437727) (lf 3178785) (lf 16510279830))) (node (node (lf 29139004465157) (lf 99135754527523827993837576) (lf 15638241449) (lf 3391829)) (node (lf 999886538786652302) (lf 14430150867) (lf 16443547861) (lf 3506559)) (node (lf 4228243471) (lf 16711950553) (lf 115457101795695841518534718) (lf 125357748158536)) (node (lf 68723570860061) (lf 140202699579599) (lf 3408169) (lf 68723570860061)))) (node (node (node (lf 1006706695) (lf 11732696719070832541742) (lf 107598678076773038304280612) (lf 3522869)) (node (lf 14429708439) (lf 7315497029) (lf 1648386740299874350) (lf 3514795)) (node (lf 25841275035655) (lf 9003002018649834291348) (lf 17114783927) (lf 109961766567966)) (node (lf 29140480991253) (lf 51132995575837) (lf 3326211) (lf 29140480991253))) (node (node (lf 109962438246537) (lf 46734143692805) (lf 108203214782563847118569510) (lf 3350935)) (node (lf 10404369013426501148690) (lf 7449862223) (lf 811091) (lf 3244397)) (node (lf 89464347826477860678582308) (lf 9076798001593970114710) (lf 8523833435) (lf 2064508)) (node (lf 31339772796951) (lf 139103053717661) (lf 3178773) (lf 31339772796951))) (node (node (lf 82209907429036952849072140) (lf 56630687948871) (lf 66527500509225) (lf 3490121)) (node (lf 52229017165847) (lf 123709085573321) (lf 8389566565) (lf 3539321)) (node (lf 7315234853) (lf 123709622509769) (lf 1139548161054703836) (lf 126455917625396)) (node (lf 66524279119913) (lf 123710025195735) (lf 3178789) (lf 66524279119913))) (node (node (lf 10182836931262867980292) (lf 128106595147913) (lf 16712016041) (lf 3359063)) (node (lf 53328528793629) (lf 1744981) (lf 8523817079) (lf 109960827043856)) (node (lf 1450033) (lf 8255152219) (lf 1148555359906676926) (lf 139651399532616)) (node (lf 68723570745373) (lf 1843297) (lf 3162411) (lf 68723570745373)))) (node (node (node (lf 2617434119) (lf 12819292319) (lf 1099008067021611204) (lf 3506487)) (node (lf 10067542152) (lf 14027432133) (lf 16040960233) (lf 3309923)) (node (lf 56627600613383) (lf 103367511432038939215151174) (lf 2039929) (lf 138549069316126)) (node (lf 93091568025198314593337380) (lf 139103322218715) (lf 3383707) (lf 93091568025198314593337380))) (node (node (lf 13691388045) (lf 11953940561512800755716) (lf 135255501365446) (lf 3260741)) (node (lf 51129237069845) (lf 14966972615) (lf 2023669) (lf 3342703)) (node (lf 128104984289417) (lf 66526426882133) (lf 17114833147) (lf 109962437656616)) (node (lf 93696104730989123407855654) (lf 1826911) (lf 3277079) (lf 93696104730989123407855654))) (node (node (lf 3422724115) (lf 127008023109831) (lf 128108608659625) (lf 3260747)) (node (lf 52231030431767) (lf 14027432081) (lf 7852433461) (lf 3309947)) (node (lf 90673421238059478307602444) (lf 16711885015) (lf 1139544861982818492) (lf 109963377180726)) (node (lf 4228341787) (lf 140202833862871) (lf 3309861) (lf 4228341787))) (node (node (lf 116560313417877) (lf 647245) (lf 68726792429645) (lf 3539287)) (node (lf 1297089471455674384) (lf 102762974726248130400632900) (lf 8523800679) (lf 92369446043676)) (node (lf 11879653521) (lf 8255135771) (lf 8523849825) (lf 136354475212896)) (node (lf 12685058205) (lf 1013431976714764496) (lf 3309867) (lf 12685058205))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e461298341063d 0x1e4e12b83c3063d 0x1a923cac2e70645 0x12bc19047978dca) (w 0x13042ae4321864e 0x7fc0d643278abe 0x15763748676895f 0x1ba430c455f8ca2)) (q (w 0x1b8e37286e28ca3 0x5341078115037d 0x163c2eb85fb0222 0x1c2c3858d0b12) (w 0x121c12445038a06 0x13ac2a08557061a 0xf6c145454185e2 0x12ec19143db87ca))) (q (q (w 0x130c18743e58962 0x6140e0430f862e 0x14fc2ab4317811a 0xcf4181479989d6) (w 0x1454198479b85ce 0x1ba4373479d812e 0xcbc26383348dcf 0x1d6c2438754865f)) (q (w 0x1e7e297856e866b 0x1db23d0c4090861 0x1dca3d1c37106de 0x1e963d1877f06da) (w 0x19b23d3c53f0ab5 0x1e3a3d4c6770dd2 0x149c262850b0ab2 0x142c23a87768f57)))) (q (q (q (w 0x14aa3d6c5270a5a 0x3b2295c52d097e 0x13b43d3452d8446 0x1ea418247af8402) (w 0x134c19f831f0f63 0x1b0c25e47b385ce 0xf9c20046c38b3e 0x1ac4360867a8f6b)) (q (w 0x1ee623d852a8f6f 0x7323ddc4b70831 0x19ba3dec517044a 0x74c0d147bf8dca) (w 0x1f0e12e843e8f83 0x2da34ac6970d29 0x2da1bfc37f03ca 0x138429340b78296))) (q (q (w 0x1f1e1f083308f8b 0x1f263bb836d0f05 0x1eca3e5c53f0ab1 0x11d429547b389f6) (w 0x1d341b887588f9b 0x1f460c0822e8f9f 0x101a3e9c619037d 0xdb438347d585c2)) (q (w 0x6143e047d78e0a 0x69c256819c8f83 0x69e2438326833b 0x1982256c5950b81) (w 0x53414285ff0d22 0x170628785268b2b 0x156a3ecc5110a4d 0xc223edc4ed0402))))) (q (q (q (q (w 0x8b2180c3010956 0x166430043098446 0x1b9436844ab829a 0x1ebc38746018c22) (w 0x88c07947dd8e1a 0x1f8625c84188fbf 0x18421f9c3f30f39 0x122c19346118dca)) (q (w 0x1a5c30a43b98772 0xc140d1879d8ce6 0x1a9c36086708fc7 0x1f9e20c83050fcb) (w 0xc1e0d284bb060d 0x1f8a339c6970ce5 0x142c29247e989be 0x1fb623e83268fd7))) (q (q (w 0x1ab23f7c7bf0da1 0x1fc635186ad8dd2 0x73a3f9c4790289 0x17fc0a647f58a2e) (w 0x1fde28585268bff 0xafc1c182a30515 0x8b23fcc405080e 0xf9c3ef47fb8302)) (q (w 0x1cb404b87108fbf 0x1c9c28e81ce812f 0x1ff61a183208a3b 0x2823ffc203045d) (w 0x90c21240338066 0x200e29f85709003 0x17ec402c6cd0b19 0x201432e4807800e)))) (q (q (q (w 0x67a402c285000e 0x1b3432e4809830a 0x20361e2831e9017 0x1b94329480f8a02) (w 0x6140df48118cde 0x165e2cc85969027 0x1a9417f84b70829 0x19f22ccc59b0cde)) (q (w 0x187e30f859b8d2e 0xc0a33ec109026d 0x205626f839300e6 0x205e08484550831) (w 0x20661738509063d 0x70a18bc509062d 0x1a5c32b461f8c3e 0x206e11a82fe8caf))) (q (q (w 0x1a40ec4e70a49 0x1f4a2c6c58f0b1a 0x2044136458f8b3e 0x1ea4406426d8602) (w 0x167e17385010606 0x1d52253c2c9094d 0x1d7a3e9c74d046a 0x17d2406c763046a)) (q (w 0x167431045f58b3a 0x16762ce86168c43 0x53230bc8070299 0x197414245fb8bf6) (w 0x195636086548cbb 0x1a403c8110609 0x17c22c3c5890b0e 0x187c19245898d82)))))) (q (q (q (q (q (w 0x204629f85728be3 0x6f60e284b10379 0x71608484550271 0x1492258c6d90b85) (w 0xe4c2cf45c38a1a 0xd7c295459f89be 0x167e039859e903f 0x20861b484e50a51)) (q (w 0x17b2411c3710a55 0xc4230cc6190dd2 0x14242f843b7876e 0x20961b885288be3) (w 0x14aa413c0350151 0xaec1ff482986de 0x20b62fa81369057 0x1a8a417c2ef0625))) (q (q (w 0x12e420b48318dd2 0x12dc21848338346 0xd642e04835864a 0x20de1cc83028b83) (w 0x20e627283610a4d 0x20ee28684610a49 0x1d4241ec4e70b81 0x1ea418147518b82)) (q (w 0xf9c2ba483f8f2a 0x210e37286ae9083 0x124e24884930b29 0x9ba422c4b70869) (w 0x1ea419248478abe 0x1414129833d0f36 0x12ec194479b85ce 0x71e30e867b038e)))) (q (q (q (w 0x1abc13781330869 0x205c35286e50ca6 0x14142048235067a 0x7d41cc83068267) (w 0xf440e3430780e6 0x101a0e3c211011a 0x1a961d6832985b6 0x6aa424c4750e51)) (q (w 0x94c424484b8402 0x2134287872c909b 0x1f963f28414909b 0x1d7a426c84d1051) (w 0xb74124484f88ea 0x131c25f8407061a 0x214e288872690a3 0x212a42ac46b0ec5))) (q (q (w 0x21663928857897e 0x1cda42dc6c10d61 0x210c337485990b2 0xc0c20484350cdf) (w 0xb9c26c83990e62 0x1bf4395846b067a 0x19c03c807d1092 0x12fc221872d035e)) (q (w 0x210e08e850f09ea 0xb9c3e9833d0609 0xb64202485d84ca 0xe9c1ce828b07b6) (w 0x6dc19243db90a2 0x1d3c173833d097a 0x1b1c0e3871307b6 0x10d435886c10cf6))))) (q (q (q (q (w 0x11ac3aa840909ae 0x1d74298884904ca 0x74442c88430ea2 0x142c4268853023a) (w 0x20a422184bf09ea 0x139c39241b786de 0x4ca0e3c36f0a4e 0x26428e413384a6)) (q (w 0xb641ee84048133 0x101a27ac28b07b7 0x10021d7c2dd075e 0xebc27a83d70742) (w 0xc1c09986fd0e5a 0x1a9c36086710c26 0x1cc411a8109102e 0x102439841338886))) (q (q (w 0x13340e387370266 0xdbc29384e309c2 0x1394414872b0267 0x6de1b781b70a4e) (w 0x71e3b581d10eb9 0x1ccc41481b71091 0x1e3c1e8871e836f 0x118429543078ef2)) (q (w 0x1a9a1d7c36f0743 0xebc0db44cd8d82 0xc1403381ac836f 0x13d64228324875f) (w 0xc8428ec55d0d9d 0x145c11081ca8d4f 0x115c22687708397 0x1b1e24385588d63)))) (q (q (q (w 0xc9420c88310ced 0x19de2048253046a 0x1d3e28984990881 0x11023a8c4990ae1) (w 0x165c00347798a32 0x205e289843a8b2f 0x20c622c8519087d 0x1f62421c02b04e5)) (q (w 0x1024219484589ce 0x201e403826e909b 0x94c428c4090869 0xb9c41b48538a0a) (w 0x26242cc4cf067e 0x15f439b4099836a 0x72c39c820110bf 0x6ac276885e90c3))) (q (q (w 0x21860e5873910c2 0x218439a836f1089 0xdbc424852a908b 0x7540db873490c3) (w 0x20da0dbc8450e4e 0x20fa422c4df00e6 0x157c138483f85ce 0x218e10f81c88abf)) (q (w 0xe8439981331091 0x18e42e6413386de 0x1d640ea874a8743 0x75c0e887668b9b) (w 0xdac3e645cd8b9a 0x20e4099872a86d7 0x1c9c1b785110a56 0x1c940eb81d10e6a))))))) (q (q (q (q (q (q (w 0x202c31e4133836e 0x1ef20dbc23f050a 0x2343b44767812a 0x13142bc47bd8e3e) (w 0x8d43c345778aee 0xb1c02445798eea 0x12be03c84ae9017 0x20023e0c4d50f81)) (q (w 0x111c429480189de 0x1e4628287909093 0x109a3c9c5050f25 0x136441b485389d2) (w 0xebe27683ae906f 0x19da0d9c4ed0365 0x164c00346778a0a 0x162e2c580068b27))) (q (q (w 0x192003c591000d 0x17dc0a640658b6a 0x16d62fc814c8b23 0x57a0a6c5fd0299) (w 0x18140af45f78c06 0x5d6303817482bf 0x63a2fcc60b031d 0x188c0f3418f8c1a)) (q (w 0x17f632c828483cf 0xa12301c65b0509 0x198414246058cbe 0xa1633182848c0f) (w 0xe02305c6810701 0x1a7420543818d06 0x188e350840a8c1b 0x102a32cc69b0815)))) (q (q (q (w 0x1a64205465b8d3e 0x197e36284bc8817 0x12f2330c6cb0979 0x1b7429e44bd8d92) (w 0x1a06370853c8cc7 0x79a29ec6df0a79 0x1ba430541e78dd2 0xe0637283808c17)) (q (w 0x17da32fc6e50cbd 0x1a5c03245f78d82 0x172e31c85ca80cb 0x57a2d9c6390b65) (w 0x18e40ba415f8c72 0x18b636c862c82eb 0x19122f1c6d90bc5 0x1b642c846398db2))) (q (q (w 0x17f636c85fc8b23 0x1762205c6d90815 0x1b6c2c545d98db6 0x16d636d85b48b17) (w 0x1962301c6db0c05 0x1b342d246458db6 0x16e636685b88b4b 0x179a2edc6cd0bb5)) (q (w 0x1b3431e45e78d9a 0x192636686488c7b 0x1772306c6cd0c19 0x1af431f45dd8d7a) (w 0x16ae35e85aa8c7f 0x1a325c6bd0c95 0x1af40a640078d7a 0x181635e8604829b))))) (q (q (q (q (w 0x19022dec6910b79 0x1a4432646418d22 0x164e34885928c9b 0x18d2303c6910c0d) (w 0x18dc2d846358c6e 0x178631b85e08b63 0x17aa2e4c6370b91 0x18dc31545eb8c6e)) (q (w 0x175631b85d48c57 0x15022cfc33b0b3d 0x111c33b4287850e 0x18de08488328a83) (w 0x67a32cc1090835 0x18443cb81090fc2 0x146c21f467789ba 0x1a0e31081c0887f))) (q (q (w 0x9ee170847904f5 0x10640a982970b29 0x94c3ab4691882e 0xf2c30346978e9a) (w 0xcfc3ca4699879e 0x8c418a469b89f6 0x1a7631d823c862b 0x1a7e17582e91009)) (q (w 0x1a8608c811f0c2d 0x2c235ec53f0ae9 0x474426406180c2 0x123c1df85708d83) (w 0x1b260c681c08d8b 0x1fb2365c21f0399 0x52c10e46cd870e 0x88c38a42198432)))) (q (q (q (w 0x884390421d8ed6 0x1b0a10ec21d043e 0x46c0e146d9881e 0x8ae111822a8db7) (w 0x76410d814d0c65 0x1b7615382488c67 0x1b7e2fe86b50909 0x106a370c1530526)) (q (w 0x82c0df46e58026 0x1c860a984848dd3 0x1af2374c18b0dd1 0x12644014225844a) (w 0x20ce25c84348fc3 0x21960b181610379 0x1662433c163037d 0x10d223fc47f0472))) (q (q (w 0x58442645998042 0x8040d8486982ce 0x133436941b189da 0x13e42048521082e) (w 0x7fc386486b89a2 0x21be113886d8402 0x6fa2ccc01f0b31 0x78410d4871840e)) (q (w 0x21d6204841490e7 0x212a372c10b0dc9 0xa6c20d484b89da 0x12ac35d4877852a) (w 0x12642bb48798e42 0x118c12e843890f7 0x10242cc487d8932 0x13e4428487f89f2)))))) (q (q (q (q (q (w 0x220623e855690a3 0x106a441c4810835 0x4409c48858aa6 0x222632b86d4910f) (w 0x2d2445c2010e6d 0x3a607280e903be 0x1b02446c2e905fd 0x12cc2aa488f8a0e)) (q (w 0x54c0a78151082e 0x2246371879709ae 0x112436082b30869 0x1b0608e85070812) (w 0x17b2449c6210d65 0x1e5c20a458f8b1e 0x225e25786fc912b 0x226624583b30f31))) (q (q (w 0x21f244dc3e90659 0x134c41f487d8a2a 0x227e285843a913b 0x2286287835f0a4d) (w 0x242451c46b0e85 0x1f32452c0070b7e 0x124077436586ca 0xbd617a84ca914f)) (q (w 0x22a61b785110f89 0x9ba455c4870aad 0x138c3fb48ad846a 0x16411648af86de) (w 0x22c6046869a80b3 0x22ce39f844b0e89 0x22d62c3863b047d 0x8a245bc2030451)))) (q (q (q (w 0x136c40d48b98446 0x22ee23585249037 0x116e286845b0a49 0x20d245ec2350fcd) (w 0x101241ac55d0d5a 0x23061ab88bf85c2 0xdee1ba837b0605 0x100a461c79d0341)) (q (w 0x144c3a848c585ca 0xbbc1aa83f28ea3 0xf761ee882a87e7 0x100a415c203064d) (w 0x6043ff48c78592 0x232e0c083089193 0x292466c0810145 0x90c18940a5806a))) (q (q (w 0x12741fa85768487 0xfd6341867e8627 0x28a341c59d0d55 0xd4c19848cf86de) (w 0x183c0d048d18a1e 0xd643e348d38d86 0x235627088a08f8f 0x27a46bc3690f89)) (q (w 0x139429348d98062 0x138c45d48db86d2 0x143423085229177 0x237624384208a47) (w 0x227e2308499113d 0xeda121c4ef0485 0x6821dbc4eb00f6 0x115c29048df83ea))))) (q (q (q (q (w 0x238e24e857691c3 0x682472c4e91155 0xf7c46048e7830a 0x23ae1f3840291d3) (w 0x1482476c2010fa1 0x23be27e81d508a6 0x23c6269833f0a41 0xc12479c4e90d8d)) (q (w 0xf8c20248c39186 0x23de23d882891eb 0x1b0a47cc4770a55 0x11d441148fb8a62) (w 0x23f6131832c9047 0x9f247fc2f30661 0x1b44290427d85c2 0x240e033809e9203))) (q (q (w 0x22ae274853f1155 0x22023f9c0350fe5 0x197a440c415070e 0xdc43dc4905832e) (w 0x241e27085248f73 0x242603e84f3035d 0x6ba485c4e30a49 0xd4053490d89e2)) (q (w 0x2402488c36d121f 0x70a480c1d70f2e 0x1384294491387ca 0x10e248ac50d06e2) (w 0x146413049178a26 0x9ba48cc43b087a 0x246e4248253025e 0x247614d83750509)))) (q (q (q (w 0x165248bc499122d 0x49248fc20b041e 0x496218843502da 0x248603680750b2d) (w 0x11a1f2c3e50381 0x226a023c1c9012a 0x2a20e4c51505e6 0x229244dc03506ce)) (q (w 0x6740c28189002a 0x10fa491c2fd0342 0x1b6c088443f88be 0x17ec2c985db011e) (w 0x8c192445f8bfe 0x1b3c310855d0386 0x96a492c08f0dae 0xb9c2a04927855a))) (q (q (w 0x24a61b787f68a83 0x90a495c2350831 0x2042121c2ef06a2 0x22821a8c4990a26) (w 0x11dc292492d89ce 0x24c61528246925f 0x15ee2bd84c9066d 0x15d2499c50b1039)) (q (w 0xaec48c49358a26 0x5dc1174937887a 0x24ee11087fa9273 0x148249ec3690a55) (w 0x250619f893f83a6 0x1fb23eac36d0fa9 0xdb441347ed83d2 0x27c01a8372904f)))))))) (q (q (q (q (q (q (q (w 0xec42ad49438146 0x100415e8406928b 0x251e29b865e857b 0x1f5240fc477103d) (w 0x7a436649498762 0x252e24587ca8d9b 0x67a4a6c1770ffd 0x80c479494f83d2)) (q (w 0xee610183b892a3 0x34c18784ef0db9 0xbbc46843118622 0x234628587c48dbb) (w 0x21fa428c44510a1 0x13ec478487f888a 0x23be26888ee91e3 0x24523e3c50f0f8d))) (q (q (w 0x12fc0d6491588ce 0xa1e1d1828692a7 0x21aa32cc4dd0cb1 0xcf42a0486b888a) (w 0x11fe26c847e8a83 0x22724aac4bf0355 0x13b40d5489d89f6 0x20d6282883492af)) (q (w 0x18da492c5091249 0x146c0e7463789ba 0x244e284891292b3 0x223a4adc50b1175) (w 0x136c2a0488f8892 0x11fe1ca847e8a83 0xa1244ec33f1139 0x10624aec389071e)))) (q (q (q (w 0x257e204810909ba 0x257a358c6b11165 0x22ce27c84451202 0xc7a480c9050609) (w 0x12fc12984310d8a 0x1b1635786790982 0x19dc40d86cd0cb1 0x148436887bf0f2e)) (q (w 0x185a482c45103ae 0x58c0ec805d0b32 0x70c09b81a3033e 0x18842fa859d1026) (w 0x185e08e8507030a 0x185c09b8151033d 0x4740c285f50b3a 0x5c42c781368c2f))) (q (q (w 0x474283844910d2 0x1742c9458f911e 0x10640e180130b32 0x18443cb86510346) (w 0x61426e85ef0bda 0x112408485070812 0x240d14961823a 0x185e0c2859d0c2e)) (q (w 0x8f429982eb0cc1 0x99c14b87210b26 0x106420b8691001a 0x4dc00d86170d56) (w 0x190435a89610272 0x1b0426e85ff0b22 0x141c08e8449086a 0x4240c2858f0812))))) (q (q (q (q (w 0x14ec176866085d7 0x8f434f866085db 0x197436f863d0a6a 0xba434e423d852e) (w 0x14ec17686610b0e 0xa5c0a982eb047a 0x1aac20c841704ce 0x4dc36084dd0c2e)) (q (w 0x112421a81390036 0x8f62048507023a 0x142c38784af0eb9 0x163e31186c285db) (w 0x1492330c10f0345 0x1e740ce469d8a22 0x15641c381e90606 0x19bc42446df8aae))) (q (q (w 0x246e48d84188cdf 0x19c43568655099a 0xcf4173881b0cda 0xc9a266c4db0812) (w 0x15744894961854a 0x24844ae49138ca2 0x258e26f881b060a 0x10624b2c4770d39)) (q (w 0x1a0e26e81a30d06 0x6fa112c5170449 0x10c20edc1d903b6 0x24d24b3c40904a6) (w 0x1d9c38f49358a7e 0x25ae3b4878f12d3 0x180c4b6c68d07a9 0x1414129832492df)))) (q (q (q (w 0x212444981c292e3 0xbcc19b49738a12 0xe2c17f42f38a2a 0x165c45a8975850a) (w 0x21c0c681c292ef 0x161c2db807692f3 0x2064157827092f7 0x53c089497d849e)) (q (w 0x26060bd82d492ff 0x23c24c1c9130d9d 0x2a228ec69b0a3a 0x6040a0498586c6) (w 0x13dc27e876a930f 0x262e2be87809313 0x6b603e84f30359 0x13ce043808f12f5))) (q (q (w 0x263616b83e30805 0x24a420c2231081 0x24e0e081bf003e 0x16524c7c64f04b5) (w 0x49a4c8c3c9079a 0x10c07349938bd2 0xc601881408087 0x257c20b82970909)) (q (w 0x265608484dd0812 0x177a4cbc5870b41 0x1daa4ccc1110b26 0x266e34e85250a16) (w 0x1f124cec4e112c9 0x102445e435986b2 0x142c286878c917b 0xb2c127826a933f)))))) (q (q (q (q (q (w 0x23860eb88e09343 0x68a4b0c2a312c1 0x13f449f49a38212 0x26961a2831e927f) (w 0x26924d3c35b080d 0x13de27b83cd049e 0x94c12a89210c45 0x26a602e897a934b)) (q (w 0x26ae1e183c10cb9 0x1ac4d6c2331009 0xd1442c82ff00e2 0x95412782e7099e) (w 0x26c622c843a935f 0x26ce32e864904b5 0x23bc0ea882d0dad 0x25ce08e8972905b))) (q (q (w 0x23f24dac11d1025 0x228247ec50f05de 0x47409d49b789c6 0x56c17549b983aa) (w 0x6144da819f0416 0x1ab4328861109fe 0x17bc3cb84170bda 0x26ee22484090212)) (q (w 0x144c2b949bd826e 0x263e2cb898e8ae7 0x1c8a4dfc36f0f89 0xe5c32e49c18266) (w 0x270e2c6897b071a 0x6f2180c19b0601 0x105a4e2c851063a 0x26f24e3c15502b6)))) (q (q (q (w 0x112408e810909ba 0x27262778420937b 0x4f24afc23512bd 0x265c01749cb820e) (w 0x96404784f4932f 0x1ab441981be89eb 0x113c26648338c42 0x273e03d80a2939b)) (q (w 0x274608484dd033d 0x67a444c88904e1 0xe2c44649d3830e 0x8ec20c49d5846a) (w 0x96442849d78216 0xf34142411f823e 0xffe17183fe93b3 0x8b2059c1df0165))) (q (q (w 0xfc06949db843e 0x277e1d8882a93bb 0x9c24f0c4b30865 0x5c421949e38056) (w 0x4b40cf49e582d2 0x1c2df49e79026 0x185c09c40938126 0x243a30bc1090812)) (q (w 0x8d43dd490f86ba 0x6c011813a8f77 0x844d449e984b6 0xb9c27d851d063e) (w 0x23c4367855d067e 0x24085813c93d7 0x27b61f382248217 0xbfa4f7c2b10649))))) (q (q (q (q (w 0xdd444649f1916a 0x22363218285047e 0x125a0f1c1e30c15 0x4b442688510566) (w 0x1aec35f872110d6 0x8fc4ba412d90d2 0xddc36148518c86 0x1814344839a92eb)) (q (w 0x1264289880293e7 0x1f8628d87e093eb 0x23124fbc2830735 0x1a3c1ea49f987ce) (w 0xa144ea825a93f7 0x8e417f49fd8c9e 0x4744bc880493ff 0x12d40f1818e9403))) (q (q (w 0x1c3c3fa870283c7 0x14cc0f186c29407 0x146e28d86ca940b 0x100c2bb82e31015) (w 0x1c7a171c3e70fbe 0x146e3c587690a36 0x4e409e81610251 0x281e15885fc8d97)) (q (w 0x24d2504c0230271 0x5240c749358446 0x51c094418f8226 0x1b2c4bf81130276) (w 0x2836100822e9417 0x283e3b488630e3d 0x1b0a508c06103cd 0x177c505453d8a7a)))) (q (q (q (w 0x284e2c585930bca 0x4744dc897f0271 0x28562c9898f0bbe 0x285e3b487af0ed5) (w 0x286609c897f0275 0x86a50dc1b10f0d 0x99c45a4a1d82e2 0x5b409d4a1f801a)) (q (w 0x7ec0a686289443 0x179421886ca829b 0x5842ca85b5056e 0x9e2218c139027a) (w 0xdb4314c46305c2 0x1cda406c80d0eca 0x212c3c04a239096 0x1d4c3ea87d2944b))) (q (q (w 0xb8a513c40d1446 0x7fc0d442e38446 0xf9c37d407980f2 0x280c3eb88b10802) (w 0x1c1a3ebc0790e1e 0x1f5e3eb8a2980f2 0x100416d83d90515 0x1d741b6898d080e)) (q (w 0x15f43eb87530fa6 0x14740408a2710b2 0xc0c1c386cf0aba 0x1efc1828235081a) (w 0xcfc17388f10da2 0x179c50542db89a6 0x26362fe865d0bae 0x289e36181b91431))))))) (q (q (q (q (q (q (w 0x188c2eb85eb1415 0xddc4c645eb8816 0x284c03185eb0d86 0x177c1bb8a26931b) (w 0x193432d4a278c46 0xa0c1bb825b0d86 0x28b622e89169457 0x47445a80150271)) (q (w 0x2012517ca1f04a6 0xca518c237049e 0x10b450c403386da 0xddc32186c30bc2) (w 0x22d40db823f00c6 0x1d32519c021052a 0x21bc51ac7530faa 0xddc1c6856f040e))) (q (q (w 0x8ba437c38709f6 0x4f40bb8a351116 0x134c5198a37802a 0x14741c386d70bea) (w 0x157418f825704a6 0x13ec19f88f10d9e 0x51c10a4a3385ce 0x5dc09b81130292)) (q (w 0x10b4215886f0ade 0x190c361862d0bc2 0x18c04283770c76 0x3450f81b7047e) (w 0x134c12982571466 0xa5437386d70bea 0x1b3c2ae831f0042 0xb9c27d833f11e2)))) (q (q (q (w 0x178450542158a3a 0x8fc31d86430bc6 0x93c4c6442b946e 0x13ec269842b046e) (w 0x1b5c2fa86cf05ce 0x8414a838711e2 0x18b63ed851a8857 0x1d4c3a6836d014d)) (q (w 0x102c361852f0c5a 0x8fc03180850c76 0x940068267143e 0x20426982150856) (w 0xc7c0108295070e 0xcfc47886cf0aba 0x18e28e82e709f6 0x1f6c3ba87d50f01))) (q (q (w 0x26cc159856f0a5e 0x4e40dd81b91456 0x1b9c27d88b5002a 0x21c5178a1f070e) (w 0x289a10ac2950042 0x8dc51885970b26 0x21c5178a1f05ce 0x28d2215c2950042)) (q (w 0x134c031842b042a 0xc7c1c386d70bea 0xcfc47886cf0aba 0x18e28e82e709f6) (w 0x73c3c784c50fb5 0x1d2a10aca170fea 0x854316c75d0fea 0x21be1c38081042b))))) (q (q (q (q (w 0x28343c783090e3d 0x1c4c1b687b4931b 0x26343a9874d0eba 0x22d400a813d02ee) (w 0x22c4043842b143e 0x17d4269806310de 0x8414a83870dae 0x23c4367855d063e)) (q (w 0x147417384fb067e 0x18b403c8a0280c7 0x1ed627888968c5b 0x1d7438982e30e99) (w 0x10ac171c7d70ea6 0x134c2be862d1162 0xe1c36b85f50102 0x23c4367855d063e))) (q (q (w 0x147417384fb067e 0xc14031885900c6 0x134c36887bf0606 0xb6c173833f11e2) (w 0x95c08c859480c7 0x10ae0ee86c285b7 0x21be3ba8a2d0f15 0x255c386c0790e19)) (q (w 0x8840e6495790da 0x8ac25188109407 0x1d2c45887130446 0x80c2ad84bf1406) (w 0x1d74380853f1056 0x1f72251c9570eb6 0x160425147dd80f2 0x1b3c2ae83870102)))) (q (q (q (w 0xe4c1c8851d11e2 0x5449c813c8947 0xc0c25180629023 0x134c47886d10f7e) (w 0x2892031c33f05ce 0x128e03c87070732 0x4cc415c5810e5d 0x88445b493980c6)) (q (w 0x1d6c3ae87010b9a 0xe441c989390fba 0x4cc397851f070e 0x1fd43b4493980c6) (w 0x17324abc84b0f1e 0x2044ab875d0fea 0x24e444e85830b02 0x4cc0ea872f0a3e))) (q (q (w 0xe5c402406380c6 0x221a2e6c071071a 0x4409e48878012 0x15c01749398012) (w 0x1c5c4fc86f692af 0x118c48b46f78faa 0x134c10083ae922f 0x27e6173833f075f)) (q (w 0xbf44fc857d0e19 0x1b443df819100c6 0xbf41d7470d91e2 0x1dd21d7c2e7067e) (w 0x1734051824f06da 0x1c341cc83af0f02 0x1efc2ae831f0042 0x1b44367808100ba)))))) (q (q (q (q (q (w 0xb9c27d88f10a3a 0x6440318067067e 0xebc09984a2875f 0x14dc24a856e875f) (w 0x8cc14244a38506 0x27e60bc85fa8e1b 0x4f4501c025013d 0x15f44868578944b)) (q (w 0x262c04080a306da 0xcfc26987bf05fe 0x23c4368851d05ce 0x64403180671096) (w 0x212c4c543af875e 0x6721d7c3af0266 0x4f24c5c10302a2 0x82c2514a2782a6))) (q (q (w 0x28bc2818a310296 0x42408186bf116a 0x61404387c10b2e 0x1b5c2ce85f50c42) (w 0x157418f80210dce 0xa5428e84fb0d9e 0xcfc2698303060a 0x23c436887bf05ce)) (q (w 0x269429b86c29457 0xb9c11a82331462 0x8d45094a2d80da 0x253449c4a138026) (w 0xbfc2e689eb0e02 0x1d3412782531426 0x28c04f836d004a 0x1b5c2fa808109a6)))) (q (q (q (w 0xc7c01086d10f7e 0xcfc47886cf0aba 0x17403382e709f6 0xacc24a47018a3a) (w 0x14e40df856f023a 0x52e0a5820b0316 0xdb4170846d04f1 0x28ce1d7872484f3)) (q (w 0x67451bc15b0909 0x28aa51cc1090c6e 0x2882515c7c1020e 0x17ec109856f02ce) (w 0xddc08186c3030e 0x94c51886cb0c46 0x17d451c88b5143e 0x1b9c3cb86d70b3a))) (q (q (w 0x134c1818305052a 0x1aec2c686d10f7e 0x842c585e50b2e 0x23c4367855d063e) (w 0x147417384fb067e 0x157418f8021114a 0x13ec19f88f10d9e 0x1cc2109c51d05ce)) (q (w 0x28ee0f48a21834e 0x6240d181a10212 0x151c36b859d0426 0xcfc2698303070e) (w 0x23c436887bf05ce 0x8ec51d819c8427 0x1b5c2ce8213020e 0x134c1818387060a))))) (q (q (q (q (w 0x1b443df82e7067e 0x1b5c2ce8a2b11e2 0x1c84435421391e2 0x27c01286cb027a) (w 0x1b5c2fa833f0472 0x19da515c6bb11e2 0x1b3617f86590d9a 0xb9c26981091456)) (q (w 0x1b443cb87bf067e 0x1c12515c54711e2 0xec45104a3b84f2 0x28ee3988a3b0406) (w 0x13ec2698231145a 0x73a51ec073049a 0x80c38188e5098a 0xe1c510c7311442))) (q (q (w 0x65c51e8a3f85fe 0x1cc36887bf09a6 0x1d42c585e51456 0x84033892100da) (w 0x23c4367855d063e 0x20417384fb067e 0x94c3654a3d8a3a 0x28ec521c2671483)) (q (w 0x93436b85f50462 0x162c2f28a2b00e6 0x19c490806d00ea 0x1b3c2ae831f0042) (w 0xb9c27d833f11e2 0x28f451f851d0102 0x1efc04084d31456 0x248403980670da2)))) (q (q (q (w 0x8403a858b0bca 0x23c4367855d063e 0x147417384fb067e 0x265a515c21300da) (w 0x56409e8a3b80ae 0x14e42b7415982a2 0xad40ac81fb0416 0x189c493898f0566)) (q (w 0x8d44824a3d8b1a 0x42411e819f147a 0x28f60c2854709a6 0x1140818159033d) (w 0x26d4107820b0bf6 0x8fc13f828f131e 0x16bc4908643145a 0x61403680750b1a))) (q (q (w 0x6140818502947f 0x156c2748730948b 0x47431186c30a5e 0x7a40fd8151026e) (w 0xe1c0a58a45033e 0x3f451e8a3f05fe 0x189c51588b1030a 0x163432786bf0ba6)) (q (w 0x1cc03a806d1242 0x17d431084d30426 0x1efc36b85b30b3a 0x8437386ad0da2) (w 0x23c4367855d063e 0x147417384fb067e 0x29120a5ca330a8e 0x52c39742138212))))))))) (q (q (q (q (q (q (q (q (w 0x22c61c681fa8297 0xdb40128a410ee9 0x28ae3c080a3013e 0x1d4a0a5c14b10bd) (w 0xebc0a5813303ae 0xb6c2f386ca8297 0x6da1d7c1390bf6 0x7ea519c7930f22)) (q (w 0x52a51ec95d0c56 0xe2c2c2414b8b02 0xa5408488b51462 0x22d2520c5970de2) (w 0x67452185511472 0x162c35d85e51482 0x1b5c2ce85f50b2e 0xc0c18282950f2e))) (q (q (w 0x8426986d10f7e 0x23c4367855d063e 0x147417384fb067e 0x27b438d4a4183ae) (w 0x27b63b1877b0f12 0x13a42ad853f0e71 0x7a42a88a0f13da 0x2140d181a10212)) (q (w 0xe1c04081d70312 0xebc31288b0941f 0x15444c581610b22 0x67409c813d030e) (w 0x2904083800d0346 0xc7c5078021052a 0xc1427d86cf0aba 0xcfc36887bf0606)))) (q (q (q (w 0x1b5c2fa859d05ce 0x134c0eb851d11e2 0x18fc127823e9163 0xe6c34286890bfa) (w 0x181c32d463f852a 0x102a344c24f04a6 0x8fc0db863b04ae 0x18fc2a686c30d12)) (q (w 0x181c29e4a0f852a 0x18a29ec24f0d12 0x1dba458c14b1162 0x1ce2520c77b0faa) (w 0x196a522ca411156 0x152442886c304ae 0x1c0a523c2e7072a 0x1f240514a498406))) (q (q (w 0x1dd41b680a29497 0x291c2c24a4d8f02 0xe541c5865c948f 0x93c528c585149f) (w 0x1d449086f10b1a 0x5ec4fc4a5380da 0x1fd43a7876493f3 0x16141ca885104ae)) (q (w 0x1b443df833f05ce 0x1d449086f1049a 0x75c4788a531496 0x28aa3a7c06709a6) (w 0x11f42a981e9064e 0x1d3c084841b0cee 0x19c269838705fa 0x1e5c36b85f50102))))) (q (q (q (q (w 0x17940eb88f10da2 0x1b403a80210b16 0x1dec1d88708864f 0x1db41d887048e9f) (w 0x121c236842290a3 0x1b0c299858494a7 0x93c4d282330cba 0x4ea52ac19705ce)) (q (w 0x1a8421981671406 0x155429a84b30bf6 0x1b5c2fa80810b0a 0xa5c2c686ad0dc6) (w 0xbfc45a827f131e 0x8426986d10f7e 0x1b3c2ae831f0a3a 0xb9c27d833f11e2))) (q (q (w 0x40c0cd8a5502cf 0x1d4036858d00ce 0xbfc01089210de2 0x1b3c2ae831f064e) (w 0x1b443df851d09f6 0x134c17381d711e2 0x7b43504a57867e 0x22d413f898f02ce)) (q (w 0x134c36887bf05fe 0x157418f851d0042 0xcfc0eb88f10d9e 0x29662c282e709f6) (w 0x4dc52c81f302bd 0x290c45a8299052e 0x1b5c2fa858b0bca 0x1b3c2ae831f0042)))) (q (q (q (w 0x1efc17f851d09f6 0xb9c0eb88f10da2 0x57e2c2833f09a6 0x7b409c89f9132d) (w 0x290c2c6816714b2 0x1efc17f858b0bca 0x147401084d30da2 0xcfc367855d063e)) (q (w 0x1b5c2fa82e709f6 0x57c2c281d711e2 0x85c080804282cf 0x5240a3817b016a) (w 0x22941d0815f02ce 0x174c2e285af0c62 0x22d4140827f0b1a 0x17d42c585e51486))) (q (q (w 0x157418f80210dae 0xbfc28e84fb0d9e 0x75c47886d10f7e 0x295c19f84d305ce) (w 0x8449086f100ce 0xc7c193806d00ea 0x147427d86cf0aba 0xcfc17381d711e2)) (q (w 0x17d4512404380e6 0x20402181090dae 0x75c28e88f100ce 0x4e20afc14b1162) (w 0x17ec4fc8161132e 0x7b44e941678b1a 0x16140af889102ce 0x16742fa806d00ea)))))) (q (q (q (q (q (w 0x8449086f10dae 0xbfc02182350212 0x1b3c2ae831f064e 0x52c458851d09f6) (w 0x75c47886d10f7e 0x10e19f84d305ce 0x39a0afc9970d95 0x31405f85cd056a)) (q (w 0x1d7c13c8762817f 0x26bc52587f50ec2 0x9342c285550a66 0xbfc11885970de2) (w 0x31619f84d305ce 0xc9e12982671425 0x55c10b80bf0189 0x44c0a4814702aa))) (q (q (w 0x16342c986310bbe 0x19c00889a9114a 0x1b5c1d0805d0102 0x8436886e30f7e) (w 0x23c4367855d063e 0x147417384fb067e 0x1474040862c817f 0x212c38087528b5f)) (q (w 0x162c2f28a2b0c5b 0x19c2d780710732 0x1b5c2fa805d0102 0x1b3c2ae831f0042) (w 0xb9c27d833f11e2 0x29322d7c0bf0a3a 0x19c040862d8c5a 0x1efc2d782ff064e)))) (q (q (q (w 0x17d401084d30da2 0x1b3c2ae831f0dae 0xb9c27d833f11e2 0x17ea380c51d00ba) (w 0x36c06581f703de 0x265c08c80f500ae 0x36e2c6813d026e 0x7be29a81ef0aa9)) (q (w 0x16342fd81f70189 0x59a062c4d303de 0x36c0f780c5028e 0xa5c14c898f0e02) (w 0x229445a827f051e 0xbfc00983271352 0x19c26980bf0b5e 0x172c2fa805d0102))) (q (q (w 0x1b8c3df86d70b66 0x157418f80210da2 0x13ec19f88f10d9e 0x18b205fc51d05ce) (w 0x26a41cc85cd049e 0x8402e808100ce 0xcfc367855d063e 0x23c428e82e709f6)) (q (w 0x1b942a78214818b 0x2042698387018a 0x23c436887970a3a 0x212c39240c5817e) (w 0x1d8210ac04301b7 0x16be11887f5101a 0x95c2048a050509 0x164c10a8a4d0b5e))))) (q (q (q (q (w 0x4c11c8a4b0b2e 0x103406282ff1036 0xc7c1268021017e 0x20402e87bf0aba) (w 0x23c428e86d10d9e 0xcfc17384fb09a6 0x10c45880670296 0x2fe099872e8087)) (q (w 0x9fc4fb40438086 0x5a40b580e6818b 0x5940b180e682d3 0xe842fa8169026e) (w 0x5a651d813a82cb 0x8563508167026d 0x5c40b980f501cd 0x1a8409d884d132e))) (q (q (w 0x17ec14180af131e 0x196c4ba40f58b1a 0xc1408482951462 0x61419f87c10606) (w 0x94c26984fb05ce 0x204c097827282e7 0x4dc08a85fa8b5f 0xc1414a88b48c5b)) (q (w 0x3144f846a18606 0x774340470184fe 0x2942458c377101b 0x17ea4bac24f0de2) (w 0x1b0c08a815103ba 0x196c09c813d033e 0xbfc40d826714aa 0xcfc129817312ea)))) (q (q (q (w 0x1efc36b859d0bea 0x23c436781850da2 0x134c27d82e703aa 0x165c37885930b1a) (w 0x1f0408486a092eb 0x61452349a989a6 0x164c26984fb0d9e 0x1efc4ba85970de2)) (q (w 0xcfc0ea88f10da2 0x1bc42c249d38212 0x117a4fbc59713e3 0x12cc29a843302e2) (w 0x4744da89f70aaa 0x22d413f8297131e 0x40c0cd89d305fe 0x1ab437186210212))) (q (q (w 0x134c27d86cf030a 0x1b443df89751352 0x75447886d70b3a 0xb9c19f8087011e) (w 0x1b0c10a865a8867 0x27dc2a581ed03e6 0x18b22a5c593030a 0x5642c281ed02ce)) (q (w 0x8f44c78927056a 0x3f4219819f0a96 0x174c4ba89a900e6 0x165c2c6864f0de2) (w 0x23c0468087067e 0x1b5c2d9859d0bea 0x61435686d10f7e 0xb9c0ea88f10d9e))))))) (q (q (q (q (q (q (w 0x1f02219c4d309f6 0x16ba2a5c075020e 0xe6c340829103c2 0x1cc34582fd06ee) (w 0x204c0b1813a86ef 0xa1429d845f022a 0xddc17f82670466 0x93c0c282e70206)) (q (w 0x544133813c86ef 0x77445881fb05fe 0x6141738377033e 0x1c3417f437780e6) (w 0x1b0c1bb8a4f0a66 0x189c1738185134a 0x1a2c3804377849e 0x5bc02245858b2e))) (q (q (w 0x18b60b185fa8b5f 0x1b5c2ce854b0865 0x27da219c1d511e2 0x1474043808f0296) (w 0x26ba378c04303aa 0x28640dc86c30a66 0x1bc41cc82ff04ce 0x1b5c2fa84d30cb6)) (q (w 0x18c4f586d10f7e 0x164c2ef814b0866 0x94c28e808f010e 0x23c4367855d063e) (w 0x13ec19f804303aa 0x173440d470185ce 0x23c043824f0e02 0x18c4f586d10f7e)))) (q (q (q (w 0x1b3c2ae831f0866 0xb9c27d833f11e2 0x10c0ea814b0a3a 0x155424b89e08e03) (w 0x4dc0898155028e 0x7bc08e899713f2 0x9fc14b898f142a 0x1bc41cc82ff116a)) (q (w 0x1efc36b85f509a6 0x27ac35686d10dc6 0x157418f843300c6 0x13ec19f88f10d9e) (w 0x1afc2c6814b05ce 0x21c2c985df0b2e 0x10c0ea851d011e 0x1ebc3c041138e02))) (q (q (w 0x223a386c7830ea6 0x165c35f898f092e 0x6fc0f086c292eb 0x1d4c50687809353) (w 0x4540f785fa935f 0x4f409d81050826 0x17d404089d39406 0x163403386e30dae)) (q (w 0xbfc28e808f010e 0x1b443df89eb0732 0x134c17381d511e2 0x21a44ba49e1867e) (w 0x2dc0654869931e 0xee07f803b02fa 0x62c0f785350db1 0x8bc0f4803b13f2))))) (q (q (q (q (w 0x5dc44888690506 0xe6423f82ff13c2 0x134c38081130de2 0x1efc36b85cb011a) (w 0x27ac35686d10dc6 0x157418f843300c6 0x13ec19f88f10d9e 0x17142d4814b05ce)) (q (w 0x21c2c686090ba6 0x10c0ea851d011e 0x6fc0ef80ca8077 0x1444fc818b03b6) (w 0x263c50a811d132e 0xbf445a827f0532 0x1c4a028c58d03aa 0x26bc4c6875d11d6))) (q (q (w 0x17d449c8177011a 0x4c17f83870dae 0xc7c21980630076 0x147427d86cf0aba) (w 0x23c436887bf0296 0x134c173804303aa 0x260425540b7867e 0x180c36186670a6a)) (q (w 0x293c1c5860d050a 0x9cc1648291016e 0x24e436a8657049e 0x1b443df801305fe) (w 0x4e40dc811d022a 0x4436b85f50012 0xc7c21980630076 0x14740a5833f0aba)))) (q (q (q (w 0x10c0ea88f10d9e 0xb8c26984fb05ce 0xe1c038808d0102 0x18c01d801305fe) (w 0x1b3c2ae831f0866 0x1efc0a5851d09f6 0x10c0ea88f10da2 0x2de19f84d305ce)) (q (w 0x18ac089c1fd03cd 0x21e437086bb06f2 0x28420bec153090a 0x27f42a985950b92) (w 0x93c139817d13aa 0x5f60a982e705fe 0x12cc0be87d71469 0x2dc4eb86e510ee))) (q (q (w 0x6ec08e81b9070e 0x1c409c82ff022a 0x2400980111272 0xc7c21980630076) (w 0x1efc3cb855d0cae 0x204046808f0bea 0x1b5c36886cf0daa 0x10c0ea88f10a3a)) (q (w 0xcfc17384fb09a6 0x10ac0d0403b8296 0x1a2451881890a7a 0x2484182804385ce) (w 0xb9c1c4838f12ba 0x19c46640b7849e 0x167426980b70606 0x8436887bf0dae)))))) (q (q (q (q (q (w 0x147427d833f063e 0x75c47886cf0aba 0xfdc132837305ce 0x160c17b851f0632) (w 0x22d450f89ca816f 0x1b0c519865a82fb 0x40c31581fb03ba 0x6840d186430c82)) (q (w 0x15740018189047e 0x61c0b083ae83b7 0x152c4c581a30272 0x22d450f817d020e) (w 0x17d426982fd03b6 0x1efc40a86d70b3a 0x157418f80210da2 0x13ec19f88f10d9e))) (q (q (w 0x2dc0eb851d05ce 0x4a20bec38f0712 0x65c05a813702ca 0x39a0b2c5f5030e) (w 0x1b0c34081e503c2 0x22941fd83a102ca 0x162c2f2858d0b8a 0x245c3c2416580ba)) (q (w 0x239443741db8ede 0x23943c441db83b6 0x1b0c29781db0f1e 0xad432d8165030a) (w 0xe1c12681d70f26 0xc7c010805d0b26 0x57a0b2c4fb0aba 0x16340c3819713f2)))) (q (q (q (w 0x39a0afc58b0bca 0x1a040f281e107f6 0x196c452815f0d86 0x279a0afc05d0b26) (w 0x1b0c34088b103c2 0x59432d815f030a 0x164c4ae8793056a 0xc1402e80751242)) (q (w 0x1884269838902fa 0x1b5c2ce83a10bea 0x8436887bf102a 0x23c4367855d063e) (w 0x147417384fb067e 0x1c120afc0b703ae 0x59652988f30406 0x14fc0b2417d8e62))) (q (q (w 0x594529877682cb 0x8c440a87370e62 0x1b443df82ff016e 0x23c419f84d305ce) (w 0x52c01d815f03ae 0x1d6a05bc03b0b06 0x1f6c3ae87551156 0x286c10088f282bf)) (q (w 0x76e0d8875c82cb 0x76c29f81650e49 0x1d6c486878682cb 0x19c2c1816503bf) (w 0xec0a580b700c6 0x163431381fa816f 0x8ec0ad8189030e 0x18dc0d1819d0722))))) (q (q (q (q (w 0x20540eb8303060a 0x19da0adc4d30212 0xe3c17e8659146e 0x840ad89210d76) (w 0x1b3c2ae831f0a3a 0x1b5c2ce87bf09f6 0x1b443cb82e7067e 0x1b2a0b2c1d711e2)) (q (w 0xfa0f2c13d025a 0x1c0c52480d10772 0x1ce43fa87690fea 0x51c10b80e70156) (w 0x249c02789950292 0x265c02680f907fa 0x2040eb88a503ca 0x193c08483a10bea))) (q (q (w 0x17942c686310d76 0x1cca068c0210b16 0x88c1a840e7922e 0x39c3b8871701f3) (w 0x245c3c540e78e72 0x8f4073878f0af2 0x52c0688185011a 0x1b5434a86ad081a)) (q (w 0x2484033824d102a 0x840ad807500da 0x1b3c2ae831f0a3a 0x1b5c2fa859d09f6) (w 0x8e440d81090f2e 0x1efc01d816505fe 0xb9c0eb88f10da2 0x160c05b833f09a6)))) (q (q (q (w 0x18408940d18076 0x18ac094808d0376 0x1ad435d84b10bc6 0x584010872110f2) (w 0x12e4259840902a6 0x42c4eb86e50272 0xe4c4f580090022 0xec2698389071e)) (q (w 0x14740688063016e 0x1b443cb86d70bea 0x23c4367855d063e 0x18617384fb067e) (w 0x3d401c89c70195 0x78c05786c30a76 0xa141698409025a 0x3dc1fe82ad124e))) (q (q (w 0x193c2c986ad114a 0xe601085970cd6 0x6c43ab80f90e25 0x1e2c48b8774815f) (w 0x9340338739015e 0x8e44f58039011a 0x1efc40d82ff0476 0x1a542ae831f00c2)) (q (w 0x172c36887970daa 0x17436b85f50742 0x34447886cf00c6 0xcfc0a5803b016e) (w 0x147426984fb05ce 0x15dc1628048815f 0x32e38982230a5a 0x1d72073c88b0351)))))))) (q (q (q (q (q (q (q (w 0x182c05580e70196 0x265c0df804d096a 0x25d44dc848f02e2 0x4b4500888f023a) (w 0xe404680af0f26 0x188404080670296 0x1b5c2e583a10bea 0x1b5434a86ad0f2e)) (q (w 0x27ac11c803b1036 0x18417f823b0b2e 0x2dc26986d10f7e 0x1b3c2ae831f0042) (w 0xb9c27d833f11e2 0x344031851d00ba 0x1e3a010c03b0b06 0x72c3b4403983b6))) (q (q (w 0xe4392884b00c3 0x34403180670296 0xec2c1802103aa 0x1dd416489e28043) (w 0x23143ea84030df2 0x10e12a80428077 0x89438d40638eea 0x2be45580ab8ec6)) (q (w 0x28c205bc48710a5 0x1d7a065c23304aa 0x2da068c717044a 0x22c49040f58462) (w 0x8cc0658285064a 0x22fa07bc06d05ce 0xf2c07b40f986da 0xb2442140f7879e)))) (q (q (q (w 0xe1c46284030df2 0x1d9c38f80f705fe 0xefc17380f90eea 0x1d8411287188217) (w 0x2822068c0d101f2 0x22c19281138036 0xf3c1e582851242 0x8e4068812985ce)) (q (w 0x34608483bf046a 0x4b63cb87bf0d99 0x1c72068c2e701a2 0x1d920a5c7150fc2) (w 0x47c0a5822513ea 0x4b411c89ab0b1a 0x1ab41df833f05ce 0x75c47886d10d9e))) (q (q (w 0x134c06883c709a6 0x17d4368833f09f6 0x23c4367855d0dae 0x346036807503ae) (w 0xc9400f80190271 0x21dc4ff41138226 0x2dc398412d850a 0x3e4031803a8297)) (q (w 0xee118814b0f02 0x18e05b80af0f11 0x25aa0a9c9690ed1 0xa5401d83c700c6) (w 0xc141bd83870462 0xee1df82e70606 0x1af43e585171491 0x87439c84e9090e))))) (q (q (q (q (w 0x294c428406393da 0x18c07b8a450e9e 0x18e1188073077e 0x56e3b4810b0f01) (w 0x1cc2031c0630f1e 0xe1c0ad81659156 0x1ce4173806305fe 0xe1c07a82fe80c7)) (q (w 0xefc17380af0156 0x1ce403183c702a6 0x3ca01dc55d0076 0x25417282d9008e) (w 0x1e0438f8403043e 0xe1c118814b0ed2 0x69a023c303060a 0x18e38d86fb0406))) (q (q (w 0x69c52480951441 0x1d3a031c0630e62 0x8c40398063016e 0xb9c031838705fe) (w 0x254431406380e6 0x2be3b4871f0157 0xf141e8804700c6 0xee1df82e70076)) (q (w 0x62451c858d0d6d 0xc140d188770476 0x1c7a023c1090606 0x42c3c08767078e) (w 0x11c39c80d10ed2 0xec2ae81090226 0x1b3c2fa86d50cae 0x1efc3cb84fb0042)))) (q (q (q (w 0x23c436b859d0da2 0x134c173833f03ae 0xf241e6812c80c7 0x44c023892100c6) (w 0x13ec269803b0212 0x17d4010833f05ce 0x1e5c3df86d70b3a 0x195c367855d0da2)) (q (w 0xee0eb88f10daa 0x11e28b82210d79 0x165a030c0610f1d 0x68c11d891d0312) (w 0x42418183050c6e 0xf3c452832480c7 0x8ec0c482b101a3 0xb9c18281a300c6))) (q (q (w 0x61c10a40638212 0xc94043858681eb 0xa541cd863f0d0a 0x4b604380648217) (w 0x1b0c15b84370cb5 0x198c0b98285022a 0x1a842cb821308be 0x30409680070b26)) (q (w 0x1ab431086d503d6 0x249427d86cf0a96 0xa540c281a106f6 0xcfc2698303060a) (w 0x40c36887bf05ce 0x23c436b859d0f82 0x21c192414b83ae 0x26ac0db858d0086)))))) (q (q (q (q (q (w 0x52c08583c3078a 0xc0c182837b052a 0x152c2ae86d10f7e 0x13ec36786d70b3a) (w 0x23c40c2892509a6 0x10e0eb82e7067e 0x70c0a5c11d131d 0xf3c07b832502a7)) (q (w 0x1b40c282e7011a 0x10dc0b8849682b7 0x196c0b9c11d136a 0xdf444686c3134a) (w 0x61435682830502 0x1a020ddc6bf05ce 0x10dc31186c303c2 0x76e0c286ad1026))) (q (q (w 0x188c0cf880d0d85 0x9c40ed811d025e 0xac415782b70b0a 0x76e349818507aa) (w 0x164c49080730376 0x1574173815b00da 0x82c29c81e683c3 0x614081819b0a06)) (q (w 0x26d42b6843683c7 0x1140ac41e5823a 0x1b0c0ee81fb028e 0x67c0acc1e50c46) (w 0xa14119828f03c6 0x28fc1e483cd0162 0x15740ad80fd03c2 0x1cc17381850d5a)))) (q (q (q (w 0x161c31285cf1242 0x162c2d680070b8e 0xddc0a541dd80da 0x76c04683250386) (w 0x1cc0c2855d05ce 0x52e036858d1242 0x70408e856b0b1d 0x9ac0ac41db8386)) (q (w 0x78c0cf81db063a 0x52c1e880fd0162 0xdd41cd80c50522 0x17d431081dd05fe) (w 0x1ab436887bf0b66 0x13ec36786d50cae 0x2484345807309a6 0x171c2c386250b9e))) (q (q (w 0x1b42c585ad000e 0x16742a580210086 0x23c40c289250dae 0xec0eb82e7067e) (w 0x52e18e81528163 0x1e2c11184990ae5 0x14bc0be878f0f7a 0x6140da86230d86)) (q (w 0x8cc0a5832502e6 0x26ac4ae82ff0462 0x1afc05883c3078a 0x1cc03689210b1a) (w 0x1efc31080210086 0x152c356855d0da2 0x13ec36786d70b3a 0x23c40c2892509a6))))) (q (q (q (q (w 0xec0eb82e7067e 0x2c649089f08087 0x52e43b83750735 0x8e405883c913b1) (w 0x424173814b05fe 0x2c6490868b00e6 0xf0c4d5895d13fd 0x1b4490858d0162)) (q (w 0x249402181090f82 0x134c01d81850a96 0x1674010833f05ce 0x1b443cb87bf0dae) (w 0xa1201dc1d711e2 0x22d42cb8a3101a2 0xcfc17384fb0312 0xf5424984368087))) (q (q (w 0x183434680850232 0x197430185950b2e 0x4bc13840b1850a 0x190c311823f086e) (w 0x1b5432b86cf0d5a 0x4d4097817481a3 0x102c08c84368297 0x52c138823f0c76)) (q (w 0x34431a84ab0432 0xae415b83cd079e 0x1b0c19280b1055e 0x40c0f6854d141e) (w 0x13ec02181a30342 0x211436a86570d5a 0xdec18183950722 0x1b3c2ae87bf060a)))) (q (q (q (w 0x23c436b859d0da2 0x134c173833f03ae 0x4ec0bc82d48087 0xa4333811704e2) (w 0x6dc301859504aa 0x1bdc3fa8760822f 0x8fc31e89f90e72 0x6400f82710276)) (q (w 0xf341e783250102 0x61c08b82b1055e 0x13ec0eb81130206 0x8fc320865a8297) (w 0x6400f8271086e 0x1b0c19282af056e 0x7b42a68a0f022e 0x44c081814b0342))) (q (q (w 0x195c35684fb0086 0xe441c388450daa 0xc141bd8303072a 0x1b44367855d0f7e) (w 0x23c436b85f50b3a 0x134c173833f03ae 0x5841d784308087 0x4f425c818703e6)) (q (w 0x340d1819d0272 0xe540218001020e 0x134c181830506f6 0x1b5c2ce85f509f6) (w 0x1efc19f86cf0d5a 0xb9c0eb88f10da2 0x229452183248087 0x155414b8129116a))))))) (q (q (q (q (w 0x17940ca84b505fa 0xb9c0cb81130b16 0x27ba08bc06d00ea 0x16340948a4f114a) (w 0x1b403a82e70226 0x45c17f814b872a 0x17d427d84d3032e 0x1b3c2ae86e30dae)) (q (w 0x23c436887bf067e 0x45e02182e703ae 0x32c4d2837d0d85 0x157407b88a5064a) (w 0x54e173806d00ea 0x56628984991361 0x58628b82210ae9 0x1d840b9c0f90ebd))) (q (q (w 0x1554297873902c2 0x61e1df819b02fb 0xc940b580d700ad 0x1b2c12d8137005e) (w 0x7cc2ff821502ce 0xf540c3819f03da 0x16842c981d709f6 0x160c2c585e50b0e)) (q (w 0xa0414782970532 0x15f40a9823f04fe 0x2484321864f0d26 0x1b5c2d9859d0bea) (w 0x1b4419f855d0dc6 0x1b3c08b806d00ea 0x13ec17381d711e2 0xbe02182fd09a6)))) (q (q (w 0x12fc260821d0ae9 0x155423e8739084e 0xefc26983cb06fa 0x180c07b896c80af) (w 0x1d9206bc075036e 0x8740b085750a26 0x18ec20586c30a5e 0x9c421b823f1496)) (w 0xc940408019003e 0xac415782b7079e 0x19c35683bf01ae 0x35e173855d00ea))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,4464580491881843695657),(23,1393961288855746101961474917198547089378058246),(24,11812544657),(25,1013420427144495249),(28,1143995677669294132),(29,37481164988541537834410025),(33,170161290143523694087094106095091863330836),(35,140204712902839),(40,70116664155208779348317877960549878653230438575998653509218786302968373231620),(43,34713217588736489606237399058386558794264532713526),(44,104463336595593),(48,138546921832502),(49,1199858334403459277046084841575046871654110269208807060125366240837638),(50,129660319644891343849947155),(60,1482909),(73,421969742839342269609615729632474566803460),(75,10134143006),(76,1761463),(82,972888031773245588),(85,1499295),(87,138546787041310),(88,1206506160962593822537022310050439628055204063089279606009694739546116),(89,10404369016175280226331),(91,16980418756),(95,6442917929),(98,12839492374438441771036),(101,27204041057644087159070738),(104,2501314838364976034921115899629579560192297104698513858564),(107,93411658748319206636632109244707870268360041735851542510255782543460940292103),(109,2072628),(115,12147916924),(116,47525620721578901624694724067850338318),(122,27038940069580326938506415316453378386435025977348),(124,15101313225),(133,2096546698500176565857908200319672571448081242425525321732),(137,465555461777269711263840507267469782843399),(139,170161290143523694087094106095091863412777),(143,108203325431501441642864647),(146,59488916131983744046680402108340305926),(148,2096675404180411074620933654831284766662375959207895883797),(150,1062178850868946647605405974547),(153,15099961385),(165,17175964916285228305784191395916781198013222562565690736541717),(166,4575067281746162974748),(172,17114652901),(173,17176050730795393840345788277963483886073998322472052756365316),(175,76473782453523345652351028),(178,140204712886372),(179,3300651858811399815833437085958517461230862340),(180,1814678264449886429629721034218077748269536200645098389508),(185,1013431974163447862),(186,130870278536229392593764366),(190,517266086352602626012568000368602828472374),(199,8194816467083355486296141260275716),(206,11363464596172608667668),(211,139103590645948),(214,14295728309),(216,16980025492),(217,139100838862996),(219,30226466255621554296102916),(221,765246408655664427382021444119371650891615587061895442772700844105386944868032516),(222,11437260579666835849238),(226,732891031327367257607480066056),(227,9371765743541136334889),(228,1148538315999994054),(229,2089143),(237,309080561971983734319200942585819923892931820198895638),(239,1134988478280138804),(242,3992255361775851520971020051186065608769183785),(247,114852565071885135562367005),(265,421971237652915203154949267573095069171716),(270,105011816611870),(277,140200350449823),(286,487333532955966191557898434356806246760452),(289,1031442526463664276),(310,1866199586675493380595453123526664),(316,1031448023216472260),(317,8302007721203017785480),(318,8560302678878136598664),(322,224306412503116),(323,1139531116745236680),(350,123709823844559),(365,2089311044680134223620899460161575),(373,7261357684282907819923501408944169),(374,9187591071964191948828),(377,9408839397120100843670),(378,9224480056518159024340),(384,841827035254919523731119710245),(387,9372081014208897974367),(388,17114202271),(391,990910679573102740),(392,544758907139085352216846114964),(393,140201625632927),(394,9003002017000365129797),(395,93694961032856553415680031),(400,12617996333166656798742),(403,221502996871613774200054076925481056448246286093795334),(404,1013430876934611145),(407,999917878962077846),(410,1067452076055625780),(424,140204712976574),(428,1139547611433017559),(434,16711852233),(437,16711950537),(445,102762974739760578751537172),(447,1270082716897075218),(448,126035018123768025208995866),(464,3547423),(475,1139529467276443805),(476,16980222109),(493,123709555400911),(494,8302025743849005637831),(498,56830784658964547859598668365763633174),(505,140202162692255),(506,103669742742809814099181590),(511,8302034753247350694033),(517,213861857525859),(533,1022574140041488761575499587634),(543,1040457421293019305),(557,136905574113509),(559,28317910103380360646309713507495490111676361097220),(575,126035128849273411341033549),(593,7748786679091443664093793047003182),(595,130857723297873),(597,224854020571180),(598,3318039),(599,16376045725),(600,3186971),(606,129359564235807841105625138),(614,2109625644956638050465994297081897),(633,26296165952668867930267652),(634,59489889687644719326815724926044258311),(635,103367843595028905834700873),(641,3456788385831168889411844909598126602343989252),(653,9297834621270286057502),(654,36573843389496063554945046),(657,136905574113496),(661,16712007896),(670,309054800931644223194078954432030786353057432814960690),(672,31133566489239492302766102),(677,93091752605228492617228293),(686,3383639),(687,103669226351082535891025928),(699,140203706269886),(700,9298185943824139460677),(701,631423777755100336306609701014),(707,213856219611140),(708,3481897),(709,216055242866692),(710,218254266122244),(712,213858904293420),(713,222652312633348),(714,3320765255823988736044),(715,224851335888900),(716,108203214755541699262603271),(717,3514711),(718,3547445),(719,38386973832974677473402909),(722,3252489),(725,3285261),(727,9961593115210722435078),(728,3350799),(729,3547409),(730,216057927548972),(732,3252501),(734,3318037),(736,136905574064343),(737,136905574121703),(740,3350811),(741,3547421),(742,28110661603829374198628358),(746,3350817),(748,3219749),(749,3252517),(750,3285285),(752,3350821),(755,3252519),(757,3300651863796856767695184347217052782416674820),(760,1785067471473744751977227037753366),(762,3547433),(763,128452353101016640017170444),(764,14757656497436332810258),(765,217707194990636),(766,213861052039244),(767,222105241501740),(768,3088693),(769,216060075294796),(770,220458121805900),(771,222657145061452),(774,218259904036963),(776,3416373),(779,4828598669015099555100735187384960258501058598),(780,2548009),(783,103669742715787666243502102),(784,3547447),(785,224307217989731),(788,8523409190730717511876),(789,3350845),(790,1783460090947706924),(793,4648863266889523363870),(794,3350847),(795,7221300422609028972431230869250068),(796,3187015),(800,3318085),(802,216060880781411),(804,3252551),(805,3285319),(806,3318087),(808,3383607),(810,3481929),(811,3514697),(813,222108194734179),(814,217709342736460),(815,126035018231867610875183154),(816,762606126775057607192802918405),(823,12581143384562709635110),(825,3514709),(827,1032473428561865710277509947433),(830,732891939054749636707565772838),(832,15053110685878018850874),(833,2109620692288900960889202582781972),(836,30226798351064124178899015),(840,484581366410975945541715262895598315356196),(843,8486403092793753395252),(844,1824010081726464031),(845,12618117933655130808342),(846,136905574121655),(847,3136320334185749331972),(848,462803294846874055095127097741814030974980),(850,1139534415280054473),(851,13909268418326325411862),(854,3383655),(856,1035937876733272169),(862,1148557009710989502),(864,13208332683068297371689),(865,124826092412252981700476978),(866,566272232668289785576306539889152041304137),(867,1139548161054646460),(868,93696104730989123407626259),(869,49187399129987718734583325122975825926),(877,767558489734897463723628347399),(878,1121518367436087446),(879,2821384590527285573202816272439180496963141652),(881,3416445),(882,881448370804924729784841445381),(883,3383679),(884,93696437024585678647124006),(891,9408852908459140825104),(902,8265132206217455468596),(936,140204511650014),(947,17114259615),(956,130857387614406),(968,103366958043230825345597513),(970,103367511432038939215175702),(971,3416421),(972,1148557009039884501),(973,287233222348656069942127542292),(974,2793781),(975,115461676610744119624187966),(976,108203214782563847118823494),(977,136903761068104),(978,119305065463880),(979,1148557009576755388),(980,2810197),(981,75264635345086908319383676),(982,1121530462130389064),(983,140204712886453),(984,103669669072943054303297556),(985,36573474423088291454156820),(986,15369412636),(987,2941271),(988,16711753897),(989,881448370657337257603008897060),(990,9297978755151536250903),(991,3416405),(992,11363739315200122454036),(993,1108013067185873097),(994,139104933036248),(995,9187491976835109216406),(996,1144033610820223048),(997,1148557009576886460),(998,16711876809),(999,977380083239551028),(1000,1540265),(1001,8412616116498780954676),(1002,15101296841),(1004,136905573990583),(1005,139104999932085),(1006,990891432280555548),(1007,1148541610709139598),(1009,19275591001400993670928681107156402196),(1010,103065206253218178899132484),(1011,19275915559573569796066474858350149652),(1012,1785062519713513823478733091405844),(1013,140204444647656),(1014,139102985756733),(1015,3088725),(1016,2941285),(1017,1646761),(1019,140204444647640),(1020,1013428677374435525),(1021,1556649),(1022,103367622126017478889357334),(1023,16979984541),(1024,127558718496969),(1025,1148557009711120606),(1026,3320765255821304053764),(1027,19275915527383199544317861489042161672),(1028,93091568025198314727579684),(1029,16040198287),(1031,103367843486943064869191750),(1032,732917326607700556806445137925),(1033,93696104730989123407880230),(1034,102762273731957281459183645),(1035,140203706351847),(1036,103366625961301253502320695),(1037,102762421323925919114084425),(1038,136905708339381),(1039,16711868585),(1040,136905708339413),(1041,2040009),(1042,1121531563521933513),(1043,123708548391060),(1044,16712007905),(1045,15033426041),(1046,2454429084098647300345526502080548),(1047,9002984003701568995476),(1048,127008962699462),(1049,71952842199210164903807937833893027878),(1050,1022571721747150195846537592854),(1051,102763306749625409193877524),(1052,136905708282069),(1053,16712106215),(1054,136904298913973),(1055,2393611563733162676467502080507924),(1056,1148555360443572383),(1057,812120101089506725772176728081),(1058,102763306749625409194074141),(1059,103669226351078687398985736),(1060,13208332683068834390054),(1061,2072757),(1062,108203214782563847118823462),(1063,1121524412534292534),(1064,9335047906772287815708),(1066,1121524412534521910),(1067,16980566197),(1068,102763306898245296610058260),(1069,3481959),(1070,6896583820305423996690734640431124),(1071,16912474233),(1072,16711950408),(1074,11437233557518913232918),(1075,767558489734897463724165423142),(1077,36573991003988746660413476),(1078,103915996545052),(1080,93698798207825464135139366),(1081,11732696752056516853790),(1082,107598678076773038438522948),(1083,107598678058756989990314020),(1085,140203236507838),(1086,140203236450505),(1087,13208413748962577801223),(1088,59155777881102248614636357660047024196),(1089,881451091183166767881649496100),(1090,7220847338972502162500218111107108),(1091,89464347826474012186419205),(1092,113945095817806883876028424),(1093,12685058172),(1094,555397317357799562043511842014838770958340),(1095,13208364209366676987945),(1097,2941239),(1098,126034796825896133218549828),(1099,16376045596),(1100,140204712829133),(1101,117111478624404),(1102,36573474445607390108893204),(1103,17114800359),(1104,16712106199),(1105,1121524411594997800),(1106,1992383480595044417540),(1107,8191282197671789641872),(1108,139104932864183),(1109,140204712960220),(1110,812120101569158107083049582600),(1111,140204444524769),(1112,15053110685878018875453),(1113,299616552156315041901262053417),(1114,30225949719762040749342724),(1115,16980099229),(1116,17114300575),(1117,16712122597),(1118,19275915564526236647572706930163220500),(1120,123709958054089),(1121,19275591001400993670946697155134767124),(1122,123709958094993),(1123,123709958094929),(1124,16979927197),(1125,17114144927),(1127,136904298381460),(1128,140204713124056),(1129,20273120547284908781218140492195577876),(1130,16980582615),(1131,139104933036245),(1132,92918800089233),(1133,16712122581),(1134,139104597377253),(1135,762608847411554062319732629524),(1136,930967483902603376592316440617),(1137,140202632405182),(1138,139105000005852),(1139,93091568025198314727579668),(1140,140202833797321),(1142,16980025513),(1143,13872496534515737878569),(1144,13872496536164938457144),(1145,139105000005820),(1146,1148541614534820047),(1147,136904298799273),(1148,16711876777),(1149,1022576860456714378504642904114),(1150,616563660990074482535658275016),(1151,9076798003793396162710),(1152,4650168178185767948605416452004964240816775205),(1153,10067443733),(1154,2821208983888179509052604793894511934878162985),(1155,139104933036264),(1156,1745077),(1157,136905708339429),(1158,15369412756),(1159,118210990252182),(1160,123708548391062),(1161,1022566885453503851782761398294),(1162,139104932913353),(1164,1071984270166835400),(1165,32705069114394032561562431790843370025581464289321),(1167,38386715538020300621275180),(1168,1842018980395655174),(1169,419247151739009632069502735504056336441350),(1170,933433389199311043900706537479),(1172,140204444647649),(1173,881448370657337264749968695332),(1174,16711868597),(1175,136905708437673),(1176,130306356609221),(1177,140204444549301),(1178,1148557008704356511),(1179,1071984270166859976),(1181,17114259625),(1182,16712007893),(1183,113643491678315717419524149),(1184,7626485628130126933109549048455221),(1185,74961665921338910543364244),(1186,9335178535359395365021),(1187,1032480380512733986576573022258),(1188,139103322054813),(1189,1148557009576632508),(1190,16979828785),(1191,93094261502034655320621092),(1192,139105000005789),(1193,135802303979668),(1194,16577429685),(1195,370271081356612996638038617247378606964740),(1196,15503646870),(1197,17114800357),(1198,1837521980522930254),(1199,881444743842984925567394422825),(1200,139101979844796),(1201,462800802483534729566910418882472429658118),(1202,136905573720233),(1203,886400735498763035597402202185),(1205,1134976383651856414),(1207,38084705520614419095715870),(1208,103366958002694580072947734),(1209,2089338279360887753966861708238870),(1211,31058303747764230562099926886913018569519687319556),(1212,93696104843579114092019731),(1213,1918587496001439842308),(1214,56831149707673279064043743775665086472),(1215,10773348927599706152964),(1217,933435202624956471990024454166),(1218,123709353525384),(1219,1384584),(1220,139650191532151),(1223,30830486416546749686530052),(1224,38386900045993434027507756),(1225,14905428604010761609222),(1227,2656412220204165152772),(1228,30224768984008543076139012),(1229,1121530463204130870),(1230,139104932520105),(1231,136905774579814),(1232,812120101421584155593287475268),(1233,762606126775057607192803090452),(1234,247617931981227831982626873365),(1235,123709823836368),(1236,562197980131838572073289304580090375847974),(1237,1783478785128718412),(1238,222854899623056136557652131844),(1241,30830929165428868883472390),(1242,767558491468922935149192454185),(1243,16711983319),(1245,6024190124117173855499940625031209),(1246,314467903544836201234215338025),(1247,139104933036257),(1248,15100870713),(1249,230282539858673816226593030148),(1250,487335859470047153388454588490772243734566),(1252,129757943210197),(1254,255046176864326375480163336233),(1255,118761551274134),(1256,93091014622876103306788905),(1257,19888187912434320179944767005308300266426747589586458763403293),(1259,881448370657337264749968433157),(1261,12282364063),(1262,8117486230120816607376),(1263,139104060448925),(1266,108203214755541699262930991),(1268,54172044679000361373051270024059551785),(1271,846786653688156478197937594390),(1273,37480242601799905253621788),(1274,140204712976606),(1276,1783457341564592145),(1277,120897230973367289347948574),(1278,4549814825290800043407227463150187443361734662),(1280,3456776136165069347913055252345859105408204804),(1281,10067542025),(1283,1751952487889862727),(1285,27041058897632974585024688894688022616954728660996),(1287,2531770942190371416431551169532616279443157747486039441412),(1291,8117387147078643187766),(1292,49187358565167906968323662714765377540),(1294,11732696745459447185438),(1295,30225949715258441121996806),(1297,1482876),(1299,732893450322704615037775151112),(1300,123157449801756),(1302,37726427271556591028104045687359086459100659359750),(1303,27038940069584979865303311522568955187428822499334),(1310,2515258979331090100189758457479196),(1312,1026941668031201352),(1316,1139514621787815964),(1317,9371621610760874754120),(1319,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1877090,get4 s1877090 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1877090 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c119829702f9 0x1b8c1df873100ae 0x8c436886d50cae 0x1574089819b0afa) (w 0xbc19f86d70bea 0x23c4367811705fa 0x10c26984fb05ce 0x160c01081d70076)) (q (w 0x244192402f8076 0x16fc15883cf00af 0xb9c4908007050a 0x9ba048c06d00ea) (w 0x38a06bc2550052 0x2d40bc81630202 0x183436185350b2a 0x8c12c801d0276))) (q (q (w 0x157404583250036 0x7614285d50b92 0x1a3400e857d07a9 0x17d419f8a4f0c06) (w 0x23c436786d70742 0xe4426984fb05ce 0x1df200ec39506ea 0x3f424c80550dee)) (q (w 0x16a42e98577007a 0x1524361860d043a 0x7c5258437070e 0xf3c19280810032) (w 0xabc15c82b7079a 0x24406b801d0562 0xdd41ca814b0206 0x45c01782ff0722)))) (q (q (q (w 0x10c033807500da 0x841df84fb09a6 0x157436b85b30bea 0x1b5432b86cf0d5a) (w 0x1efc19f803b108a 0xb9c0eb88f10da2 0x1b0c24080f4803b 0xc944c7840910d6)) (q (w 0x229440d828306fa 0x1b4094814b0122 0x11fc089806300ea 0x13ec269801d0212) (w 0x17d4010833f05ce 0x1e5c3df86d70b3a 0x23c4367855d0da2 0x34200ec03b03ae))) (q (q (w 0x21c15782b70b2e 0x283c36183250162 0xe5408181ed0a9a 0x1f041bd81a10722) (w 0x1ab42ae8303060a 0x152c36887bf108a 0x13ec36786d70b3a 0x23c40c2892509a6)) (q (w 0x8e0eb82e7067e 0x5a2017c11d086d 0x117c08a881302c6 0x169c0c28103007a) (w 0x15340cf40438b0e 0x188c36185350086 0xf3c13580fd005e 0xac415782b9056e))))) (q (q (q (q (w 0xe4417e8395149e 0x1ab42d985f50c42 0x1efc42286d50cae 0x134c27d86cf0da2) (w 0x161c2e7858d1242 0x614492802300da 0x16742a582e7067e 0x10e0eb88f10dae)) (q (w 0x164c3df86210375 0x1b5c2ce854b00da 0x249401189210afa 0xb9c3678185067e) (w 0x23c436884d309f6 0x160c1ea406383ae 0x144c39940918d26 0x5d410387390aea))) (q (q (w 0x40c09a812f08be 0x75c1df84fb033e 0xae40c2859d0c42 0x58c09b40b1856e) (w 0x7cc2ff81151026 0x14bc29a80b10336 0x9c401786230d86 0xac415782b7047e)) (q (w 0x56c031809104fe 0x190c2be804305fe 0x8c03689210b26 0x15742fa86210042) (w 0xec36a86570d5a 0x16742a586d10f7e 0x134c27d86cf0dae 0xcfc4788185124a)))) (q (q (q (w 0x8e00e81d705ce 0x45433e81631025 0x7b40f985930bfe 0x4243e0819f00da) (w 0x6142a589250046 0x17d42ce803b003a 0x75c47886d70c42 0xcfc17384fb09a6)) (q (w 0x25c41338a0a803b 0x285c3a54023864a 0x63a01dc7390396 0x212c3a940438bbe) (w 0x21403240638f02 0x19042ef4065815a 0x7c1388a19047e 0xac415783250032))) (q (q (w 0x7c19240858002 0x177c12a80291432 0x40428607036e 0x25426281cc8123) (w 0x1c4c2748557043e 0x212c3aa874b066a 0xc0c1c3803b07a2 0x134c19f86d10f7e)) (q (w 0xf4405782e711e2 0x1efc18183870076 0x7447884d30da2 0x2fc173833f0042) (w 0x2b61fc83028077 0x2c647886d10f7e 0x87439282010451 0x2d61e383c512d6)))))) (q (q (q (q (q (w 0xee00e80210076 0x25fc192825913d1 0x173408980d70116 0x177c323806b00e2) (w 0xb9c303860313e6 0x24440240d185fa 0x8a07ac3cb079e 0x8e02e85df0bd2)) (q (w 0x3d434c8091036e 0x3de1e583cf0026 0xb9c45283270649 0x11c3a541038026) (w 0x45e42580478eba 0x4a603383bf03be 0x24430380230205 0x6dc17380130466))) (q (q (w 0x1ac2e640238026 0x1d2c0558712826b 0x4a41e8884b0297 0x74010806703be) (w 0x634032403b8076 0xba032c65701ea 0x15dc3ab8697091e 0x14fc42082230a26)) (q (w 0x54e2b586c28253 0x63419281c10d12 0xf341428597010e 0x19438981290eba) (w 0xdb43a682370216 0x13ec3a980910802 0x1b5c2fa8621077e 0x195c36786ad0aba)))) (q (q (q (w 0xa541c3837b0daa 0xcfc2698303060a 0x23c436887bf05ce 0x28bc12d410b83aa) (w 0x1943238003046e 0xc9404889f30c06 0x17d427d808d079e 0x195c367855d0dae)) (q (w 0xc1414a837b0daa 0xb9c19f84d30606 0x75447886d10f7e 0x56e22c841e80cb) (w 0x5943c4878d090e 0x21c364416189da 0xadc017816082cb 0x5920b0c96f0562))) (q (q (w 0xc920a9c18d02a6 0x3409c825b0372 0x1b0c2cb8015046e 0x1574173865b02a6) (w 0x3409c416b879a 0x5d64bc8597002a 0x4740b5852f0fb5 0x180c142864702ea)) (q (w 0x157417380910c0e 0x13ec0858161079a 0x1ab436b85f50c42 0xdec36a86570d9e) (w 0xc1414a8231070e 0xb9c19f84d30606 0x75447886d10f7e 0x222c114410b80ca))))) (q (q (q (q (w 0x1c7c3c781618446 0x5ec07f80c882f3 0x34007813d02a2 0xdfc2cb8991002a) (w 0x196c0b581530a72 0x171c0ba8115023a 0x181414285d10c8e 0xf344f986070c06)) (q (w 0x42c3ad809102f2 0xc141bd829500ca 0xb9c27d84d30606 0x172c2fa8621067e) (w 0x157436887bf0dae 0x23c436a86570d9e 0x24139400f83aa 0x594104853c80cb))) (q (q (w 0xf4407a81b700be 0x23419283cb079e 0x1dd2064c0130aba 0x8c4064823304f2) (w 0x1b5c2fa862109a6 0xc9412686d50cae 0x1b3c2ae833f011a 0xb9c27d81d511e2)) (q (w 0xe5c44b40c98f0e 0x13c406482ff01a2 0x36c3ad87870f02 0x13ec26983cf0796) (w 0x1b5c2fa833f05ce 0x1b3c2ae86d10f7e 0x75447886d50cae 0x6c50c40c9801e)))) (q (q (q (w 0xc9207fc11b01a3 0x162c047811b01a2 0x47412d40d18bb2 0x18ec07f81750c72) (w 0xa04446823f0bc2 0x12e4438857681ff 0x4740178435091e 0x2861b980a08217)) (q (w 0x1ce439881590e65 0x1c07f89fa82a3 0x47412c897112f2 0x1574173831d02a2) (w 0x27d439940078026 0x1ab41df80070216 0x4a438940078e72 0xe7c1d6828a8253))) (q (q (w 0x9405081290f5e 0x17445a826512fa 0xac404283250102 0x1ce400382ab04fe) (w 0xefc173831905ee 0x4c03386ad0aba 0xcd4274815a800f 0x57a050c7550eae)) (q (w 0x1c29f82ff070e 0x134c28f82e70e72 0x17d4310833f09f6 0x1b3c36887bf0dae) (w 0x75447886d50cae 0x151c01d800f0192 0x192003c021003a 0x13cc3a680658522))))))) (q (q (q (q (q (q (w 0x10042e6836d13e6 0x1741c385470ea6 0x13ec19281b1011e 0x195c367855d077e) (w 0x7400780670daa 0x8400383cd0792 0x23c436887bf05fe 0xb9c2a3803b03aa)) (q (w 0x1b0a064c33f09a6 0x1944bd41298316 0x19606b813513e6 0x19410081a71481) (w 0xf341e486d50cae 0x1efc17f8387000e 0xb9c0ea88f10da2 0xec007833f09a6))) (q (q (w 0x566010801d0a8e 0x9cc098812f0bed 0x12ac32681f904b6 0xa7414d82910c56) (w 0x76c08a820b0cb6 0x25e40b2815313e6 0x564002806b00be 0x188436986cf09f6)) (q (w 0x3c36a86570dae 0x1c1e683c9003a 0x23c436887bf05fe 0xb9c2a3803b03aa) (w 0x32418e833f09a6 0x159c0b240c98042 0x10041b6874d00ca 0xbfc1c380c90ea6)))) (q (q (q (w 0xcfc27d84d305ce 0x1efc36b8621077e 0x23c436a86570da2 0x7401d800f03aa) (w 0x1c1e683c90a8e 0x1ba44fc40c98042 0x4c62c689970262 0x2840acc0670361)) (q (w 0xec00780c90462 0x2860108547003a 0x8400e8159001d 0x1d32064c5470076) (w 0x1d4c142823301f2 0x17d41df81750192 0x1c1e683c9003a 0x13d436b86210042))) (q (q (w 0x157435680a1023a 0xec0ea88f10d9e 0x32619f84fb0a8e 0x32417f88871385) (w 0x28408e897909ea 0xb9c0078007079a 0x8419f84fb09a6 0x1b5c2fa8621003a)) (q (w 0x1ab42ae86d10f7e 0xec0ea88f10d9e 0x62c4d440078a8e 0x1d7449a87568143) (w 0x21cc36140c98e26 0x740ac80c882b7 0x1c1e283c7077e 0x5c40df41598042))))) (q (q (q (q (w 0xbc21a84970972 0x16bc0b4415f823a 0x57c18e8051037a 0x8cc14c899701f6) (w 0x16cc2e58285051e 0xf041e283c3078e 0x1afc4bd8021000e 0xb9c06885ad02ea)) (q (w 0x13d42c385d71432 0xcfc367855d0d5a 0x7427d862112f2 0x1b5c2fa8013023a) (w 0x151c01d81d511e2 0xfe417f40fb82b2 0x134c17380fb02b3 0x23c436887bf067e))) (q (q (w 0x1c2a3803b03aa 0x134c17380ad0042 0x23c436887bf067e 0x1c2a3803b03aa) (w 0x62c21540078042 0x1dd422e8424815b 0x3ee27882310466 0x45402f815b02c9)) (q (w 0x18d400981750b2e 0x26ac306809102b7 0xf141e183c7050a 0x1e2a0afc55d0782) (w 0x160c3ad878701f6 0xb9c0af8007003a 0x74010833f09f6 0x1b5c2fa86210d9e)))) (q (q (q (w 0x134c47886d50cae 0x57e2c1803a81f7 0x7540af40fb81f6 0x1efc0ac40fb81f6) (w 0xec0ea88f10da2 0x134c17380fb0b06 0x17e207dc021067e 0x1b0c03b848303de)) (q (w 0x53c20585bd0d76 0x175c2ef85e10bba 0xc9400f8a190276 0x44c00282550052) (w 0x10c36140298aba 0x8fc31d86410816 0x44c00280130052 0xdf401140298aba))) (q (q (w 0x134c17380850052 0x74010833f09f6 0x1b8c36b85f50076 0x195c367855d0da2) (w 0xa617e88f10daa 0xc9436182670bd5 0xb9c081805d00be 0x7419f84fb09a6)) (q (w 0x1b3c2ae86d70bea 0x1b0a021c01311e2 0x8fc02f863b0816 0x8c1be804312ee) (w 0xcfc27d84d305ce 0x17d401d801d0042 0x157436887bf0dae 0x23c436a86570d9e)))))) (q (q (q (q (q (w 0x2292011c0290026 0x8c4f7804380ba 0x4c2ae80210052 0x13ec19f88f10d9e) (w 0x6450c402385ce 0x27a400fc325003e 0xc92014c11312fe 0xa4021810384b6)) (q (w 0x1a3434785d90c96 0xa04119857d07aa 0x13ec173802304fe 0xec00e8021067e) (w 0x1b3c2ae86d70bea 0x38a011c01311e2 0x54205ec0bd0186 0x8401180e387a2))) (q (q (w 0x7a011c0fb017e 0x16ec2fe85dd0562 0x1400080770b6e 0x23ec4b740018aba) (w 0x17c15889b30d12 0x1574021897b064a 0x12b41588056803f 0x1b2c2f285e90c06)) (q (w 0x7c00180090022 0x7e05f80010aba 0x1b0a021c8c50de9 0x15e4bd805f0a92) (w 0x15c00480110d95 0xf3c52785e70c1a 0xdd41ca8001003e 0x1efc01182ff0732)))) (q (q (q (w 0x1b5c36886cf0bea 0xb9c01d80bf11e2 0x7419f84fb09a6 0x3fa000c0fb0042) (w 0x23c048832504aa 0xcfc27d84d305ce 0x17d4310801d0042 0x157436887bf0dae)) (q (w 0x23c436a86570d9e 0x280c50c401f83aa 0x17d400e80810372 0x8e0ea88f10dae) (w 0x7dc2aa8157144d 0x287c50c81150bfe 0x1b0c0c58023064a 0x188c14285d706fa))) (q (q (w 0x7c2cb85870b26 0x1b44371802109a6 0x1b5c2fa86cf0aba 0xcfc00e81d511e2) (w 0x25f2011c4fb05ce 0xc9445a80811406 0x1ac01182b1010a 0x7419f84fb05ce)) (q (w 0x1b5c2fa80670042 0x1b5432b86cf0aba 0xbf400081d511e2 0x120c2aa40238026) (w 0x1adc10d814903b2 0x1b0c311860d0c6a 0x4542be896f06fa 0x25ec02f897902ca))))) (q (q (q (q (w 0x13cc19282b1003e 0x13ec26982e70046 0x3ec00e8021067e 0x1b4437186d70c42) (w 0x75447886cf0aba 0x7e00982fd0002 0x19742cb860d02a5 0xf241e68091050a)) (q (w 0x1d6c38f81610f1e 0x13ec26982e7003e 0x1c010801d067e 0x157436b85f50c42) (w 0x23c436a86570d9e 0x7e009800103aa 0x1914325802902b5 0x1a3434786930bb2))) (q (q (w 0x217c009855d07aa 0x7c13f82810466 0xcfc27d84d305ce 0x3ec003801d0042) (w 0x1b5c2fa86210d9e 0x4e00081d511e2 0x4e00980e30041 0x25bc1ca81790eb5)) (q (w 0x194014401f86ea 0x19240358071026a 0xa1432e89f30bc2 0x1b5c2fa801d09f6) (w 0x1b5432b86cf0aba 0x1b443df82ff06ea 0xcfc26982e711e2 0x1ed43ad40238042)))) (q (q (q (w 0x15f43c38023072e 0x1c00e8021003e 0x1efc00982ff01f6 0x40ea88f10da2) (w 0x619f84d305ce 0x8400083cd02a1 0x4e29a81288003 0x601080e30001)) (q (w 0x742c180e70eb5 0x2fc00fc067000e 0xa648687308047 0x1d9c3ae405780ce) (w 0x7402b874b0e26 0x1cbc0e5817280af 0x3dc11980858e72 0xefc00e84fb00ae))) (q (q (w 0x1b5c2fa801f0042 0x1b5432b86cf0aba 0x1b443df839905fe 0x134c173802311e2) (w 0x1cc202bc57d067e 0x72c3ae40918f6a 0x15c2be80910e96 0xefc0854057803a)) (q (w 0x94c07f83d4817f 0x1a3400f80bf0562 0xbfc010857d01a2 0x17d4443897b0732) (w 0x157435684f5003a 0x408e89790d9e 0x13ec02b86d70c42 0x8c47886d10f7e)))))))) (q (q (q (q (q (q (q (w 0x2fe19f84d305ce 0x364070805102d1 0x25c4192828f0532 0xb9c04680f5037a) (w 0x195c2d985cb0042 0x17d4443897b0daa 0x157435684f5003a 0x4744bc833f0d9e)) (q (w 0x13ec47886d70c42 0x2044b887c880a3 0x14405f809f0152 0x15f450c82ff004a) (w 0x161c4bd85d70732 0x4744bc84f5110e 0x13ec26982e700ae 0x4033801d067e))) (q (q (w 0x1b5c2fa8621003e 0x1ab42ae86d10f7e 0x8e01188f10d9e 0xdb404089710ee9) (w 0x286401280a9013e 0x221c27a85870bae 0x17d42ae86ad12f2 0x23c436b86cf0c42)) (q (w 0xec3c081d5023a 0x19c000801f0046 0x7419f84fb05ce 0x160c3974001800e) (w 0x21640488724800f 0x270447886d10f7e 0x4095801d000e 0x754058800e803f)))) (q (q (q (w 0x134c173801f0076 0x400e8021067e 0x3e0e587268003 0x2f4192816313d1) (w 0x1634020811f0116 0x19744b785950c92 0x3e43e9401f89f6 0x1efc40d80848047)) (q (w 0xb9c4e088f10da2 0xefc000872f067e 0x160c2be812b0042 0x10651487528077) (w 0x10c0d481ff0df9 0x144463884280a3 0x17419282b11366 0xcfc27d82e7000a))) (q (q (w 0xe540108375077e 0x1b5432b86cf0aba 0x153c20a840900ce 0x23c4368879705fa) (w 0xe441cc80411382 0x74000803b070e 0x1bda028c4d30256 0x3f4192801900aa)) (q (w 0xabc15c83cf007a 0x17f42d585d30562 0x16dc2dd85b901ae 0x414028807712f6) (w 0x153c39c86e50836 0x134c17382fd0afa 0x841ba833f09f6 0x1e5c36b85b3072a))))) (q (q (q (q (w 0x195c367855d0da2 0x1044e088f10daa 0xec1c383910732 0x66095801d0002) (w 0x8c07c80790e09 0xf601083bf0082 0xb9c00c8305046a 0x270447886d10f7e)) (q (w 0xec1c883990082 0xcfc095801d081a 0x155200cc00109a6 0x56c10d840f03b2) (w 0xf2c1be83c90c6a 0x45408e89b313fa 0x13ec002897902ca 0x17d431086cf03aa))) (q (q (w 0xc0c23f86e30dae 0x1b443df82ff1036 0xb9c000801911de 0x84158833f09a6) (w 0x414316813a8077 0x44c00d818b037a 0x25ec2dc89250236 0x13cc192803b00ee)) (q (w 0xb9c18182ff0476 0x75400e84fb09a6 0x1efc36b85f50c42 0x23bc367855d0da2) (w 0xee000833f0032 0x247c2ca820912dd 0x10408288828083 0x47415889b3046a)))) (q (q (q (w 0x25e40b28325022a 0x134c1738005010e 0x1b5c31081d509f6 0x1574368847f0f2e) (w 0xcfc00c88ef0d9e 0x841ba83910002 0x10341c8803c80a3 0x411a803b003a)) (q (w 0x1e5c2a7841a807b 0x23bc368803d0076 0x134c19f80010032 0xc9450385b680ab) (w 0x15400884f300ee 0xdd4028803d060a 0x13ec26982e70076 0x11fc3df801d0042))) (q (q (w 0x23bc367855d0da2 0x46000833f0032 0x59c2fd81151059 0x103c24080130077) (w 0x1b5c2fa86cf03aa 0xea01ec58d11de 0x23bc36b85f503aa 0x7dc2aa403b8b1a)) (q (w 0x7bc20b803b0966 0x75427d8113007a 0x1b8c3cb86d70bea 0x23bc367855d0da2) (w 0x6f40b781688077 0x1c6201ec11510ca 0x8a028c7830456 0x8e0bb80510352)))))) (q (q (q (q (q (w 0x20404f80250276 0x30c06382d1007a 0xf2c1be855503d2 0x10341df801d0cba) (w 0x16cc2fa862103aa 0x104c2be80670dae 0x11fc4d586690dc6 0x16342fd81150042)) (q (w 0x13ec36784110026 0x1ac038803b020a 0x1efc40d82ff106e 0x441cc88ef0da2) (w 0x417384d3067e 0x58c4e9403d8032 0x7542aa84b5037e 0x14608a84d30732))) (q (q (w 0x30c063802302d1 0xc94040805103d2 0xac415782b9079e 0x26ac2fd8115007a) (w 0x841df801d0b1a 0x17d431081d5081a 0x157423f86d70b66 0x1044009810500ce)) (q (w 0x104c2be84fb0d9e 0x20dc03580710076 0xb9c3df82ff1036 0x1b4437180110732) (w 0x419f801911de 0xf2c319402389a6 0x4ec2c18865003e 0x12d4158801b0aaa)))) (q (q (q (w 0x249408d8325037a 0x4c2be8023011e 0xec08284110826 0x206c17f806b00e2) (w 0xb9c0088399106e 0x75401084fb09a6 0x1b5c1d085f50c42 0x1b4423f86e30f7e)) (q (w 0x23bc36786ad0aba 0x46000833f0032 0x25ac35e8857008d 0x2d43974019843a) (w 0x4400e80210266 0xf1400c8038803f 0x18200cc3bf078e 0x255c09e4023822e))) (q (q (w 0x21ac348815d05a2 0x46416d8045020a 0x197c2b48539109a 0x1754332840901fa) (w 0x17f44d985a50b62 0xf441e4865d050a 0xc9415880190046 0x19c035805f00ba)) (q (w 0x1e5c2ae86ad0606 0x1b3c2fa85b30f7e 0x7c47886d70da2 0x13ec26982e7000a) (w 0x841df801d067e 0x8e411a823b0022 0x11c3ad40398002 0x146a01dc3bf01ce))))) (q (q (q (q (w 0x212c3b48307012a 0xdb404a80a2807b 0xf43a587d30e26 0x19742c6811f00c6) (w 0x15841e883c9079a 0x8e401c80190076 0x7401083190476 0x1ab40088001081a)) (q (w 0x1efc18180670d9e 0x134c00f88f10da2 0x1efc17f82e7067e 0xb9c00f88f10da2) (w 0x40a00cc33f09a6 0x7e00280871402 0x4144f481630bfd 0x47c192818b037a))) (q (q (w 0x23c492811b0226 0x181c324801f0b1a 0x13ec1e183c11356 0x1b5c2fa862103aa) (w 0x23bc36786ad0aba 0xe64368228803f 0xe401dc0c90eb5 0xac44d983cb0792)) (q (w 0x1ac192811d040e 0x14043897902ca 0xefc19f84fb05ce 0x28744e2400583aa) (w 0x1024447811d0142 0xe635681d509f6 0xe401d884b02f1 0x1b3c1df84d305ce)))) (q (q (q (w 0xcfc47786d70c42 0xf3c1e5865c807b 0x11611c8631007a 0x16d41e5862f0079) (w 0xac44f481630082 0xc940c581bd020a 0x249408d8113023e 0x114324858d011e)) (q (w 0x1ab42fa81d509f6 0x8e411d801f000a 0x1efc181881b05fe 0x157417384d30da2) (w 0x23bc36b86210d9e 0x4400c8001067e 0x264200fc021003a 0x62c0de8105041e))) (q (q (w 0x23c492811b0226 0xf241e6865d0b1a 0x8ec11c8005003e 0x1574181881b05fe) (w 0x1b3c31085f50f7e 0x75447786d70da2 0x13ec26982e70032 0x400e8021067e)) (q (w 0xefc01140058022 0x66010801d0022 0xf440a5884b015d 0x44010801d0032) (w 0xe43ee803a8033 0xf141c9895d0c6a 0x134c17383c70786 0xe1c00883bf003a))))))) (q (q (q (q (q (q (w 0x18843678021000a 0xcfc00c88ef0dae 0x4d4182401f8002 0x1dd42bc82550047) (w 0xf3c200832506da 0x1f744258179011a 0xefc27d84d305ce 0x1b443df8021081a)) (q (w 0x6447786cf0aba 0x7c3868001067e 0x740088005070e 0x1f4c42180428073) (w 0x100c1b682c90e9a 0x841df80390802 0x23bc36a8657081a 0x1c34000833f0032))) (q (q (w 0x440028387003e 0x445114039803a 0x27cc09788768077 0x2174032813512f2) (w 0x1d343e980d704e6 0x1004201836d0592 0x13ec269803b0ea6 0x4420683bf003a)) (q (w 0x7540028375070e 0x1e5c3df86d70c42 0x23bc36a86570da2 0x7c000833f0032) (w 0x60108039079a 0x1c42002c18113b5 0x1c8c008c1810612 0x74c49240198002)))) (q (q (q (w 0x232c389401d830a 0xac4157826a803f 0xe600e89208043 0x1c8a00cc0190e71) (w 0x25c4399403b8002 0x23433684650aba 0x604393881b0286 0x1cbc41381cb0e52)) (q (w 0x19c01d833f05ce 0x11943cd8732807b 0x1c9c0a18729011a 0x1cbc0e5818101f2) (w 0xf601d803d09a6 0xf2020c7a912e1 0x1ce400c83c7077e 0xd423c827c8033))) (q (q (w 0x1cc42378142807b 0x6600c803b0302 0x10e36b8621062d 0x1bf438882031171) (w 0x11e2048416808b 0xe619f82e70071 0x292028c5990249 0x10b4093405586da)) (q (w 0xdb401a827a80af 0x11bc243842280bb 0xf61b6803c80bf 0x62030c48f0aed) (w 0x1e437e406387f2 0x1cda032c0190732 0xe1c032806b8f5e 0x1b12032c7250032))))) (q (q (q (q (w 0x2cc09640718f7e 0xc1400a858d02ca 0x740c280390346 0x13ec26982e703a6) (w 0x167431086d5067e 0x172436887bf0dae 0x1a4c490830480ef 0xdd44b783d5052a)) (q (w 0x1a2c03b8686810b 0xdd42698085018a 0x1efc173833f003a 0x18c39740778da2) (w 0x22e2eb811080c7 0x9cc135801b0109 0x195c36887bf0042 0xdb41ff401b8daa))) (q (q (w 0xbf42a881a0810b 0x24636b859d0036 0x70c4b8820d1325 0x24404683170d32) (w 0x100c1b682c90e7e 0xe1c00084fb0802 0xb9c00e81d307ee 0x157436b8621030a)) (q (w 0x134c19f893f0d9e 0x64032800f072a 0x202a048c063077e 0x88c184857702fe) (w 0x22a050c7170fbe 0x248c3e0858703e6 0x6c17e8235046e 0x24fc36b859d03a6)))) (q (q (q (w 0xdd44b782af09a6 0x21c48880a1072a 0x25bc15883250102 0xfdc1ba800109f6) (w 0x1b3c2ae82e7003a 0xe54269833f127e 0xefc00c8065001e 0x68200dc09100c6)) (q (w 0xf3c14285510072 0x16740c281d306ea 0x134c19f893f0dae 0x3c00c801b072a) (w 0x15c361401b80ca 0xe42c586810bca 0xa54182807500da 0x70c192820d0412))) (q (q (w 0xf3c046831713e6 0x427d801b00ee 0x18c1fb801906ea 0x614173801d03a6) (w 0x1b443df86d70c42 0x3c49f86cf0aba 0x6e03284d3067e 0x175c36184110221)) (q (w 0x4b42cb85870d02 0x540f580c103e2 0xe643e081a1060a 0x16743df801b00e6) (w 0x1b5c36886cf0daa 0x24fc0e9801d030a 0x134c1738065001e 0xdd4000833f09f6)))))) (q (q (q (q (q (w 0xaa401f40198032 0x6600c87388037 0x1cda01fc93b0e4d 0x18e06d80578b06) (w 0x1ef2032c51d03a6 0x205203bc5831196 0x11400f893f0fde 0x19404680771096)) (q (w 0x6d419f84d305ce 0x104445886c2803f 0x7c00740658b2e 0x19200fc03b0032) (w 0xc140d181a10cc2 0xfe01f803a80cb 0x209c01482350e51 0x19c3df82ff0e5e))) (q (q (w 0xb9c3ca889d0cf2 0xa619f84fb09a6 0x46014808d0021 0x1e403583990df9) (w 0xfc01d8011070e 0x463928019003e 0x8a014c5330701 0x134c173824f0196)) (q (w 0x283a011c38d067e 0x15341c586c30822 0xc0c182831f002a 0xee3e081a1108a) (w 0x1cba035c10d033d 0x24ec3914077803e 0xf9c05040798e4e 0x14cc32f408b8e2e)))) (q (q (q (w 0xbfc40d80cb134a 0x154045824f149e 0x2342ae831f0e46 0x1b44367858d0102) (w 0x61449f801d0a3a 0x134c173803f03a6 0x64000833f09f6 0x4403a806d00ce)) (q (w 0x250403c407780ee 0x134c03b87bf0da2 0x1de008800109f6 0x147404680450e6d) (w 0x1cc03b800f03a6 0xea022c0110032 0x1b3c2ce87bf0aba 0x61449f86d70da2))) (q (q (w 0x134c173803f03a6 0x7c00c833f09f6 0x266200fc0450022 0xc1400a815500ca) (w 0x1efc3e081a10606 0x1b4436780870b3a 0x24fc00e851d0dae 0x7c01f81d3030a)) (q (w 0x13ec26982e7008a 0x4400c8001067e 0x662be80118e72 0x49a00fc7251446) (w 0x24137403b82da 0x26b201fc237060a 0x1efc01f4045846e 0xfe36a86570da2))))) (q (q (q (q (w 0x9ca032c623128d 0x17c39b40779406 0xf44002871080bf 0x439187270022) (w 0x1e6423831e800b 0x51c25182070ff5 0x197c311841b090a 0x27cc35d86bf0a6e)) (q (w 0x95412782531242 0x1cc00884d305ce 0x7c28e81930332 0x166c37786790f2e) (w 0x22e19f84fb0f2a 0xde4029804f01c9 0x1a2c2d1839b005a 0x1cc03689210b16))) (q (q (w 0x404074402d80ea 0x1a1434584b10baa 0x1754080404f8736 0xde416a80e50cd6) (w 0x9c00b804f0506 0x22c137826b005a 0x7c039806d0002 0x19ec32a867f0742)) (q (w 0x5e19f84fb0f2a 0x10fc29788e50f15 0x1cc412682530cbe 0xa4443b826b134a) (w 0x6426982e7002e 0x14740c98199070e 0x195433c8797003e 0x1427d87950cf6)))) (q (q (q (w 0x209c0408729067e 0xfdc03380ab0e22 0x9e4ac8732802f 0x1ca4016c25300f1) (w 0x5c04f8025004e 0x13ec1738067104e 0x9a00bc005067e 0x1ca2013c08104a6)) (q (w 0x9e04080271222 0x1ecc336855d0d36 0x134c1738017060a 0x444158005067e) (w 0x17c39840178e4e 0x14e118804f846a 0x14c02fc7f30e51 0x1c1200bc0170032))) (q (q (w 0x1da2029c7751192 0x9c18f40799192 0xb9c336855d0d36 0x16002833f09f6) (w 0x1cc413804f00a5 0xbfc181823100ce 0x5c00c84d3000a 0x20ac173833f003e)) (q (w 0x439187270022 0x1142cb8064800b 0x34a00bc237046a 0x277c10188d90036) (w 0x154382877510a2 0x6603382f71286 0xcc1d886a513b9 0xa1200dc20306da))))))))) (q (q (q (q (q (q (q (w 0xfc13585970522 0x9e36a8657008a 0xa5400a84111169 0x1d0201fc3050346) (w 0x64027c73f0faa 0xe1c013803f00e6 0x74000851f0632 0x16042be87bf0b3a)) (q (w 0x158c32f83cd0792 0x2040b286d105ce 0x442b381c1063a 0x188427d818503a6) (w 0xcfc002893f0dae 0x1d02013c01f09a6 0x1cfc37f87470036 0x11403380730032))) (q (q (w 0x20401382ff0606 0xf342b381650382 0x13ec28f83190792 0x740c281d30002) (w 0x188436887bf05ce 0x134c19f893f0dae 0x16042be8005003e 0xec2b7401b8022)) (q (w 0x7a403540279026 0x83c10582290bf6 0x197c0138623040e 0x9cc14889f30a6e) (w 0x162c2f28903004a 0x1d401c82fd0b1a 0x16740c2800109f6 0x15f436a86570dce)))) (q (q (q (w 0x8c12984f70102 0x157440c86d10f7e 0x21c173801d0d9e 0x16040e9801b0a3a) (w 0xcfc49f86d70c42 0x1400f801109a6 0x13dc1298017060a 0xb9c00e818509f6)) (q (w 0x206400886d10f7e 0x134c49f86cf0aba 0x6c28e8087067e 0x8e002801f03a6) (w 0x1f4200cc0730031 0xc6400c81a103d2 0xe1c011804f030a 0x1b5c2ce80010a3e))) (q (q (w 0x24fc00885810afa 0x1474040833f09a6 0x1400f81d30036 0x1d044a4873e8047) (w 0x28b400c86ff0e8e 0x8c17f830300e6 0x6c40c851d0102 0x1efc2ae857d0b02)) (q (w 0x24fc00e86d10d9e 0x7c00281d3030a 0x147c17383190022 0x419f84fb09a6) (w 0x25c43db88488003 0x4627187ea800b 0x22a439b401988e6 0x76038881a8037))))) (q (q (q (q (w 0x7e3aa866f10b9 0x9ba011c4690b85 0x10440d4027804a 0x11bc210403985ce) (w 0x11dc414403b890e 0x8400489c2807f 0x19cc40c826f1036 0x1a8c354855d0cae)) (q (w 0x150420c8087011e 0xb9c2048253117a 0x129a004c23509b6 0x94c4b3826b091e) (w 0x109449884208043 0x13e03380a88083 0x1d5c34b884712e1 0x1f9417f40538e9a))) (q (q (w 0x206c4d0895c80ab 0x19ec2cb87bf0caa 0x1e44016800b0cf2 0x2628482e70012) (w 0x1faa005c4e10075 0x220417f402d89c2 0xb9c00e406589b6 0x439a401d8812)) (q (w 0x1c601f876080d7 0x1da2045c4e712ca 0x22c035409191da 0x10623980408117) (w 0x28603584e712c9 0x2442bf84771335 0x22c03580a109ce 0x1b142a788948117)))) (q (q (q (w 0x13641738409003a 0x11f402a4091846a 0x1ab411a84090042 0x206c33886550cda) (w 0xb843fc402185ce 0x108a01ec03d00ba 0x51202ac4890482 0x19541298579004e)) (q (w 0xb9c3ba89710cf6 0x2862a7841480bb 0x1c1a020c4e70081 0x12bc3bd80210732) (w 0x1df43c0804109b2 0xbdc3d1836f06e2 0x14ac19c84e70046 0x22c035850908ee))) (q (q (w 0xce447c40ab91da 0x21c0478008815f 0x1743c385790013 0xbdc3dc80410eea) (w 0x1e2c1e2833b0116 0x15fc23b84e70046 0x8202ec06b0156 0x1ddc3c4839309b2)) (q (w 0x142c4cf82ed0f1e 0xcec2738477103a 0x142417b87b90082 0x2ac035808b00ba) (w 0x940a2402191da 0x1063e982e700a6 0x1d642bf803f0ea5 0x141404840538002)))))) (q (q (q (q (q (w 0x142c44f892f0eae 0x1d3419e80190eaa 0x1d64029875d11ee 0x743e740198002) (w 0x14ac3ab87550a0a 0x11dc44f895b125e 0x643a9833b0722 0x1d6c029875d0a16)) (q (w 0x6600080210eb2 0x76000803f0eb1 0x1d3402087d30011 0x1d4c1e287550eae) (w 0x8c47c8339003a 0x1d744ce874b09c2 0x1d6423b8019005a 0x23e41b880210002))) (q (q (w 0x2c01080010eb2 0x401087590032 0x19e43df89008013 0x137c17389710a82) (w 0x2e2048235067a 0x197c18281970831 0x6626f87bf0f2e 0xb9c11a87b10f21)) (q (w 0x1064ae82fe803b 0x1a72029c4df1185 0x1d9202ec47309c6 0x242a045c5050a12) (w 0xfc3be409188e6 0x2c63d288f88157 0x29c0338025100d 0x26aa059c36f119e)))) (q (q (q (w 0x20a43bd40b58bce 0x1a8400a8304817b 0x137c30887bf0346 0x2fe1c480ca802b) (w 0x692060c3f50f29 0x1e7426f87e70972 0x9642f840c3860a 0x5540a640c58246)) (q (w 0x3261b78404818f 0x34623b869d0ec9 0x8d406bc5970c45 0x137c02988d3046e) (w 0x3863dc875e81b3 0x192038c99d00e1 0x19e429787bf0f2e 0x141417389710016))) (q (q (w 0x192005c409046a 0x1efc3cb80190a5e 0x19628589be8033 0x259c1df848f1005) (w 0x6433c86af1032 0x13841738409046a 0x38e129850b0a12 0x2043298027013d)) (q (w 0x102411a800b0032 0x62013c25305ce 0x1c0a00cc409046a 0x64398805d00f2) (w 0x94c3c8859f0cf2 0xf14270854705ce 0x138401180d10a02 0x14416680b480bb))))) (q (q (q (q (w 0x19e4357826b0f22 0x2c11a80190ca6 0x2409582e70812 0x1ccc39882530a0a) (w 0x8c02e899b08e6 0x146004807109c2 0x38434e847b0e51 0x1c22028c4e100a2)) (q (w 0x13144a8405d9192 0x6401d805c80e3 0xb9c2cf880f0cf2 0x24028850909c2) (w 0x142c39c407984a6 0x1ce2048c091016b 0x1e4048873101c6 0x8c39980510012))) (q (q (w 0x1ee4394407989c2 0x2c203cc0790123 0x1fc01340b18a3e 0x64427082f70e62) (w 0x20a439740d18a12 0x24068847301c3 0x232402880790162 0x1e427080230156)) (q (w 0x146411873e8047 0x8ec03cc6ad0479 0x26ec0d186830c1e 0x61426f81090812) (w 0xe3c18140ab83a2 0x14c30a8a2f0ce6 0x61426f82e70342 0x41c10940b183a2)))) (q (q (q (w 0x89c0bb813701a3 0x81c10580b103d2 0x17bc33c89b5101e 0x21c04780150c36) (w 0x4740c2850105ce 0xc8a058c0ab03a2 0x224c09840e38c3e 0x26f44dd8139047a)) (q (w 0x74408e81850212 0x1c141b880a281cb 0x18644da40e980ce 0x8a401282070276) (w 0x80c3ff809f02ee 0x2c4033807301d2 0x4740e880e30102 0x140417383c500a2))) (q (q (w 0xdac3a04051830a 0x140a058c0510e7e 0x4e4105814f020e 0x17bc01289b50276) (w 0x23c00a80a70c36 0x14041738081010e 0x2ac0e8811d030a 0xc14a81b681d3)) (q (w 0x1efc00a8303060a 0x38c30d82570792 0x3a406281c30be2 0x140426f82e70156) (w 0x74408e87a5030a 0x31604780c48007 0x4ec0bb87ff0df9 0x940e1861d0b12))))))) (q (q (q (q (q (q (w 0x1cc05180a90102 0x4740e8800300ce 0x147c02887a50162 0xe0c285010046) (w 0x1bfc3a180711175 0xbc2b289b480a3 0x6442d805103a2 0x19fc33c867b0c42)) (q (w 0x1384173859f101e 0x2ca028c2530a02 0xb9c00582350102 0x228c12984df09c2) (w 0xc7a005c7411052 0x19442ae86ad03ca 0x1cba038c1d10a02 0x1314054c7c506de))) (q (q (w 0xc0c0f483870ab6 0x2c626f84e10342 0x94383894d0275 0x1cc0338903119e) (w 0x17b4307866d0162 0x7442f8808100e2 0x94c028800b023a 0x61401182e70006)) (q (w 0x2e28689be8007 0x1cca028c7450e82 0x2c64df80718a1a 0x137c08482350fc5) (w 0x1df422d877a8167 0x138417380b30162 0x14602881d1030a 0x1c2c058c2031289)))) (q (q (q (w 0x13844df84c50a1a 0x3a441d877c81d3 0x146028807309c2 0x203a074c83b0e89) (w 0x183c29b855d0196 0xb9c0d0805301b2 0xc12029c50109be 0x19cc4078303017e)) (q (w 0xb9c30786150aba 0x188405680d0817f 0x3660e886750cda 0x32c25e859b063d) (w 0xc140fd83890a72 0x189406c88150606 0x41c2cb85870c46 0x14c05f81a302aa))) (q (q (w 0x140426f8087011e 0x6140e880b3078a 0x31c0d1405385ce 0x83c33f859d0342) (w 0x3043ca83930416 0x140426f8053107e 0x14e0e883c5030a 0x203c4be8a2d0081)) (q (w 0x18542ae86550ce6 0x137c173860f0c26 0x10649081850a02 0x28b414282cd04e5) (w 0x1954407897d0a6e 0x19b4338855d0d86 0x61428084df05ce 0x116c38440b39242))))) (q (q (q (q (w 0x45424a40bf8e16 0x1bac29b81bf0ade 0xbfc00b80450c36 0xc7a00bc6bf12ba) (w 0x5c12782cb0abe 0x940598229040e 0x140426f82e7013e 0x19c0e883c5030a)) (q (w 0x23c490808100da 0x138431180bf0406 0x5e047892100e6 0x157432b897d12c5) (w 0x17bc2f685f30f7e 0x7a41178177027a 0x27c0128041033e 0x7440c284df05ce))) (q (q (w 0x5c11a810900ce 0x253a00bc081011e 0x18842ce822901a2 0x81c105867f0236) (w 0x5c060879501c6 0x3a40e8805300da 0x151c1738051078a 0x140426f802309c2)) (q (w 0x1dc200bc003030a 0x149c286877d06d6 0x106270851f0f4a 0x1163a289150e7d) (w 0x2fc30a86731029 0x13840f482030342 0x35c06c405189be 0x16740d081a3020e)))) (q (q (q (w 0x14e0e881850cea 0x1a84182800d1021 0x542f7805100a6 0x360e8818509be) (w 0x5638289150e15 0x8a42ad82070f3d 0x26cc15980150406 0xc0c1c38389071e)) (q (w 0x1b9c339880f102a 0x68c30786150aba 0x1384173800d0212 0xf140c2850109be) (w 0x36047808703a2 0xe4c10388b70029 0x137c006883f0182 0x7441e281850a02))) (q (q (w 0x1461b88728801b 0x81c06080810146 0x1cc00a82030452 0x1140e8800d00ce) (w 0xc00b8041078a 0xe0c285010046 0x3628684671049 0x5626f81091179)) (q (w 0x14942e185110ec9 0x10602887c4802f 0x118439940458a22 0x5e00184e1002e) (w 0x1d7a028c2cf1085 0x14ac29283710a22 0x11602284e1109e 0x1143c880190cf1)))))) (q (q (q (q (q (w 0x1d8a00cc4e105ce 0x13142888a490d8e 0x11ac398405389c2 0x14e02985250167) (w 0x140427083c50032 0x6603980170006 0x1d843818a491289 0x2a427084c50a22)) (q (w 0x6600180730032 0x94c00e859f00a5 0x137c27083c5008a 0x7600c80170006) (w 0x14443b0836b0ebd 0x11628f87a50f8a 0x1d8400a88551051 0x14e02282e70e7a))) (q (q (w 0x149400a846b0ef5 0x14c45485110e82 0x5c00c801d008a 0xc01184e105ce) (w 0x1a8c2fa80788007 0x102408484170d56 0x12942954017830a 0xdc410187ff0f56)) (q (w 0x10428587770e1e 0x1e2200cc4e10a8e 0x1414013801d9176 0x6403384610f1a) (w 0x9e270852500e6 0x1ffa022c2030df9 0xe9417a4053894a 0x138437e87a70a7e)))) (q (q (q (w 0xc6417b8027008a 0x15c2013c0b500e6 0x1e9c1dd8383093e 0x14fc27087cb1296) (w 0x8ec23e8016808b 0x102408487e70dbe 0xdc429584710f12 0x1d243bb876b038e)) (q (w 0x13142858511133e 0x64427082e70082 0x5400e407989be 0xb9c3a484610f1a) (w 0x56270852500f2 0x137c11a81090185 0x1f2c0298044803b 0x14e4df84e10a4a))) (q (q (w 0xb9c00e88bb0e61 0x1c8c17b805303d2 0x8c0138079002a 0x1f32001c003016a) (w 0x80400ac74d0f9e 0x147c4aa8014803b 0xdc4238852a802b 0x7400a8040804f)) (q (w 0x1d5a00ac0030a3e 0x246a00ec4610366 0x19ec3cb865510b6 0x203c26d84090cf2) (w 0x1cec3a987550fa6 0x106129826505ce 0x1384292801d035e 0x1d7200ec8bb137e))))) (q (q (q (q (w 0x1d5a00ec01d0352 0x22ec03cc04108c2 0x74054c2010eba 0x762708525137e) (w 0x9943aa87d30999 0x2fe04088ce816b 0xe1c05a840d0669 0x15642ad873b0eae)) (q (w 0x1314270854712a6 0x1205ac01d0a1a 0xb9c3aa8041017e 0x103419a8420800b) (w 0x474002804188d6 0x1cec3ae87570e96 0x143428880b50402 0x162708547003a))) (q (q (w 0x13840d580790eb9 0x2a427085251176 0x762708525137e 0x1f4c39d84cd0ead) (w 0x23cc13289550eaa 0x1314270855b070e 0x7a03cc01d0a1a 0x474020875509b6)) (q (w 0x80439d87570e96 0x74286851100f2 0x151c00a800500ce 0x16001802309c2) (w 0x1f3c05d82010089 0xdbc2b0851f0032 0x56016850b0f8a 0x6617b850b00a5)))) (q (q (q (w 0x6400ec2010e49 0x2c2001c003000a 0x1fb431b400589c2 0x13840d54019833a) (w 0x110c483401f8402 0xdc439f40238006 0x1124221852b0122 0x8c0018071088e)) (q (w 0x10627088dc805b 0x11628684430f0a 0x113c1b880410edd 0x1d0a029c4430a56) (w 0x1d52038c4430082 0x17412988ed0b3e 0xdc4285876f0f12 0x1c402084430a56))) (q (q (w 0xc221804500a6 0x2f2011c02d0046 0x110c01680230082 0x116421040038006) (w 0xb627484870047 0x1cd2020c00300d5 0x75c39140038006 0x14e27488dc808b)) (q (w 0x110c39184530e62 0xe001804100bb 0xc035c1810285 0x512001c0410886) (w 0x8f2020c729006a 0x1e5c2c4885b13ae 0x102426d861b0c3a 0x38c1850212)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,139094127206485),(2,1139548161390157981),(3,15033409657),(4,761165517469425716),(5,139104932913377),(6,136905574113481),(7,2089014),(8,140204444549349),(9,1022576255735541137062188507191),(10,9408979025201021386804),(11,19275996696641136275219697266059452420),(12,484613270905248446009908226648235730829332),(13,136904298651772),(14,16980090932),(15,16980582581),(16,6678482520200327110708),(17,134156258173157),(19,16711983305),(20,126035128804232467466305562),(22,16980435173),(23,886400735498763035595321565225),(24,11812544657),(25,1013420427144495249),(28,255046176864330880180107681814),(29,139104597352617),(30,123709555286185),(31,16711950505),(32,15570640968),(33,113944468511401592092008479),(34,92367097372725),(35,107598678076773038438522916),(39,14496628757),(40,812120101421584147895967621137),(41,16980443365),(42,127558718431433),(43,16912425057),(44,104463336595593),(46,139099496194153),(47,1384520),(48,140202632265839),(49,8120967220),(50,140204713124065),(53,1900713),(56,6308086909397407341161123089391657),(59,812134005950149677491031711812),(66,1013431976714641553),(69,126456051982423),(73,421969742839342269609615729632474566803460),(75,10134143006),(76,1761463),(80,881451091183166767883663155268),(82,972888031773245588),(85,2576123542325499983154278962634772),(86,1022574140041488761575499587639),(87,16711491673),(89,16712015972),(91,16980418756),(98,255042247670922653255986462727),(100,136904298971344),(109,2072628),(112,16712007776),(114,11601985148189055524606024747168984168823059955716),(115,12147916924),(168,8456552548),(214,14295728309),(222,11437260579666835849238),(226,732891031327367257607480066056),(228,1148538315999994054),(286,487333532955966191557898434356806246760452),(289,1031442526463664276),(310,1866199586675493380595453123526664),(322,224306412503116),(323,1139531116745236680),(350,123709823844559),(373,7261357684282907819923501408944169),(377,9408839397120100843670),(384,841827035254919523731119710245),(391,990910679573102740),(392,544758907139085352216846114964),(393,140201625632927),(394,9003002017000365129797),(400,12617996333166656798742),(404,1013430876934611145),(407,999917878962077846),(424,140204712976574),(428,1139547611433017559),(434,16711852233),(437,16711950537),(475,1139529467276443805),(476,16980222109),(493,123709555400911),(494,8302025743849005637831),(498,56830784658964547859598668365763633174),(505,140202162692255),(599,16376045725),(657,136905574113496),(661,16712007896),(686,3383639),(699,140203706269886),(701,631423777755100336306609701014),(708,3481897),(710,218254266122244),(712,213858904293420),(713,222652312633348),(714,3320765255823988736044),(718,3547445),(736,136905574064343),(749,3252517),(760,1785067471473744751977227037753366),(762,3547433),(765,217707194990636),(767,222105241501740),(768,3088693),(776,3416373),(779,4828598669015099555100735187384960258501058598),(784,3547447),(788,8523409190730717511876),(808,3383607),(811,3514697),(827,1032473428561865710277509947433),(833,2109620692288900960889202582781972),(847,3136320334185749331972),(851,13909268418326325411862),(854,3383655),(856,1035937876733272169),(862,1148557009710989502),(864,13208332683068297371689),(877,767558489734897463723628347399),(878,1121518367436087446),(936,140204511650014),(956,130857387614406),(971,3416421),(972,1148557009039884501),(976,108203214782563847118823494),(979,1148557009576755388),(982,1121530462130389064),(989,881448370657337257603008897060),(991,3416405),(992,11363739315200122454036),(993,1108013067185873097),(994,139104933036248),(995,9187491976835109216406),(1002,15101296841),(1004,136905573990583),(1009,19275591001400993670928681107156402196),(1011,19275915559573569796066474858350149652),(1012,1785062519713513823478733091405844),(1016,2941285),(1017,1646761),(1019,140204444647640),(1020,1013428677374435525),(1021,1556649),(1022,103367622126017478889357334),(1024,127558718496969),(1028,93091568025198314727579684),(1033,93696104730989123407880230),(1034,102762273731957281459183645),(1035,140203706351847),(1037,102762421323925919114084425),(1039,16711868585),(1040,136905708339413),(1041,2040009),(1043,123708548391060),(1044,16712007905),(1045,15033426041),(1047,9002984003701568995476),(1048,127008962699462),(1049,71952842199210164903807937833893027878),(1050,1022571721747150195846537592854),(1052,136905708282069),(1053,16712106215),(1054,136904298913973),(1069,3481959),(1071,16912474233),(1072,16711950408),(1075,767558489734897463724165423142),(1082,107598678076773038438522948),(1085,140203236507838),(1086,140203236450505),(1087,13208413748962577801223),(1090,7220847338972502162500218111107108),(1091,89464347826474012186419205),(1092,113945095817806883876028424),(1099,16376045596),(1100,140204712829133),(1101,117111478624404),(1103,17114800359),(1104,16712106199),(1107,8191282197671789641872),(1108,139104932864183),(1109,140204712960220),(1110,812120101569158107083049582600),(1111,140204444524769),(1113,299616552156315041901262053417),(1117,16712122597),(1120,123709958054089),(1127,136904298381460),(1128,140204713124056),(1130,16980582615),(1131,139104933036245),(1133,16712122581),(1135,762608847411554062319732629524),(1136,930967483902603376592316440617),(1137,140202632405182),(1139,93091568025198314727579668),(1140,140202833797321),(1143,13872496534515737878569),(1146,1148541614534820047),(1148,16711876777),(1150,616563660990074482535658275016),(1151,9076798003793396162710),(1154,2821208983888179509052604793894511934878162985),(1156,1745077),(1159,118210990252182),(1161,1022566885453503851782761398294),(1164,1071984270166835400),(1168,1842018980395655174),(1172,140204444647649),(1173,881448370657337264749968695332),(1174,16711868597),(1177,140204444549301),(1179,1071984270166859976),(1182,16712007893),(1183,113643491678315717419524149),(1188,139103322054813),(1197,17114800357),(1198,1837521980522930254),(1199,881444743842984925567394422825),(1200,139101979844796),(1209,2089338279360887753966861708238870),(1217,933435202624956471990024454166),(1218,123709353525384),(1219,1384584),(1220,139650191532151),(1231,136905774579814),(1233,762606126775057607192803090452),(1235,123709823836368),(1242,767558491468922935149192454185),(1243,16711983319),(1245,6024190124117173855499940625031209),(1246,314467903544836201234215338025),(1247,139104933036257),(1248,15100870713),(1252,129757943210197),(1254,255046176864326375480163336233),(1255,118761551274134),(1256,93091014622876103306788905),(1266,108203214755541699262930991),(1310,2515258979331090100189758457479196),(1319,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1877090 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x239a020c0410e45 0x122c254407983a6 0x2a603889b48123 0x14a023c449008d) (w 0x1124055405388d6 0x2d603d872a8163 0xd6205dc3e905e5 0x25439340bd8a1e)) (q (w 0x1562368054812b 0x1e205fc4d5127d 0x1344459407989aa 0x30e1a988fc8183) (w 0x2382063c45512bd 0x141c4da40cb89aa 0x35e0e889bc81a3 0xe2017c507005d))) (q (q (w 0xdb401e4039867a 0x3660e882ea807b 0x1c2071c1d11375 0x136c3f3407183a2) (w 0x5e224801681d3 0x241207ac1090479 0xd9412440f789a2 0xc34152852b083a)) (q (w 0xea42ab8361098e 0x3e62708839098a 0x34201dc4e90075 0x8d44e640d183a2) (w 0x38e26e80e281f7 0x5a038c44900e1 0x74407a401789ba 0x3de11a80f681eb)))) (q (q (q (w 0x3f63bb84710f11 0x1e0c22180ab0ef5 0x1df429580270ec2 0x1d4c00687d90fee) (w 0x1daa006c7410eda 0x267c4df40ab91a2 0x1ab42c480f481ff 0x1a0c30786130476)) (q (w 0x102426d81090346 0x23443a44101830a 0x40400a875c8207 0x20a422180ff0206) (w 0x270417b88a90156 0xce419e833b001a 0x3f200ac4e10006 0x3400a882900ca))) (q (q (w 0xc19c833d0676 0xc6c017401589c2 0x47430d86af0386 0xcec1b5800c8157) (w 0x13840018339067a 0x1f14286877081fb 0x1cfc3a6875f0162 0x34454801501fa)) (q (w 0xc19c833d0676 0x20a4006401589c2 0xcf427083390676 0x14c3b7400d88ea) (w 0xc19e8015001a 0x6f418d8434801b 0x56282861b0d5e 0xcec19e88230ed9))))) (q (q (q (q (w 0x3600f800c8163 0x34057c0af0005 0x19d4419866c801b 0x36006873481fb) (w 0xa058c0b10005 0x2c6058877f0676 0x1d7a07fc4e1035d 0x70a080c3b10faa)) (q (w 0x1c408e80e5011e 0x11240368075030a 0x1ddc3b7874d0ee2 0x39617d833d1292) (w 0x40407287d50e7d 0x27041d8800b0116 0x1d32005c33d1152 0xdac045c70500e6))) (q (q (w 0x2c4006800b067a 0x3fc05880650006 0x12005c00d00ce 0x22a002c7c5098a) (w 0x3419e8005004e 0xc19c80b10016 0x2bc002c735003e 0x1dfc41387728017)) (q (w 0x2c001833b067a 0x160068067000a 0x2e13a829f048d 0xe002833f0005) (w 0x1639884450e65 0x3639c8499102d 0x42430887970031 0x123412284268033)))) (q (q (q (w 0x7c42ff401f89d6 0xa7c124406583d6 0x2be26e89a28117 0xa2a047c08f0db5) (w 0x101c15e828705ba 0x2c61b183a90faa 0x6433b80670629 0x1bc2c9401989d6)) (q (w 0x1cd2032c06500d2 0xd0c19c84eb0a46 0x3961a1873480d3 0x5207fc7f101b1) (w 0x274430880ab0aca 0x4740c284490812 0x81c31080d0802b 0x7a406c82270d66))) (q (q (w 0x540f881eb02ee 0xd94072401581ae 0x74400a87048157 0x14c39f83b70ede) (w 0x1f1447c87ad098e 0x13ac3ec875f0a0a 0x39405587710672 0x1d3200ac34100d2)) (q (w 0x5407283651212 0xbc418640158682 0x20d2034c4eb0746 0x474489406180c2) (w 0x2bc03780f48157 0x1874308858910b6 0x1be0e881850c36 0x36608e89830a41)))))) (q (q (q (q (q (w 0x1b3c129855d0ff9 0x1423c85210e52 0x13ec0c0803b0286 0x17406c403b8e66) (w 0xf1c046803b0e46 0x135427d87330e22 0x30402040d983a6 0x9941188731093e)) (q (w 0x1a445587990aee 0x1ccc1d183ed050e 0x36411183130516 0x982060c00f1132) (w 0x342208463057e 0x126429f80d98ea2 0x362072c5610a26 0x1cd406085130932))) (q (q (w 0x5418c85610a7e 0x74c02180be8183 0x2ae04680aa8087 0x1cd406cc5810e71) (w 0x74c01d40c18182 0x1c4400783c7011a 0x94c39f403b89aa 0x157404683210156)) (q (w 0x1ccc388800f078e 0xd9c35885210d9e 0x135427d803b008a 0x6201dc31901ca) (w 0x22ac3d3873103d2 0x14841d182f10da2 0x114391805d0516 0x226426a84fb09d6)))) (q (q (q (w 0x50a00cc2230626 0xfb43cc8577093e 0x640c0828b0746 0xec11188990626) (w 0x5606080150e6a 0x6604686a7017d 0x36c39a801501b1 0x18842ae83e4802b)) (q (w 0x13ec29086d70d9e 0x5428588d68077 0x2ae0e8872280bb 0x1c8c39880d70e65) (w 0x342060c1770e72 0x1c8c398873300de 0x30411682070dfa 0x131c02983b70e4e))) (q (q (w 0xda446b85230fb2 0x221c057405389d6 0x11c35585f50b3a 0x13742248109002e) (w 0x1c9200bc11d030a 0x11e02e801500a6 0x11c029c36911f1 0x2c43978909002a)) (q (w 0x11e4448520802b 0xea02ec3d90ea1 0xee04683d10422 0x101a037c07d01cd) (w 0x54395407d86c6 0xc39540158006 0x17d408e86168163 0xc601886f28183))))) (q (q (q (q (w 0x62052c3670149 0x123c2178577077e 0x1cc422887288033 0x2bc03289d081af) (w 0x1a0c25d80e880cb 0x3960848455046a 0x39e177834f0659 0xcb207ac49b0871)) (q (w 0xfc413141018986 0x282081c3310666 0x136411a881b08aa 0x41c11b87e28143) (w 0x41e1cf8400820b 0x1cb2085c0150e59 0x8d443a40b18162 0x45e11a87308227))) (q (q (w 0x4661d682dd134d 0xa2a083c3d7020d 0x41e1ad81070232 0x41a080c4bf0201) (w 0x22b2083c35b07b6 0x14643e141198696 0x2f4058411b8e5a 0x11dc0a140b181f2)) (q (w 0x1cbc0838736817b 0x1c9207cc5810afa 0x1be26784d500de 0x132a08fc4730e61) (w 0x1012092c2ef09d6 0x14fc092412786b6 0x1004150828a824b 0x14540924129880a)))) (q (q (q (w 0x112c40087288257 0x1234213412d8886 0xa2a097c4e90482 0x24a098c3e907de) (w 0x1b60c2806d00ea 0x112c00280550e51 0x21fc0e140938852 0x176c2c681110246)) (q (w 0x15ea099c4f90bf6 0x4d628a82c1058e 0x23fc05d835d04c5 0x2ee09885150516) (w 0x1da09ac13501e5 0x4d406c4077859e 0x36209ac20707e2 0x4d621481350176))) (q (q (w 0x12dc17489e50b29 0xc0c1c88a3c8273 0x7640aa8139102a 0x16740c280790346) (w 0x1ab436887bf0dae 0x141c26f85210d9e 0x1bf41dc80568273 0xa34049813900e6)) (q (w 0x1c443968097026a 0x214067807e8127 0xb0402482630066 0xf8407980f1065e) (w 0x164076403386b6 0x1fc0538229019a 0x1660c882f70146 0x3b407883f10091))))))) (q (q (q (q (q (q (w 0x12406682288093 0xd7c051807f00b2 0xcc39780930e6a 0x1c440c88429040e) (w 0xce17b80970e5a 0x45a023c44b008d 0xe44294826d08e6 0x1f1419887370986)) (q (w 0xb3c02387350a1e 0x93413183dd0e5e 0x33411480eb065e 0x243c3948429019e) (w 0x29c01282f700fe 0x170426187c680ff 0x1f1439b857f0e5e 0x25c39687110a1e))) (q (q (w 0x229c16080ee810b 0xf844154093865e 0x21439a8093019b 0x1fc02482230e72) (w 0x1c4439684df0a0e 0x1260c886f3012e 0x126024809d130d 0x1a7c2eb80ad0b21)) (q (w 0x8dc11982350222 0x1e40d1807702aa 0x11c2ce8657085a 0xb3c36b86cf0daa) (w 0x1cd4397844b0a42 0x27c1af835b004a 0x141c37980490146 0x48409184df030a)))) (q (q (q (w 0x1cb4391890f0e52 0x5fc0184049812e 0x48c0368049009a 0xcc06888130e46) (w 0x4fc29540318a0e 0x1cd41af80a7017a 0x1cd2019c1d30156 0x50c2218521017a)) (q (w 0x113429040498302 0x1344db8734809b 0x12439180710e62 0xcc01886510d9e) (w 0x25c396850709be 0xfc413b82628063 0x208436e80a70666 0xce1aa82ef0a1e))) (q (q (w 0x16214812d0009 0xa2416080b901dd 0xa2a024c32b04c6 0x2002036c3eb07e2) (w 0xcbc198804904ee 0x7d439b801f00da 0x29c37e80670342 0xd5417789cf0146)) (q (w 0x1b62368800803f 0x7e2148185003d 0x40c02480cd065d 0x304391890f139e) (w 0x1674356801f0e62 0x141c29086d70d9e 0xfcc39c835505de 0x10a40198735000a))))) (q (q (q (q (w 0xcc39a84d503a6 0x1cb404b80310e56 0x1bf200fc7110852 0x273c033803191be) (w 0xd8c00340338146 0x5439b81850066 0x1429086d70b3a 0x2d401840338a0e)) (q (w 0x5439b403180ce 0x13943fb87390afe 0x344391404986d2 0x183c103813f0ca2) (w 0x8140188229045e 0x1cbc05888290e6e 0x273c05180a70092 0x644019873506d2))) (q (q (w 0x24f2019c2f7030a 0x137439a873108d6 0x11dc035404989aa 0x74c055873500ef) (w 0xce024803300f3 0x1cc439189730e51 0x614235847708ea 0x15b42bb873880ff)) (q (w 0x20d4190848f077e 0x1c8c44d872904a6 0x70c0188207023a 0x18842ce855d0382) (w 0x148439b86d70d9e 0x141c03f8735002a 0x1e402482f7030a 0x110c00f80330102)))) (q (q (q (w 0x4740358722810b 0x148436b86210386 0x1cd2049c507000a 0x1e40428093127a) (w 0x61402480330102 0x9c3944049803e 0x17c403882530e62 0xb9c0c285070386)) (q (w 0x4439c4027823a 0x1ca407d857f0e62 0x1cbc1c8852b06e2 0x4600187371052) (w 0x1ce4038c95b0e61 0x1cdc1c8857f01f6 0x81c07e40798006 0x1634527830300b2))) (q (q (w 0x29c0338037020a 0x1cdc28388cf06de 0xb9c0c280c50006 0x442218087023a) (w 0x137c39180270102 0x94c38880490e56 0x1cba01bc01f0e52 0x1c8c394803700f2)) (q (w 0x11d400f80490e56 0x12439587230022 0x4603b80ab003e 0x112c01bc44d0081) (w 0x1cd202cc0010886 0x12439580590022 0x2ac0134011803e 0x7e04680770e46)))))) (q (q (q (q (q (w 0x4400f881f0e59 0x31c10480fe804f 0x126283844f0152 0x124042c8230e51) (w 0x138c39880170902 0x9c39180ab1142 0x143c1af87c50e6e 0x5e008801f0e5a)) (q (w 0x1cb4046807f1279 0x14c27280ab1142 0x5e00880170e56 0x20d412980a50e51) (w 0x47400c80310e46 0x1ce40e182070e6e 0xec0468043002a 0x6140da872d0136))) (q (q (w 0x167431086cf01aa 0x1cac00285210dae 0x6628384d503a6 0x1c8c01a8985000d) (w 0x1ca412187310182 0x7e00281d309aa 0xf7c1ed826301cd 0x10a4003851506aa)) (q (w 0x99428a81250e6e 0x14540928737003e 0x148436b86cf0d5a 0x141c26a81d3000a) (w 0x145409287370062 0x148436b859d030a 0x141c26a81d3000a 0x1ce2002c72b0032)))) (q (q (q (w 0x64002801f81f2 0x5c39a8011000b 0x1c8c040890e8033 0x238a013c0d10382) (w 0x1ce402a80bb0262 0x81c10880810e62 0x1ab406881c30182 0x113436b86cf0c42)) (q (w 0x1fcc391811d009a 0x440c285070852 0x16439681d309aa 0xc600b87350032) (w 0x132424e8263066d 0xd628a85750aee 0xa141dc80290e6d 0x248437e869f12ba))) (q (q (w 0xa3409c807300ea 0xd41ef81310e5e 0x20404480dd01be 0x112c29086d10852) (w 0x141c26a81d30e52 0xa61088739040e 0x70c08e87fb0e45 0x440c282070052)) (q (w 0x188400c80590e5a 0x1ca422585210dae 0x1cd426a81d30062 0x1212014c507002e) (w 0x164c34f86b90026 0xa4c086810f0266 0x8d4089892b04e6 0x50439880250812))))) (q (q (q (q (w 0x484035818108de 0x204c39180830112 0x61401480d10382 0x1b5c31080190022) (w 0x1b3c35686d10f2e 0x112c29086d50cae 0x13540e980310e52 0x4628380170e6a)) (q (w 0xd24395812b003d 0x5439681070e5e 0x5e22180368027 0x98a00cc01310bd) (w 0x1cac073801f8576 0x1ca2014c2650696 0xf7c20280291182 0x1ce400385150672))) (q (q (w 0x4c39b84290032 0xe9c16b828a8053 0xc62008405073a 0xf6414583a70651) (w 0x1ce2018c03107c6 0x1ca401880358afa 0xd0c1a2872b0e5e 0x1cdc014872d00b2)) (q (w 0xa600883390026 0x94134804f0d05 0x102407181c50212 0x1c8c0558731023a) (w 0x208c394847708d6 0xce40c288290886 0xa241c280c2806f 0x143c26587c50a8a)))) (q (q (q (w 0x1cac39684e505de 0xce413283470682 0x1ce401b872f010a 0x7c08040378852) (w 0x1cbc39683df0192 0x208c3948347067a 0x142c3fb88db0e56 0xce40148735006e)) (q (w 0x1caa008c4290022 0xd0419e872f1072 0x1c8c20480a08053 0x138c03b82e70e62) (w 0x6c41c87d90e56 0x19e43cb87bf06de 0x73c04080290642 0x26439682530a22))) (q (q (w 0xe41c887368037 0x236c39880150e56 0x1cb400d872f1176 0x14440e780810132) (w 0x25438883d1010a 0x3c39c8511039e 0x6e39380990e5a 0x1cdc014c00f0069)) (q (w 0x1c9c04c872d002a 0xe600a885e806f 0xde00d80370e69 0x12bc1de40118022) (w 0xa8400f81c90202 0xd6c1ef84050802 0x1c9413280071212 0x23a4397401f8e6e)))))))) (q (q (q (q (q (q (q (w 0x1ce400f872900ae 0x1cb421487370afa 0x1c94484872b00b2 0x208c39a403b8022) (w 0x4406d803b0093 0x1ca407d80b2809b 0x1cb40048723009a 0xe64414892d0886)) (q (w 0x1cdc484872b112e 0x36c01d873509ce 0x1cda026c0110e4a 0x1e4391404f8afe) (w 0x24b4221872d0012 0x1cac02787391266 0x36c01d87351212 0x13439780110e4a))) (q (q (w 0x36c01d8735010a 0x36c42f40098022 0x2142c087348023 0x141c10380268077) (w 0x3043984027830a 0x4c402f812f0e46 0x188435680270d7a 0x2fc28a86d70d9e)) (q (w 0x1cdc00a80130e5a 0x18c26a81d30b06 0x1ce40078729002e 0x4e39480490076) (w 0x9e36087f1018d 0x3c009800900e2 0xee28588db0e56 0xee01d80770e45)))) (q (q (q (w 0x1bcc10381830459 0x261c391802b01a2 0x11c36b80250c42 0x112c26a81d3017e) (w 0xb2c01d8735069a 0x141c004801304a2 0x164396403b801e 0x1cc200fc429003e)) (q (w 0x24b4396895b01f6 0xe44009801f0e6a 0x242439580db0e6e 0x1cb2023c03b0e4a) (w 0x24cc49684430042 0x7c39a40218e4a 0x1cac02387230042 0xec39280db1212))) (q (q (w 0x7e06c80138026 0x1cdc00a88d50e59 0x1ce400f87350afe 0xac37940138026) (w 0x5dc0c1811d0276 0xfc11687231382 0x17d4376856f040e 0x20a422186b310b6)) (q (w 0x14c4004849109fe 0x4c39780b10e6e 0x1e8408f8722803f 0xcba010c443005e) (w 0xf341e9872d012e 0x7c010403b877e 0x124427f82511052 0xaac13282630076))))) (q (q (q (q (w 0x4c397836f0852 0xfc391401f8012 0x1cc43958725004e 0x24a445784e509ce) (w 0x6c004801f0e72 0x1cbc43080130e5e 0x6405f401b8026 0x95c07c872c8033)) (q (w 0x1c8a00fc491005e 0x1b3c356801f00be 0x2400880370032 0x4600d8735002e) (w 0x1cac02c88e90e59 0xdb400887390062 0x1cd4009872f0e52 0x72409440118036))) (q (q (w 0x18200bc35b07be 0x1c44040822307ce 0x2fc00280330d9e 0xd1439589090e4a) (w 0x3c00b872d00b2 0x112c12880130e5e 0x994131801b0e6a 0x10a400482ab0022)) (q (w 0x1cb4083885e800b 0x1cd400287390072 0x16009872f0036 0x1cca004c3df024d) (w 0xeac187400f800a 0x4e15084008023 0x5e1eb839d0801 0x661d3839d0515)))) (q (q (q (w 0xbfa008c3630021 0x136c3df87970f76 0x7e12f80f48037 0x42010c25d0c51) (w 0xb7c048401180f6 0x7e28c801e804f 0xb439b402f88b2 0xce2be8734805b)) (q (w 0x1cbc1ef80190801 0x21f412f8729069a 0x1439984990ef2 0x21f439940378672) (w 0x1cac1a580050e52 0x60c02d4037806e 0x9401582c90de6 0x1b5432b811904d6))) (q (q (w 0x1c8c025823511de 0x1194126825f0e52 0x12643bc887d0886 0x143998151001a) (w 0x88439382230ac2 0x118c0064025806e 0x4c41da83108057 0x7a40fa83310dfa)) (q (w 0x202439b80670102 0x4ac1aa87c10382 0x424310859d05de 0x10c39186d70e5a) (w 0x74c22184650a42 0x144c006802b030a 0x1bc39981510e4a 0x158439580051212)))))) (q (q (q (q (q (w 0x13f41118711040e 0x3a002c2210e4e 0x1cb40008443001a 0x162b08005004a) (w 0x1cac39480310e5d 0x1cb419f83450686 0x160028339006e 0x36228844b02a1)) (q (w 0x23a010c3570041 0x8d400d40258a12 0xc61a580f68037 0x1cda01bc00310bd) (w 0xdc01540398006 0xee2a1805c806f 0x4226803d0e45 0x1ca201bc0370e66))) (q (q (w 0xdc000857d001a 0x4da001c0030e6e 0x11743e1400d90ce 0xd2c29040378a32) (w 0x12e4074403d89a6 0x13bc011403f8fd2 0x18842fa800c8047 0xd3c00b400d822a)) (q (w 0x10141c18406802f 0x118c08d40438516 0x12641e8724808f 0xfa025c2c30879) (w 0x38201fc0e5096e 0x15fc39c404d88c2 0x138439b804d113e 0x1154084803e809b)))) (q (q (q (w 0x13441d403f846a 0x340128064809b 0x4240c286210b3a 0x964848724801b) (w 0x13e0fa81ad0e49 0xe2029c92d0e49 0x156001872f0b06 0x261ef80130011)) (q (w 0x135c3cb88850035 0x7a40274013846a 0x1efc180801a809f 0x2fc30087c08037) (w 0x16e083810a80b3 0x3a009c0130ced 0x1cd41ef800510f6 0x1cdc39a80350092))) (q (q (w 0x1cb43978049020e 0x36c39b40498b06 0x14c39a40498092 0x2024c0490e5a) (w 0x14e398872b08a6 0x3a02ec0250e55 0xac007404d809a 0x1cd402a80488057)) (q (w 0x1c9a024c04d00ba 0x6c33b40558132 0x8d401f86d105f2 0x1141a5803d0062) (w 0x1cd200dc72308a6 0x11c0074031809a 0x8a01fc319007b 0x10ec3fc800b0942))))) (q (q (q (q (w 0x3c1ad85191062 0x8e22c800e8017 0xe9c4d3400b8016 0x2c045824b0492) (w 0xa7c03e400b807e 0x23d400c403f8546 0x3a022c07d0616 0x11416c828b0076)) (q (w 0x24dc007403b807e 0xb8412489c90942 0xb841248023007e 0x12c00c4045807e) (w 0xd8c20384050ff2 0x660228023001e 0x92413280850065 0x1cdc01d87390032))) (q (q (w 0xc200cc03f00b6 0x1cb400c872b0006 0x208c125400b8016 0xce01e824a8033) (w 0x402984430081 0x1cd412582650e56 0x1c8a000c0330032 0x7a400e84650cee)) (q (w 0x8c40c18961004e 0x3c232806a8033 0x34c02786fc803b 0x19c37980190e6e) (w 0x2744057805103d2 0x167432b801d0e46 0x148436b86d10daa 0x13f41a682a3054e)))) (q (q (q (w 0x1ca412480d703a6 0x11c26e81850e6a 0x3c0128055009a 0x2c39782310e5a) (w 0x15a000c0010e62 0x1cbc0268735002a 0x1c8a000c0010016 0xb40074015803a)) (q (w 0x2c39785830002 0x162000c04d0e6a 0xd54393882f00ce 0x1ca4085834d0132) (w 0x13423181090e6a 0x1cc4221800f004a 0x16c3978001016e 0xa2a005c72309d6))) (q (q (w 0x42c1aa801f00d2 0x1caa00cc001001e 0xd54186400b8016 0x641d9810b05de) (w 0x1cac275801d0016 0x1ca2005c7370002 0x1cd44c480470036 0x13404c800f003a)) (q (w 0x405b87310092 0x158400580390e5a 0x1439a400b8e6e 0x1ce4007804d06a2) (w 0x22002c7370016 0x1424006400986b6 0x362c180048017 0x241ed80170515))))))) (q (q (q (w 0x14003872d06aa 0x1ca2004c005006a 0x114c22b873100da 0x13bc0118424802f) (w 0x2c01440198002 0x133c1a285210dae 0x13ec00a801703ae 0x1bf400c87310012)) (q (w 0x2600280010022 0x24394857d0055 0x1240028007000a 0x122425080428013) (w 0x116401784231232 0x1cb41ad800f006e 0x1cc4006872f0006 0xe004872b0002))) (q (q (w 0x8d406580130da1 0x15439484fd0696 0x4002800f0042 0x42422981d70e56) (w 0x1034029872d0092 0x1400380090006 0x31002a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h76 h80 h81 h92 h96 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u12 := (R u76 Z565 76)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1877090 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1539 96),(R (R Z2484 u80 80) u128 128),Z3525⟩,⟨Z512,(R u37 Z1875 37),Z2771,Z3733⟩,⟨(R (R Z803 u12 12) u32 32),Z2139,(R u57 Z3011 57),Z3944⟩,⟨(R u120 (R u96 Z1226 96) 120),Z2299,(R u64 Z3270 64),Z4139⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1586 96),(R (R Z2589 u82 82) u113 113),Z3579⟩,⟨(R (R u76 Z613 76) u80 80),(R u101 Z1933 101),(R u120 Z2888 120),Z3774⟩,⟨Z954,Z2192,Z3076,Z3980⟩,⟨Z1311,Z2359,Z3351,Z1311⟩⟩,⟨⟨Z317,Z1750,(R (R Z2646 u83 83) u113 113),Z3639⟩,⟨Z681,(R u101 Z1997 101),(R u121 Z2931 121),Z3830⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z2228,(R u121 Z3137 121),Z4025⟩,⟨Z1364,Z2383,Z3428,Z1364⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1813 u67 67) u97 97),(R u120 Z2678 120),Z3668⟩,⟨Z744,(R u120 Z2054 120),(R u121 Z2973 121),Z3872⟩,⟨(R u21 Z1130 21),Z2261,Z3211,Z4056⟩,⟨(R u21 Z1462 21),Z2415,Z3496,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1565,(R u57 Z2490 57),Z3547⟩,⟨Z529,(R u101 Z1895 101),(R u120 Z2791 120),Z3746⟩,⟨Z898,Z2143,(R u57 Z3015 57),Z3953⟩,⟨(R u57 Z1245 57),Z2330,Z3318,Z4147⟩⟩,⟨⟨Z151,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2594,Z3602⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u101 Z1941 101),(R (R u120 Z2911 120) u128 128),Z3782⟩,⟨(R Z962 u17 17),Z2196,(R Z3102 u92 92),(R u81 Z3994 81)⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2367,Z3375,(R (R (R Z1335 u82 82) u89 89) u92 92)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R (R Z1761 u66 66) u97 97),Z2651,Z3645⟩,⟨Z692,Z2011,(R u121 Z2940 121),Z3840⟩,⟨(R u21 Z1046 21),Z2235,(R u64 Z3161 64),Z4033⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z2394,Z3449,(R (R (R Z1388 u83 83) u89 89) u92 92)⟩⟩,⟨⟨Z465,Z1833,Z2682,Z3691⟩,⟨Z749,(R u57 Z2070 57),(R u121 Z2977 121),Z3881⟩,⟨(R u21 Z1140 21),(R u76 Z2265 76),Z3225,Z4063⟩,⟨Z1500,Z2420,Z3505,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1572,Z2551,Z3564⟩,⟨(R Z533 u12 12),(R u37 Z1907 37),Z2823,Z3756⟩,⟨(R Z906 u17 17),Z2166,(R u121 Z3029 121),(R u81 Z3962 81)⟩,⟨Z1288,Z2341,Z3323,Z1288⟩⟩,⟨⟨(R u76 Z184 76),Z1712,Z2615,Z3609⟩,⟨(R Z640 u5 5),(R u37 Z1969 37),(R u57 Z2922 57),Z3789⟩,⟨Z995,Z2219,(R u57 Z3106 57),(R u81 Z4002 81)⟩,⟨(R (R Z1339 u82 82) u89 89),Z2371,Z3390,(R (R Z1339 u82 82) u89 89)⟩⟩,⟨⟨Z370,Z1771,Z2661,Z3652⟩,⟨(R Z718 u80 80),(R Z2032 u56 56),(R u57 Z2948 57),Z3859⟩,⟨(R u21 Z1078 21),Z2251,(R u64 Z3174 64),Z4040⟩,⟨Z1396,Z2401,Z3470,Z1396⟩⟩,⟨⟨Z477,Z1843,Z2687,Z3712⟩,⟨(R Z773 u80 80),(R u121 Z2096 121),(R u121 Z2981 121),Z3892⟩,⟨(R u21 Z1144 21),(R u76 Z2269 76),(R Z3258 u128 128),Z4107⟩,⟨Z1517,Z2426,Z3512,Z1517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1576 u32 32),Z2565,Z3572⟩,⟨(R u76 Z548 76),(R u37 Z1912 37),(R u120 Z2837 120),Z3765⟩,⟨Z943,Z2170,(R u121 Z3039 121),Z3972⟩,⟨Z1302,Z2348,Z3328,Z1302⟩⟩,⟨⟨Z261,Z1729,(R Z2641 u113 113),Z3620⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R u37 Z1973 37),(R u57 Z2927 57),Z3816⟩,⟨Z1013,Z2223,(R u57 Z3118 57),(R u81 Z4016 81)⟩,⟨Z1355,Z2375,Z3415,Z1355⟩⟩,⟨⟨Z385,Z1785,(R u120 Z2674 120),Z3661⟩,⟨Z734,(R u120 Z2045 120),(R u57 Z2952 57),Z3866⟩,⟨(R u21 Z1084 21),Z2255,(R Z3206 u128 128),Z4047⟩,⟨(R u21 Z1449 21),Z2411,Z3489,(R u21 Z1449 21)⟩⟩,⟨⟨(R u76 Z497 76),Z1865,(R u120 Z2692 120),Z3718⟩,⟨Z786,Z2124,(R u57 Z3001 57),Z3916⟩,⟨Z1188,(R u37 Z2285 37),(R Z3262 u128 128),Z4131⟩,⟨(R Z1523 u32 32),(R u64 Z2438 64),Z3519,(R Z1523 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1542 96),(R (R Z2485 u80 80) u128 128),Z3531⟩,⟨Z524,(R u37 Z1879 37),(R (R Z2776 u53 53) u56 56),Z3735⟩,⟨Z894,Z2140,(R u57 Z3012 57),Z3945⟩,⟨(R u120 (R u96 Z1228 96) 120),(R u101 Z2304 101),(R u64 Z3276 64),Z4140⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1589 96),(R (R Z2590 u82 82) u113 113),Z3589⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u101 Z1936 101),(R u120 Z2889 120),Z3775⟩,⟨Z956,Z2193,(R Z3099 u128 128),(R u81 Z3982 81)⟩,⟨Z1312,Z2361,Z3352,Z1312⟩⟩,⟨⟨(R Z323 u5 5),Z1752,Z2647,Z3641⟩,⟨Z683,(R u101 Z1998 101),(R u121 Z2933 121),Z3833⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2229,(R u121 Z3143 121),Z4026⟩,⟨Z1365,Z2387,Z3441,Z1365⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1814 u67 67) u97 97),(R u120 Z2679 120),Z3670⟩,⟨Z745,Z2055,(R u121 Z2974 121),Z3874⟩,⟨(R u21 Z1131 21),(R u76 Z2262 76),(R u64 Z3214 64),Z4057⟩,⟨(R u21 Z1464 21),Z2416,Z3498,(R u21 Z1464 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1566,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3559⟩,⟨Z530,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2793 120),Z3749⟩,⟨Z899,Z2154,(R u121 Z3026 121),Z3954⟩,⟨(R u57 Z1248 57),Z2335,Z3319,Z4152⟩⟩,⟨⟨Z160,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2606,Z3604⟩,⟨Z618,Z1958,(R u57 Z2917 57),Z3783⟩,⟨Z989,Z2213,(R (R Z3103 u92 92) u128 128),(R u81 Z3996 81)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z2368,Z3376,(R (R (R Z1336 u82 82) u89 89) u92 92)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),(R (R Z1762 u66 66) u97 97),Z2655,Z3647⟩,⟨Z695,Z2016,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z3841⟩,⟨(R u21 Z1050 21),Z2237,(R u64 Z3162 64),Z4034⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),Z2395,Z3458,(R (R (R Z1389 u83 83) u89 89) u92 92)⟩⟩,⟨⟨Z466,Z1839,(R u120 Z2684 120),Z3696⟩,⟨Z766,(R u57 Z2074 57),(R u121 Z2978 121),Z3882⟩,⟨(R u21 Z1141 21),Z2266,Z3227,Z4064⟩,⟨Z1506,Z2421,Z3506,Z1506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1573,Z2560,Z3568⟩,⟨(R Z534 u12 12),(R u37 Z1908 37),Z2824,Z3757⟩,⟨(R Z908 u17 17),Z2167,(R u121 Z3036 121),Z3964⟩,⟨Z1291,Z2342,Z3325,Z1291⟩⟩,⟨⟨(R u76 Z185 76),Z1723,Z2616,Z3610⟩,⟨(R Z642 u5 5),(R u37 Z1970 37),(R u57 Z2923 57),Z3792⟩,⟨Z997,Z2220,(R u57 Z3111 57),(R u81 Z4004 81)⟩,⟨(R (R Z1340 u82 82) u92 92),Z2372,Z3399,(R (R Z1340 u82 82) u92 92)⟩⟩,⟨⟨Z371,Z1773,Z2662,Z3653⟩,⟨(R Z723 u80 80),(R Z2034 u56 56),(R u57 Z2949 57),Z3862⟩,⟨(R u21 Z1080 21),Z2252,Z3178,Z4041⟩,⟨Z1398,Z2402,Z3471,Z1398⟩⟩,⟨⟨Z478,Z1844,Z2688,Z3713⟩,⟨(R Z775 u80 80),(R u121 Z2102 121),(R u121 Z2982 121),(R u81 Z3899 81)⟩,⟨(R u21 Z1145 21),Z2270,(R Z3259 u128 128),Z4111⟩,⟨Z1518,Z2427,Z3514,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1577 u32 32),Z2567,Z3574⟩,⟨(R (R Z564 u67 67) u73 73),(R u37 Z1913 37),(R u120 Z2838 120),Z3767⟩,⟨Z944,Z2179,(R u121 Z3040 121),Z3973⟩,⟨Z1305,Z2353,Z3331,Z1305⟩⟩,⟨⟨(R Z270 u5 5),Z1732,(R (R Z2642 u83 83) u113 113),Z3632⟩,⟨Z671,(R u101 Z1985 101),(R u57 Z2928 57),Z3817⟩,⟨Z1014,Z2224,(R u57 Z3124 57),Z4017⟩,⟨Z1358,Z2377,Z3417,Z1358⟩⟩,⟨⟨(R Z404 u80 80),(R Z1788 u33 33),Z2675,Z3663⟩,⟨Z735,Z2048,(R u57 Z2954 57),Z3868⟩,⟨(R u21 Z1085 21),(R u76 Z2256 76),(R Z3207 u128 128),Z4048⟩,⟨(R u21 Z1452 21),Z2412,Z3491,(R u21 Z1452 21)⟩⟩,⟨⟨(R u76 Z498 76),Z1869,Z2693,Z3721⟩,⟨Z792,Z2133,(R u57 Z3002 57),Z3940⟩,⟨Z1194,(R u37 Z2287 37),Z3263,Z4133⟩,⟨(R Z1524 u32 32),(R u64 Z2451 64),Z3521,(R Z1524 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1551 u86 86) u93 93),(R (R Z2486 u80 80) u128 128),Z3534⟩,⟨Z525,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2777 u53 53) u56 56),Z3742⟩,⟨Z896,Z2141,(R u57 Z3013 57),Z3949⟩,⟨(R u57 Z1239 57),(R u101 Z2316 101),(R u64 (R (R Z3288 u32 32) u56 56) 64),Z4141⟩⟩,⟨⟨Z141,Z1598,(R (R Z2591 u82 82) u113 113),Z3598⟩,⟨(R (R u76 Z615 76) u92 92),(R u101 Z1937 101),(R u120 Z2898 120),Z3776⟩,⟨(R Z957 u17 17),Z2194,(R (R Z3100 u92 92) u128 128),(R u81 Z3984 81)⟩,⟨Z1313,Z2365,Z3353,Z1313⟩⟩,⟨⟨(R Z326 u5 5),Z1755,Z2649,Z3642⟩,⟨Z684,(R u101 Z1999 101),(R u121 Z2935 121),Z3835⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z2231,(R (R Z3155 u93 93) u117 117),Z4027⟩,⟨Z1366,Z2388,Z3445,Z1366⟩⟩,⟨⟨Z429,Z1818,(R u120 Z2680 120),Z3689⟩,⟨Z746,(R u120 Z2057 120),(R u121 Z2975 121),Z3875⟩,⟨(R u21 Z1132 21),Z2263,(R u64 Z3220 64),Z4058⟩,⟨(R u21 Z1467 21),Z2417,Z3500,(R u21 Z1467 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1570,Z2541,Z3560⟩,⟨Z531,Z1905,Z2796,Z3752⟩,⟨Z901,Z2164,(R u121 Z3027 121),Z3959⟩,⟨(R u57 Z1251 57),Z2336,Z3321,Z4153⟩⟩,⟨⟨(R Z162 u12 12),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2610,Z3606⟩,⟨Z619,(R u37 Z1959 37),(R u57 Z2918 57),Z3784⟩,⟨Z990,Z2217,(R (R Z3104 u92 92) u128 128),(R u81 Z3998 81)⟩,⟨(R (R Z1337 u89 89) u92 92),Z2369,Z3384,(R (R Z1337 u89 89) u92 92)⟩⟩,⟨⟨Z353,Z1765,Z2656,Z3649⟩,⟨Z703,Z2022,Z2946,Z3854⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2240,Z3168,Z4038⟩,⟨(R (R Z1390 u89 89) u92 92),Z2399,Z3467,(R (R Z1390 u89 89) u92 92)⟩⟩,⟨⟨Z469,Z1840,(R u120 Z2685 120),Z3707⟩,⟨(R Z771 u80 80),(R u57 Z2083 57),(R u121 Z2979 121),Z3884⟩,⟨(R u21 Z1142 21),(R u76 Z2267 76),Z3231,Z4105⟩,⟨Z1507,Z2424,Z3508,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1574 u32 32),Z2562,Z3569⟩,⟨(R u76 Z544 76),(R u37 Z1910 37),(R (R Z2829 u53 53) u56 56),Z3762⟩,⟨Z941,Z2168,(R u121 Z3037 121),Z3965⟩,⟨Z1294,Z2346,Z3326,Z1294⟩⟩,⟨⟨(R u76 Z187 76),Z1726,Z2618,Z3612⟩,⟨(R Z643 u5 5),(R u37 Z1971 37),(R u57 Z2925 57),Z3810⟩,⟨Z1001,Z2221,(R u57 Z3112 57),(R u81 Z4012 81)⟩,⟨Z1341,Z2373,Z3408,Z1341⟩⟩,⟨⟨Z375,Z1774,Z2663,Z3656⟩,⟨Z724,(R Z2035 u56 56),(R u57 Z2950 57),Z3863⟩,⟨(R u21 Z1081 21),(R u76 Z2253 76),Z3183,Z4042⟩,⟨Z1403,Z2406,Z3475,Z1403⟩⟩,⟨⟨Z479,Z1845,(R u120 Z2690 120),Z3715⟩,⟨Z779,(R (R Z2112 u73 73) u97 97),Z2999,Z3901⟩,⟨Z1154,(R u37 Z2278 37),(R Z3260 u128 128),Z4112⟩,⟨Z1519,Z2428,Z3515,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1578 u32 32),Z2579,Z3577⟩,⟨(R u76 Z606 76),(R u37 Z1914 37),(R u120 Z2840 120),Z3769⟩,⟨Z945,Z2188,(R u121 Z3041 121),Z3974⟩,⟨Z1309,Z2356,Z3339,Z1309⟩⟩,⟨⟨(R Z272 u5 5),(R Z1734 u33 33),(R (R Z2643 u83 83) u113 113),Z3635⟩,⟨Z677,(R u101 Z1986 101),(R u57 Z2929 57),Z3823⟩,⟨Z1015,Z2225,(R Z3129 u53 53),Z4018⟩,⟨Z1362,Z2380,Z3418,Z1362⟩⟩,⟨⟨(R u1 Z408 1),Z1799,Z2676,Z3665⟩,⟨Z736,(R u120 Z2051 120),(R u57 Z2955 57),Z3870⟩,⟨(R u21 Z1086 21),(R u76 Z2258 76),(R Z3208 u128 128),Z4049⟩,⟨(R u21 Z1456 21),Z2413,Z3493,(R u21 Z1456 21)⟩⟩,⟨⟨(R u76 Z501 76),Z1870,Z2753,Z3722⟩,⟨(R (R Z800 u12 12) u32 32),Z2135,(R u57 Z3003 57),(R u81 Z3942 81)⟩,⟨(R (R Z1206 u32 32) u56 56),(R u37 Z2290 37),(R u64 Z3265 64),Z4134⟩,⟨(R Z1526 u32 32),Z2457,Z3522,(R Z1526 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1553,(R (R Z2487 u80 80) u128 128),Z3543⟩,⟨Z528,(R u101 Z1891 101),(R u120 Z2790 120),Z3745⟩,⟨Z897,Z2142,(R u57 Z3014 57),Z3952⟩,⟨(R u57 Z1242 57),Z2329,Z3317,Z4146⟩⟩,⟨⟨Z148,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z2592 u82 82) u113 113),Z3601⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u101 Z1938 101),(R (R u120 Z2906 120) u128 128),Z3780⟩,⟨(R Z959 u17 17),Z2195,(R (R Z3101 u92 92) u128 128),(R u81 Z3986 81)⟩,⟨Z1314,Z2366,Z3372,Z1314⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1760 u66 66) u97 97),Z2650,Z3644⟩,⟨Z688,(R u101 Z2000 101),(R u121 Z2937 121),Z3839⟩,⟨(R u21 Z1044 21),Z2234,Z3158,Z4032⟩,⟨Z1367,Z2389,Z3446,Z1367⟩⟩,⟨⟨Z459,Z1822,Z2681,Z3690⟩,⟨Z748,(R u57 Z2067 57),(R u121 Z2976 121),Z3880⟩,⟨(R u21 Z1133 21),(R u76 Z2264 76),(R u64 Z3221 64),Z4062⟩,⟨Z1470,Z2418,Z3501,Z1470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1571,Z2547,Z3563⟩,⟨Z532,(R u37 Z1906 37),Z2806,Z3754⟩,⟨Z903,Z2165,(R u121 Z3028 121),Z3960⟩,⟨(R Z1256 u17 17),Z2340,Z3322,Z4167⟩⟩,⟨⟨(R Z163 u12 12),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2613,Z3608⟩,⟨Z622,(R u37 Z1960 37),(R u57 Z2921 57),Z3786⟩,⟨Z992,Z2218,Z3105,(R u81 Z4000 81)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z2370,Z3385,(R (R (R Z1338 u82 82) u89 89) u92 92)⟩⟩,⟨⟨Z360,Z1770,Z2657,Z3651⟩,⟨Z704,Z2029,(R u57 Z2947 57),Z3858⟩,⟨(R u21 Z1077 21),Z2250,(R u64 Z3172 64),Z4039⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z2400,Z3469,(R (R (R Z1391 u83 83) u89 89) u92 92)⟩⟩,⟨⟨Z476,Z1842,(R u120 Z2686 120),Z3708⟩,⟨(R Z772 u80 80),(R u121 Z2093 121),(R u121 Z2980 121),Z3885⟩,⟨(R u21 Z1143 21),(R u76 Z2268 76),Z3237,Z4106⟩,⟨Z1510,Z2425,Z3509,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1575 u32 32),Z2563,Z3570⟩,⟨(R u76 Z545 76),(R u37 Z1911 37),(R (R Z2830 u53 53) u56 56),Z3763⟩,⟨Z942,Z2169,(R u121 Z3038 121),Z3969⟩,⟨Z1296,Z2347,Z3327,Z1296⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1727,Z2619,Z3613⟩,⟨(R Z644 u5 5),(R u37 Z1972 37),(R u57 Z2926 57),Z3813⟩,⟨Z1011,Z2222,(R u57 Z3117 57),(R u81 Z4014 81)⟩,⟨Z1344,Z2374,Z3412,Z1344⟩⟩,⟨⟨Z377,Z1782,Z2667,Z3658⟩,⟨Z731,Z2042,(R u57 Z2951 57),Z3864⟩,⟨(R u21 Z1083 21),Z2254,(R Z3205 u128 128),Z4043⟩,⟨Z1409,Z2409,Z3488,Z1409⟩⟩,⟨⟨(R Z480 u12 12),Z1854,(R u120 Z2691 120),Z3716⟩,⟨Z781,Z2117,(R u57 Z3000 57),Z3906⟩,⟨Z1182,(R u37 Z2284 37),(R Z3261 u128 128),Z4113⟩,⟨Z1520,Z2435,Z3517,Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1585 96),(R Z2588 u113 113),Z3578⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u101 Z1932 101),(R u120 Z2886 120),Z3773⟩,⟨Z946,Z2191,Z3052,Z3979⟩,⟨Z1310,Z2358,Z3341,Z1310⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z1735 u33 33),(R (R Z2644 u83 83) u113 113),Z3637⟩,⟨Z678,(R u101 Z1995 101),(R u121 Z2930 121),Z3825⟩,⟨Z1034,Z2226,(R u121 Z3132 121),Z4022⟩,⟨Z1363,Z2382,Z3427,Z1363⟩⟩,⟨⟨(R u1 Z414 1),Z1808,Z2677,Z3666⟩,⟨Z743,(R u120 Z2053 120),(R u57 Z2956 57),Z3871⟩,⟨Z1102,(R u76 Z2259 76),(R Z3210 u128 128),Z4053⟩,⟨(R u21 Z1461 21),Z2414,Z3495,(R u21 Z1461 21)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u37 Z1873 37),Z2770,Z3724⟩,⟨(R (R Z802 u12 12) u32 32),Z2138,(R u57 Z3010 57),Z3943⟩,⟨(R u96 Z1225 96),(R u37 Z2296 37),(R u64 Z3267 64),Z4138⟩,⟨(R u96 Z1538 96),(R Z2483 u80 80),Z3524,(R u96 Z1538 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
