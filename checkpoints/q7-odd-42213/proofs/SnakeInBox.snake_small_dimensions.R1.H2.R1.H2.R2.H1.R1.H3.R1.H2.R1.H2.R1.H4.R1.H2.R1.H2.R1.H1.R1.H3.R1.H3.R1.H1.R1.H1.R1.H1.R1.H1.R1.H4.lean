import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683683) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 62127843385361) (lf 2056403)) (node (node (lf 113809185431687) (lf 16644595832) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 68725987057749) (lf 1153061708313116862)) (node (node (lf 118209782145171) (lf 138554572243056) (lf 118209782145171) (lf 118209782145171)) (lf 139100905971869) (lf 128108474179749) (lf 3293515)) (node (lf 15100813469) (lf 98531217821735768159698950) (lf 893035) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 8043744303020015894674) (lf 1040505)) (node (node (lf 7674638256168252850312) (lf 117661971955796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098981675319574676) (lf 8265136760400524181660) (lf 9482770506747171700960)) (node (lf 102814874558611) (lf 140200551866527) (lf 127008828350631) (lf 3539297)) (node (lf 99517413531813) (lf 12101532530700077023240) (lf 139104127590605) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 139650057355316) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 14967038163) (lf 17114833147)) (node (node (lf 12147925139) (lf 138552827412566) (lf 12147925139) (lf 12147925139)) (lf 66524279136309) (lf 140202833862863) (lf 3293473)) (node (lf 8117414157133615939732) (lf 140750240579744) (lf 66528037642341) (lf 3424633)) (node (lf 30239321546759) (lf 14027432133) (lf 132507191861423) (lf 138549069316126))) (node (node (node (lf 13490004101) (lf 13423370312) (lf 13490004101) (lf 13490004101)) (lf 11879686313) (lf 1843401) (lf 9445872513900345131228)) (node (node (lf 30238650327059) (lf 139653278580836) (lf 30238650327059) (lf 30238650327059)) (lf 68723570810925) (lf 1585320401457250336) (lf 3506487)) (node (lf 18144022470673) (lf 97926681115943859833552900) (lf 132506789404841) (lf 10939924496)) (node (lf 1384489) (lf 14027448463) (lf 132507192074449) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 11274838056) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 114912724066449) (lf 1728691)) (node (node (lf 113810124955783) (lf 17047249022) (lf 113810124955783) (lf 113810124955783)) (lf 33538930286613) (lf 68725718556749) (lf 17249067261)) (node (node (lf 7896026205551422750854) (lf 139654889193596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307647519) (lf 9003074085041039229092) (lf 3424597)) (node (lf 15100813457) (lf 127008023109831) (lf 1925347) (lf 92369446043676))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 1531274456545656852) (lf 1040487)) (node (node (lf 10134659219) (lf 15772319828) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 1826911) (lf 3227907)) (node (lf 837756402579759250) (lf 140200551768223) (lf 1044962122311188646) (lf 3506533)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 9298240007368016167084) (lf 92369580261406))) (node (node (node (lf 7305658333200028598407) (lf 116560447045686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 14967038103) (lf 17114816699)) (node (node (lf 10537312389) (lf 15033262176) (lf 10537312389) (lf 10537312389)) (lf 12819341499) (lf 140202699579599) (lf 3506473)) (node (lf 52229017165847) (lf 1597507) (lf 66527500738601) (lf 3539321)) (node (lf 96218610196615) (lf 14832738501) (lf 140203773255855) (lf 12080021539))) (node (node (node (lf 13490266249) (lf 14362894422) (lf 13490266249) (lf 13490266249)) (lf 16174686381) (lf 14967087323) (lf 9335178535360133824700)) (node (node (lf 47832446984199) (lf 136354877866086) (lf 47832446984199) (lf 47832446984199)) (lf 16980091067) (lf 17248821457) (lf 3227973)) (node (lf 1297054836638056464) (lf 117111747289221) (lf 136905372803301) (lf 9664225296)) (node (lf 89464347826474012186542088) (lf 16040845519) (lf 141303419314385) (lf 15302156388)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 8265082710607389065360) (lf 16712114389)) (node (node (lf 927837190414786694) (lf 125357748158536) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387141674337476628) (lf 139103053766813) (lf 17249067233)) (node (lf 1237129) (lf 12819292335) (lf 9003074085041038983332) (lf 3359063)) (node (lf 1351843) (lf 8486466157489772093634) (lf 68727060930637) (lf 109961632350236))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 1531274456545656852) (lf 843831)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (lf 100617327796375) (lf 69825498701911) (lf 3416479)) (node (lf 981886983952621714) (lf 17248542909) (lf 62129454243941) (lf 3441009)) (node (lf 125905692565637) (lf 1925325) (lf 1957999) (lf 116558836432926))) (node (node (node (lf 9731907719) (lf 126456051843126) (lf 9731907719) (lf 9731907719)) (lf 62125695688745) (lf 14430150857) (lf 68726792364093)) (node (node (lf 14295408773) (lf 138553498501216) (lf 14295408773) (lf 14295408773)) (lf 12819325107) (lf 9371954918371161194702) (lf 3326251)) (node (lf 122608365592731) (lf 1630403) (lf 62129453998121) (lf 3391869)) (node (lf 127004935774343) (lf 14832738445) (lf 1974385) (lf 1597475))) (node (node (node (lf 95117487743109) (lf 15302418532) (lf 95117487743109) (lf 95117487743109)) (lf 132503030800529) (lf 14698569883) (lf 141304358887647)) (node (node (lf 14429642899) (lf 16108052592) (lf 14429642899) (lf 14429642899)) (lf 12685058221) (lf 59930430971973) (lf 3408201)) (node (lf 10805829777) (lf 8412634141899923931268) (lf 136905372803273) (lf 117657408552976)) (node (lf 92919941079177) (lf 1712209) (lf 9445818464107209818288) (lf 1335403)))) (node (node (node (node (lf 1409359877) (lf 11275165736) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 14698586323) (lf 16980549813)) (node (node (lf 97316511015053) (lf 131954818023496) (lf 97316511015053) (lf 97316511015053)) (lf 103915996995733) (lf 121510330736797) (lf 17249050849)) (node (lf 87970997764232) (lf 17114325167) (lf 131407277777095) (lf 3440993)) (node (lf 1351717) (lf 1646665) (lf 132507057823917) (lf 125354795368476))) (node (node (node (lf 11208302727) (lf 15772057652) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 14832804037) (lf 17249018101)) (node (node (lf 46732801122323) (lf 14362173526) (lf 46732801122323) (lf 46732801122323)) (lf 100617260679318) (lf 69825498701855) (lf 3490065)) (node (lf 86322065875085) (lf 17248526513) (lf 62129454243881) (lf 3539313)) (node (lf 8412490009117514285188) (lf 1794243) (lf 132507192058063) (lf 126454441230366))) (node (node (node (lf 13490004103) (lf 136351656640566) (lf 13490004103) (lf 13490004103)) (lf 132503030849705) (lf 2040023) (lf 1711436585126035516)) (node (node (lf 117110136348821) (lf 15772450916) (lf 117110136348821) (lf 117110136348821)) (lf 16845856923) (lf 1585320401457348688) (lf 3506485)) (node (lf 8191210140627843104910) (lf 46734412161093) (lf 128108608659657) (lf 3539325)) (node (lf 127005875298439) (lf 7449862223) (lf 13577312604388730732592) (lf 13423108168))) (node (node (node (lf 112711552966797) (lf 1925315) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 53332555817045) (lf 140203773386943)) (node (node (lf 12282159239) (lf 16913358972) (lf 12282159239) (lf 12282159239)) (lf 16980091053) (lf 13134568226422339960868) (lf 3539273)) (node (lf 10805813393) (lf 56630151028807) (lf 8855486620552901755048) (lf 15771762704)) (node (lf 128104984289445) (lf 53331750395977) (lf 2007267) (lf 16643981347))))) (node (node (node (node (node (lf 1106053) (lf 17046986878) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 62128917192721) (lf 2056371)) (node (node (lf 96217938927759) (lf 16912449603) (lf 96217938927759) (lf 96217938927759)) (lf 6863008549520194945170) (lf 53332555767837) (lf 1148555359906676926)) (node (node (lf 118208171532423) (lf 139654083887216) (lf 118208171532423) (lf 118208171532423)) (lf 139100905906333) (lf 130307497435301) (lf 3342667)) (node (lf 1319057) (lf 127007486189767) (lf 909419) (lf 86871887822876))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 11879686285) (lf 1744981) (lf 991335)) (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098977826827436180) (lf 9298167940976811344028) (lf 3162371)) (node (lf 120407060603027) (lf 105015642808479) (lf 131407143297191) (lf 3391845)) (node (lf 95119098552453) (lf 12101532530700077006856) (lf 139104127590573) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 14430134471) (lf 16980599003)) (node (node (lf 14295408787) (lf 139652339056726) (lf 14295408787) (lf 14295408787)) (lf 66524279136297) (lf 140202699612375) (lf 3227943)) (node (lf 8117414157133615939724) (lf 1153025970829394080) (lf 62129454227529) (lf 3449251)) (node (lf 56628540153895) (lf 14832771277) (lf 140203773452495) (lf 139648580960286))) (node (node (node (lf 110512261111941) (lf 14227767363) (lf 110512261111941) (lf 110512261111941)) (lf 97318390276241) (lf 2040033) (lf 9445872513900345131196)) (node (node (lf 47832446984211) (lf 15435915366) (lf 47832446984211) (lf 47832446984211)) (lf 68723570810909) (lf 1585320401323032608) (lf 3211577)) (node (lf 53328528793629) (lf 125907840344261) (lf 136904835915977) (lf 92368640737296)) (node (lf 31339370061861) (lf 14966972615) (lf 132507192074417) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 123709085556881) (lf 1126034062429536434)) (node (node (lf 113811198697607) (lf 116561655005256) (lf 113811198697607) (lf 113811198697607)) (lf 31339638464533) (lf 68725718556701) (lf 141304358969585)) (node (lf 10134659209) (lf 12819325111) (lf 8707908163813707907236) (lf 3473749)) (node (lf 1335331) (lf 118211393151111) (lf 2056427) (lf 98966515908636))) (node (node (node (lf 13221798021) (lf 109963242962996) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 186923151433748) (lf 1040471)) (node (node (lf 14161191059) (lf 131955623329876) (lf 14161191059) (lf 14161191059)) (lf 11437260579666835849238) (lf 69825498701915) (lf 3252619)) (node (lf 981871590655615122) (lf 9371806279240076607646) (lf 1071984270166769830) (lf 3539301)) (node (lf 125905424130181) (lf 1695949) (lf 8855504637150434525356) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 14430036119) (lf 16846119099)) (node (node (lf 12147990677) (lf 15772418144) (lf 12147990677) (lf 12147990677)) (lf 12685107379) (lf 122609976598687) (lf 3522857)) (node (lf 52231030448159) (lf 565315) (lf 57731139051561) (lf 3187075)) (node (lf 127005338443943) (lf 15906480325) (lf 9372026984762366017710) (lf 12080930868))) (node (node (node (lf 7379454313395251101828) (lf 15033172035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030833297) (lf 16846135515) (lf 9445872510601273245884)) (node (node (lf 10256632915856606773254) (lf 138553901154406) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103916399665309) (lf 15504023779) (lf 3227975)) (node (lf 10805829789) (lf 125907840311429) (lf 132506789388489) (lf 13087408144)) (node (lf 89464347826477860678582280) (lf 14966972559) (lf 9445818464107210014928) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 8855446076609906933904) (lf 16712114357)) (node (node (lf 927837191354310790) (lf 126457259802696) (lf 927837191354310790) (lf 927837191354310790)) (lf 1387139475112755220) (lf 139103322218709) (lf 141304224751857)) (node (lf 1319061) (lf 12819292319) (lf 1892455) (lf 3318163)) (node (lf 1368227) (lf 7896134315035445444742) (lf 68727060930605) (lf 116558702215196))) (node (node (node (lf 4765048839) (lf 125356405981236) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 14832804051) (lf 712759)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 105015642742935) (lf 53332690001951) (lf 3449251)) (node (lf 1286173) (lf 17248542897) (lf 57731273498697) (lf 3457393)) (node (lf 125906229436549) (lf 1695939) (lf 69826572574823) (lf 117658348077086))) (node (node (node (lf 92918464454791) (lf 12214689846) (lf 92918464454791) (lf 92918464454791)) (lf 62125695672361) (lf 1761493) (lf 208915598770268)) (node (node (lf 14295670933) (lf 139653010145376) (lf 14295670933) (lf 14295670933)) (lf 12819325083) (lf 8265145767599913156766) (lf 3391797)) (node (lf 7010483411371519295630) (lf 1728707) (lf 66527500509225) (lf 3416479)) (node (lf 100617059360903) (lf 15906480269) (lf 13577312605488510992464) (lf 1335363))) (node (node (node (lf 112709673787525) (lf 15435874371) (lf 112709673787525) (lf 112709673787525)) (lf 16174686353) (lf 16846119067) (lf 141304358887615)) (node (node (lf 10671546503) (lf 16643981419) (lf 10671546503) (lf 10671546503)) (lf 12685058205) (lf 1603340847951945796) (lf 3424585)) (node (lf 1319071) (lf 8412670170696942895236) (lf 136905372803241) (lf 123154966773776)) (node (lf 97318121824393) (lf 53331750412361) (lf 9445818464106941382832) (lf 1925283)))) (node (node (node (node (lf 9463472261) (lf 15771959336) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 14295916691) (lf 16443547861)) (node (node (lf 6493974569610265067656) (lf 136352864600136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996881045) (lf 139103053717661) (lf 17249018097)) (node (lf 87421711769747) (lf 17114325151) (lf 131407277777063) (lf 3473761)) (node (lf 29140078370853) (lf 40136939708425) (lf 139104396091597) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 131953475846196) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 9003002017000365523092) (lf 16712114409)) (node (node (lf 46732801187861) (lf 15772336214) (lf 46732801187861) (lf 46732801187861)) (lf 104465886920854) (lf 69825364418591) (lf 3522833)) (node (lf 103914386186389) (lf 17248526497) (lf 66527500755017) (lf 3252619)) (node (lf 8412526040113556504708) (lf 1925339) (lf 132507192058031) (lf 15771877406))) (node (node (node (lf 9731907717) (lf 138550679928886) (lf 9731907717) (lf 9731907717)) (lf 11879702673) (lf 1843413) (lf 1711436585126035516)) (node (node (lf 117110136283269) (lf 131956697071716) (lf 117110136283269) (lf 117110136283269)) (lf 9224227824150620029082) (lf 12986944728738600452128) (lf 3522869)) (node (lf 8191210140627843072142) (lf 55531042054213) (lf 128108608659625) (lf 3383707)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 132507192107241) (lf 14227767331))) (node (node (node (lf 774704907479523460) (lf 16107044931) (lf 774704907479523460) (lf 774704907479523460)) (lf 12148170899) (lf 68725987057755) (lf 1153061709118554334)) (node (node (lf 14429642887) (lf 17046683755) (lf 14429642887) (lf 14429642887)) (lf 16980091037) (lf 130307766132963) (lf 3162443)) (node (lf 1319069) (lf 43435608825863) (lf 9150634525732254580904) (lf 131951059927056)) (node (lf 128104447385737) (lf 62127843418185) (lf 2007251) (lf 16644333688))))) (node (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 132505178595529) (lf 1859795)) (node (node (lf 113810124972175) (lf 16913031292) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 68725987057741) (lf 141304359002361)) (node (node (lf 118209782210711) (lf 138555109113976) (lf 118209782210711) (lf 118209782210711)) (lf 9298010295745849426076) (lf 134705543946405) (lf 3375445)) (node (lf 15100813457) (lf 127008023060679) (lf 1941739) (lf 10469269532))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 51132995510293) (lf 991319)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (lf 9002857884217955877012) (lf 9298167940976811278492) (lf 3187075)) (node (lf 120409073885339) (lf 140200551833775) (lf 1071984270166999238) (lf 3424613)) (node (lf 125905692598437) (lf 13490512069) (lf 130307497500845) (lf 139648446742556))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 14430134423) (lf 16980598971)) (node (node (lf 99516339626131) (lf 125359358771296) (lf 99516339626131) (lf 99516339626131)) (lf 66524279119913) (lf 122610245099679) (lf 3408169)) (node (lf 8117414157133615890572) (lf 140750240481440) (lf 62129454227497) (lf 3473785)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 140203773452463) (lf 11274616867))) (node (node (node (lf 11342585993) (lf 14228676692) (lf 11342585993) (lf 11342585993)) (lf 132503030833321) (lf 2040009) (lf 9445872513900345000124)) (node (node (lf 30238650327047) (lf 15772467302) (lf 30238650327047) (lf 30238650327047)) (lf 12685107381) (lf 17248821471) (lf 3547567)) (node (lf 53328528793617) (lf 125907571875973) (lf 136904835915945) (lf 98965710602256)) (node (lf 31338833158153) (lf 16040714439) (lf 141303419363505) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 109962437656616) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 132505178579089) (lf 16980582645)) (node (node (lf 113811198828687) (lf 117661166649416) (lf 113811198828687) (lf 113811198828687)) (lf 33538661720085) (lf 139103053766869) (lf 17249067257)) (node (lf 1237141) (lf 12819325087) (lf 9003056068993060733092) (lf 3490133)) (node (lf 303139) (lf 127007486173319) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 186922681532436) (lf 1040439)) (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (lf 105015642841255) (lf 53332690034719) (lf 3326211)) (node (lf 981886983952629915) (lf 12819341489) (lf 1071983720075411622) (lf 3342703)) (node (lf 99517413499013) (lf 1679555) (lf 9298240007368015970476) (lf 100066161770526))) (node (node (node (lf 40134925950983) (lf 123157516910646) (lf 40134925950983) (lf 40134925950983)) (lf 8781505959783715618958) (lf 122609976533143) (lf 9372081034554964132026)) (node (node (lf 14295474325) (lf 131956428636256) (lf 14295474325) (lf 14295474325)) (lf 12685107355) (lf 140202699579551) (lf 3244331)) (node (lf 87421577519247) (lf 581699) (lf 66528037642313) (lf 3219847)) (node (lf 100616656707719) (lf 13758931085) (lf 8855513644349823500462) (lf 12214255651))) (node (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879653521) (lf 14832853147) (lf 2089087)) (node (node (lf 10671546515) (lf 139653412798566) (lf 10671546515) (lf 10671546515)) (lf 139100906021045) (lf 8634112179769926238370) (lf 3342663)) (node (lf 88521357631633) (lf 125908377182341) (lf 132506789388457) (lf 109960827043856)) (node (lf 89464347826477860678565896) (lf 16040714383) (lf 9445818464107210014896) (lf 15436374118)))) (node (node (node (node (lf 873787397950718084) (lf 125355600674856) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 8855446076609772716176) (lf 16980549861)) (node (node (lf 82209907429036952849072136) (lf 13422649416) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1387141674136010772) (lf 139103322218701) (lf 17249050873)) (node (lf 1220745) (lf 17114325175) (lf 61029808136231) (lf 3375457)) (node (lf 1466531) (lf 8486430125394151096454) (lf 139104396091621) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 126455917625396) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 14295916741) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104465887019174) (lf 69825498701903) (lf 3547567)) (node (lf 33537050976269) (lf 17248542881) (lf 66528037642343) (lf 3482023)) (node (lf 6641602578041397330052) (lf 1794255) (lf 110621361574202983892762670) (lf 123155906297886))) (node (node (node (lf 110510650499207) (lf 15772074038) (lf 110510650499207) (lf 110510650499207)) (lf 62125695639569) (lf 1843415) (lf 208915598770236)) (node (node (lf 99516339626117) (lf 126459138850916) (lf 99516339626117) (lf 99516339626117)) (lf 16845889723) (lf 9371954918371161129118) (lf 3424565)) (node (lf 8191075032088930599054) (lf 1859779) (lf 132506789404901) (lf 3441021)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 13577312605488510992432) (lf 1597603))) (node (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 8855234388183685070992) (lf 9224371956933029675162) (lf 141304358756543)) (node (node (lf 12282224791) (lf 16644923512) (lf 12282224791) (lf 12282224791)) (lf 16980091061) (lf 1603340847951945764) (lf 3457353)) (node (lf 10805829777) (lf 1630279) (lf 132506789159081) (lf 126453501706256)) (node (lf 128104984289447) (lf 62127843434569) (lf 9445818463007429755056) (lf 16107044899)))) (node (node (node (node (lf 10000343173) (lf 131952670539816) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 14698602707) (lf 16443547829)) (node (node (lf 7674566190327676371080) (lf 138551887888456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846776247694688404) (lf 139103053652125) (lf 17249018081)) (node (lf 102815008792731) (lf 105015911309471) (lf 128108608413863) (lf 3490145)) (node (lf 29139809902597) (lf 12101532530700077023300) (lf 139104396091565) (lf 15771861020))) (node (node (node (lf 10134610055) (lf 136351522422836) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 1761367) (lf 17249018089)) (node (node (lf 46732801122309) (lf 131955757547606) (lf 46732801122309) (lf 46732801122309)) (lf 855784546461073558) (lf 140202833862875) (lf 3211543)) (node (lf 6936696433977169445004) (lf 104466222547104) (lf 66527500754985) (lf 3375481)) (node (lf 1368103) (lf 1053962173398220994) (lf 140203907735759) (lf 131951999451166))) (node (node (node (lf 92918464454789) (lf 139650191573046) (lf 92918464454789) (lf 92918464454789)) (lf 16174686383) (lf 1745097) (lf 141304224768221)) (node (node (lf 7822230220957683957892) (lf 136354743648356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1548349) (lf 1585320401457348640) (lf 3408183)) (node (lf 8191210140077751713934) (lf 46734143692805) (lf 136905372803303) (lf 85771570872336)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 141303419363565) (lf 14228414548))) (node (node (node (lf 918828892453707908) (lf 16107724912) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550856883) (lf 68725718605909) (lf 1153061709118554302)) (node (node (lf 14429905047) (lf 17047576702) (lf 14429905047) (lf 14429905047)) (lf 103915996946589) (lf 130307766132901) (lf 3195211)) (node (lf 15100813469) (lf 56630687899719) (lf 9150666052579047833768) (lf 136349106503696)) (node (lf 792726454291169416) (lf 62128917192777) (lf 2007219) (lf 16912449571))))) (node (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 132505178595473) (lf 1859763)) (node (node (lf 96217938911367) (lf 17046683715) (lf 96217938911367) (lf 96217938911367)) (lf 33538930286629) (lf 68725987057693) (lf 141304359002353)) (node (node (lf 118209782145159) (lf 139654620758136) (lf 118209782145159) (lf 118209782145159)) (lf 34638576148511) (lf 9003074085041039229124) (lf 3391829)) (node (lf 1843361) (lf 127007083520135) (lf 1958123) (lf 10940022812))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 186923151433796) (lf 991287)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 1098981675319459988) (lf 9298167940976408625308) (lf 3195139)) (node (lf 120407194820755) (lf 140200551833759) (lf 1071984270166999206) (lf 3457381)) (node (lf 99517145063557) (lf 13490512009) (lf 139104127393965) (lf 10940039198))) (node (node (node (lf 13356032135) (lf 109963377180726) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 14967038151) (lf 17114816731)) (node (node (lf 117110136283283) (lf 126458870415456) (lf 117110136283283) (lf 117110136283283)) (lf 1405189058262908980) (lf 140202699612319) (lf 3457321)) (node (lf 1302559) (lf 140750106263712) (lf 66527500738633) (lf 3506553)) (node (lf 100617059377319) (lf 14027432077) (lf 131407143362735) (lf 11275624488))) (node (node (node (lf 13490069641) (lf 14362001475) (lf 13490069641) (lf 13490069641)) (lf 11879686289) (lf 1117015867253227720) (lf 9445872513899808129212)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 12685107357) (lf 17248821469) (lf 3178821)) (node (lf 53328528777233) (lf 125908377247941) (lf 128108608430249) (lf 100065222246416)) (node (lf 89464347826477860678582308) (lf 13893165199) (lf 132507057856689) (lf 15301640227)))) (node (node (node (node (lf 1597575) (lf 116559507521576) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 8855446076609906966728) (lf 16712114405)) (node (node (lf 927828394321764486) (lf 123158724870216) (lf 927828394321764486) (lf 927828394321764486)) (lf 1387141674337476644) (lf 121510733455517) (lf 17249067249)) (node (lf 1319063) (lf 17114325179) (lf 9003074083391570215076) (lf 3539285)) (node (lf 319523) (lf 127008023044231) (lf 68727060930661) (lf 13087506460))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 1531274456545656852) (lf 843863)) (node (node (lf 14161207443) (lf 138552693194836) (lf 14161207443) (lf 14161207443)) (lf 105015642841239) (lf 53332690001999) (lf 3350935)) (node (lf 981886983818403986) (lf 12819341473) (lf 1908841) (lf 3408241)) (node (lf 125906229502117) (lf 1794253) (lf 9298226494919463764140) (lf 13087522846))) (node (node (node (lf 40134926016521) (lf 125356540198966) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 999917328870719638) (lf 2072701)) (node (node (lf 12147925125) (lf 136354475212896) (lf 12147925125) (lf 12147925125)) (lf 16845873339) (lf 140202699514015) (lf 3309867)) (node (lf 122606218076303) (lf 1614019) (lf 66528037642281) (lf 3375485)) (node (lf 127005875314855) (lf 15906611405) (lf 9372026984762365821102) (lf 12215148598))) (node (node (node (lf 86321394720901) (lf 15301640259) (lf 86321394720901) (lf 86321394720901)) (lf 16174686377) (lf 14967070875) (lf 141304358985919)) (node (node (lf 12282159251) (lf 16107044971) (lf 12282159251) (lf 12282159251)) (lf 139100906021021) (lf 1876069) (lf 3375433)) (node (lf 10805829789) (lf 7822338331541218279556) (lf 136904835899561) (lf 116557896908816)) (node (lf 97318121824421) (lf 8781650092566125265038) (lf 8892402629997261095088) (lf 1925155)))) (node (node (node (node (lf 1089541) (lf 126455112319016) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 14430150867) (lf 16980549845)) (node (node (lf 82209907429036952849055752) (lf 15772221512) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915996995749) (lf 139103053717709) (lf 17249050865)) (node (lf 1319049) (lf 12819226783) (lf 131407277777123) (lf 3408225)) (node (lf 1859747) (lf 8486466154191170060422) (lf 132507057823949) (lf 123155772080156))) (node (node (node (lf 10134560903) (lf 12080472116) (lf 10134560903) (lf 10134560903)) (lf 7449468943) (lf 117112149942421) (lf 206716307046456)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 104465887019158) (lf 53332689936415) (lf 3178765)) (node (lf 85837127663781805736230924) (lf 12685025441) (lf 62129454243913) (lf 3506545)) (node (lf 8412526040113757855906) (lf 1925327) (lf 140203907735783) (lf 125354929586206))) (node (node (node (lf 11342520455) (lf 131953610063926) (lf 11342520455) (lf 11342520455)) (lf 11879702697) (lf 1761481) (lf 208915598639164)) (node (node (lf 117108525670533) (lf 15301697636) (lf 117108525670533) (lf 117108525670533)) (lf 12550824091) (lf 1843297) (lf 3473717)) (node (lf 8191210140627843104918) (lf 1613893) (lf 136904835916005) (lf 3506557)) (node (lf 127005338427527) (lf 6376005711) (lf 13577312605488242360368) (lf 13422362659))) (node (node (node (lf 112710479126669) (lf 1925187) (lf 112710479126669) (lf 112710479126669)) (lf 12282405043) (lf 1810525) (lf 140204578824383)) (node (node (lf 14429708439) (lf 16912449643) (lf 14429708439) (lf 14429708439)) (lf 12684992669) (lf 1603338648727093284) (lf 3490121)) (node (lf 15100813471) (lf 47834058006599) (lf 9150666052579048063176) (lf 9664552976)) (node (lf 97318121808009) (lf 62128917192783) (lf 2056437) (lf 16107462768)))) (node (node (node (node (lf 11074084997) (lf 136350717116456) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 14430134419) (lf 16443416757)) (node (node (lf 7674638256168252850316) (lf 139651399532616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675319574692) (lf 9298167940976811344076) (lf 17248952545)) (node (lf 120407194837147) (lf 140200551866551) (lf 131407143526599) (lf 3514795)) (node (lf 55528894308389) (lf 12101532526851584983048) (lf 132507057627309) (lf 131951865233436))) (node (node (node (lf 11208351879) (lf 138550545711156) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 1540282755446259734) (lf 140754200461544)) (node (node (lf 10537312403) (lf 136353804124246) (lf 10537312403) (lf 10537312403)) (lf 31339772813353) (lf 140202833862871) (lf 3522845)) (node (lf 8117288054694580748428) (lf 140750240579760) (lf 57731273269289) (lf 3408249)) (node (lf 30239724216359) (lf 1679437) (lf 140203907735727) (lf 136350046027806))) (node (node (node (lf 11342520453) (lf 13422362691) (lf 11342520453) (lf 11342520453)) (lf 132503030849681) (lf 2040021) (lf 139105067180221)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 68723570860085) (lf 12986944728738600452128) (lf 3473719)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 132506789404873) (lf 86871082516496)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 132507192107185) (lf 14362001443))) (node (node (node (lf 87420906365063) (lf 16643981379) (lf 87420906365063) (lf 87420906365063)) (lf 12282388627) (lf 53332555767885) (lf 1153061709118423230)) (node (node (lf 118208171532435) (lf 136355548954736) (lf 118208171532435) (lf 118208171532435)) (lf 139100905971885) (lf 134705812644037) (lf 3244363)) (node (lf 10805813393) (lf 47833655336967) (lf 9150666052578913616040) (lf 138548129792016)) (node (lf 1044931881915957412) (lf 53331750363153) (lf 2056419) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7614e85fd054d 0xa72485c277056d 0x4f206ac0d5034e 0x194a486c2270452) (w 0x13e439286b30eaa 0x1ace2c7835b0a86 0x243e18783190431 0x199a488c7530e45)) (q (w 0xa82333c66b0bee 0x1d6c388466b85e6 0x10fc377c6ef1227 0x245e3a98750922b) (w 0x246e32989198e2e 0x91415e491d89ba 0xc0c10c83250cfa 0x144248fc66705de))) (q (q (w 0xcf2285c50b0bf2 0x92c04841f383e6 0x248630385268a23 0x4fc0a282cd0261) (w 0x130425e83bc9247 0x24963208660897b 0x33c00a49278c2e 0x3cc00a49298182)) (q (w 0x245c397492b81da 0x24be2e98653125b 0x24c613f827d025d 0x2412492c6851249) (w 0x2342499c6130c32 0x86249ac6950d3a 0x222a49bc30d062e 0x22b249cc45f08ca)))) (q (q (q (w 0x24ee49c889b08ba 0x24f62328463111d 0x24f446784611135 0x19043448664927f) (w 0x1a3434a89089283 0x251618d81529287 0x251e17a86191281 0x1b524a4c75b0e29)) (q (w 0x1a2448346d58e86 0x19f24a5c943120a 0x190418a894d8b6e 0x254619382ba929f) (w 0x1c1a4a9c327056d 0x255e38b89558ea6 0x252438844298852 0x25660e785289293))) (q (q (w 0x1c7c38e495b870a 0x1c263a1870892bb 0x136a4a2c1731289 0x1184469495f92ae) (w 0x19043314961913e 0x6a446c821892c7 0x1e0a4b2c1910342 0x1af4075496782f6)) (q (w 0x1af60b5815281d7 0x1e4a4b4c1a10431 0x8624b5c78b01a6 0x119441e496d84c2) (w 0x9bc1a3496f9056 0x25ce0b5815492e3 0x20fa4bac0790285 0x199a4bbc6130c1a))))) (q (q (q (q (w 0x180c33149798b2a 0x183430b88ac92f7 0x210406988b092fb 0x1b3c389870092ff) (w 0x20f2380c2070752 0xae24c0c6190c1a 0x9bc19f4983839a 0x261e0d0829c930b)) (q (w 0x19924c4c6170cc9 0xd124c5c61905ea 0x1b424c6c1730636 0xaea368c2070d5e) (w 0x243c19f498f839a 0xada4c8c2f50342 0x18ac483499384fe 0x265e3228218932b))) (q (q (w 0x25ac06580cd1059 0x26662fe82b892d7 0x8624cdc2770541 0x1d4c369499d843e) (w 0x1fec4408014933f 0x268e2fd86649343 0x269624e859b0ccd 0xa4c386871f0db1)) (q (w 0x22fa4d3c42d0db3 0x22324d4c45708ca 0x26ae4d4889b08b2 0x26b639387350e15) (w 0x138a4d7c4f7085a 0xc0415049b192ae 0x26ce0e382ba8603 0x10c24dac31f0431)))) (q (q (q (w 0x1c7c38649b79362 0x26e6342863e8e1b 0x8024ddc26f0409 0x1d024dec1910326) (w 0x255439f47418e86 0x270630482b8937f 0x1982367c6cf040d 0x81248fc91f0bfa)) (q (w 0xd124e1c2610342 0x1ebc00a49c584de 0x3dc07d80f10f4e 0x21a449587b28f4f) (w 0x1f3a3d3c7a70fc2 0x1ebe0c981950572 0xc0613b86190601 0x24ae07c80ef0029))) (q (q (w 0x271e2ba826f0405 0x2726444892b10b9 0x272e0bd82fb068d 0x27361c483831119) (w 0x1d5236ac6d50ea9 0x1b5432b49cf8e86 0x274624386568dab 0x182a4e9c62d1095)) (q (w 0x67c147465d8cba 0x90411c833c93ab 0x32405f801493af 0x276e34688b093b3) (w 0x277636987530d89 0x13424efc66d13b5 0x56c0a983e308de 0x278e325860a93c3)))))) (q (q (q (q (q (w 0x1c644f2c7430de5 0x13844f4c3a113cf 0x27b6320867a93d7 0x141c286822b0b59) (w 0x894115820493df 0x193430549f18b5a 0xbb417f821893e7 0x27de48d84d893eb)) (q (w 0x27e635887510cad 0x138c4fdc9190cad 0x25a64b482a293fb 0xa8a4ffc1ad0545) (w 0x1d4c3784a0184ee 0x28161ce8a038e0e 0x281e08f849108e9 0x862504c5a10a11))) (q (q (w 0x13da177c2ef0606 0x1abc3564303833e 0x1abe13d80b48d5b 0x282e3588707084d) (w 0x79a506c27d0c15 0x28462a28a0f833e 0x10aa509c27d0431 0x138a50ac4830176)) (q (w 0x152c27b4a179232 0xc2c1a04a19833e 0x28764ab84dc9437 0x287e427858f10ad) (w 0x17b41ed859f0779 0x1372510c3510be6 0x8942f54a2393f6 0x111c33d4a258be6)))) (q (q (q (w 0x1a02513c63f0bee 0x28942d74a29888e 0x192410c45af8bd6 0x1bde38f86f68bd7) (w 0xbdc49b4a2b8d92 0x28b60b78347068a 0x86449b82e70681 0x100c2704a2f84c2)) (q (w 0x28be0b78a2e9463 0x18fa519c35b084d 0x1c243aa4a358c26 0xd5c3298431146f) (w 0x28e6284850d0b1a 0x1aa635586a90001 0xa42355c60f1471 0x183c2834a398daa))) (q (q (w 0x16342c788b51477 0x67c35588b4947b 0x8e419f46ab8332 0x4740ab4a3f8482) (w 0x290e16e86569483 0x226251eca3d1179 0x278a522c8910b1e 0xd6c41949e3883a)) (q (w 0xd6c4234a479056 0x284c15b4a49909e 0xdca525c19303aa 0x9dc14f4a4d8056) (w 0x294616a860a949f 0x64c10c8a4b04fa 0x1ad43654a5383aa 0x5252ac1eb0d97))))) (q (q (q (q (w 0xa8406a8a5784f6 0x296e0e5821894b3 0x29761fe85510741 0x194a35ac6b50db5) (w 0x6bc5274a5f8b1a 0x298e4f384e294c3 0x10c2532c3fd1039 0x150c1fe835b140a)) (q (w 0x281644f890311c2 0x81a533c3fd0739 0x28dc21542078d9a 0x152c46d46cd8ca6) (w 0x1bfe37f83a894d3 0x862535c2e50431 0x2964175c2fd05d6 0xa840d38a5694b3))) (q (q (w 0xb3c4b44a57854e 0x1cca4b4c58b0c06 0x29b638d87338e6a 0xe72537c4e30bb2) (w 0xd6c2a184e313ce 0x150c1ce4a7187fa 0x47c23a4a7386b6 0x1bc253ac647098e)) (q (w 0x9c1504a779222 0x29ee11382a094f3 0xa0a37ac7350de9 0x100c3b640b18162) (w 0x1bc0a24a7d87fa 0x2a0620780a294ff 0x2541c5a30a11 0x55a351c6a50d46)))) (q (q (q (w 0x67c46f46a58236 0x10aa542c60f12ee 0x1cd43634a878906 0x2a2624184dc8d8f) (w 0x17aa545c3150cf9 0xd5c51e45eb8b16 0x64c52c81da947b 0x2a3613e82da94b3)) (q (w 0x240a547c6410cf9 0x1e32548c8bd0c56 0xff445e4a938906 0x2a5e1b6850c952b) (w 0x7a254cc3270d05 0x27a54dc19f0a96 0x1b4c1484a9d80ea 0x2a544e646b18d62))) (q (q (w 0xc4c4f046d38712 0x10fc4a484e0939b 0x193254ac4b11293 0x294c15b820b0cde) (w 0x19be30186010b16 0x2a7e40884b11045 0x2a8620d827f0c15 0x250a551c3210d05)) (q (w 0x250e34a88c10c56 0x2972552c0b30841 0x1a5431f4aa78dde 0x250e4a1863e9553) (w 0x2304555c62b1211 0x17dc31c860d0cf6 0xd441c983e31286 0x2724a1c459008e))))))) (q (q (q (q (q (q (w 0x148c4a14aad80b6 0x108430549438a3a 0x250e2328942955f 0x28404d83c7081d) (w 0x26c64d88a149563 0x18cc42d4ab38906 0x2ade34d8902956b 0x2ae617180bb1471)) (q (w 0x228255dc62d1185 0x18ac4254abd8c66 0x1b5636a8294957f 0x2b0617181631445) (w 0x194a561c62b0f29 0xab45574ac58b1e 0x5ac4b989e10236 0x5cc4e64aaf86a2))) (q (q (w 0x1ecc1c983e7158f 0x11c1a8845908ca 0x2a943054ac989ae 0x55416980b10c9a) (w 0xf9c0b9835113c2 0x22ec058c393076a 0xd440c9845908ca 0xa1432784d7008e)) (q (w 0x11941c949e18846 0x2784565c3e3154b 0x11c1a884590f66 0x18e4290862b1592) (w 0x57c4e649e19286 0x1e4c24382e31446 0xf8c1f3866f155e 0x11642328393076a)))) (q (q (q (w 0x11c1a8845f0f62 0x250c32784d70a42 0x1194058466f8c72 0x117c45487b108b2) (w 0x135c02383510326 0x116455240b1850a 0x2c41f1804706a2 0x18e432785210cde)) (q (w 0x2282058c9e11286 0x12c4337c45f08b2 0x27ca058c9e10162 0x18b442442838506) (w 0xb6416b860a939b 0x5641688a5085af 0x3b4210828305ae 0xf9c31587b301ea))) (q (q (w 0x11940878393076a 0xd440c9845f08b2 0x250c3278521008e 0xa0e0588639050a) (w 0x11c1a8844d1595 0x1eec07b8aa485a3 0x2c41688283076e 0x2afa058c04706a2)) (q (w 0x28f41ce42838c5a 0x1d0c3ab86f30ca6 0x136438e87190e3e 0x1a6c45e86d30aa2) (w 0x228444688110902 0x117c23283930c56 0xd441ba8283039e 0x250c290851d008e))))) (q (q (q (q (w 0x2c622c80b10972 0xa0e461863310b9 0xb4626b80f5158d 0x2dc06f804b0231) (w 0x1bcc215843f14ba 0x1d6c3a187070e22 0x1c5c38a87190ea6 0x1e9216cc3fd09b2)) (q (w 0xb640af817b1566 0x12cc34d890307fa 0x73c41182d10f86 0x227c1c983e70506) (w 0x116423284811186 0xdd4058845f1162 0x2c64a1804706a2 0x242141c6491545))) (q (q (w 0x1a3405842d18486 0xb6631588408163 0x1164058882f0d1a 0x27bc52286528163) (w 0x109c26c835707fa 0x193c3a787050e2a 0xa82383c5d10902 0x9dc38ac90b0662)) (q (w 0x18cc21f885d01be 0x1c1c3ad87110c56 0xcc452b81da8e0f 0xd440c982410626) (w 0x275c52c4711808e 0x108416b812f05e6 0x5640ad80ed01ea 0x12cc3e181730e22)))) (q (q (q (w 0x117c1ba87070962 0xedc30981931252 0xf9c1f183b50756 0x11c1a884650726) (w 0x1c1c3158ab68e0f 0x1c461788a6a8e0f 0x274c13b81d50542 0x24a429087071186)) (q (w 0xe4c1db86130326 0xd4428e80b108ca 0x1a344a1804708b2 0x2a5407387b08e0f) (w 0x76c4eb815f02e6 0x295c15082771092 0x11c0c9892906ea 0x7544e6471d86a2))) (q (q (w 0x1c7417882e50432 0x222c34d88ab07fa 0x64c38388a113b6 0xe4c1db861308be) (w 0x11641a880b108ca 0x1acc45a40b1808e 0x1082383c9ab117a 0x5643d8471d815e)) (q (w 0x121c5118ac102be 0x228445887930962 0x29cc45a475b905a 0x2a4431589ab0da6) (w 0x195c3a887530de2 0x2812369c48106ea 0x1b4c42087a50176 0xb343ad87518902)))))) (q (q (q (q (q (w 0xf8c1ba82e70592 0x1d423adc2dd07ce 0x59c511475186ea 0x1dbc25889e1890e) (w 0x1d4445088b10f26 0x89c110820500ca 0xb743ad821905ee 0x28bc195475b876e)) (q (w 0x5041a3834105a6 0x27da4ecc9d902f6 0x12c41fe858f090e 0x229445888ab0f26) (w 0x20ba502c8a11116 0x1e92517c2e305b2 0x28143a88a2f1586 0x19ec2d7875b13b2))) (q (q (w 0xed41f183db093e 0x11941c983b70756 0x18fc2fb860f08b2 0x64c0ed8a3508be) (w 0x147402383510c6a 0x250c32784d70a46 0xa3435547518162 0x18ac41787071022)) (q (w 0x120422c86350da6 0x208c0cf86b28d57 0x210444f88e11206 0x1aae23284810d56) (w 0x2284369c62b1161 0xf6c33d85af0d56 0xe4c1db83ab07c6 0x183c309845908ca)))) (q (q (q (w 0x73c22f863f0bee 0x148428e804706a2 0x2c44a1864f0a46 0x1c1e22f89cc8b5f) (w 0xd445148acb0d01 0x117c38388b08eb7 0x183c30986aa8e0f 0xe4c1ed85f30c7e)) (q (w 0x1c1c1a8845908ca 0x72c02382410eb6 0x2c42d787510472 0x250c28e85210a46) (w 0xf6e23188d28163 0x119433d83e30725 0xd4431f8a270bee 0x148c28e804707b6))) (q (q (w 0xf2c28443db8162 0x1a7446945218a1a 0x2ae22d7c3db0162 0x1a342d746ab8916) (w 0x3d415b43db87b6 0x1b9436d82928b5f 0x1c1e51b86568db7 0x2ec24587518856)) (q (w 0x17b24a1c2e30eb7 0x24a4e6c5f3078a 0x27fc53549d98486 0x1c7430549ff8542) (w 0x162c1dd858910f2 0xd0412d87108e3b 0x122c2154a05868a 0x198c27e829e944f))))) (q (q (q (q (w 0xd1c133890e9453 0x87c14f4a2f8682 0x28f611286630c06 0x155c528c4eb0a51) (w 0xc2c188821894af 0x29ae2e2821894b3 0xd0411f822104e9 0x280c1d14a95868a)) (q (w 0x273e4e787249547 0x29e613b8a79149d 0x2a961a3821f0539 0x2abe18a84bf0cfd) (w 0x1c4255bc4bb120d 0x86255cc2f511f2 0xa7a55fc2e705ee 0x2b0e10582790372))) (q (q (w 0x2b1e02280470571 0x173a564c48b0d65 0x8a40a24acb87ca 0x2b3e2758526959b) (w 0xd12568c7430e61 0xb8c14a4ad384ba 0xc4455f4ad58176 0x286a56bc345068e)) (q (w 0x9a412e8219157e 0x28dc32c4ad995ae 0x1c963a187248cb3 0x198a56dc9ad09e5) (w 0x9a449b4add8b1a 0x1eba56fc341068e 0x3e40ee4ae181fa 0xad415b81930472)))) (q (q (q (w 0x2b9631588b495c7 0x23b2573c58f0ca9 0xdd42964ae98c56 0xad2576c5b115d7) (w 0x2bbe18a867d0a36 0x1c9a56ac6d715a9 0x2b443794af18e6a 0x13c20083a30bb2)) (q (w 0x13e40f283a295a3 0x1d4c3a187230de6 0x7962ec872f0e62 0x24dc379c2390689) (w 0x24da391c2f10e22 0x1cc61a0834704ce 0x24dc12d80830499 0x1cc417887110e46))) (q (q (w 0x199430182a08e47 0x109c2168477016e 0x180c56e84f88e87 0x1d4e15382a10332) (w 0xc2c18882690431 0x286256ec341068e 0xd6c56a87350e4e 0x75415a4727833e)) (q (w 0x2bce18582188e6b 0x47416d4af5835e 0x2be618a82b495ef 0x2bee00e801f0539) (w 0x2b42557c691155d 0x4740a04ad18b1e 0x2bfe13b8ae295fb 0x2724580c6211341)))))))) (q (q (q (q (q (q (q (w 0x30457f81d91216 0xaa413b82a1019e 0x18b442c4aff83c2 0x2172582c9071607) (w 0x2c141618b078c42 0xcf41a0869115fe 0x242c5834aff830e 0x74c5824b098586)) (q (w 0x2c2447a89a10e22 0x2c2606080cf0d22 0x23d4161890b10a9 0x2c241a282390e22) (w 0x1a443264b09830e 0x1c4411c83450c16 0x21e41a983550772 0xa6458480431252))) (q (q (w 0x2bfc17282f5030e 0xd541dc89f28533 0x14f444949f386a6 0x2b243d24b098aa6) (w 0x22c444f8b0b91c2 0x2422586c6211206 0x11845868b0f8c42 0x24ac0d9845b161b)) (q (w 0x8e41a2869f13e6 0x66413b81870426 0x1c4422d871c93e7 0xbcc17a80fd13e6) (w 0x19f238ec27705ca 0x8e438885eb0b0e 0x61c38e8691068a 0x9dc151890b05e2)))) (q (q (q (w 0xd143488b068e3b 0x1c7442a87110472 0x241a38ec1870586 0x2c4634889f38c5a) (w 0xd12589c62b117d 0x23d438882391622 0x18a44744b11830e 0x2c4442c81d5162b)) (q (w 0x8e41a28691120e 0xa6438e88f50e22 0x76a38ec18715fe 0xa8408c82770072) (w 0x2c46319885895ff 0x2c6622a8b17917e 0x76458dcb15120d 0x2bfc4948b19062a))) (q (q (w 0x1c44440818703c2 0x76a58ec24111ea 0xace12082b30086 0x212a58fc5950cc5) (w 0x23e2590c4550c4a 0x8642c585850cc6 0x2ae45278347043e 0x182c22a84209647)) (q (w 0x162c1dd858910f2 0x34c10f8219164b 0x2bfc52783470182 0x22ea593c277030e) (w 0x1c4447e84550c56 0x3045924b27964e 0x2b244814b2581a6 0x1884458889f11c2))))) (q (q (q (q (w 0x8640d78b0c9593 0x32c0698199164a 0x1a7c1988aff149e 0xc541858b270d32) (w 0x2c741618b2104ee 0x78438e82410566 0x4344ff42b3830e 0xad415c83111256)) (q (w 0x8a4051471d84ee 0x1a6458749ff8432 0xc4418581871646 0x1e9434f8ac895ff) (w 0x87c0d780cb068e 0x1c4452782a10332 0x241c47e8aff0432 0x61c18583110c56))) (q (q (w 0xad413b846108b6 0x2b26159827715f2 0x2bfe47a82c310a9 0x1e824cec23b1339) (w 0x2c3605b80cb144e 0x267258ec03b0a51 0xd1c15082a704f2 0x2c963128b10854f)) (q (w 0x2b263128ac91621 0x23a4593c63110b1 0xb0c38e884a9653 0x2b2445f88bb10d2) (w 0x24aa159c2b308aa 0x2c8a38ec0fd10d2 0xc44185864f0d32 0x194c49685d89593)))) (q (q (q (w 0x1b3424587a0925b 0x194a595c0b70196 0x22fa596c427146e 0x181c14f4b2f8c66) (w 0x10041d14b318bf2 0x17e430382a29667 0x2cde11f867c966b 0x259cc90f068a)) (q (w 0x18bc47446ad8d5a 0x14a259ec8bf1677 0x143a59fc4eb0aaa 0x118c58c4b41844a) (w 0x2d0e02783a29633 0x2c825a2c25d0e21 0x2d1e58c8b218586 0x2d2618886f30569))) (q (q (w 0x26742c78b2b0539 0xd1c56e830b11fe 0x9dc5a487110682 0x11f45964b2b91ea) (w 0x7941fa83fb0752 0x2cac34f88ff0b1e 0x187446e854b06b6 0x116c159893f115a)) (q (w 0xb1c371874d0dfa 0xa1426b88f310fe 0x2d1c1548463030e 0xb1e312871c83cb) (w 0x22ea1fdc5f71515 0x1bf607e86e38c4a 0x1dc438ec35b15a1 0x2a2e44688b5117a)))))) (q (q (q (q (q (w 0x236a568c629116d 0x2a2a595c54f0a92 0x1e02545cb2b0c4a 0x258447089030e3a) (w 0x2cb631088b08e3b 0xc2c10c82671516 0xd041a38add062a 0x188447e4b4b8e22)) (q (w 0x2d2c2c383fb169b 0x2d2e30e82771692 0x27409583b513b1 0x275c10c827505b6) (w 0x51452c833d056a 0x9dc14e81ad0046 0x90c050871c94b3 0x1c4419c8621056a))) (q (q (w 0x3bc1638a590662 0x78407a80f90222 0x149238ecb2b04ee 0x27645a7c3ed07ce) (w 0x1ac0ee8229013e 0x2bec01c8219053a 0xc4c18583310666 0xae448581190482)) (q (w 0x1c7613b81e10e3a 0xfc4ec83b31251 0xc4c1998a8b0142 0x43408a82b91216) (w 0x228238ec2770e3a 0x7641c94a8b8c4a 0x1bf447282b90a4a 0xedc43c88fd0c52)))) (q (q (q (w 0x15fc545871d0b0e 0x1a7c34884e709d2 0x17dc2fc861d1696 0x116c22a84610566) (w 0x61c0f084d703ca 0x7965a3827708c6 0x1a6417a8ac90681 0xae238ec9051266)) (q (w 0xc545874ac983b2 0x18645a48ab90682 0x79438e82770566 0xace0c38463168e) (w 0x2d2e07e86251181 0xacc34c8691161d 0x118c5a381e50e3a 0xc4438841e5830e))) (q (q (w 0x28a159c347068a 0x44449582a30046 0x265238ec277021a 0x22fc1598b478d22) (w 0x61c231845511ea 0x1e025a8c1e5049e 0x18845a9c90304aa 0x18d414c82ba96ab)) (q (w 0xc545a6429996a2 0x2d661a282b316af 0x1acc179848b0f49 0x258448188e114b2) (w 0x3d40f0862111fa 0x3bc088810d01f2 0xb1c545861d0bee 0x296438e8b5494b3))))) (q (q (q (q (w 0xb1e12782c70012 0x8a404f8b4f0125 0xa7457d806b0372 0xc44198803903ba) (w 0x242c15c857f0626 0x1c5413b85f90c3a 0x240a38ac2770232 0x18844b0897f1616)) (q (w 0x1c7606582850c3a 0x188447e89ff16a5 0xc2c1888331053e 0x1c5408a871d0532) (w 0x78c0f084d7058e 0x1a7c230863504ee 0x2d6427484e70d22 0x93c5a8845b08aa))) (q (q (w 0xae214cc18703ca 0x45449480a1007e 0x9545a5877f0e2a 0x13a414c88851202) (w 0x11845ac86990d3e 0x78413b8b510c6a 0x7960f2824f030e 0x56a14ccb13120d)) (q (w 0x79458c42c78106 0x7720f2c1e51642 0x19f415a85bf0b6e 0x1c5618f82cf09d3) (w 0x195a38ec3251369 0x6cc15149298916 0x91415a49618c3a 0x242c12082b8936b)))) (q (q (q (w 0x29ec15149ff84ee 0x14001810894b3 0x29ee2d886828213 0x56a585c2cf0c15) (w 0x2c6619182bb0486 0x242a590c2390575 0x27645564b4b8e3a 0x19fc25e84c100e6)) (q (w 0xc544854073856a 0x2d462f5867c969f 0x2d4e01c803f0135 0xd125aac0ab0c15) (w 0xad20bbc177126e 0xaa45704b598086 0x2d6c31287e096b7 0x2d7e23187fa96bb))) (q (q (w 0xb0c5af4b5d96ba 0x7960f28b5d0f9e 0x1c545aec0f9056d 0xc5412e821904fa) (w 0xba410c47158442 0x11544174b6185f2 0x2d8e0f282c50c4a 0x289a5b2c6211081)) (q (w 0x8441824b678176 0x8fc5474b698412 0x180c33e4b6b96c2 0xd145a4823f16db) (w 0x102c25e4b6f862a 0x9d413e80730cfe 0x1c545b782190bd6 0xc541a083450442))))))) (q (q (q (q (q (q (w 0x23d40f0862b120e 0x24ac07c80f5030e 0x2d8c5a38b631102 0x102e275852480e7) (w 0x12f61888b210689 0x2d84110827d0609 0xd041a282b7157e 0x12f43158907062a)) (q (w 0x2d8c0f2818711ea 0x1ce5b18b4700e6 0x2d8c0398455117d 0x1c56315889e80e7) (w 0x2092039c46300e5 0x2162161c83d0586 0xb0c440c2c5057e 0x24ae31988248587))) (q (q (w 0x79403984630585 0x2c86317885080e7 0x1cc3e582c516bd 0x18944ca407383ca) (w 0x19fc2df85ea83cb 0x153c44c4b478d02 0x3d44a94b5f8aa6 0x2d1456e4b6384ee)) (q (w 0x9a41a342b38566 0x17fc2874b4585e2 0x180c2c2866296df 0xbd41a082a1054e) (w 0x22741ad88de854f 0x8c11481b896e3 0x14461f6851096e7 0xb424ecc03f13b1)))) (q (q (q (w 0x6445b942d1807e 0x19362c5864c96e7 0x172a2e6c5870b99 0xd441c845cb8b0e) (w 0xe561a883948723 0xe4a276c35509d9 0xd4c210439386a2 0xdbe1a7836e8843)) (q (w 0xdca1b8c34f06e1 0x64c0ed4373869e 0x77e0c981de83b7 0xe5a0eec19303b9) (w 0x161c2e7439786a2 0x16ae2c285aa8b9f 0x16a22d6c5850b59 0x6440dc45a98b0a))) (q (q (w 0x6d60c881b48373 0x6da0ddc1910375 0x184c52741b78322 0x29361a78a4c96eb) (w 0x2802542c60d1509 0x6444ce4a018c26 0x2b2e2c38aca933b 0x7125bbc0cb0cd5)) (q (w 0xd2c1b041c5831e 0xd7e1a5835e86c3 0x16d21c0c34d0701 0x200c4e445b58b06) (w 0x282630a8a089393 0x2a5a541c6151505 0xbfc51e4a978c36 0x28861068a20947b))))) (q (q (q (q (w 0x27c24b4c5f712d1 0x85456149f18b0a 0x1cc60ba87309587 0x2daa560c4871581) (w 0x5d43914b6b8672 0x26460c889908e47 0x1d0a48fc641123d 0x18643a947438c32)) (q (w 0x635380008ea7 0xea2353c6fb0751 0x1c7c35c43a98e06 0x1afe37286be8d73) (w 0x1a9a35dc6e50d75 0x1d3400046a78e96 0x1b0e39d86c28003 0x1baa372c73b0dd1))) (q (q (w 0x1c4c36046e98e76 0x1bae43c80148d83 0x521d9c3b30029 0xd3c00a435386a6) (w 0x1bee3e88014869f 0x521a4c3490029 0xd5400a435186a2 0xeb61d6801486ab)) (q (w 0x521dcc3b90029 0x21c400a47039016 0x1c7e43080148e27 0x5239dc8650029) (w 0x222400a474b910a 0x1f4643e80148e9b 0x52405c8690029 0x21d400a4845908a)))) (q (q (q (w 0x2196436801490c3 0x52414c8290029 0x1e3c00a476b8ed6 0x4e00983bc802b) (w 0xef23c7c7d50779 0x3c1de40098012 0xef63f9878e801f 0x13b2375c7f30dd5)) (q (w 0x62c37d44ed832e 0xd263e983488df7 0x29e21aac19706a9 0x1f1c381478f8c26) (w 0x1c4e3f487128e07 0x1cea38fc7d90e3d 0x1ffc3a5473b8fba 0x1d36401874c8e97))) (q (q (w 0x202a3e8c7f70fa1 0x1f3c42247d58fc2 0x202e3f688608fef 0x20a2422c7e510c9) (w 0x1d843b548298f96 0x563c380148ec3 0xaea3b5c6191479 0xcb45b548619496)) (q (w 0x21a60cf829290cb 0x6e2436c19f09f1 0x21c61518a59003e 0x2400780131341) (w 0x3bc1a7487591ea 0x3bc4d0487981f2 0x1ad4147487d81f2 0x163c32a8759110b)))))) (q (q (q (q (q (w 0x8bc3324889833e 0x87c0dd4a3d8b56 0x9ec1514a4b8402 0x1c7415b4a798352) (w 0x17f45ae84e896d7 0xdf441a44e98bee 0x16dc2f64b5d9056 0xd6c44f4b798ac2)) (q (w 0x69c1514b7b91c2 0x227c2a388e096fb 0x28f651e866096ff 0x80415a831f1339) (w 0x16dc2b089210406 0x3bc414431f839e 0x72c2f54b8181f2 0x2de433e85270b32))) (q (q (w 0x2e0e2b684eb0b6e 0x16dc5c2c1cf0a4d 0x2e262b684eb170f 0x2d8443283190689) (w 0x96c1338af290cb 0xd12579c3470682 0x2d8412d8b8b8622 0x21941a04b8d95e6)) (q (w 0x8ec123809a90cb 0x2e46013829e971f 0x864561cac304f2 0xd1c1a0876b0476) (w 0x2dcc0a24b93854e 0x244427a4b95853a 0x2e661fe83a2972f 0x16aa531ca630745)))) (q (q (q (w 0x113a5cdc3cf0456 0x8944cb4b9d8952 0x19fa4cbc6670cca 0x18645c94b9f8c82) (w 0x8ac0dc4b9385ea 0x180c14f82a1004e 0xa82013c6670cca 0x862561c2791586)) (q (w 0x17525d0c26704b6 0x281a5d1c5810b06 0x281e32184c5083a 0x1fec47a8ba10ef9) (w 0x2e9e18982b6974b 0x2eae13b8ba9820a 0x23725d6c8590f7e 0x1eb25d7c54f0a8a))) (q (q (w 0x1f0a5d8c85d0636 0x2ec65d88313062a 0x10aa5d9c3cf0b55 0x2ede38b8bb592aa) (w 0x130c43a4bb989ba 0x2a3c5cf83e91777 0x268403f815a977b 0x133418d8b9e977f)) (q (w 0x87c0dc4bc18d12 0x2f161e786649787 0x2ef63208963177a 0x19941e7848d10e9) (w 0x21d25e3c64112c6 0x1d32262c4cb098a 0x2f2647e8009001e 0x10aa5e5c689173d))))) (q (q (q (q (w 0x1d404d4bcd88ee 0x63427a87e6979f 0x2f4e098814297a3 0x21bc441858f09e5) (w 0x195447b4bd58696 0xc5435048f78b02 0x2e5a5ebc347067a 0xc543414bd98b1e)) (q (w 0x2f761a5842697b7 0x2e7a5efc68912c5 0x1a5c5ef859d121e 0x2f8e34389ec97c3) (w 0x21543e78be110ad 0x1a1c5cf4be190ba 0x2f9e578874497cb 0x2fa630c82f51335))) (q (q (w 0x2fae48484cd0f81 0x2fb630c82f512c5 0x2400780130fed 0x2f8423483cf0992) (w 0x186417a894112c6 0x2f8642d885d10aa 0x2fbe42d869710ad 0x2fc634486971205)) (q (w 0x2fc4480868f1211 0x2fce2db868097e3 0x157c5fac3850a49 0x105c21d4bf78b6e) (w 0x2fee26687ac97f3 0x21725fec58109e9 0xfcc1d04bfb97f6 0x3006015834e97ff)))) (q (q (q (w 0x24009800f0e25 0x301637b87469807 0x2ae617a87ff1571 0x3002295c5b70a55) (w 0x16744b14c018322 0x86217fc61905fe 0xe241f74c079586 0x132c04284070b72)) (q (w 0x2d1c1348342880f 0x3026347831b02de 0x302e2dd81d50a4d 0x1f52606c68705fd) (w 0x22ec0098009001e 0x279e4f383a2981f 0x17fc3414c1189c2 0x27a64f484e29827))) (q (q (w 0x301a60ac1bd03d1 0x124443a4c0793ea 0x19143344c17893a 0x1a3c4878b469833) (w 0x9744878b509837 0x266a60ec68f04d2 0x36630f82f301b2 0x30742af85b71399)) (q (w 0x2b0a60fc68f0b6e 0x19143314c21859e 0x109c27886529847 0x6e2278c955122e) (w 0x30963098a4f0f1e 0x3002613c4b91445 0x12ac37f4c29801e 0x4c5e44c2b896a))))))))) (q (q (q (q (q (q (q (q (w 0x13343d84bc991fa 0x1a144b14c2d9162 0x29a62a88a68985f 0x1a0a618c58f0bb1) (w 0x9243884c3387ca 0x5d43988723140a 0x9a412e82188e47 0x162c33d88fc986b)) (q (w 0x6540c8829e986f 0x30de2c38c369873 0xa8a17fc2ff121d 0x18142944c3b8c06) (w 0x120442d4c3d889e 0x310638b84da987f 0x282a4f3c9e709b1 0x29b426f4c438902))) (q (q (w 0x47c09e4c458bb2 0x149412281da988f 0x16242764c498a52 0x2e465c882a089db) (w 0x1732625c22b0cd1 0x2f146174c4d8492 0x314603b8144989f 0x249a629c5bf0cf9)) (q (w 0x27a493c59b092e 0x26a62ac25f0106 0xf7c2e74c5780fe 0x316624086b287bf) (w 0x109a62dc6ed0701 0x27a62ec7290e1a 0xad262fc0a10036 0x73c2954c61838e)))) (q (q (q (w 0x2e1a295c575070a 0x13c431b4b878ac2 0x13c638b87190e82 0x19b429283db0a4d) (w 0xf8c226839287b7 0x2b4098444d808a 0x129c1d784a298c7 0x129e4ae87468947)) (q (w 0x6c03e4c6589ba 0x208a633c09f0142 0x18ac4084c698c56 0x31b6310882298d7) (w 0xbc45524c6f862a 0x2042552c691121e 0x18641534c718c66 0x31ce3128810854f))) (q (q (w 0x10843054c7581fa 0x31e6112827498ef 0x199a432c31510c9 0x31ee1a38c7998f2) (w 0xba45b08c351715 0x1d5c32b4add95ba 0x1c1e383842698fb 0x10ba63fc03903b9)) (q (w 0x10be27987290e1a 0x31ca638cc71100d 0x16644874c8188aa 0x32162db8c1c9907) (w 0x1154643cc73103d 0x188440f4c8988c6 0x32362c6850a9917 0x207a58ec0391639))))) (q (q (q (q (w 0x246426f4c8f8c4a 0x121c1718a2289bf 0x324625384e09233 0x324e40a85411039) (w 0x2d8419f85df17bd 0x2b022efca8f0b7e 0x25545b34ac18972 0x325624084dd0e2e)) (q (w 0x772432c68910c9 0x325e02382450a46 0x285264cc689151d 0x2b7264dc71712aa) (w 0x120c5dc4add8d2e 0x100c2ec4c9d8176 0xbdc59c8abe993f 0x32861ad8c109673))) (q (q (w 0x328e2eb8a6d09c5 0x32965a2890f0681 0x329e406853b102d 0x205a654c627103d) (w 0x188c40b4cab8c5e 0x32be347898c995b 0xd7e35186e706bd 0x1a0a351ca170cb5)) (q (w 0x29640dc46e78a22 0x2d8c3d44a178546 0x32c64088a9f0966 0x19a2659c2fb0f11) (w 0x8943344cb58b46 0x119422b8c86996f 0x1a5464588229973 0xbec0bd83410d12)))) (q (q (q (w 0x207c22c8c6a9977 0x32ec18a88230c42 0x2fa40898b2298d7 0x207c40289810d2a) (w 0xc2c3278621142a 0x1c5c4aa87c70622 0x12e41fe816309c2 0xc5441183130f52)) (q (w 0x203c22f8c8a9647 0x2c8e18a88231646 0x32ee22f8453190d 0x24465ec2670679) (w 0x90c1f38b610432 0x12e43d4817302b6 0x11c64b8c991046 0x1f1c40d84a9089e))) (q (q (w 0x32fc64d84d8997f 0xadc402860904fa 0x119c07e890b0576 0x120c59183fd0c6a) (w 0x204c4068cbb101e 0x2fa4086890a997f 0x12a45cf8a9e9983 0x28544aa871709b2)) (q (w 0x116434a8cc1100a 0x203c2418cbf103e 0x31ac3c48b231976 0x204c65c880d07fa) (w 0xb745114b239912 0x1ea44cd816318d7 0x184c48585af021a 0x250c40282771962)))))) (q (q (q (q (q (w 0x117c4078459090e 0x16bc18a8c688b5f 0x2c8c41084591022 0x20122d7cc891026) (w 0x204417180fd1216 0x1c5c48b86250cae 0x8b402d8a809963 0x24c419e8703075e)) (q (w 0x218415b826704fe 0xfc121808503ba 0x3d40ad81570576 0x59c0b187630f52) (w 0x136427184a902be 0x16bc40f8c6f1962 0x174440d8133090e 0x208465c880d07fa))) (q (q (w 0x16be64488131646 0x2e8435086030dcd 0x2afc5eb8341056e 0x55c01f8243023a) (w 0xaec3e3881b02b6 0x1a0c64b844e8dcf 0xadc41186030c12 0x1ea425984b91022)) (q (w 0xaec40984a90dce 0x114c215880e8dcf 0x195c40888050512 0x255448b86251216) (w 0x174437384d90e2e 0x5ec644881307fa 0x2c8c41085af0f12 0x31d465c880d103e)))) (q (q (q (w 0x114c63946e7903e 0x1b9c540c481101e 0x2c8c4108c891026 0x1b9e40f8c6f103e) (w 0x155c2758a5f0a0d 0xd6c40b88150c1e 0x245c213862f06ae 0x120426c871712aa)) (q (w 0x254411c8abe94bf 0x1ea456b834101ea 0x2a7c259868d062a 0x117c408880f14be) (w 0x1e240bd86e708b2 0xff459188210b5e 0x322440987c71036 0x26322d7ccb9101a))) (q (q (w 0x12cc60d87a904d2 0x1f1c40d84a9153e 0x157465546e79022 0x1f1c18a84e90c7e) (w 0x11644088c690d36 0x2a7e30f82a094bf 0x16bc40e8a5f190d 0xcfc0af8c6a9647)) (q (w 0x208461a8481068a 0xadc27485df04fa 0x1f1c40d83150d1e 0x114c07e880f18da) (w 0x207452f881f1646 0x13a664488130b5e 0xada52fca5f1915 0x31a63018b2381fa))))) (q (q (q (q (w 0xc54347867f0dce 0x13a42548a5f1046 0x322440985af103a 0x32a22d7cc7109d3) (w 0x13a440385af08b2 0x16640d7850889d3 0x1b9e2a6881c8b5f 0x18fa52fc4591021)) (q (w 0xa2c27b4c6d8aba 0x2c4293428b885a 0x244414540b18a4a 0x13ac284428b92aa) (w 0x31c62b4863e98df 0x16c08c4c758d16 0x13ac51d4c878192 0x9244da4a3b8aae))) (q (q (w 0x295e0ec8a56936b 0x2d6613b8b591215 0x1732638c69318e1 0xbfc2ef4c8987d2) (w 0x32c61be843e9917 0x2be265cc17f0ec5 0x7542e28b6d96da 0x32fe02181dc9977)) (q (w 0x28b2661c58f1235 0x2502662c2e71742 0x2c2663c2fb0936 0x18fa664c55709d6) (w 0x89419f4ccb8aae 0x31c63078c70999b 0x333e0bf8ba1068d 0x2afa662ccc50e61)))) (q (q (q (w 0xc6c1a08681047e 0x26ba668ca2d02de 0x2e8419e4cd386b6 0x1a3433f4cd582ea) (w 0x56c0b7812e99af 0x6645cb4cd982ba 0x3376185899c99b7 0x293a66fc23903b9)) (q (w 0x6245c64cdd99ba 0x338617e8a60971b 0x182a671c35b0861 0x12045ee4ce589d6) (w 0x339e319886697bb 0x28c2674c24b02b5 0x189c43f4ceb82ca 0xd342a68a6699db))) (q (q (w 0x1adc0364cef8696 0x170c1c1852480db 0x1ade2a484f68707 0x19ea678c1a90539) (w 0x241a44cf38b6e 0x187453c4cf58026 0xd2c0cf86b694f3 0x33de17d86668d6f)) (q (w 0x1a02602cc050c6d 0x19a267cc5bd099e 0x198a67dc6170936 0x168c30a864105f2) (w 0x1164315886699fb 0x34061a5830299ff 0xa82681c6b50e55 0xd345334d058c26))))))) (q (q (q (q (q (q (w 0x40c2274d078696 0x342e1b7850c9a13 0x2bc45ea4d0d9412 0x2f7443d870b0a86) (w 0xf6c441886f0b6e 0x18fc2fc860d0c1e 0xe7453b8bd49a1f 0xd2c1a6886f0a86)) (q (w 0x19ec626867e97ab 0x18fc307886e989b 0x21ea688c52f0a66 0x2dc1484d138d36) (w 0x345e02b82029a2b 0x301268cc7470c6d 0x33be6778d1b8a9a 0x268a68ec9370679))) (q (q (w 0x15c08c49a38c02 0x348621688629a3f 0x30413d841f0169 0x3c67a4d2381e2) (w 0x308e2ca8c2299eb 0x16b267ac87719e9 0x13ac2864d258462 0x2c7e30a8b1e9a4f)) (q (w 0x339a663c617198d 0x28a673c84308b2 0xd22694c40d00ee 0x28a695c05700be) (w 0x1a3c33e4d2d84e6 0x210c6738cec9a5f 0x339e0698d209087 0x2672676c621110d)))) (q (q (q (w 0x80c15c82bb04fa 0x21cc40481cf0402 0x210c43b853b0aa6 0x210c18a8cec9a43) (w 0x143400f83489a63 0x17f4303827f0072 0x3f469882b70576 0x30141cf4d339086)) (q (w 0xae21a6c34b069a 0x20240e78d2b04fe 0x210c29d855310e6 0x34d63128866980b) (w 0x339e1a580b719cd 0x21ca69bc1cf0401 0xc544434d398c46 0x34f607e8d349a77))) (q (q (w 0x183c2ab868d0c7d 0x21fc43988871a7f 0x219c312862f0c56 0x21826a0c84301fa) (w 0x18fc28686730456 0x155c2758a3b1992 0x18bc3158873110e 0x118c22c886b10ce)) (q (w 0x350442188770c1e 0x1f4c38e88609a87 0x2f726a2c84310ee 0x26fe4418637137e) (w 0x20244138615058a 0x8ac0d281af0a0e 0x33bc16288089a8f 0x187443d89f1104e))))) (q (q (q (q (w 0x143454185990b4a 0x13ac6a28d470a16 0x221c6a08d331a42 0x218c31188730c42) (w 0x21ac22b885f08a6 0x21fc312886708aa 0x2d3c4134d339a86 0x21ec4048cef058a)) (q (w 0x217c69985550ab6 0x21cc22a845710d6 0x18843118867110e 0x210c6a1887f0c4a) (w 0x2dc08c4d339a82 0x30166028d209a83 0x1da421681851a81 0x14dc689418592aa))) (q (q (w 0x249444347699a22 0x13cc31584770b1a 0x2554488860d1466 0x341c1fe86f117aa) (w 0x13ce437834b0a86 0x2496279846510bd 0x34cc492845f10c5 0x2494312887e924b)) (q (w 0x1834349863e924b 0x221c3458d0e8d27 0x218c232885f19fe 0x18bc439855d08be) (w 0x249443d862510fe 0x2f5618a82ba924b 0x221c4398cff839e 0x343e42186210c46)))) (q (q (q (w 0x18da688cd31056d 0x35064888d218e7e 0x343c40486b7058a 0x151c698890b104e) (w 0x3f422b885f0d6f 0x21bc49288671086 0x116443f4d0f9a66 0x249649288671a1e)) (q (w 0x2494687c46310d5 0x21ac22a8d349a63 0x2496698887f124a 0xa8a698c1cf0571) (w 0x1352699c0d30c3e 0x18bc4394d43875e 0x114c69a887e9a8f 0x14bc6024d3588be))) (q (q (w 0x35260698be8980b 0x351a666cccd12c5 0x220c43d86930aba 0x118c4358bdd1a0e) (w 0x34d443186f70e1a 0xc7c4044d4b90be 0x209c3178d0110e6 0x840148a0110f6)) (q (w 0x21bc1b98a4d09e6 0x218c492884310ee 0x351a279c85f1a6a 0x220c342863f0aae) (w 0x341c378895517ba 0x13cc3078c7510f6 0x34d4431862b110e 0x343c6a5872910be)))))) (q (q (q (q (q (w 0x31d62ae869289e7 0x1194279845910cd 0x340669b880889e7 0xdcc526854b0042) (w 0x14bc492884310de 0x119442f876910e6 0x3402687cd3509e6 0x14242ee887b0aa2)) (q (w 0x14bc42180210056 0x92410c4d0189d6 0x69415c82bb04fa 0x210c43b87d3039e) (w 0x20242a88d129a8f 0xdbc1e585091a8e 0x13ac31f8d0110f2 0x21cc687860f1992))) (q (q (w 0x1194435885f0ed2 0x1f4c279852f08c6 0x13ce69a89251086 0x21ec41382c519dd) (w 0x221c6a285b7035e 0x13cc43f885f0c42 0x220c23b86688ed3 0x1cfc4aa8bdd084e)) (q (w 0x153c32382c50c6e 0x6bc43d8cf5104e 0x35142db85c3044e 0x141469a88630696) (w 0xd8c279887f0a06 0x21fc67689250ed2 0x188443f450389e6 0x9fc15b8d3b09e6)))) (q (q (q (w 0x140c29381d90692 0x1f4c421887909d6 0x61439f4349924a 0xd3431b804b009e) (w 0x13cc43f834b180a 0x6160398d3510c6 0x21e40c2846110bd 0xd3649287d31086)) (q (w 0x219a1a4c34910d6 0x13cc43f862508ae 0x301450489be8a07 0x218c281885f06de) (w 0x1f4c43c84eb1a6a 0xd344358349124a 0xd36279887f1086 0x187452789ff0e21))) (q (q (w 0xd241a682c5104e 0x21e4279887f10ee 0xd2649287d31086 0x351c13f8d2b0401) (w 0x20240e785270572 0x24943e988790692 0x21ea1a4c4eb1086 0x21ac162859919de)) (q (w 0x115428488270432 0x17f413b827d0492 0xae415d83e50726 0x21dc3e985290a4e) (w 0xc27584f310fe 0x34dc404836510be 0xd2442180210056 0x614435434d924a))))) (q (q (q (q (w 0x1664162887b19de 0x9dc2848a53104e 0x21fc43b85fd0c12 0xd9442f84eb09e6) (w 0x840158d371012 0xd3442189250692 0x210c279887f1a22 0x13cc43f88431a7a)) (q (w 0x13cc311887e8693 0x6a406082a2869b 0xd3443945038c3a 0x156c69c43498692) (w 0x14161a484f310fe 0x255413b8ce70545 0x341c16286f1104e 0x3f40c2886b19de))) (q (q (w 0x217c43d862510ce 0xd3443985590aaa 0x13fc28085051012 0x249442183490a5e) (w 0x21ba0c2c4f310fe 0x219c07e81850d6e 0x210c279887f0c4a 0x61422b885e830b)) (q (w 0x13cc43f862510ce 0xd2625f867a830b 0x2d20e2c6c30389 0x18c100434d8246) (w 0x4c39d44f38ace 0x13fe454800f0012 0x140606080cf0e75 0xa7a282c23f0b9d)))) (q (q (q (w 0x25b235bc1a904f2 0x96410146c384ae 0x58c50e47698396 0x24723e9c483142a) (w 0xac0da48098902 0x217e2758958904f 0x218e10c82ef1831 0x219e05c80bd0d59)) (q (w 0x31e20d80c70d5d 0x2a3a169c2d3025d 0xb2410c46af8e3a 0x21be3328661045e) (w 0xaec01e80f5011d 0xb4c0aa408f85a2 0xa9e34a82a682ab 0x1382169c2e313a1))) (q (q (w 0x113a439c3ff02ca 0x21de048838907d6 0x21ee08c806708cd 0x16961b585a50a1d) (w 0x196a42fc55b10bd 0xfb42e6421d843a 0x87414748838496 0x87648b899f05c2)) (q (w 0x2ce4443c6031691 0xc543488341157e 0x116431587de924b 0x26fe067896092db) (w 0xa8405480f90df5 0x27d43c7861304ee 0x28260c587ef0622 0x1bec27682d516a9)))))))) (q (q (q (q (q (q (q (w 0x6840e681cf0432 0x184c13b87ef0316 0x1a540898346943b 0x87c30982770542) (w 0x282415c8a1d180e 0x27d414f82a10f1e 0x184c0c587ef0622 0x27d414f8af504ee)) (q (w 0x9dc3f7818b0622 0x3182504ccc10c26 0x12e426e4a1d8622 0x2bd631787ea94a7) (w 0x155c57a4b398aba 0x2ce43fa86b30fce 0x1f6c3ef87d70902 0x28d422f845908ca))) (q (q (w 0x1a3450487fd031a 0x1acc23187e28d67 0x1acc4b688008d67 0x25b622b87d68d67) (w 0x1acc504c6210ff1 0x187c06d8b7c95eb 0x2ce6083898281b7 0x6345aac35b09ed)) (q (w 0x3f431287de96fb 0x20045a786b30ff2 0x188440046b395ea 0x73407c82b895eb) (w 0x30162d886ae97bb 0x2b3a603c04b0409 0xc4415a4acf83aa 0x58c5dc4c1983aa)))) (q (q (q (w 0x2fda660c4830972 0x188c3f54bf789d6 0x12542d5866299cf 0x3c00986fa892b) (w 0x189c3e64ced8012 0x33d62a987c499df 0xd02680c1af1505 0x18cc3e64d0782e6)) (q (w 0x11643ef4d0f8d66 0x2a3a687cd0f1a23 0x189c3fc4d138b6e 0x1acc3e68d0f1a57) (w 0x182c28f844e8d67 0x343e2758bf48a3f 0x34d62b9868b0c7d 0x113a69cc3cb06dd))) (q (q (w 0x28d269dc6830c02 0x12042154d3d8d1a 0x17c02b86fa9a8b 0x1f9c2c78bd09a8f) (w 0x34760b98d1c97a3 0x352e30e82e50d6d 0x2d14388890f15a5 0xc544e24ad3994a)) (q (w 0x149c1f28392938b 0x329607c8d1e968b 0xae402f827f0df5 0x347e0e78ca50232) (w 0x12c3e2855303d1 0x6340c781191a3e 0x35362d885d29a3f 0x1a3c5c18c8316f1))))) (q (q (q (q (w 0x1f143fa87e7190a 0x154c2a685470fd6 0x2de63f7818b0a76 0x86402f81a30409) (w 0x7340e386c30df6 0xadc15d827f04fa 0x1bee18a87ef0316 0xad25c1c5b707b5)) (q (w 0x5ec4924c8384fa 0x2ec24586d4924b 0x1acc3e4818d05c6 0x286e50d86c29a9f) (w 0x1fbc0c589cb02f6 0xb043e287cd05f6 0x354635987c9058a 0x354e1e982310b55))) (q (q (w 0x355608c806908cd 0x10ea6abc9ad1465 0x60c1a24d598c02 0x16fe2df8b609ab7) (w 0x32626aec27d15ed 0x32ec5b04d5f862a 0x62c344831517be 0x8942d54d618fde)) (q (w 0xcfc62785571ac7 0x344c5b08d610c7e 0x1fbc0c586410c1a 0x1fe434683151976) (w 0x200431987cd0c4a 0x358631787eb0c56 0x118c3ed8c590fc5 0x158c3f387d708be)))) (q (q (q (w 0x1fac0c6863f0aae 0x18943fc868d0c5e 0x35843fe862b1002 0x2afc08783409acb) (w 0x1ca43868b670f0a 0x73c3e2854517a2 0xadc15a87db0fce 0x35942fe86110c1e)) (q (w 0x1acc3e487ef0316 0x1fe434683151976 0x200431987cd0c4a 0x1ff431787eb0c56) (w 0xfec31f4bd19ac2 0x2f443fa855d0b6e 0x1fac31987cd0d1a 0x1fe431588010c5e))) (q (q (w 0x17e41ed4bd18c4a 0x1a2c2ae85b70c7e 0x2e0e2ae8b828d17 0x33ba688cbd11a21) (w 0x1fbc6764d6181fa 0x1fe42a38b7c99db 0x13ac4ad4b7d9a22 0x2f446b087de92b7)) (q (w 0x18da6b0cd110ff2 0x34443fc8d658a9a 0x21bc1e18cec9acf 0x130c51283250992) (w 0x16dc68986af0cf6 0x188c40087eb0c82 0x1fe43f7818b0c42 0x1abe5e887df1a22)))))) (q (q (q (q (q (w 0x17e433d84470a49 0x2f443ef86af0b6e 0x188c3f586270f9a 0x1fe431088010c82) (w 0x35443c246af9a22 0x1c3439f8a151ace 0x1acc3e487291222 0x1f12488cd110ff2)) (q (w 0x1f246b382c50df6 0x3f468887f90d66 0x174a512cbd10fbe 0x258c2c685a3180a) (w 0x1e146a8828f05ba 0x1ad44aa8733142a 0x28943a4873f0e8a 0x24445be87e70c2a))) (q (q (w 0x1abc3fa854d07fa 0x189c31087cd1002 0x1fe40c687ef0316 0x1f8c35987c91a22) (w 0x1f5c22987db08aa 0x1abe5e887df08ae 0x1f9a488c02b06dd 0x267c6904a259712)) (q (w 0x34443fc818d0526 0x1abc29786b30f92 0x8ac6a381fc980b 0x2d8410c86c30cc6) (w 0xc2c30185fd04fe 0x3f415d82b90622 0xb043e287cd039e 0x1fbc0c58c05058a)))) (q (q (q (w 0x34443fc86b30f92 0x2bd2602cbd10fbe 0x73c07e82bb062a 0xb1416087c50f9a) (w 0x34443fc8bd10fbe 0x2df2676c6b30f92 0x114c3ed8d6717ce 0x159c2ad87d70fce)) (q (w 0x1abc6768bd10fbe 0x1e1412789ca8fcf 0x1f6c36580bb03ce 0x63c6b384530e92) (w 0x1f7c35987c9031a 0x3014676852f17a2 0x1f7c22b87d70d5e 0x1fd43f387c517a2))) (q (q (w 0x1abe68887f919ce 0x1f34400894f0fd5 0x1fe431386210c46 0x1abe3fe86af1a22) (w 0x28223ebc2fb1349 0x344469547e79a22 0xadc13e8c34929f 0x1f3418a80fd068a)) (q (w 0x20043f7818b129e 0x253e5e887df0fce 0x26965e884530fbd 0x1e146a78a098fb6) (w 0x253e357894f02f6 0x12f456b8abf1435 0x353c3c2817b1437 0x1f3407e89a50fb6))))) (q (q (q (q (w 0x62c16282c10f8a 0x1f7c35987c90fde 0x34443fc86af17a2 0x1fbc0c58a1a934b) (w 0x286e68887f919de 0xa3c12782dd068d 0x1d2436586b503ce 0x6340c7854f0c6e)) (q (w 0x253c3fa86b30f92 0x1f120c7cd110ff2 0x35840bd818f1436 0x1acc3e486ab0f0a) (w 0x63e50486af134a 0x20043f58a250fe9 0x188c2a685470f9a 0x1fe431b86270c42))) (q (q (w 0x2de43fc46af9a22 0x1f9c40047eb9a22 0x31fa4a7c18f0d12 0x46415d823903e6) (w 0x1b2c18a8bd71a3e 0xa4c05b828f05ba 0x1a3c0c686b30f92 0x63c68887f90d6a)) (q (w 0x1fe431b874919de 0x20040af8d611a22 0x6363f388010fd6 0x1fd43f3868f1001) (w 0x12040c684e307fa 0x6360c787fd0fc6 0x1d0431b86af19e9 0x1f6c4a7818d0e32)))) (q (q (q (w 0x2f443ef845308aa 0x1f7c4b68d110ff2 0x2afc19e418d97a2 0xc5415d81c703ea) (w 0x1f143f7818b0df6 0xb043e680fd058a 0x1ff46a7878502f6 0x1f7c22987db129e)) (q (w 0x34443fc818d17a2 0x1fe457a86b30f92 0xc5415b418b9a22 0x34920c7c0fd031b) (w 0x183461741f387a6 0x1abe3448cfc87a7 0x1402359c6871a25 0x1a5c3eb450181a6))) (q (q (w 0x1e1630e8ce08df7 0x1da23e2c6151845 0x187435b47698ac2 0x1f262ad895a8d6f) (w 0x26423e6c641189d 0x185c5e347d78d12 0x1f7e5f78be08fb7 0x2b4a013c619004d)) (q (w 0x1a3c17f47e38d1e 0x1f9e34c8b8c85ff 0x177a3f5c68f1915 0xeac20945df8d12) (w 0x9ec2814413882a 0x140e34287cc882b 0x32ea3e6c3b1183d 0x18643f547ef864a))))))) (q (q (q (q (q (q (w 0x14f42a488d48fd7 0x11e423f83a88feb 0x11fe0098c2888f3 0x5123fccb09194d) (w 0x109a3fec6671aa6 0x62c1af48019546 0x253e2b9869286bf 0x24424adc4ed0c15)) (q (w 0x15cc31f496d8792 0xa4c68184f69323 0xff42c786a28527 0x21c402b8352934b) (w 0x28260c88609003e 0x300a50dc6251675 0x19043054a2591b2 0x2b4e3448cf69547))) (q (q (w 0x2bd602b81cd0401 0x21725bcc62311d9 0x3c43a64b7d8c4e 0x18c44634b8d81f6) (w 0x1c4436181fd0396 0x17c00388cb109a 0x69c14e827904ee 0x309a5e3c0db01a6)) (q (w 0x1ecc4618bd1890e 0x1ee25f0c7951182 0x1e6c47588ed17a2 0x91433e8be10c5e) (w 0x189c42a4bd18396 0x1c445f7c8f517cf 0xcdc19d81fd17a2 0x1c0af8173065e)))) (q (q (q (w 0xb7413b860300be 0x69c14e82f305ea 0x117c22980db01a6 0x59c6618a3097a3) (w 0x1de447884b1090e 0x2ae446c879d1176 0x9b4361826f11fa 0xbcc1a2867d04ae)) (q (w 0x288c25888be9463 0x18bc3cd4c038c42 0x121c6014c058f2a 0x307e31788ea9807) (w 0x300c6024c239182 0x30a631788d49807 0x300c0b386210ef9 0x23b2601cc23180a))) (q (q (w 0x3154601885d0c62 0x1a842b085e903be 0x245f388749807 0x300c34184cf098e) (w 0x28c419c81fd040a 0xb740d38003000e 0x300e08482f305ea 0xc6c49b8b4d11e9)) (q (w 0x30be12281fc980b 0x313e2c387110d86 0x180c01683691805 0x4246028279189e) (w 0xa7417880db04ee 0x562601c007034e 0x11a423687110486 0x10ec1e884a50776))))) (q (q (q (q (w 0xce40fe8c03004a 0x1824301861f1462 0x4246028279189e 0xbd417980db04ee) (w 0x1c0d3829d05e2 0xb42b681f281b7 0x28c61b68a970a1e 0x2f1c5e880db0231)) (q (w 0xbd4229845f1462 0x17c0d3829d166a 0x10ea06dc0d30c3e 0xee41a78a31894a) (w 0x9bc2bb4bc7875a 0x11429681fd0402 0x9ec6278bc70086 0xa8c59a81950c12))) (q (q (w 0xbcc17282f50c3e 0x300e1b8843a97a3 0x1f8c32683af08d6 0xb9417a861f0b16) (w 0x301630f860b08d7 0x31fe25c84b31185 0x31fc3d984b10f85 0x171435083449917)) (q (w 0x182c29689690492 0x187c0fc8c050aee 0x25a614b819105ea 0x6441728bef0d85) (w 0x30163108b7c97df 0x145c126890f0532 0x25a42c484ed0e22 0xf40228bef1a2e)))) (q (q (q (w 0xbc422980f90086 0x4445e88191021e 0x34c06d845d08be 0x58c24386a28a2f) (w 0x237449d83fd0b1e 0x1efc47f89050f42 0x22f44d2888c92d3 0x121c51184b3116a)) (q (w 0x18cc3ca4ca782c6 0x1eca653cca70f1a 0x329e65387ad0c66 0x329c65dc62710b5) (w 0x22ec3f1496992d2 0x1e6a63fcc7f0966 0x1e54388862f0ed2 0x288a653c2f30f3a))) (q (q (w 0x339e0b18ce1890e 0x31fe16e8c7f194e 0x1eec3f186210f85 0x1da44ad4c7f98fe) (w 0x64463f495b9572 0x121c613890698ff 0x33b63d087e302c6 0x256c63f87bf11ea)) (q (w 0x3bc076896908d6 0x187c2118517178e 0xbcc17a82dd08a6 0x2f4414b8191021e) (w 0x36c22e845f0222 0x33b4482429781a6 0xbd416e87bf11ea 0x31fc611446b85e6)))))) (q (q (q (q (w 0x2fbc68b856108d6 0x3cc07c804312d2 0x64414b841b06a6 0x36c069842317a2) (w 0xb7422f845308ba 0x44408782f305ea 0x22ec31788e4852f 0x1140fe852d0d86)) (q (w 0x18246278bc70086 0x6a41518b35032a 0x187c0888297082a 0xbd422980db01a6) (w 0x1e7214bc2f305ca 0x7243888ab919c2 0xcec33e81fd1916 0x57c0b9832f066e))) (q (q (w 0x2f1c02b8119189e 0xa8c30181950c12 0x34c30f84150352 0xbd416e845301b6) (w 0x11ae14b82f305ca 0xedc2c284110be1 0x7242bb87110762 0xcec0fe820503a2)) (q (w 0x4646278183066e 0x182413d8bc700ae 0x34c30f82a3032a 0xbd422f845d01b6) (w 0x19f228bc2f305ca 0x282408c832f0676 0x10ec310841b11fa 0xeec47a8371094a)))) (q (q (q (w 0x187c2c585870762 0xbd422f845d01a6 0x121c65344a585e6 0xbd460f82dd1446) (w 0x14b42bb895b9916 0x19f41268be10082 0x72417982f505ba 0x14641f2839097a3)) (q (w 0x345c5e8824b0092 0x180430283530392 0x17041c880488a33 0x11a460143918496) (w 0x2f822e0c4d3075e 0x22c2e0868112b6 0x187c2bb8391049a 0x72417982f505ba))) (q (q (w 0x22c3b489688117 0x2f1c0e482bb1a2e 0x117430f84230a32 0xbd416e845f08a6) (w 0x1294361871105e6 0x145c0c882e501b6 0xcbc0b9815f08d6 0x34c14b81190676)) (q (w 0xebc2368c028117 0x93620d80c7025a 0x187c08c81730116 0xb9422e80db01a6) (w 0x22e235829705e6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,77380587534779238151790760),(54,14315015698960621871108),(57,15099961385),(69,67707705062674480770383969),(71,927845989125062799),(88,9187550532977523703905),(99,959366236768223379),(106,846776247090651269),(108,117110270763165),(109,1008923426667438213),(117,14462490564662384541702),(132,963870386419851397),(170,4503234731599910820776388678795406),(187,77379886544969447977009311),(194,67),(197,35),(198,140200014921878),(199,140202162446514),(218,810742502202318980),(219,1026919682631073957),(220,1026915284316102788),(221,1026919682631049348),(226,14647174191377277050886),(237,819750800968704134),(238,1035923583082487942),(239,1035927981531652230),(242,17047683159),(249,138554573168781),(259,14610298719827390726178),(270,15385147558008480768045),(294,2721001287134120249408556014426525846583009412),(321,1148548761762881695),(325,126034354072502719222325301),(329,31435797858558812415623188),(331,67707705062674480770506849),(332,139654621479032),(334,103366241058964),(339,9335173997120923631764),(345,77380144839922725451743392),(353,1116992775226073129),(355,67102393539577835217404049),(360,113260906021007),(361,1711436584387518493),(363,1099002567986733211),(364,139650057035828),(373,8633927506343123763357),(375,9335106447525364908189),(383,77078356138430072796651682),(384,1139511323186667668),(385,13134550210372348321833),(399,77077913385045456571408520),(420,9445881521099197128919),(422,66196437058138960729112723),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(431,247610980104290664207699984388),(432,11953940565911115702276),(439,954875284611965060),(440,1026932878649892996),(441,1026937276696404100),(448,12027736550504854511622),(449,9408884439714182586569),(457,963883583378350214),(458,1035941177416278150),(459,1035945575462789254),(468,15053020595190753755202),(470,923326993851793540),(473,932334193106534532),(476,986377388634980484),(478,119860593524899),(489,1148557009912430780),(493,9408961004756541432034),(495,1144046262788169902),(509,1153061708783009975),(515,8892371093253319286929),(517,1071984270167023814),(521,1080987069898621072),(522,125906229469331),(528,981902380739747986),(532,1589821251701473300),(535,32644834507276464907911188),(550,122608969900183),(565,69219268273653178757881953),(572,123314344747336099095494722),(575,8634058124478226407589),(586,42540427933790804778689814218281549996),(593,1135030266232471708),(594,4766930825223761745707438554923140),(595,3088737),(606,1153022121666150550),(610,9150589481488032718968),(623,14056855885013754445856),(628,11274756136),(630,15436906723),(632,106692315812000538479468600),(633,8523301078498788278405),(639,981901280825409620),(640,99515802632276),(641,9408979025203169960124),(642,1144046262788145329),(645,1062977070777794724),(648,131401304367238),(651,564568365619196079834771259542),(655,5071206587893929989214439466221718),(656,9003056068993060806820),(661,77077913371525862804349097),(722,73752924623204365970473093),(724,1135039063399366828),(725,1080994217999302828),(726,1135039063399170220),(727,73753367372096930460377261),(730,13503584176538181550126),(735,77078356138432824461467810),(741,1144046262788341934),(742,1080995317645164718),(743,1144046262788145326),(751,77078356151944722855215266),(757,1148555905367113890),(806,1144052860663316666),(812,1535796199658586172),(814,77682819061743790233108658),(819,1153060608667254972),(821,1098977826827378836),(823,16710811732),(837,140204444623079),(841,139104932995304),(849,37782916796576829731733536),(850,67102393472023290916814995),(851,14352044320389790793794),(852,14647012050793696116740),(853,562996686424023069),(854,15089733908562725355524),(855,140204712960173),(856,1878034033720860692),(857,1148557009375518910),(858,3547445),(859,1031427681311695017),(860,3514641),(861,3547409),(862,7010478906672380297358),(863,3547421),(864,3318049),(865,1053944579265732770),(867,3481897),(869,3547433),(870,563009333223923732),(871,14905446625006743552034),(872,15089914065743839068194),(873,139652204519508),(874,4612100382582011887636),(876,1535758262815981588),(877,1950089428534067220),(881,15772336249),(882,3252549),(883,8855193826645483528232),(884,3252551),(885,129202415255684),(887,2810185),(889,1153025969956905120),(890,3481929),(891,3514697),(893,139104395829405),(894,129204898422905),(895,14610298737421724516418),(896,2150158270771006118241827568320546),(897,756685010740740136),(899,563000536661000252),(900,3449173),(902,3514709),(904,1053946228801650850),(905,1026900988382969956),(906,139651399213128),(910,9408893424920318804130),(911,900800198816596040),(913,9445786907568770375825),(914,3449189),(915,37782658488106155097006109),(920,9445786911417061073041),(921,3481969),(922,1040435979809603759),(925,954843394345042004),(928,3449209),(929,102768140539723291105599556),(933,1134987379439861884),(934,1143994578694602878),(936,563000536660934676),(937,7221171720671603667255883295662148),(941,562996686692458525),(944,657604719426961424),(949,1153060604975915181),(962,1031424932129906845),(967,1121499673590669445),(979,83021986971678),(983,10939973686),(994,9445872508951535780027),(996,8523427204579471057065),(998,9408924972109419585698),(1000,1080944183911415920),(1001,3579091735397427044381),(1002,963850593599782998),(1003,77078356106875737340190885),(1005,633902378470284644474674446456),(1007,64986478234349958526271542),(1009,9408924973757076095136),(1011,9335106467317178187921),(1013,9408979020804452163746),(1015,1153061707843035311),(1018,1035953266741813289),(1019,819735405523927094),(1020,1035937876733272169),(1022,5192923328738667914020240177209492),(1024,31435465893739874790965256),(1028,4612172460519766794272),(1029,1035908187637710950),(1043,887308094182588581),(1044,810728206269186100),(1057,1491011),(1058,1008886589873487968),(1071,1040457421293019305),(1072,8634116662475879710870),(1073,5132053815798301307210009802981533),(1074,9408979016952738758816),(1075,123615801299355078483943430),(1076,11363649243757330898964),(1078,107598382910851808959569961),(1079,5192923331761572821935160869372066),(1080,73752887527039391577047177),(1081,12986944728737324982289),(1082,1117012568181407864),(1083,571993285661066193087746924678),(1084,887309742778802308),(1085,614085967227608350223437562001),(1086,1116993323036344440),(1088,1116992766971650089),(1089,131957436235919),(1090,1950091627758788644),(1091,1153059505598488736),(1092,37783101282014371540017193),(1147,208924121587772),(1157,104465887043734),(1158,6383316631413488566420),(1159,1148546560659128482),(1160,954875284611965093),(1161,3383639),(1162,1481735960290443286),(1163,3416445),(1164,4612122919271846379549),(1165,194072191795292),(1166,4612172460519766851616),(1167,42540468506035234244706733728592011414),(1168,1071984270166614182),(1169,544759509646406076895413289100),(1170,9408893443612016394397),(1171,9445881522748665798861),(1172,1711436583582269469),(1173,100067638435892),(1174,37783101313563760603562032),(1175,37783101322573159686963280),(1176,981885336094474395),(1177,134702322122872),(1178,141303955292256),(1179,1053947327709200543),(1180,16710795336),(1181,8053751880),(1182,16710893640),(1183,8053850184),(1184,1148557009576755388),(1185,68725181423645),(1186,1148505326489878670),(1187,140204712886453),(1188,29319919505397767626555414),(1189,141295700902008),(1190,9445881521099398504638),(1191,139104932995241),(1192,1148518521434792086),(1193,1148518522240098454),(1194,3416405),(1195,2892117),(1196,8560329705973257527465),(1198,3514721),(1199,12581116359116990316576),(1200,1031423832416747653),(1201,9445881522748867313852),(1202,6863004042621361627236),(1203,88521289482268),(1205,81919253839900),(1206,995412079304810661),(1207,98964100153396),(1208,1153054008375845024),(1209,8191070527389791600782),(1210,66498484090646673965162650),(1211,136905640345652),(1212,9445872508951536042172),(1213,9445872510601272983731),(1214,139104663568468),(1215,1143996227424780340),(1216,139104663568436),(1217,824256599686299783),(1218,1153054008510218409),(1219,846776247359185044),(1220,9445872513898734330044),(1221,1153060609606779061),(1222,140754602557599),(1223,855784545856962695),(1224,1153058410181042345),(1225,104465886789779),(1226,139654620708951),(1227,5192923329947815094563755007525026),(1228,134702456684694),(1229,1098981675453816980),(1230,1053947328648847525),(1231,3416373),(1232,1116972980930379896),(1233,1153060607593439420),(1234,309519165702428384634585186336),(1235,3136252768095167610900),(1236,13489864790),(1237,8053768264),(1238,2924885),(1239,3837377677627759034388),(1240,29319845709414272392757277),(1241,855784546259771542),(1242,131403921899695),(1243,29319845709414273399390228),(1244,1148557009912496360),(1245,1085495064887853192),(1246,127554691555464),(1247,125906229543045),(1248,116010759012502),(1249,1044934630963486856),(1250,9445881516147703357600),(1251,1085478022457639048),(1252,1143997327339405366),(1253,140754468339869),(1254,9445818464106941358256),(1255,3121509),(1256,1711436584387575837),(1257,117659959025750),(1258,11363649245956555579433),(1259,103365838430368),(1260,113260906135695),(1261,1157562007659987028),(1262,2531625),(1263,1157565308678602836),(1264,4612122919272316117009),(1265,9003029041897000100018),(1266,3449161),(1267,257520848090887012944982867976),(1268,257520848017045989606123896840),(1269,257520848090832965900962103304),(1270,1153061709319880926),(1271,5111771407403575510474127448834244),(1272,76171182140357687318487176),(1273,139654620708919),(1274,9335106447525834768546),(1275,4612172460519766851664),(1276,229256563753020),(1277,194072191664188),(1278,4612122918174146920480),(1279,100617462079638),(1280,1121496924677243028),(1281,2793801),(1282,77379886387346209127006353),(1283,1139531116677685405),(1284,604183655728324849371358314633),(1285,229254349103172),(1286,9224471039422762541239),(1287,732891939054749636707565772838),(1288,732894659137843769623208861734),(1289,8633900483645847994530),(1290,1531277205324603421),(1291,73752887527039391577047172),(1292,13134536684180303421481),(1293,16644882519),(1294,100617260753065),(1295,8855464076159572877366),(1296,633898146676441616215547707565),(1297,4612122919274463854624),(1298,1026940575633997924),(1299,1531292598487195668),(1300,5192923331761572817436508843057330),(1301,2695465),(1302,9445786904819991306397),(1303,77380661348759536823173265),(1304,41875631329831172920331569458331222164),(1305,1531279404817883209),(1306,140754200363189),(1307,3121493),(1308,4612100382582213353492),(1309,1121526065091354820),(1310,633901773896676373164203933900),(1311,140750106255527),(1312,67102393593621030745907350),(1313,208919893876828),(1314,8855464086055177527368),(1315,8412616116498780954676),(1316,8412616117598292582454),(1317,574473093641759578005508784260),(1318,1026937276696404133),(1319,1098981675453816996),(1320,1044962122512515238),(1321,12987079838376688615455),(1322,130870057148278909912268808),(1323,9187519006128649724039),(1324,1098977826827509908),(1325,70730683680981960566825122),(1326,99136086609449551411879944),(1327,136900472651816),(1328,9003042535651304448173),(1329,257520848017045989605989679112),(1330,8855193813449733382184),(1331,99136086640987943144570948),(1332,1080989261941514281),(1333,77077839598069161934553250),(1334,3023201),(1335,279807093712985204193264795680),(1336,279804977834523939713378205728),(1337,99136086627470547662479430),(1338,9408830389920510238877),(1339,2924873),(1340,1031423831812767891),(1341,1148555358832672879),(1342,900799097895395409),(1343,66497856775238581375606917),(1344,6198669025246794457128),(1345,9335097462319832473764),(1346,1121531005711491109),(1347,1531277205324406804),(1348,12986944728738130296861),(1349,117661972242516),(1350,9224227824150620070042),(1351,1153061709319880894),(1352,139654084608112),(1353,6715317457704702353462),(1354,77380107968956423587758224),(1355,8560320698775009263749),(1356,9408965508355497320607),(1357,732891031327367257607480066056),(1358,62870636653085369849487502),(1359,959370086871089300),(1360,9224471039422963835027),(1361,9408979022453182972082),(1362,631420150497886516220074918036),(1363,103669558433004410817028104),(1364,139104933019880),(1365,139654889177175),(1366,7674566190327676371077),(1367,1148555359034204343),(1368,4868332964281059952614886513688712),(1369,3579051200252001648669),(1370,138550679928919),(1371,9372062948129113825311),(1372,103915996954748),(1373,139652338729015),(1374,117661971939383),(1375,1053946228331790493),(1376,4686035998005518393373),(1377,9003038032051945513128),(1378,1711436585461653596),(1379,109413689344135),(1380,1040432131183132807),(1381,1144046262788087982),(1382,66497856833789775383339156),(1383,8781695141208258961583),(1384,126458199531606),(1385,1148557009039884445),(1386,15643401971191922327581),(1387,77379886355818262956343453),(1388,77380144839922724176658589),(1389,1535786853541388356),(1390,9335137997462372106400),(1391,77380144839925472955728031),(1392,118209782243382),(1393,8486358058452854907048),(1394,125358687903844),(1395,1711436585461653564),(1396,139653412601943),(1397,1071983720075149383),(1398,1040455769877504071),(1399,77380661420841874503426226),(1400,3481957),(1401,77379886378340109383893137),(1402,1044935730206638215),(1403,75564874335441879278280861),(1404,140200014921894),(1405,103366240837765),(1406,66497856896837421320347796),(1407,1117021912418426921),(1408,1116972980930379903),(1409,136351656697976),(1410,139654621216888),(1411,139650191532086),(1412,1035937873579024425),(1413,9003029036947452944562),(1414,102767845067537494347546709),(1415,139654889177209),(1416,136351656640599),(1417,136353804181624),(1418,136354877923448),(1419,136353804632184),(1420,8191178623676855869590),(1421,139654621610104),(1422,1044962122310688903),(1423,9445872513900143747260),(1424,126456051720246),(1425,118210252169394),(1426,16644489303),(1427,136351656640615),(1428,136354878374008),(1429,1080989263015518249),(1430,139652204798036),(1431,136353804124215),(1432,124807187701924),(1433,99136086640974748669059080),(1434,124806717800596),(1435,9445881521095975510191),(1436,968374537145360519),(1437,136354877866071),(1438,136354878636152),(1439,1085494519158849702),(1440,73752924623199418436657316),(1441,99135754491495030840434705),(1442,574474002033391393989526339718),(1443,77380661380303427791585442),(1444,1153022121867600032),(1445,77077654900917355112841366),(1446,17047576697),(1447,140200014946454),(1448,77380661366775035649687714),(1449,6494006103054195196039),(1450,13134550210373489336356),(1451,129205435555961),(1452,104465887043719),(1453,14429905059),(1454,8486403092793753395252),(1455,1080973869852729385),(1456,1139539361270186146),(1457,140200014946463),(1458,139650057314356),(1459,1531292598487392285),(1460,1135011022027219100),(1461,77077654900915705845399702),(1462,9445881514498905792678),(1463,9261364533069014925476),(1464,9298185943824139460677),(1465,125355601207437),(1466,1121499673590669476),(1467,134152566751389),(1468,139653412798585),(1469,9371972920119111884869),(1470,139650191573113),(1471,9371972920119112179817),(1472,824257697989820468),(1473,1148554810352263394),(1474,8781695141208057634985),(1475,9408924972110828724393),(1476,9408924972111030050985),(1477,1153022121733382304),(1478,1144032512986611838),(1479,7047444454062500708488),(1480,1098981675319574661),(1481,633901773306308472771840327840),(1482,564567155771003225575670390932),(1483,1878060425221546020),(1484,99136086640987943144554504),(1485,1080994217999442085),(1486,968389381894357087),(1487,1153061709319749822),(1488,1053944579265675409),(1489,1657386792460812336),(1490,1116994974048518160),(1491,100617260621974),(1492,118209782366367),(1493,118209782390943),(1494,9150553433993678077982),(1495,1117018059497611305),(1496,105011816611870),(1497,1080994217999442092),(1498,229254349103124),(1499,194069977014292),(1500,3579091739247865233428),(1501,77078171589914098054824056),(1502,5192928284428571947153069450952824),(1503,41210571034729980558821460444955312248),(1504,140204712845471),(1505,1026918033095172228),(1506,77380587633871627382005948),(1507,343045171853964588254497894858681318686852),(1508,1144034165945630846),(1509,140204712902846),(1510,186931808477204),(1511,53199119357155448965939336),(1513,4462669911486872350414054800638092),(1514,140200014823574),(1515,623996742056093830621481533600),(1516,15385147569556574478372),(1517,1148555359906676919),(1518,100617260703879),(1519,1148557009576886460),(1521,1148557009375576286),(1522,1148557009375445182),(1523,15772074105),(1524,139100503318676),(1525,9298163434072474353694),(1526,1153061709319864501),(1528,141295700902000),(1529,9445881516150925017278),(1530,8781695141208057897161),(1531,9408924972111030313161),(1532,9003002018100078477460),(1533,8228216230858358964254),(1534,1603340298196131876),(1535,99135754568059523376398344),(1536,108312969494662),(1538,17047142521),(1539,1044931881915940873),(1540,77077913330978620133597341),(1541,8892375605650314944687),(1542,1148557009375109293),(1543,981902380337037398),(1544,257520848090832965900827885576),(1545,1148548762098712766),(1546,89466672332408328242364424),(1547,9335169515514481582200),(1548,127005875388591),(1549,9408924973759827640482),(1550,9408924975959656243362),(1551,138553901154391),(1552,9261364528668149719208),(1554,75264044833085625088704680),(1555,38388006895682649101434911),(1556,126459138834519),(1557,119688342092277903713206338),(1558,8228216247351033626654),(1559,8818336396986193051784),(1560,111225787599528250737033264),(1561,9408965499558397796542),(1562,1085496165540438178),(1563,140753260757118),(1564,134153036538019),(1565,1130537659036631188),(1566,70126220933327874010955926),(1567,9297978721614351212598),(1568,15348127970173423058976),(1569,1878069770600489028),(1570,2292179711696774801765023678332960),(1571,66195625320336024197562508),(1572,70126220951332925597876358),(1573,76473782561661418051313829),(1574,77380661420845722727334094),(1576,66498484090639526938181777),(1577,9445881521099398168751),(1578,72845455265533977341075596),(1579,53198639737299335484866695),(1580,37783101282034714451451940),(1581,15053002578593220976646),(1582,196269000269892),(1583,7674638256168252850309),(1584,855784546461147305),(1585,981886983952621719),(1586,1697910392141611040),(1587,515044718053547161499015979150),(1588,138003139248311),(1589,6973432263148254756896),(1590,1153058410181042407),(1591,9003074085041173471396),(1592,139104932995301),(1593,117659019452456),(1594,139104932995303),(1595,619043772456596853526675996818),(1596,5192923328738372621993826374189200),(1597,5192923328738372621992176704028816),(1598,235303877705788),(1600,123706333405224),(1601,104466155495590),(1602,9408924973760431661218),(1603,720662262109577349),(1604,1080995317645303982),(1605,1144031963700273247),(1606,1044961020786016365),(1607,136350716846120),(1608,1697910392141512736),(1609,8855464068462723014696),(1610,37782510954692559136620573),(1611,131404995559591),(1612,140204713033918),(1613,1589824000480419869),(1614,3579091735397427052573),(1615,111225344855152483302244369),(1616,2109620691987628867296612329979912),(1617,279807698175895011507852148768),(1618,824251651279978631),(1620,136350716583976),(1621,126455112196136),(1622,126455112474664),(1623,140203907219615),(1624,12618036868861838041110),(1625,1139514620848177180),(1626,76473782561666368001245357),(1627,76473782561661418051346605),(1628,756693258620698640),(1629,138550679928953),(1630,855787294904549521),(1631,1035923583082487959),(1632,4685909890617405841428),(1633,1589839395522650204),(1634,9445786897123208568977),(1635,140204712829085),(1636,1121527164602982497),(1637,1153058410180960485),(1638,77380661434358717948068013),(1639,77379886378341758651310225),(1640,77380661348778228520837277),(1641,3837377677628094578708),(1642,70729171056982811749900433),(1643,1148555360644874430),(1644,549711270910478344306795102350),(1645,1878091761571397733),(1646,73753108933009770930413745),(1647,1035925232349929606),(1648,4612122919272316141597),(1649,12544240884268099248148),(1650,9224471042172816867506),(1651,4612122919272316133405),(1652,72241508932122967436157078),(1653,12987016787982039638033),(1656,1031427680908943508),(1657,9445881521099398504670),(1660,9445881516149314142367),(1661,9335178530960543547549),(1663,1148544910854791318),(1664,9335097462319832539309),(1665,2924853),(1666,1121499673456427156),(1667,140750240579743),(1668,8191322758108935348359),(1669,4949482416688578056024804088381572),(1670,5132053814589191047197133896974468),(1671,8781695141208259223753),(1674,1387190602873372725),(1676,235303609368632),(1677,1481750805442273336),(1678,8633922999994583105695),(1681,118209647952019),(1683,9003056070092773687460),(1684,72845344589573134576918664),(1686,8892267480221159096456),(1687,1148555360108134590),(1688,1040432131183288470),(1689,117110136520868),(1690,1148554810553671849),(1691,8560329682331811217544),(1692,1067469673342738564),(1693,77077802650529023699435670),(1694,140204444549301),(1695,140204444541157),(1696,196270946582584),(1697,9371954918370355814558),(1698,1531292599292960788),(1700,139102516601013),(1701,125906632220841),(1702,13577880060690827116624),(1705,131957302001805),(1706,614085967227608355171910992020),(1707,1607840598483181641),(1708,9261364524271848161428),(1709,140750240481425),(1710,75564874335441879613825181),(1711,140204713033911),(1713,1080994217999302833),(1714,1693419987928686648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f1a126c61f0499 0x644069861f1412 0xdc61b88a308723 0x241446e89a51275) (w 0x189c425451991fe 0x146628c85c18c4a 0x17043d081670ef9 0xbcc17a82dd0a32)) (q (w 0x17bc2688ce88a33 0xf0c28c87698d1e 0xaec1a28477079e 0x1704482495b8756) (w 0x189c3d04969890e 0x1da428c89690f1a 0x256c21d83cb0782 0xd1415d83710756))) (q (q (w 0x31c1268127126e 0x19402b83910836 0x22c08b81fb03e2 0x64425287110d86) (w 0xbcc14b846b0a2e 0x108c17882f505ca 0x117406d80d30c3e 0x1a0a045c45f08a6)) (q (w 0x170458b40c78b8a 0x187c045899b01b7 0x22e22f845301a6 0x233a093c62111a5) (w 0x93645981fb8c4a 0x22e22f808b08a6 0xc440e3810f0575 0xdc631288b2852f)))) (q (q (q (w 0xe463ca8ce11181 0x11ae3af81670f05 0x11ac0b181650eb9 0x14b42c38a6a88d7) (w 0x225c5d0876c894b 0x226228bc3fd0806 0x1d8228cc40307fe 0x1de400780090026)) (q (w 0x1946328842a8ebb 0x10ea3afc1cf15f1 0x1cfa3b0c5f90c0a 0x62c00047699416) (w 0x1ab60c586ac8003 0x1b3a354c18b0d51 0x62c36846cf8316 0x81e0c582068da3))) (q (q (w 0x219a380c18b0e01 0x11a4269418b8316 0x117c22988be8f07 0x15c0e6820290cf) (w 0x25a622f88aa92b7 0x269605f80c91341 0xae2504c5591a1d 0x156c2934a319242)) (q (w 0x2042535c4eb039e 0x23fa5e3c8b5033e 0xff42eb4bd187fa 0x24007884497c3) (w 0xea25f7c8cb0026 0xddc1ce4c038d5a 0x199c32184a09847 0x16fc64c4c4f8cc6))))) (q (q (q (q (w 0x80c00f81fe8b7f 0x329e3108b7898ff 0x33a6118822f0289 0x2c8a52dc19314b5) (w 0x1c404d4b238c12 0x142a676c05b1742 0x40754cef8362 0x7441c785288003)) (q (w 0x2dac0e38a1281d7 0x1c743414a138576 0xd661ac8c0296d7 0x2baa601c19f18b1) (w 0x18cc45d4aeb837a 0x1594612885508b2 0x8343098a351996 0x23e2612c32d0666))) (q (q (w 0x225c40d86631806 0x158c2b2863b11e2 0x33240588a250aba 0xedc1d885870b16) (w 0x18ee2c485850776 0x18ec67ac4631195 0x33de22f88a88c77 0x20e419683330c76)) (q (w 0x1b6c3a4463b984a 0x189c5ab88548db7 0x9bc40d4c2591ea 0x15042a48cfd91e2) (w 0x18ee31d8c249a1f 0x1422371cbf50dc5 0x16141d885071222 0x188461b49118b12)))) (q (q (q (w 0x309624084d90952 0x33f261bc1bd0a4d 0x23c267ec5530a9a 0xe4a688c77904e6) (w 0xe942854d138076 0x161c293852503de 0x1cfa1d2c5890b0a 0xb142c78637172e)) (q (w 0x15542934d17833e 0x34860cf81ec9a3f 0x3496027845d112d 0x161c29380470a49) (w 0x189c47a4d2b8b12 0x34261c78d089a8f 0xae26a7c62511e9 0x18643314d5181fa))) (q (q (w 0x23d26b0c5850b16 0x239422c8d678c46 0x18bc45d4d698c76 0x18ec4728d691ad7) (w 0x3bc07c86ea8c77 0x122c2c7842e9ad3 0x35b63068662885f 0x35aa6b7c62911f9)) (q (w 0x35b26b5c8e508b2 0x109a6b6c5850b16 0xa3432b4d718902 0x35ce5f784810856) (w 0x1c026bac0fd1215 0x1a3433e4d778b26 0x161c31d8d671af3 0x35b26b3cd6f0b16)))))) (q (q (q (q (q (w 0x32fc15b4d6f8d2a 0x3f415d4cbf856a 0x35f617d84a09af7 0xa3a6bfc37d0739) (w 0x27760cf81ed13ba 0x1fcc28b83ff1a21 0xdba28bc897042e 0x2c45f74d118052)) (q (w 0xe944724d8188c6 0x145c2ec43a59ace 0x1a7447c8bef0b1e 0xedc1d8824f0d2a) (w 0x18343304d838776 0x23e26c2c5850b16 0x109c23b8d8515ce 0xd0445482dd06b6))) (q (q (w 0x18ec44b8d8308be 0x27dc2408cf69b07 0xec41dd8a250b1e 0x117c6be49f7876e) (w 0x23e434a8d6f1b0a 0x2fbc28b84b113ee 0x23f42b188f108c6 0x35e46c0855d0aae)) (q (w 0x161c2c5862511ea 0x16241dd83b70762 0x27de6b388e50c76 0xedc1dd8459181d) (w 0xb1440d4cf78762 0x225c15d8d65039e 0x3f4485883908ae 0xec41db83bb181e)))) (q (q (q (w 0x215431d8d6711ca 0x27dc67b88f50c4e 0x23f469788f09adf 0x33dc47a86211ade) (w 0x27dc31d85870b16 0x35be5fa88969a5f 0x23e41098ab91ac1 0x28940278d209ac3)) (q (w 0x14bc2af8555112e 0x157e1dd83b70762 0x33f40278c3703d5 0xb14139875d049e) (w 0x360447a826f1036 0xeec2c48d6711ca 0x30de2c383b1076e 0x209e28488270a0d))) (q (q (w 0x23d461b86e3112d 0xedc1dd85891b02 0x1d2436585870762 0x1b8e6b388e51a5e) (w 0x225c46c83a51035 0x23d467e8d0f0a9e 0x16246b388e51b02 0x161c1d883b70776)) (q (w 0x23d40e78be6874b 0x16246b388e51b02 0xedc1d883bb0b0e 0x23942c485870a4e) (w 0x1bf415b4c379ace 0x14242fe8d2b03b6 0x79c508819911b2 0xb142c28213037a))))) (q (q (q (q (w 0x16246c088f51036 0x161c1d883b70776 0x23c41d28c370a4e 0x16242c3824f0dc6) (w 0x1b2c6b388e50c76 0x1d721d2cd2f0e92 0xec412782730abe 0x359c47283bb076e)) (q (w 0x158c6c18a248abf 0xeec1db83b10aae 0x245c4aa8d6711ca 0x34bc3a287330e7e) (w 0x14bc68b46e38a5e 0x60c3718d469423 0xafc2af88f104ea 0x1d243658213041a))) (q (q (w 0x30de40d83a51a5e 0x12a425d868311f9 0x22ec3dd84bb887e 0x37c07e80f506ea) (w 0x30dc42a82bb0a5a 0x18ec2c485870b16 0x1cf44898d6711ca 0xdb43754c379a5e)) (q (w 0x22a430d8aa10a1e 0x79c46c81991ae6 0x23e416288f11422 0x326447a868f0d22) (w 0x161c2c58d790cfa 0x16141dd83b70762 0x284640d852f0b12 0x1e74550c0c90231)))) (q (q (q (w 0x116c45486ab0dfa 0x1bac6b489929a1f 0x22a41b6802c9327 0x1e7461280c900de) (w 0x2fbc350851705a6 0xedc1d888f91a1e 0x257439f89170776 0x60c47a8d2f0e8e)) (q (w 0xe946b388e50ab2 0xa437e8118984b 0x236461286150a1e 0x6640cf804b0306) (w 0x157c0f381eb04ea 0x84c10688f5058a 0x206c29785890b0a 0x255448b81bd1422))) (q (q (w 0x34bc3a486cb0e7e 0x30dc0ec8993049e 0x18ec1d28d6711ca 0x9d40c186e28dfb) (w 0x84c106855d11e2 0x22a2371cd6711ca 0xb8c6b9879d019a 0x3264148869111f2)) (q (w 0x46447e80b70cfa 0xec42c3858b0c5a 0x255435a83bb076e 0xb140f3873f122e) (w 0x1d24365852f11ea 0x10c01c82750306 0xb1442a81db0abe 0x6f437188f50dfa))))))) (q (q (q (q (q (q (w 0x834127881b186e 0x1d24365863b0426 0x351a2afc3a51a5e 0x23941d2855f0aca) (w 0x3e41c946fd9ace 0x215415d852d01fa 0x157c2b381f50dfa 0x16241db8587074a)) (q (w 0xe966b388e50c76 0xad40e786e31a9d 0x242c07e88bb04ee 0x20e431d8d6711ca) (w 0xdd425d455f874a 0x22ec3dd855f0a4a 0x242c06f80fd01ea 0x18ec2c485870b16))) (q (q (w 0x1cf44898d6711ca 0x12ee1d288391a5e 0x2c021803f19b1 0x1ce03984e88abf) (w 0x115431dc9f71175 0x3c406081188dfb 0x6cc13a83510306 0x24442aa850f0ab6)) (q (w 0xd5c1ad88d90c3a 0x145c1d0839d0096 0x83421186fd1196 0x16242c282130fe6) (w 0x1bdc1d2883906ea 0x23d467e8d2f0e8e 0xe1444b843d19ee 0x145e6b388e50c76)))) (q (q (q (w 0x145c37ec4531151 0xe3c31d45178c76 0x145e6b388e50a2e 0x7ac0c18d250ef1) (w 0x10c01c8aff0232 0x76c297881b0dc6 0x14b429281bd03ea 0x93c2c482130b0e)) (q (w 0x12ec28b8d6711ca 0x1b2c1d2883901a6 0x2ae231dcd2f0e92 0x19a239ec2dd1252) (w 0x358434c86190942 0xeec1d8858b11f2 0x1cfc4aa8a270b0a 0x2dc31d88a91a5e))) (q (q (w 0xe9441c80cb0f3a 0x84c065879d0e7a 0x20e4697873f122e 0x18ee31d88a9074a) (w 0x18ec08c83370539 0x1b8c57f81e70332 0x10c01c852f1036 0x14940de81f503b6)) (q (w 0x20e43a486cb0a5a 0x161c1d28d2f0976 0x239412785890426 0x142219bc5171ace) (w 0x85c10988d912ca 0x2e1210bc5890b0a 0xad21d2c5890b0e 0x187410b44bb84ee))))) (q (q (q (q (w 0x3dc08c421791b2 0x161c2c583488a2f 0x18ee08282ba8693 0xad2371cd8511f1) (w 0xd6c181473d8bfa 0x11dc24086e28607 0x1fce05f86ea8dc7 0x1cb2494c4871889)) (q (w 0x36046b546d18da2 0x16241dd83b70762 0x310c38b472d8b0e 0x117c23184a092cb) (w 0x161433083bb0762 0x35b417d860d0b16 0x2b6c51946618d2a 0x117c45486e306b6))) (q (q (w 0x1574478858f0a5e 0x23e43968563112e 0x158e396863d0cc2 0x35aa330c2f30f39) (w 0x259426c45638ac6 0x158c67a46e386b6 0x18ee189863a8ac7 0x158c46c85571ad5)) (q (w 0x12c426c45638e5a 0x28dc519472d87fa 0x1041ca49658ca6 0x85e10b881a93ef) (w 0x28462b1862111e9 0x2ae61ad847d084d 0x2e1610381c10d51 0x1952612c6150cd1)))) (q (q (q (w 0xc4c1a24c3785be 0x161c2c58bda988b 0x33d62b18d4e97b7 0x33d445d86910691) (w 0xd264658a1111fa 0x23d42a98547042d 0x1de210bc52f0ac6 0x24c2465c4e107fe)) (q (w 0xfc15b8993190e 0x56c0ab82bb011e 0xeec1db831301ea 0x1a5c47c499382e6) (w 0x33f602f8aa099ef 0x464229802106dd 0x60c4654d0f8762 0x115c44b8d0f02be))) (q (q (w 0x6640cf88d90a1e 0x2574148828f016e 0x18dc3a487470d6a 0x158c47a85890b0a) (w 0x17f467a88bb0692 0x3f448582b71072 0xa4640d8cf51176 0x57c0b386610679)) (q (w 0x33da330c349066e 0x23c445485f10902 0x13841f8840308a6 0x16142c3866109ba) (w 0x1eea330c349066e 0x2a2434184cd02c6 0x22a4508879d11fa 0x60c19e845305e6)))))) (q (q (q (q (q (w 0x1d1c4ae86610ef2 0xcdc2c3858b0c6e 0x22ec1a4856311ea 0x35d45f3466199ea) (w 0x19823bcc56311ea 0x35d42b1881b15fe 0x22ea330ccf51176 0x23d23bcccf50ef2)) (q (w 0x1de63bc856316ae 0xd6c478855511b1 0x149c1ba839f14ba 0x6f40e188e50a5a) (w 0x70e1a485890b0e 0x57c0bd8a890f39 0x1de45f348cb8692 0x351a3bcc56311ea))) (q (q (w 0x2d5c1484a118ac6 0x206c1628a1110aa 0x158c47a87791072 0x1de650888548523) (w 0x188c47e8cff11c9 0x28462b188f50c42 0x158c47a8cf797ce 0x3f45f342918522)) (q (w 0x33d445d82911a1f 0x3192148c56311ea 0x2bfc3dd863702c6 0x188447e83150636) (w 0x32c454879d0906 0xd242b188f501a6 0x2152330c6611036 0x6e40e1861d1336)))) (q (q (q (w 0x464025801f03d2 0x1b2c37b895d1196 0x83431b87490e8e 0xb7414e81991036) (w 0x198422b88970522 0x158c47a8cf51176 0x23d45a78b4c8387 0x70c37e420d8ac6)) (q (w 0x158c40d820d15fe 0x23d467b8cf51176 0x158c47a8d0f0ac6 0xcf20e1ccf51176) (w 0x1d1c4ae88cb16ae 0xa4416e83370c6e 0x23d40e18839058a 0x309447c41c38ac6))) (q (q (w 0x162c3ce84a105c6 0x135c2c283bb0762 0x2f9a106c2dd0692 0x1bf42b188f50386) (w 0x284467a88bb1036 0x343c2b188f517ce 0x33d445d856311ea 0xa461ad8a0a8387)) (q (w 0x1fca1ddc4b911f9 0xeec3dd458b8192 0x12a41a48bdb1326 0x1aa20e1c1c30ef2) (w 0x256c5f343bb817a 0x158c47a83370b16 0x22ea2c5c1c30a5e 0x35bc472466199ea))))) (q (q (q (q (w 0x16242c3853d0aa6 0x70c297856311ea 0x19420885ee8dfb 0x162c2a6811911e2) (w 0x161c0bd8457112e 0xcdc2c283b70762 0xd2426b856311ea 0x1bf440d81c30a5e)) (q (w 0xb0451c88f88763 0x83405d88550c2a 0x236441c83a51222 0x14ec2a3821711ca) (w 0x1e742418457112e 0x198437e881b0762 0x23d421181c30a5e 0x225a106c3490ac6))) (q (q (w 0x6ac5fa88d90a8e 0x17c63f820503be 0x3ec078881b0dd6 0x33d445d86fd01fa) (w 0x16241098587041a 0x14bc2b188f5066e 0x114c33041c38386 0x175a0e1c1c31152)) (q (w 0x1e320efc3d907ae 0x2f2a106c7a5169e 0x174c47742138636 0xb0608e8152842f) (w 0xcde60482f7168d 0x2e5217ec2fd1729 0xd260bd80cb05e6 0xd1a180c0cb0601)))) (q (q (q (w 0x81a1d2c2f50d32 0x76429441c5838a 0xc440c982188763 0x70c15b82b90616) (w 0xf5e0c383a4876f 0x102a1ecc3130681 0x81a205c5550b6e 0x1bfa2b1c25304a2)) (q (w 0xa3a2c2c48908fa 0x8343c5458785be 0x240c0bd8ad8841b 0x70c40187a510ba) (w 0x56c1f686828b13 0x17be03c81448b17 0x213c330c3151795 0x1bf618a8b9e8dd7))) (q (q (w 0x1de60ca81930569 0x1e7627585b71a3d 0xe7a3ddc3150cfd 0x242a3f9c37f009a) (w 0x209240dc31301ea 0x210434488410dfa 0x20e62aa85068dfb 0x70c0c38aa50681)) (q (w 0x20e6275883890ab 0x86244bc1c3121d 0x70c48f42198386 0x22ee0e189369153) (w 0x21823ebc1c30fad 0x70c51648618386 0xbbe0e182ee9197 0x27ba175c1c305d5)))))))) (q (q (q (q (q (q (q (w 0x70c38848d98386 0x23960e18abe8e23 0x2b7a478c1c315ad 0x70c15948f58386) (w 0x23e60e1899c8567 0x1cc238ec1c30e39 0x70c0bb47318386 0x23f60e18b6082ef)) (q (w 0x2d2a487c1c313e9 0x70c50249118386 0xc7e0e1831e923f 0x2e4a004c1c30011) (w 0x70c57949378386 0x264e0e18a2e92b7 0x2e824cbc1c3132d 0x70c007499d8386))) (q (q (w 0x4e0e18012801f 0x306a4f7c1c31839 0x70c3f549f58386 0x177e0e185de8fd7) (w 0x30d2391c1c30e45 0x70c3f14a058386 0xbfe0e182fe8fc7 0x2b72508c1c31909)) (q (w 0x70c4324a2d8386 0x28be0e18ad890cb 0x3312552c1c319a9 0x70c6684abf8386) (w 0x1f9e0e187e695af 0x333a56cc1c319b9 0x70c4924add8386 0x21be0e1886e924b)))) (q (q (q (w 0x218a361c1c30d85 0x70c68e48638386 0x11fe0e1847e95bf 0x33b2579c1c316d5) (w 0x70c52d4aff8386 0x16fe0e185be94b7 0x138a0e1c1c31425 0x3d408c4a1382ce)) (q (w 0x61405380009697 0x29e388829c8003 0x9dc18a8b49197d 0x5ec0c38796969b) (w 0x2d8634f82b296af 0x2e9a5b5c0091051 0x18745bb4b9381ea 0x2e862db8524972b))) (q (q (w 0xa725d3caf90fed 0x30e449b4bdb85ea 0x1bf637e883e926f 0x2f9e00480130fed) (w 0x24009800f1015 0x30260d380a697eb 0x225a60dc2770ebd 0xd141a38c1d85e2)) (q (w 0x30d644b8340984b 0x309412b82610e22 0xd1c17b8896984b 0x17ac6ae4c65868a) (w 0x2f5c12b82610d86 0x2daa642c16f0636 0x225a5b5c013001e 0x33161a0834704c2))))) (q (q (q (q (w 0x15b40d285990a11 0x334605d8b56999f 0x1c0068193174d 0x19fa5d3c011032a) (w 0x3d419389530c06 0x1f5c13c86c292a7 0xbd461c829d0542 0xbfc4c247d78c32)) (q (w 0x24009870299ab 0x33b6361834499bb 0xbe41748cf5912e 0x335267bc689198a) (w 0x186417a8c390d12 0x259e0b9896699ab 0x1252687c1a50409 0x1b0c4cb8d4b0c8a))) (q (q (w 0xe944b882570ed6 0x1b0a1d2c61905ea 0x12561a383410616 0xba447e86c31715) (w 0x5540ad4971892a 0xb20aac0f30112 0x156c6934b8b80de 0x6540c882a29a2f)) (q (w 0x3476441815a8547 0x13e2194c329018d 0x6a468b4d1f8b1e 0x1e1417e4d258c3a) (w 0x1c74175898685fb 0xbdc67a4785864a 0x1a444c3ccc505ce 0x263e07c898e99eb)))) (q (q (q (w 0x349e05f80c91089 0x34ae12c82650431 0x862697cba710c9 0x5140a08075023a) (w 0x1de467a4d4785de 0x19844034cf5862a 0x6841db4d4f9042 0xc7410c4d5d853a)) (q (w 0x2f4000431d8646 0x9bc2df833e8003 0xfa42694323862a 0x70a547cb9f151e) (w 0x3c00a41c38e3a 0x13d200ac0090026 0x9fc6984d618332 0xc5413083449acf))) (q (q (w 0x9942f64d698d22 0x33726b5c5610b6e 0x3c5f34cdd801e 0x2f4e05f8bd297cf) (w 0x1e926b6c30b0431 0x12f447e4d6f8906 0x9dc6984d73892a 0xbbc57e82189aeb)) (q (w 0x35f6303895895fb 0x25626c0c5671a62 0xad26c1c80b0ace 0x1a641d24d85839e) (w 0x361e16d8218874b 0x462695cd2b0405 0x22ea6c4c05701e6 0x341c1a38d8b84c2)))))) (q (q (q (q (q (w 0xba436181769a0f 0x5de34c8d0705f2 0xe926b6c3111ad9 0x7f21d2c6191872) (w 0xd620e4c1c900ae 0x360c38f435986ba 0x156c100435d86aa 0x2b2c5354d8383a2)) (q (w 0x9f46954d8d90be 0x73c6c08d31074e 0x1a7c5174d2b8aea 0xc7452082188d3f) (w 0x65469887ec9b03 0x31ee47e8c7a9b1f 0x23c46c8c25711c9 0x36560bd8d93892a))) (q (q (w 0x122c32cc2e30cb1 0x28043fd4b6796ce 0x14a26cbc1910f96 0x36662b28b45968a) (w 0xb26cdcacb0a4d 0x175a016c50b03e6 0x21f448841f394da 0x20d4345883a94db)) (q (w 0x9dc309866a9b3b 0x28cc51b8ac48cd7 0x367e0b187be946f 0x368613b8a59076d) (w 0x2be443e81c71811 0x9dc05b8907169e 0x368e50e87109813 0x9dc60486130542)))) (q (q (q (w 0x1a346ca4c09816e 0x18bc41a4da59082 0x29c26d4c75f1b4f 0x2d741a2883302be) (w 0x25bc2b2856f1076 0x18fc4c884650d86 0x120c6d485fd04fa 0x36943c584631062)) (q (w 0x20f442083150d1a 0x2dc6cb862b1812 0x12a453d496f8c4a 0x2d76317880a94e3) (w 0x189417980d510f9 0x357613b8d5c9813 0x357406289831341 0x189417980d51812))) (q (q (w 0x32c33540c584ee 0x2b46ae40c5818a 0x73410c89a105b6 0x69c6b682b5038e) (w 0x266c14e85f70342 0x289c38687571486 0x9dc5f489050916 0x33c4d0466b8ff6)) (q (w 0x1e8433580a901f2 0x2d3c4ca466b8c4a 0x3182335c6250cd6 0x341452c87111ada) (w 0x368a604c61304ee 0x4346044c6184ee 0x4341514c098cd6 0xa8e33586131812))))) (q (q (q (q (w 0x31841db81a116e9 0x19ac15182b90326 0x3164b78277018a 0x9946958d130405) (w 0x92456583e50432 0xaec2b2892112b2 0xa8e15c827d0c0e 0x369a335c5fd1b51)) (q (w 0x1a34335863f0aca 0x31441e862b1082 0x159431f40c58c4a 0x3b407989a08cd7) (w 0x2dd62dd852692df 0x21d2604c0571341 0x2843be4d2b898e 0x368e0628b249abb))) (q (q (w 0x36962ca856d0a11 0xdba541ca830431 0x2cc45414da98792 0x81411c890f0d6e) (w 0x5fc19e42398402 0x2a0e2318da28d6f 0x2172598cac510ad 0x1d5c598862b1a6a)) (q (w 0x21342408a330e1a 0x184c062885b108e 0xf6a541ca831b46 0x2a0a598c5650b8a) (w 0x1a6c2d64a838c66 0x142411783cb0c7e 0x184c6788b350a1a 0x2c8259ac1a90ade)))) (q (q (q (w 0x33c3fb80571b06 0x213c0d48415166a 0x2cd669c85089643 0x368c54186331641) (w 0xbac14e4a83818a 0x11945414b218196 0x1b0c1a34a839b46 0x30e414f811304f2)) (q (w 0x2f6c30982f50d2a 0x13dc53b8a7297b7 0x15945544a7786fa 0xff453b88511b07) (w 0x211c524884d10ae 0x253e4a784630c26 0x1d0e3a989ad0e85 0x1d4e28185ab07a5))) (q (q (w 0x253a53bcc5d09ed 0x2a0c5ed81990c66 0x28ca4a7c0c51b46 0x18cc4274bdb92ae) (w 0x253e062894f18bb 0x8e60d489bd0471 0x17c02b83551a19 0x15bc0d484150472)) (q (w 0x368c3098423129e 0x253e6d184651506 0x143428480291a71 0x9e40d082189507) (w 0x23b2686c2a1053a 0x16446bb4d398d1a 0x253c062892a9aef 0x366400181ba818b))))))) (q (q (q (q (q (q (w 0x17e41008203043e 0x253e56d84268377 0x253a525ca4b0405 0x18344dc494f8b1e) (w 0x2b6e1b788d89373 0x1f5a6d1c17d1b25 0x355a3ebcc250226 0x15c1aa4dab88ee)) (q (w 0x15b411c8da500be 0x34aa11cc1a9082a 0x11a42504415899e 0x34ae0e782a28adb) (w 0x36960ad88830d05 0x35826d6c1cf1b31 0x34ac4764d618e4a 0x10f4315862f1006))) (q (q (w 0xaec33989209a57 0xd426d7c1cf1a62 0x15946d74db1958e 0xf2c02f89f09b67) (w 0x233c34881e48797 0x18ac46949f18c4a 0x27c64f8869d0d1a 0x1e824a7c35b129d)) (q (w 0x1fec16e82e3190a 0x159c2334c85920a 0x10f4211887d18fe 0x9f436181cf09ae) (w 0x241c50d80db0ebe 0x18943fd843d0c56 0x321432b49f193e2 0x2dc215870d0eae)))) (q (q (q (w 0x10f426b81731aaa 0x321648284810846 0x79450d8cff01b5 0x1b3a4f8c43d13e2) (w 0x320a0b4c1690d82 0x2722360c6c30666 0x34ac0e786c118fe 0x1594346880310ba)) (q (w 0x18ac31786331a72 0xc8452046c193e2 0x8bc6b58b3a8643 0xd1c1a281e5112e) (w 0x9bc31287fb030e 0x27266ca87a08d9f 0x1fec316894310b2 0x28541ff895e93e3))) (q (q (w 0x5ec0c187a10efa 0x271406d495f82be 0x26343df84b312be 0x233c24089f1120e) (w 0x9bc312843d0d9e 0x29060b98c448d9f 0x29043df8ac11391 0x286a520cb110ff6)) (q (w 0x290448380db063e 0x1b3c44d8069127e 0xc7e312843d04de 0x13063af84c10b99) (w 0x12543d082dd0eb5 0x1b3e48287fb1b46 0x98419685eb0cfd 0x61c36780da8eb7))))) (q (q (q (q (w 0x189406286c1087a 0x290607a8c848d9f 0x1f4c4af8d930f41 0x1fec52087bf0966) (w 0x24144f889070902 0x10ac4ab84d893e3 0x233c4f880da92af 0x241418f843d0d9e)) (q (w 0x1b3e31280c50d82 0x1efc25987d31391 0x36c0f287fb1482 0x10f418f86cf127e) (w 0x189448286c1018a 0x1d6c13e84c0863f 0x18fa260c5eb0cfa 0x1d6e2b786cf8c1e))) (q (q (w 0x21424e4c0ef0571 0x290631789f18c66 0x73c6d68b1d0375 0x159433581bb8bf2) (w 0x183c3354b1d8eb6 0x31fe23188c6988b 0x31fc58e8399127d 0xa14312843d0c5e)) (q (w 0x3312642c9f118ff 0x10ba662c17b11ca 0x33143cb842f8176 0x234c3458b31119a) (w 0x118c3f2884d0c5a 0x19ac2fc835b18fe 0x18bc312893f190a 0x31fe18f86c1018a)))) (q (q (q (w 0x2712642c481129d 0x17f4476818d021e 0x2c7447389910c56 0x1a2c42e4d2b887a) (w 0x23941a34d9390a2 0x18cc6c94da382f6 0xa141cc8d2b0c56 0x18cc42b4db5990a)) (q (w 0x3141428d2b1b6a 0x32141cc831f0d82 0x2852695c62f18fe 0x331232cc4810cb2) (w 0x291432c87910fb2 0x18ac44f868b1662 0x1194449866b0bf2 0x322232cc62f09de))) (q (q (w 0x2be43dd83fb038e 0x1962522c5fd0bee 0x1b040628c7f1a56 0x64c0ff4659863e) (w 0xe9c10141ff8322 0x29121d3c1cf12b2 0x291631f85fd0ebe 0x1d6c2328b1d1851)) (q (w 0x2312598c285087a 0x2cc462e4c2988c6 0x1b0418f8659018a 0x196618f86c10eb6) (w 0xa1421e8b1d183d 0x5ec4c34b3188ca 0x19645988ab4930f 0xc7e18f86c1018a)))))) (q (q (q (q (q (w 0x1efa32cc62b1295 0x61c0bb8cf7156e 0x189418f88cf0ff6 0x1fec0b98cf682ef) (w 0x12cc25887bf120e 0x5de312831f02ee 0x79255bc3930a59 0x1fec18f818719ee)) (q (w 0x35f2598c625119e 0x10fc2b3875f06ea 0x244c44d8a1b01b6 0x2854241870512be) (w 0x7944c38cf70f42 0x1fec18f80c5087a 0x2cc40bb86250d82 0x16746b58a1a8e0b))) (q (q (w 0x18943fd88590386 0x136c20188ff03ca 0x120c3be89550e2e 0x1e840af8183142a) (w 0x1fec42c8d951ae6 0x22ec67641c38c4a 0x5cc68382f905d2 0x70c07387bf05d3)) (q (w 0x5dc598870501be 0x1b043fd831f018a 0x198448341778c4a 0xc7e05d87a48387) (w 0x43c1f489b30b99 0x219433086410cfa 0x214447687ed062a 0x18ac31f85730c5e)))) (q (q (q (w 0x18cc360860d0cd6 0x232c6c583408e0b 0x8ec4cb495f82de 0x231c66588c49663) (w 0x1e6c665879898bb 0x67c36c842a98ff 0x322623287908db3 0x334a662c0410725)) (q (w 0x11944234cd3833e 0x341e5ed84d899db 0x2d0a599c04f1665 0x15a446a4d2b87fe) (w 0x67c4d74d6b8aba 0x35ce3578896935f 0xbec4a04d7d8cfe 0x225c11289629b17))) (q (q (w 0x11941a087d9113e 0x322417d89cb02f6 0x178c4f74c898c1a 0x30d60bd8c348bc7) (w 0x23845bd819f14ed 0x23b253bc3990aae 0x11dc53b8db58c5e 0x5ec1a0823b132e)) (q (w 0x200c3d282fb1396 0x18fc05d8c891046 0x355c43649978c1a 0x258c4a0858d08ee) (w 0x171433e4a7786b6 0x1e1c6abc8fd112e 0x190417c82fb0f36 0x272c11287529b6f))))) (q (q (q (q (w 0x205c3c4868b1b73 0x31fa6ddc60d12c6 0x36ec53b8d6b1b72 0x30d26dcc60d12c6) (w 0x13bc2ab8c7f0fda 0x36dc4b18db90b46 0x272a61ac60d0c7e 0x31fe2bc87990bce)) (q (w 0x225c008819518ed 0x19040bd84910682 0x11a45cf4c779282 0x31dc3c384a1112e) (w 0x250463f86af09f6 0x183431f89630a06 0x13c52e44fb88c6 0x265c3178c348f0f))) (q (q (w 0x265e38280bb1912 0x11a415f87bb19d9 0x140c4a084a110d2 0x355a63bc6410c1a) (w 0x155c4488c7705f2 0x118c306863f1126 0x31de32084650fb2 0x11a433d85db1899)) (q (w 0x140c4a084a1076a 0x176e320860d12c6 0x1c3c35a862f18ed 0x24fc406889f142a) (w 0x4cc31a842308ca 0x2dec4d74c779912 0x36d41cc855711c2 0x183431f8c771046)))) (q (q (q (w 0x29dc31986ea935f 0x29dc3198d4e94ef 0x176c250855708d2 0x193c21185031282) (w 0x1fa46ab4a778c1a 0x1fa617c864111aa 0x12a41a2815f09b5 0xff433e8b9f047e)) (q (w 0x1fb447388fd112e 0x25543f487170aae 0x35ac62e8a150906 0xbe4320860d0c7e) (w 0x205c3e38d568fd3 0x29dc17c87e919a6 0x183431f8c350266 0x15e23f4c64108c6))) (q (q (w 0x272c27d85e709de 0x18fc4b185db0266 0x1fa227dc4630c1a 0x265c63b89af0c5e) (w 0x21b22edc62b0e0a 0xfa45cf45e7935a 0x1c523f4c6410cfa 0xd6c3a1471588ca)) (q (w 0x341427e897a8e87 0x1d0c470860d053a 0x183431f862b1082 0x1d0e17a82d889fb) (w 0x24dc16c44fd89fa 0x9e451447ed8c1a 0x30e43b582190c8a 0xd1c11d87ed05b2))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c306863f0682 0x1c1438a84fd0226 0x18cc37e42d98bb6 0x12840898469053a) (w 0x89411589cb068e 0x13ec2ab868b0ea6 0x10f44b185031282 0x118c336860d0c9e)) (q (w 0x13ee21189b908ca 0x13f633e85c51b4d 0xbd43e588fd112e 0xb6432084fb05f2) (w 0xb6634a85db0e0a 0x32fa1acc34b06b1 0xaea27dc2b5147e 0x89444b45db848a))) (q (q (w 0x5ec4e589630682 0x9142e646fd85f6 0x1c562ce88968e0b 0xb64297860d1551) (w 0x1acc2ce871c85b3 0x1d4e232880c8e87 0x1fb6359871512c5 0x21d240bc0870431)) (q (w 0x258c4a083cf08d2 0x32643f485c511fa 0x1fec3578897173e 0x5cc1ec46af8c2a) (w 0x21b63e987a087b3 0x2a3c19f846918f1 0x5cc0c186b311fa 0x34bc33083150fde)))) (q (q (q (w 0x18cc42c862b120e 0x5dc47487fb087a 0x235626b82d90c4a 0x265249bc1d91341) (w 0x18940c387fb10ca 0x1894467863310b2 0x2a8246ac2d911aa 0x16408c497b80c2)) (q (w 0x189432c88d4932f 0x1c542f648d58c9e 0x1c5650885b70d66 0x12cc4aa84031881) (w 0x2854241877d135b 0x1e840af81830f7e 0x207c4c38cf705d2 0x1fec38a88ff175e))) (q (q (w 0xba616c86af0a5e 0xba467b8187119d 0x1c5447f8baf103e 0x18ac4a589070d5e) (w 0x1fec46a852f0c9e 0x23fa174c2d911d2 0x270a4d7c8dd0a86 0xf3c40f85ab00d2)) (q (w 0x1abc4b188ff175e 0x18ac48389470fd6 0x226c17a87fb0a5e 0x28a602c89a08d5f) (w 0x28fe1b281b30a19 0x235432786590d5d 0xba441e898111d2 0x6a4541465985b2))))) (q (q (q (q (w 0x207c46e84eb19e2 0xe6429785510a86 0x1a5c38a89948d5f 0xbd432c86af11fe) (w 0x23a41748981107a 0x14bc16c84230ff6 0x10142fa42d991aa 0x190c502836308fe)) (q (w 0x13a2174c5090a0e 0x2cac6494363858a 0x11fe5af880c880b 0x17d64de86c30405) (w 0x2c7c3e285ff05d1 0xb62174c5950c2a 0x171464c42d98c4a 0x1abe2e285268cb3))) (q (q (w 0xd961b281ab1a2d 0x12f211fc23f0b99 0xb6238ac17301ea 0x366c29442d98c5e) (w 0xbe444b865891ab 0x185446e465991fa 0xba62b582e89303 0x4c004800f0e3d)) (q (w 0x17b42dd88fc8ad7 0x17b63e28a048b77 0x1abe10c8a5b0d5d 0x26f62db85b91791) (w 0x51408f807910e9 0x1845144a778282 0x209c10f85089453 0x190c2488668951f)))) (q (q (q (w 0x191460582189553 0x15546374b2b8bfe 0xc7618e88609793 0x2e6261ac1790231) (w 0x17145674a2b9456 0x3d468e8a989883 0x66c1474327864e 0x29fe0648a7e9533)) (q (w 0x108262ec46f0261 0x512059c0b308e2 0x92c55b4471934a 0x140a046c08d010e) (w 0x9dc4df424b8c1a 0x259e09989668a07 0x28fa4dfc18119e9 0xcb456c4a3f8c3a))) (q (q (w 0xd2e1a5835e865b 0x1a7a181c54b0605 0x1a3c4e241818302 0x1a7e1548d2e86bf) (w 0x29124e2c5511665 0x30e46864a458d1a 0x2b660038afe956f 0x55242ac69110a9)) (q (w 0x1a2437e41558016 0xe9e2b383a68dfb 0x23257fc5811aed 0xc6c19b408d8486) (w 0x6ee2b281ba866f 0x8e21d2c2f50749 0x60c56c42398c2a 0x5561da815495b3)))))) (q (q (q (q (q (w 0x1f5a19bc68f066d 0x183c0dd47d78d12 0x2cce1ad842c8377 0x31be3318d63068d) (w 0x7aa63bc6030579 0x2f144b1439b8736 0x16d636885b492c7 0x7b208fc11f02ad)) (q (w 0x296453646d19456 0x28ae3fd82770a06 0x20aa536c0bb0f19 0x4f25e2c7910176) (w 0x1b9c23f4c798236 0x153c477447f96be 0x181c15b46e79032 0x181c13e86ae96bf))) (q (q (w 0x1abe0e7871d056a 0x21a263fc2491b19 0x125c66e4c89933e 0x7cc2704c93891a) (w 0x32fe18a87e883e7 0xae2669c6591281 0x86267ac1950326 0x33d418e4cf783aa)) (q (w 0x1bc06b8144863b 0x216042815a9a1b 0xd1a68bc3dd0141 0xa8a598c3411662) (w 0x73c2898db31b1e 0x36b402289588547 0x125c43a4d1d8aca 0x8ec10c4d2f891a)))) (q (q (q (w 0xd541a889589a9f 0x34de0d18d369aaf 0xaf263fcc7f14d5 0x4c1a74d6384fa) (w 0xdb41b383bd001e 0x35ae02282ba86cf 0x32466b283fd1921 0xa8e2b282a30c7d)) (q (w 0x29a444c85451121 0xeac1d784d294d3 0x351e0b68d469aef 0x1226b3c0ef1acd) (w 0x363e1c6852d07da 0x30226cdc07f0139 0x35b44304c0980be 0x36d622f81e49b5b))) (q (q (w 0x1b4a6dbc6151791 0x55a369c2d91b6a 0x32fc06d4db5882a 0x10f432c8db98fb6) (w 0x19643f64dbb8ff6 0x36f60b98a2c8fdb 0x224a6dfc0b71911 0x215a6e0c77507fe)) (q (w 0xa5c4b84dc38c4e 0xbe444b85be852f 0x225c2ce83d28b7f 0xafc27443d38b7e) (w 0x33e618d8cf89b8b 0xd4a6e3c6271099 0x61c51643bd877a 0x372e05b87fc9b93))))) (q (q (q (q (w 0x23f26e6c04102b5 0x8b46334dcf84ba 0x97c10c4c67813e 0xc6c0b9834284bf) (w 0x374e0ec82b49ba3 0x2a9261ccc390f95 0x14408c4dd58416 0xc4c6ea88609baf)) (q (w 0x142c275857c9bab 0xd5c2c681990a1e 0x13c5a185d903da 0x85a6ecc39904aa) (w 0x18da10bc5810b06 0x153442344a7894e 0x14ec44f458190ae 0xc2c641453b91da))) (q (q (w 0x106453a4ddb8bea 0x3776314880294eb 0x12ea546c30b1519 0x18c447444bb839e) (w 0x378622f8a1a9bbf 0x177a6f1c62f118d 0x36ec0f243d387a6 0x252a6ddcde10c4a)) (q (w 0x36ec31586250c9e 0xf942e64dbb88be 0x37961ad8c429bc3 0x22e26f3c46d093d) (w 0x238c47788950a56 0x14ae40c885311f6 0x302c2928a210431 0x19f42ff86470c92)))) (q (q (q (w 0xc5434785b71422 0x22543e488d69443 0x23bc373854d0a82 0x1fc42978a210a9b) (w 0x1f2622b88b88dcf 0x19841a182dd11ed 0x1ddc25f86910312 0xc541fe84011192)) (q (w 0x6243e488948313 0x1ccc5d18217049e 0x18dc39f8745122e 0x23ec47186e711de) (w 0x22520c4c8531172 0x2e2450488190aa6 0xd8a10bc54d0b6e 0x2d3c41b454d99fe))) (q (q (w 0xcfa2a6c0fd0a9a 0x1a3c50887ef0e22 0x15343f883150312 0x214c45c88fb11c6) (w 0x1dde5a788fa8dcf 0x235c0cf8d4117f9 0x1fc40c48a210aaa 0x22e447d88e30a9a)) (q (w 0x266431f47c990a6 0x22560e785651b66 0x22e2477c0fd169d 0xd6c14948f788b2) (w 0x1dda149c19f0a96 0x6223bbc8b901fa 0x20dc3e48819170e 0x235c27582170eee))))))) (q (q (q (q (q (q (w 0x238c47b88f30a9a 0x85e42988b911f6 0x1fc40c485611441 0x214c45c88fb0a9a) (w 0x206447188f711e6 0x62647b88f30f92 0x15042a485470a55 0x85e10b88f711e6)) (q (w 0x85c0c486e7106d 0x27020c4c8f711e6 0x188c4794217888a 0x62645c818908b2) (w 0x2f62222c1cf06c5 0x1884479452b833e 0xd6c217454d88b2 0x22e42a68188885f))) (q (q (w 0x15360df8b848313 0xe4a373c55117c1 0xae42dc844b158e 0xd123bbc5270a52) (w 0x28123e4c2030c7a 0x90437947f185ca 0x13e62a284f88de7 0x199a216ca470859)) (q (w 0x20ba2cec59d05f2 0x25f240cc82d05b2 0x230a41bc8bf05b2 0x118c45f48538c42) (w 0x238e22d88ac91af 0x23de3f082d90fb9 0x188c4618cd3116d 0x64c67b48fb8c42)))) (q (q (q (w 0x22fa4ccc4eb0a5a 0x13fa504c2d910a6 0x22fa27fcc0f05b2 0x22b247dc2d911f6) (w 0x1cf447d84631516 0x115463d83110de6 0x1a646e489710fce 0x23da34cc18708c6)) (q (w 0x1a6622d869916b6 0x61c34f84631411 0x1a6424986d31142 0x124e22a81870d3e) (w 0x1a664588629114d 0x29d2369c6270ff5 0x14dc6bf473d891e 0xe5e22583968fcf))) (q (q (w 0x23de2e183890a49 0x23ee15c827d0d85 0x9d2504c2f91175 0x1e72523c20b0422) (w 0x2a6253ac40b008e 0x59c48c4a9985c2 0x9fc08080b4970b 0x10046ec4b87883e)) (q (w 0x1c740868a588803 0x2e2613b82b50572 0x140452c871d16a1 0x9dc0ec81d50a36) (w 0x2e8e31788a696a3 0x2e244ef863f16a2 0x277e33786130fba 0x2d4608781131b41))))) (q (q (q (q (w 0x1c4234cc9df0d31 0x29646828d6d0e6a 0x184c34c82770fba 0x434564850093bf) (w 0x1a6613b869913be 0x18fa4efc5570a19 0x146c33e49db93b6 0x2f5428dc603055a)) (q (w 0x44469b873a9713 0xa8c6b386af01f2 0x1a643ee85650376 0x6ee23284591162) (w 0x163c2e98b970e5d 0xf6c45285b1033e 0x22bc4ed85f90c1e 0xff434c882d1372))) (q (q (w 0x203c2a884631146 0x22ac31a893b0376 0x2bba0ddc8b10d16 0x88410c85eb0596) (w 0xc543f783450682 0x1f763ee810f0d33 0x18f43ee8b890319 0x19bc31588b10376)) (q (w 0x1f7647281448377 0x75443082491461 0x1a6c51747ef8412 0x6ee0dd8ba2914b) (w 0x2812452c17b1149 0x6ec33749db84fa 0x35e41f487048377 0x63415d860319ae)))) (q (q (q (w 0x68c0fe4aef862a 0x2e8e13e899c9713 0x2c725fec8e50681 0x355a58ec565146a) (w 0x73c1008af500be 0x15cc4dd4af59ace 0x2ade3888ab698f7 0x335e0c981970a51)) (q (w 0x2dae26484c316d5 0x1b3a67bc625105d 0x2b843fb45698ad2 0x1b3e00680070022) (w 0x25261be83fd1291 0x1fda570c5951b6d 0x345a24cff8c4e 0x34ca5a2c1970326))) (q (q (w 0x2c7a0cac191032a 0x34ea699c6410d0e 0x34de0ad83e707da 0x1f821ddc0b90775) (w 0xe542274d3b8c56 0x19fc34086010b7a 0x18c45d38ddc9a83 0xbd430c8c389aaf)) (q (w 0x12dc26c4c398f96 0x65c0c88520896f 0x200c3678d3a832f 0x443fb8779062a) (w 0x202a290c00d000e 0x120437146cf9aae 0x34ee31985208dc7 0x1fea6abc6270a41)))))) (q (q (q (q (q (w 0x34ec3ea8d5708b2 0x3400880071a77 0x1b8e1fe86e29aaf 0x1b3a214c42909b1) (w 0x1b3e00680070022 0x14826b3c5910ca5 0x18944d045218da6 0x35fe1428c388da7)) (q (w 0x1fda23ec47d0cad 0x14d4313870306ba 0xd766b286370a9e 0x173a29ac4891acd) (w 0x359e2948525048a 0x36ce1a088f9068d 0x20a26dbc4591601 0x3f448582bb088a))) (q (q (w 0x189c40587f7062a 0x1362222c74d0c46 0x36dc2224dc98902 0x376622c8874888b) (w 0xeb41dc83b3088a 0x115c2b544459aae 0xeb41d983b907fa 0x36fc3fe4ddd9aae)) (q (w 0x1c0c30a87131b7f 0xbec4c388291282 0x5432086891316 0x1204241815f0e96) (w 0x257426c84e108ee 0x11142e8873f0e8e 0x12fc5f78ddd0952 0xeb41d98db70e9a)))) (q (q (q (w 0xd441ae8d570772 0x11644d08d57088a 0x111607e8cfe86bb 0xd744c5c4530e75) (w 0x116422289a086bb 0xd4c1a8835d089e 0x1894607435d9aae 0xee41d683b306ba)) (q (w 0x15ac23289a11aae 0x355c1d683b30772 0x28946928702888b 0x14dc2a185511016) (w 0xeb41d9834f0772 0x1cea2b5c4451aae 0xa140628db788be 0xecc1ae8c0f0ad6))) (q (q (w 0x37766ab83b9075a 0xecc1ae862f181d 0x202c6ab83b9075a 0x163c51d8a249bd3) (w 0x33240dc4deb8b1a 0x2dc2d88a0114b2 0x12041fe86cd125e 0x2fba0dcc2770c26)) (q (w 0x37ac0dc8cc988c6 0x37742b5834f1bd2 0x13fc3a584450e76 0xeb41dc835d08be) (w 0x520dccd570766 0x259423b848b0692 0xd5462485570e26 0x37ac6ee81b906a2))))) (q (q (q (q (w 0x1cec1a784ff0e96 0xeb41d9835d08be 0x2d742228d570772 0xecc1d6835d181e) (w 0x2b320dccd570772 0x15ae674850f044e 0x2d7210fc21f1681 0x174430788d90aae)) (q (w 0x303c16c834f06aa 0xee41d683b306ba 0x300c66449659aae 0xb643a589650e26) (w 0xeb41d9835d181e 0x6e44148d570772 0x18cc3fb41b9888a 0x6e438186c1163a))) (q (q (w 0xd74607862f1016 0x355c1dc83ad0766 0x6e66db84450732 0x14b429281cf0afd) (w 0x303c0dc86d2888b 0xee41d983ad06ba 0x17f45ee41b99aae 0x25962a888fe8aff)) (q (w 0x280e2138a030fcd 0x9dc5a7804315f1 0x30406787d4959b 0x3bc07c87d4963b) (w 0x2a7e0698a9e9683 0x2d7602d80510fa9 0x2f7602b805f0fa9 0x79202ac0551b35)))) (q (q (q (w 0x117c4584c0f8c6a 0xf8404d4c49920e 0x36de0bf8cc98146 0x141a2b4c69b0ad1) (w 0x96c4724ddd8b2e 0x37ae25989489bd3 0x9b41a282271175 0x257a6f6c1750e62)) (q (w 0x8624afc8cb1b22 0x22c26c8c3b704fa 0x36dc0044def88a6 0x226f8c499091e) (w 0x4c26f9c499091e 0xb7c2a64df588da 0x230c6078c489bef 0x13ac4ef4c0f9bde))) (q (q (w 0x18344c049df8c1e 0x243648681b49303 0x20ba624c4b11445 0x2a5433e4def8c56) (w 0x24ae18a892a952b 0x2062497c58f125d 0x206641f845f08b2 0x112c3f78acb1461)) (q (w 0x41c08088289bf3 0x20cc62288349bf7 0x109a622c5430a6e 0x120451b47098e12) (w 0x14241e5850c9bfb 0x117c41643cb8356 0x24be2d8892e9bff 0x20cc41684a90dc5)))))))) (q (q (q (q (q (q (q (w 0x17dc30786110cf6 0x78c4964e019032 0xff42a8848118b2 0x2f6c26e41e38b1e) (w 0x19f411f833e925b 0x1a3418c84fc847f 0x24ac1a044fd8bee 0x13f4472892b82f6)) (q (w 0x20bc41e868d0f96 0x20f4346892a89fb 0x380e231883c9257 0x26743b281651445) (w 0x5ec41683450902 0x1a3440c84b308be 0xc6417382dd107a 0x20c43e5892b11ca))) (q (q (w 0x27ec26c4e059c06 0x37fc703c48113f7 0x178c254883b0806 0x2afc4658ad70eca) (w 0x380c4188e050f56 0x13f431f892b05ba 0x20f434688190f96 0x133419b44fd905e)) (q (w 0x24ae4ed833e8f57 0x13f44edc4591079 0x2afe0bd8c6489fb 0x183c700892f1065) (w 0x3672497c3fd1032 0x3144198c450a66 0x1a2c6d34ad78eb6 0x20cc6658da6988b)))) (q (q (q (w 0x20ec2a8892f129e 0x20c456b8805188a 0x122c346882b08c6 0x13f43c5883d1032) (w 0x11944ed882f105a 0x13f641e845f107a 0x5bc47a825d11c9 0x11646f7478b9196)) (q (w 0x13f627e8841107a 0x94e2a882530bb1 0x256a497c60f1995 0x13f2478c8f11bd2) (w 0x1154418494f8c4a 0x2096313882493b7 0x11ac6354ad789fa 0x2afc19f8d5b0902))) (q (q (w 0x12a42668831107e 0x19fc55785df140a 0xadc30185fd04fa 0x1f2c56b831501fa) (w 0x177e4a7882f1082 0x17b2557c30b1ac5 0x2d22f6c25d11fa 0x41422742818502)) (q (w 0x129e25384e295af 0x20ba622c68f19e5 0x188c41a4c65929e 0x19a42ee8664906b) (w 0x17b634b85ec98d7 0x96c0ba808318cd 0x319e3448d7c82eb 0x332e30482b1089d))))) (q (q (q (q (w 0x33ce41e845719ed 0x350a6b1c64f1032 0x32f44304d438756 0x16f42648be290c3) (w 0x32f60288d9a97c7 0xe026bec10f089d 0xe061ce83a30062 0x40613f81010571)) (q (w 0x3132696c1831a59 0xdb45fc4c4d8c8e 0x1a3c5f9436d8c36 0x249e343892697e7) (w 0x19fc437824913d9 0x1a1e30b86870c82 0x1952223c4470d05 0x150c2e9872f122e))) (q (q (w 0x9242e746558b1e 0x35560b98d5490df 0x9601283cd06dd 0xf3616482211a9d) (w 0xb0202ac40900a9 0xb060b6899d061a 0x292a186c1e510a5 0x17e46cc800300ae)) (q (w 0x119422c863f146a 0xf8c6194a4b8aca 0xe1c1d84c338726 0x14241178a4e870f) (w 0x92415e4d4f835e 0x266a6ccc1d5159e 0x2bc4854d9b8592 0x2ae30e80ab1b36)))) (q (q (q (w 0xb544cd80a91215 0x13ac055860b059e 0x862055c61d04ee 0x187427581d51a9e) (w 0xae2057c0ab0022 0xb3e05782770152 0x6bc284822f0549 0x26d410c4d4f8c3a)) (q (w 0x2bc29382cf1a9e 0x9dc27580110156 0x28fc54189608157 0xeca057c61d0366) (w 0x36c42948d6703b2 0x2ac13b84eb015e 0x8642108b0a859f 0x2a0c2cc83b5054a))) (q (q (w 0x6cc51f85090726 0x141a4b0c61d0006 0x16545958c6b1b52 0xe346cc85cf121e) (w 0x7642948527008a 0x340430e8277070e 0xd3c283438d89d6 0x2bc167838d0b2a)) (q (w 0x187413b84eb1aae 0x1b4c3ea42cf8156 0x2ac6d8852903b2 0x14842758277015e) (w 0x16b41768218815f 0x2a0c1b58d4f054a 0x28fc4b0850d0a12 0x64c0ec83510366)))))) (q (q (q (q (q (w 0x13ac2938525159e 0xe36055861d04ee 0x1c74059890f1b0d 0xb3c55186410b8a) (w 0x187413b84eb1a02 0xe1c1b740b3871a 0x236428481b31802 0x182c21083af0b5a)) (q (w 0x187413b84eb0bd6 0xe342db80b30156 0x2a0c1c3834e8167 0x6bc6a7850d0052) (w 0x2ac30e827709d6 0x7645638528859f 0x2ba290c27709d6 0x359c28385dd146a))) (q (q (w 0x14841a883b3069e 0xe34055861d09d6 0x2be28182cf0166 0x1141a88a3f0725) (w 0x7542e38d990a52 0x2ac13b84eb015e 0x16ba057cd57071a 0x377400740b38c3a)) (q (w 0xb54305841906ce 0x148c1c98045057a 0x2cc10c861d04ee 0x2bc6ab84eb1816) (w 0x2a5c1a740b38b72 0x28d458042d58a1a 0x108c60783678bba 0x76416a81b30b6e)))) (q (q (q (w 0x187405580b30a52 0x141c0578d5709d6 0x14a40ec82d51802 0x2ac30e84eb0166) (w 0xb52059c0af1aae 0x14940ec83510366 0x2ac30e84eb0a4e 0x1f421c6c0af1aae)) (q (w 0xb540d985218372 0x10dc28642d58c3a 0x1c7430581af1a9e 0x366415e8acb0cee) (w 0xb540ec8529008a 0x2ac30e827709d6 0xb561c680af1aae 0xe3416a845d0165))) (q (q (w 0x2ce22980af815e 0x16b216ac38f0761 0x142400482ed0b72 0xa4600836b054a) (w 0xbb630e84eb069e 0xeb43e883671379 0x143428381b306ba 0xb3c10c89e305da)) (q (w 0x14a42928cd703aa 0x2cc055861d04ee 0xbb627580af05aa 0x7545ba865f0b59) (w 0x278c20e82190c16 0x2a0c1b582a50012 0xd440d9850d0a12 0x2ac30e8277059e))))) (q (q (q (q (w 0xe1427582d50166 0x2ae05782ed0712 0x1c0c881971a15 0x2cc17683850156) (w 0x2ae30e84eb015e 0x9dc28189c91b61 0x2be0558d570a3a 0x1c44059c9b51331)) (q (w 0x9dc4cd8a5905ca 0x65e0578d570c3a 0xa9632683b50b9d 0x18746b6871114c1) (w 0xbb607c8ac8859f 0x9dc6e989b5059d 0x13ac0ec852d1aae 0x27fc167435d815e))) (q (q (w 0x2ca1b3cd571216 0x2e44172871105e2 0xd741b380a90a42 0x355c30e8277032e) (w 0x2a605780ab0aaa 0x2042055c1071591 0xcf2057c80f05b2 0x259444d40b3862a)) (q (w 0x1e820cbc47f103e 0x22b441e89050d56 0x22b416c88be86bb 0xd6c3b4863686cf) (w 0xe3613e88f8870b 0xec61d583af09a1 0x165441c896d15c1 0x13460798dd6886f)))) (q (q (q (w 0x6cc150827b0371 0x1f3a286c29d0c3a 0x147618a88970c4e 0x5622d7c61b19c9) (w 0x183441b4159823a 0xc3631a830c8b73 0x32fa2eec60d1b05 0x1a3c67c464d8d12)) (q (w 0x11602283968cbf 0x26ca1cbc0fd1681 0x35fc15346778622 0x1b4e1058ad8854f) (w 0x36223b4c17914fd 0x17dc61047d182e6 0xb3e18882ce906f 0x1fb23ebcd7f0fad))) (q (q (w 0x1a5c17447ed8d12 0xc8e344832285d3 0x37b247cc4cf1a6d 0x1874515490f8322) (w 0x259615f89dc92c3 0x3752107c20f052d 0x18341e9429781ea 0x23ee67a88fa87a7)) (q (w 0x24a200c1e10801 0x8f6051809d047a 0xd9613f83650a41 0x2a324b6c3750815) (w 0x49632588e5024a 0x1482325c71d1905 0x6a459a49998012 0x6a6275861d1a4a))))))) (q (q (q (q (q (w 0x26ce44f86211135 0x15cc4dec69b1469 0x27766b682b49393 0x278e347851d1309) (w 0x152515c0cf0539 0x1d40a1405580ee 0xfbc12485ca947f 0x40e081838b02b6)) (q (w 0x181c13e8ccf0431 0xbbe1778cfa87df 0x131c2e5c16b023d 0x29862a58d2094b3) (w 0x1a645a481dd15f1 0x2ec1494a7f81f2 0x2a5e1c98d669507 0x1dda4c8c69b1321))) (q (q (w 0x22723bbc1cf074e 0x240429b8aa388ca 0xe9c6fc8d12958f 0x256436185f507ca) (w 0x2914303827d1242 0x1a444e43a7839e 0xc2c46f85f50a86 0xe9c50e8d851b1a)) (q (w 0x291456388eb039e 0xf9629787ff1202 0x1ddc47585331545 0x9bc46f85f90bfa) (w 0x14bc1f285691322 0x2486312890487cb 0x5ec5174a4588c6 0x3bc13f818c9547)))) (q (q (q (w 0x2b26314894a958f 0x9dc5a7810f14fd 0x26b450a4ad9946a 0x1e8c3e0877f0906) (w 0x57c0bd81730306 0x9d24d6ca4511a2 0xd041108a95110e 0xa52443c315068a)) (q (w 0x29fc35a863f150a 0x285405d818d0e1e 0x23c44ce87a304fa 0xd141a082dd110e) (w 0x1ffc56c883f135a 0x24844108a4511a2 0x18cc42d83151202 0xa5655589210d1a))) (q (q (w 0x31b45788a1912ed 0x18bc51988eb0e16 0x22745b887a30906 0x23443ff8465114a) (w 0x237c34d8821148a 0x18cc42d82950ad2 0x261c48442959242 0x7cc55984b10f46)) (q (w 0x119444e83fd0ffe 0x234414a89210d82 0x17e405885b1148a 0x248436085650cd6) (w 0x1c3e52288d1052a 0x1e8c5b884831405 0x18a448489870eb6 0x119444e83fd0ffe))))) (q (q (q (q (w 0x234414a89210d82 0x301c4004a03948a 0x1e8c52d8483044e 0xd146d183470592) (w 0x292c5b8824f0396 0x23ac2b2892f0e1e 0x22744d683fd1406 0x23443ff86c108ca)) (q (w 0xb264908295148a 0xa5449083e51569 0x1a2c60f42c98592 0x2404490862b1212) (w 0xff43f342c98592 0x15bc48088eb16e2 0x291446885730aca 0xf9644e82951242))) (q (q (w 0x252c34d872d1201 0x9b41f28205121e 0x1dfc37a871700ca 0x59c38589550f82) (w 0x18d42418a1502c6 0xa541648465113a 0xf9652288d11242 0x368a2b7c6c10529)) (q (w 0x9b4101856f0de6 0x257a2b7c2950ffe 0x1b0614a87ff0d82 0x5943bf80650add) (w 0xa540af86c10f82 0x1e8c1648a4511a2 0x280c47542c987ca 0xb242b985651202)))) (q (q (q (w 0x2062164c2951242 0xa5416489211392 0x13ac1e581a887cb 0x14dc2a188eb11be) (w 0x1194480852f113a 0x20644bb842307ca 0xa5416480c51242 0x230422f89208353)) (q (w 0x5c4268429588a6 0xf2e2fb8c3a8593 0x23021f2c4591209 0xa5445781a908b2) (w 0x15be13b82b889a3 0x6a446088ef10b5 0x2c3c3138295115e 0x22bc0d488c107ca))) (q (q (w 0x2e8c53f4295852a 0x2bbc0878345110e 0x183c3ad892f0c7e 0x22ca1f2c68d062a) (w 0x118c25489ab0dc6 0x1a3431a86030f76 0x1f842e883e5116a 0xd140fa8a7e8ae7)) (q (w 0x1a3418a863f021e 0x26aa0fac18d15f2 0x13a403988b303c6 0x26d41f485cd0ebe) (w 0x18341fd87bb1182 0x22d431a81f50bee 0x22843f085d107ca 0x1fdc68d08be)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25691666153878105062809606),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(18,116561655931021),(19,77380587534779238151790760),(22,5111761501465224958596606862622853),(34,126457260597399),(42,61964864567030738534408327),(54,14315015698960621871108),(57,15100870713),(66,67103020796430335752716433),(69,123159597981865),(70,69823804974946434722029711),(71,927845989125062799),(83,815247201072857236),(84,127008962437301),(85,1040449723704950919),(87,1139528367697362984),(88,9187550532977523703905),(89,1148521271354851488),(98,761165517469425716),(99,9408965504507206680751),(106,846776247090651269),(108,117110270763165),(109,16644751542),(117,8560329705974398263431),(128,118209782268051),(129,345766766297050945559740203866483701432455),(132,963870386419851397),(143,67103463518288104782012566),(146,8080516178032094101661),(147,139653010104416),(170,8191286701821508419719),(172,67102393593621030745907342),(180,262460819450183661710485979152),(186,62871669742819338093822097),(187,1116985623300464725),(192,1085491217536663709),(194,67),(196,7181353014),(197,15089819494550180372486),(198,140200014921878),(199,140202162446514),(202,14295670947),(203,1117024662406365289),(212,138546787311701),(218,810742502202318980),(219,1026919682631073957),(220,80273342496881),(221,136903426236500),(225,9335169516062693638264),(226,262474118076966323544475885574),(228,792729753027379335),(237,819750800968704134),(238,1035923583082487942),(239,13577312602189103489072),(241,309519165702428380786294464553),(242,17047683159),(249,279807698175895012607363776544),(250,9408961008051787546786),(253,136354475016279),(255,127555161366691),(259,1783483730447679532),(262,5756059760214342533148),(263,1153060605110116521),(265,140204712902815),(267,118211661455526),(268,102266259734690),(270,15385147558008480768045),(271,9003042556542897758381),(284,1139543212245295273),(286,515045321926098099812703469702),(287,633902378359568160581247025340),(293,1148557009912176828),(294,136354475982944),(297,111225344855139287552073769),(303,8892168410377017901201),(320,7748474768760792842387),(321,1148548761762881695),(325,126034354072502719222325301),(328,1878056576125411401),(329,30528513220555479965835284),(330,16912916604),(331,8523242539399945379985),(332,139654621479032),(334,103366241058964),(337,75264635322567810335711382),(338,76776087835077566113726638),(339,1139547607070408852),(345,9445818433866948690080),(352,53500944979185885357678734),(353,1116992775226073129),(355,67102393539577835217404049),(356,87421107708039),(359,1031429330310701218),(360,113260906021007),(361,1711436584387518493),(362,8560329705974398378119),(363,1099002567986733211),(364,16979255381),(372,9335137994714801209506),(373,851279847053607069),(374,127005875388551),(375,76473782525628771802038429),(382,544748932320315260028465684628),(383,9408979020801566482594),(384,139100503318685),(385,13134536690777708732457),(390,17047404665),(398,1040432130780553366),(399,9371648620261259255829),(400,77077212197062438848536726),(401,9408979020801029513378),(403,631424986754742959874925396127),(404,9408965504507206557855),(406,1098983324721258673),(411,9408924967158731235485),(420,1026941673467609245),(421,30225949719762040749342724),(422,66196437058138960729112723),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(428,262470492295739760873408970758),(430,76171477175644285463101496),(431,1148550408412930208),(432,11953940565911115702276),(433,92367097372725),(434,4949502224333780162829817136619654),(435,1139547059529613432),(438,8449599695888791535749),(439,954875284611965060),(440,123159664599136),(441,1026937276696404100),(448,6653437518339196800118881595760708),(449,9408884439714182586569),(450,36573843421024009725747256),(451,8560329705973458854023),(454,860288146155643045),(456,623986463087002093054058790944),(457,963883583378350214),(458,1035941177416278150),(459,100615448461398),(461,6003850756274581760990178428919846),(466,1139534412930949280),(467,616566683673625936982728581282),(468,15053020595190753755202),(470,923326993851793540),(472,1144037465621446861),(473,932334193106534532),(475,100617260728470),(476,986377388634980484),(477,14647097636781151133702),(478,65894242622850078675615876),(485,138000857333908),(486,105016045478050),(489,1148557009912471714),(491,139103321890992),(492,140750106321055),(493,9408961004756541432034),(495,1144046262788169902),(498,9408961005855851339938),(503,604187585401330398467301122210),(509,631424683563845671008294584377),(512,33618195383758859592642659868003948489212365709329),(514,1080989266169765993),(515,8892371093253319286929),(517,1148550411634647238),(521,1080987069898621072),(522,9408956492908697215096),(528,981902380739747986),(532,29319919527918515213860884),(534,102767107283359978630840340),(535,309519165813126859627061223453),(539,626471413245770012429454573768),(546,5030631864864080937448332884230327),(547,9408965508355027689662),(550,122608969900183),(565,711654512695975969),(568,614084757342323854930804260984),(572,123314344747336099095494722),(574,1711436583985127484),(575,1080973873006977129),(585,16980385975),(586,9445579743085892747424),(593,1135030266232471708),(594,631419243840446821342454792354),(595,36573843403009610880581664),(603,12986944727638283509791),(605,1040435979809628329),(606,1153022121666150550),(608,23386869869015719981317701364006960530239127888034),(610,9150589481488032718968),(616,16913473660),(623,14056855885013754445856),(628,11274756136),(630,15436906723),(632,106692315812000538479468600),(633,8523301078498788278405),(636,107598567396306944564469796),(637,77379738813397469150724264),(638,12080578612),(639,9335034403677772824780),(640,99515802632276),(641,125906363785349),(642,1144046262788145329),(645,1062977070777794724),(646,8449455562004655816817),(648,131401304367238),(651,968361891486400648),(652,1080973868241920017),(653,77380661344279578105241767),(654,140200551743609),(655,5071206587893929989214439466221718),(656,131951194325124),(661,126035128889807458126962729),(666,1711436585461522509),(669,9371981927318366920809),(678,2150098843603716459575852614696964),(687,67103426624814251550957703),(689,14610330271413866733609),(692,16712081637),(693,4949474988141426546028659145416852),(694,8265145769249046364316),(695,100617462005910),(697,5172631007755023741410147744530517),(703,134702456709255),(704,8855337975369738035254),(706,119688268305299409180672066),(707,11363757331797856657444),(708,9445876949321391718428),(709,631424986090556572836222460054),(718,1153060609002799277),(722,73752924623204365970473093),(724,1135039063399366828),(725,1080994217999302828),(726,1135039063399170220),(727,9224412494277075681458),(730,311994441502579288907440308268),(732,139104664338552),(733,5192923329041194570895913798467746),(735,1148557009375174818),(736,14362787961),(741,8191340761509711290518),(742,1080995317645164718),(743,1144046262788145326),(749,1076464776828543126),(750,139104932913321),(751,9445818432213989630004),(753,1148550411768438946),(755,103064911087296949554421801),(757,1148555905367113890),(758,1139543212245262498),(759,66498484090646673965162644),(762,1044937379474096264),(797,118209782268063),(805,9408681751339047633058),(806,140204712779959),(808,12544348980005004877844),(810,37783101322569309785497660),(812,1148557008704086178),(814,77682819061743790233108658),(815,140203907473567),(816,140204712902839),(819,1153060608667254972),(821,1153058410180960425),(823,16710811732),(827,100617059377302),(835,77078356138423477673304226),(837,140204444623079),(841,139104932995304),(844,77380661344279578105102496),(847,140204712583328),(849,37782916796576829731733536),(850,67102393472023290916814995),(851,14352044320389790793794),(852,1787965337157812228),(853,562996686424023069),(854,1842008532686258180),(855,77077581330114941900103842),(856,1878034033720860692),(857,1148557009375518910),(858,3547445),(859,855787295105851537),(860,3514641),(861,3547409),(862,7010478906672380297358),(863,3547421),(865,102266461036706),(867,3481897),(869,3547433),(870,563009333223923732),(871,1884323),(872,18777455051243149505071527548124692488),(873,95117487751301),(874,4612100382582011887636),(876,30528771529015707428003860),(877,1697887849401319444),(881,37783101282034715055530057),(882,3252549),(883,111225344864155832655675433),(884,3252551),(885,9408979013656820613174),(887,2810185),(890,3481929),(891,3514697),(893,139104395829405),(894,1148557009576280221),(895,14610298737421724516418),(896,262470492037476332793191841836),(897,756685010740740136),(898,1080995317645164711),(899,563000536661000252),(900,231453372358724),(902,3514709),(904,103915996954786),(905,1026900988382969956),(906,140749770711199),(910,1148522920622260386),(911,900800198816596040),(913,1153021021282099345),(914,3449189),(915,37782658488106155097006109),(920,1153024869572796561),(921,3481969),(922,1040435979809603759),(925,954843394345042004),(926,1148538315798208669),(928,3449209),(929,77078356138431724748464290),(933,1134987379439861884),(934,1143994578694602878),(936,563000536660934676),(937,136900472537128),(941,140754200338601),(942,981897982155816976),(944,1022438075987951764),(948,990895282651799685),(949,1153060604975915181),(955,596757225156504617180370174121),(956,12752183459),(961,8265145769249180598430),(962,631407152995754114171500994708),(963,99136086609449551411879953),(965,1153054006630932637),(967,1121499673590669445),(974,1148550411634647206),(979,83021986971678),(981,9408924963310440538269),(983,10939973686),(989,1153061709118423223),(994,9445872508951535780027),(996,75262642826485130046210184),(998,9408924972109419585698),(1000,92919404068999),(1001,3579091735397427044381),(1002,963850593599782998),(1003,140204712566953),(1005,633902378470284644474674446456),(1006,66497340275413366634348684),(1007,64986478234349958526271542),(1009,1148550408278655136),(1012,1153061709319626942),(1013,1148557009375109282),(1014,9408979022454189777058),(1015,1044962119425319062),(1016,1085471426193268898),(1017,99135754523020228232028167),(1018,1035953266741813289),(1019,819735405523927094),(1020,1035937876733272169),(1022,5192923328738667914020240177209492),(1024,31435465893739874790965256),(1028,4612172460519766794272),(1029,1035908187637710950),(1035,6862963503626974257287),(1036,136901278269492),(1037,12282405023),(1042,100067638714420),(1043,604186074354943536044875022504),(1044,810728206269186100),(1050,126455917781044),(1051,1130528863346401448),(1052,9003096605238333579460),(1057,1491011),(1058,1008886589873487968),(1065,139652339015766),(1066,9408852890874270728340),(1071,1040457421293019305),(1072,69822476692270190467137681),(1073,626471413061253001856599474333),(1074,1148557005482639520),(1075,14295171158),(1076,11363649243757330898964),(1078,614065412020169065424677675039),(1079,1144046262788145343),(1080,73752887527039391577047177),(1081,12986944728737324982289),(1082,1117012568181407864),(1083,571993285661066193087746924678),(1084,887309742778802308),(1085,614085967227608350223437562001),(1086,1116993323036344440),(1088,1116992766971650089),(1089,131957436235919),(1090,1950091627758788644),(1091,77380661375778386210979984),(1092,37783101282014371540017193),(1098,9408961000904961892502),(1099,140200551743650),(1106,1121528810648649885),(1108,5192928284428129117191315299475606),(1117,105014904504479),(1125,1153018272503029917),(1130,76775645027646455489609894),(1131,123709420404822),(1132,623995533130310267332200071364),(1137,136354542321748),(1138,103915527094429),(1144,9445557213542279782545),(1146,9445818436614452674719),(1147,9408884439714182652111),(1148,77076954032733892203765910),(1149,824256049930616982),(1150,139100905914530),(1157,104465887043734),(1158,445709195115306919975552450692),(1160,9408663735841026490518),(1161,3383639),(1162,1481735960290443286),(1163,3416445),(1164,4612122919271846379549),(1165,194072191795292),(1166,4612172460519766851616),(1167,9445588749185166082193),(1169,544759509646406076895413289100),(1170,1148541612319850653),(1171,1148557009375371469),(1172,20771479613851007288923743741341335581),(1173,77380144641767090760868002),(1174,30528956037008634526900256),(1175,140754200355045),(1176,981885336094474395),(1177,134702322122872),(1178,141303955292256),(1179,74961924036119613473325176),(1180,16710795336),(1181,8053751880),(1182,16710893640),(1183,8053850184),(1184,1148557009576755388),(1185,68725181423645),(1186,1148505326489878670),(1187,140204712886453),(1188,279805582297442755326731616278),(1189,141295700902008),(1190,9445881521099398504638),(1191,12080308276),(1192,1148518521434792086),(1193,1153061707239055519),(1194,3416405),(1195,3579091739247865626644),(1196,8560329705973257527465),(1197,9445579743085422968977),(1198,3514721),(1200,77078171616918101954822264),(1201,77380661434362020106969276),(1202,257522055762161382530610438152),(1203,10805813278),(1204,136905304703060),(1205,81919253839900),(1206,1148550411634647111),(1207,1116980128896811128),(1208,9445872477061671829664),(1209,8191070527389791600782),(1210,66498484090646673965162650),(1212,9445872508951536042172),(1213,905311496569012357),(1214,139104663568468),(1215,1143996227424780340),(1216,139104663568484),(1217,824256599686299783),(1218,1153054008510218409),(1219,1153061703682113693),(1220,9445872513898734330044),(1221,968354193227153492),(1222,140754602557599),(1223,104465886945415),(1224,136905574195369),(1225,9445881487009235861649),(1226,139654620708951),(1227,905311496099233927),(1228,8855419053362740609158),(1229,1098981675453816980),(1230,102266460979345),(1231,3416373),(1232,1116972980930379896),(1233,1153060607593439420),(1234,1116979029250982008),(1235,3136252768095167610900),(1236,13489864790),(1237,8053768264),(1239,9150666049822886010953),(1240,29319845709414272392757277),(1241,139654621364296),(1242,131403921899695),(1243,29319845709414273399390228),(1244,140204713124072),(1245,1085495064887853192),(1246,136905372795061),(1247,1148541612319907997),(1248,116010759012502),(1249,1044934630963486856),(1250,12101573059248096878609),(1251,1085478022457639048),(1253,140754468339869),(1254,9445818464106941358256),(1255,3121509),(1256,1711436584387575837),(1257,117659959025750),(1258,11363649245956555579433),(1259,103365838430368),(1260,113260906135695),(1261,118209580367924),(1262,824256599887757474),(1263,1121523316177797284),(1264,4612122919272316117009),(1265,9408924948467704733817),(1266,3449161),(1267,257520848090887012944982867976),(1268,257520848017045989606123896840),(1269,257520848090832965900962103304),(1270,1153061709319880926),(1271,1148550412103983266),(1272,126456051843159),(1273,139654620708919),(1274,1148550411030200482),(1275,1035941177416278159),(1276,229256563753020),(1277,4612122919274464018492),(1278,4612122918174146920480),(1279,100617462079638),(1280,1121496924677243028),(1282,132503634845858),(1283,1139531116677685405),(1284,1139515721770090655),(1285,229254349103172),(1286,9224471039422762541239),(1287,732891939054749636707565772838),(1288,1148550411634221218),(1289,12986944727638283100177),(1290,1531277205324603421),(1291,73752887527039391577047172),(1293,16644882519),(1294,100617260753065),(1295,8855464076159572877366),(1296,9408924972660920082594),(1297,4612122919274463854624),(1298,1026940575633997924),(1299,1531292598487195668),(1300,1117003218305491064),(1301,103366241058949),(1302,1139543209158131872),(1303,9445818433865673605277),(1304,8781695141205171814550),(1305,1531279404817883209),(1306,140754200363189),(1307,4612194980716792684617),(1308,4612100382582213353492),(1309,1121526065091354820),(1310,633901773896676373164203933900),(1311,66497856833787026402918545),(1312,15436529751),(1313,208919893876828),(1315,1080966726785761424),(1316,8412616117598292582454),(1317,9445854489055400894630),(1318,1026937276696404133),(1319,1098981675453816996),(1320,1044962122512515238),(1321,12987079838376688615455),(1322,130870057148278909912268808),(1323,9187519006128649724039),(1324,9408825870374541697174),(1326,99136086609449551411879944),(1327,136900472651816),(1328,732891031327367257607949852680),(1329,257520848017045989605989679112),(1330,8855193813449733382184),(1331,99136086640987943144570948),(1332,1080989268317118505),(1333,1071983720276615337),(1334,6715317451105015078933),(1335,279807093712985204193264795680),(1336,1148555356684542047),(1337,99136086627470547662479430),(1338,1148550411634647175),(1339,41210530509533317509903960959219826808),(1340,1031423831812767891),(1341,1148555358832672879),(1342,900799097895395409),(1344,6198669025246794457128),(1345,30528513220555479965835293),(1347,1531277205324406804),(1348,12986944728738130296861),(1349,117661972242516),(1350,1126003273486491802),(1351,604186074354943536044875063464),(1352,139654084608112),(1353,6715317457704702353462),(1355,5152326320672602221556276708049030),(1356,11363757330148387823657),(1357,732891031327367257607480066056),(1358,62870636653085369849487502),(1359,117110606307506),(1360,720662262109503621),(1361,1153054008040243357),(1362,7010609527005029589137),(1363,103669558433004410817028104),(1364,9335151509363181977757),(1366,7674566190327676371077),(1367,102816619479190),(1368,4868332964281059952614886513688712),(1371,9002826355171669590164),(1372,12544348975607361216585),(1373,139652338729015),(1374,117661971939383),(1375,1153061704151875741),(1376,4686035998005518393373),(1377,9003038032051945513128),(1378,1711436585461653596),(1379,17114259603),(1380,141295566651495),(1381,1144046262788087982),(1382,140200014946439),(1383,8781695141208258961583),(1384,126458199531606),(1385,1148557009039884445),(1386,15643401971191922327581),(1387,8191322758108935544991),(1389,41875631369449486008200261808541991044),(1390,9445579744734690386065),(1391,846773498512949407),(1393,8486358058452854907048),(1394,125358687903844),(1395,1711436585461653564),(1396,139653412601943),(1397,1071983720074371111),(1398,1040455769877504071),(1399,9408961005855918448790),(1400,3481957),(1401,77078245444448234050519202),(1402,8560329682331811217570),(1403,75564874335441879278280861),(1404,140200014921894),(1405,103366240837765),(1406,5131994375935777747448446611333268),(1407,309519165997544756919495245870),(1409,136351656697976),(1410,139654621216888),(1411,139650191532086),(1412,1035937873579024425),(1414,102767845067537494347546709),(1416,136351656640599),(1417,136353804181624),(1418,136354877923448),(1419,136353804632184),(1420,8191178623676855869590),(1421,139654621610104),(1422,963869836059918422),(1423,9445872513900143747260),(1424,815247201072857245),(1425,118211661512887),(1426,16644489303),(1427,136351656640615),(1428,136354878374008),(1430,139652204798036),(1431,136353804124215),(1432,77380587606836832189563040),(1433,1531279404348022804),(1435,9445881521095975510191),(1436,968374537145360519),(1437,136354877866071),(1438,136354878636152),(1439,1085494519158849702),(1441,99135754491495030840434705),(1442,1044962121505898659),(1443,77380661380303427791585442),(1445,824246703410544776),(1446,77380661330742390809755808),(1447,140200014946454),(1448,134152700993697),(1449,6494006103054195196039),(1450,13134550210373489336356),(1451,10805313564),(1452,104465887043719),(1453,14429905059),(1454,963850594338021462),(1455,124807321936022),(1456,8892344054061624213664),(1457,140200014946463),(1458,139650057314356),(1459,563009332753899549),(1460,1135011022027219100),(1461,9408843898519966613556),(1462,9445881514498905792678),(1463,9261364533069014925476),(1465,125355601207437),(1467,134152566751389),(1468,139653412798585),(1469,9371972920119111884869),(1470,139650191573113),(1471,9371972920119112179817),(1472,824257697989820468),(1473,1148554810352263394),(1474,4612122919271846354961),(1475,968374535534575763),(1476,6494033129601170997381),(1477,59243416400319521383055493),(1478,1144032512986611838),(1479,7047444454062500708488),(1480,1098981675319574661),(1481,12282380447),(1482,125906229543069),(1483,1878060425221546020),(1484,99136086640987943144554504),(1485,1080994217999442085),(1486,968389381894357087),(1487,1153061709319749822),(1488,9408924972660920434886),(1490,1116994974048518160),(1491,17114095670),(1492,118209782366367),(1493,118209782390943),(1494,9150553433993678077982),(1495,1117018059497611305),(1496,105011816611870),(1497,1080994217999442092),(1498,229254349103124),(1499,194069977014292),(1500,3579091739247865233428),(1501,77078171589914098054824056),(1502,5192928284428571947153069450952824),(1503,41210571034729980558821460444955312248),(1504,140204712845471),(1505,1026918033095172228),(1506,7379508363184359145493),(1507,8412679160296561352741),(1508,9003096605238333579428),(1509,140204712902846),(1510,186931808477204),(1511,53199119357155448965939336),(1512,9150665990447714410569),(1513,4462669911486872350414054800662668),(1514,140200014823574),(1515,623996742056093830621481533600),(1516,15385147569556574478372),(1517,1589826199973699657),(1518,963863238788849750),(1519,1148557009576886460),(1520,111225344864159682557190192),(1521,1148557009375387855),(1522,1148557009375445182),(1523,981897982156128310),(1524,139100503318676),(1525,9298163434072474353694),(1526,1153061709319864501),(1527,1008926177124515936),(1528,141295700902000),(1529,1148550411634589886),(1530,1035947774888738918),(1531,9408924972111030313161),(1532,9003002018100078477460),(1533,8228216230858358964254),(1534,9445588745336875384989),(1535,99135754568059523376398344),(1537,309519165702428380786294431785),(1538,17047142521),(1540,1116985626119446648),(1541,8892375605650314944687),(1542,1148557009375109293),(1543,17046683732),(1544,257520848090832965900827885576),(1545,1148548762098712766),(1546,89466672332408328242364424),(1547,9335169515514481582200),(1548,127005875388591),(1549,1148544910854889641),(1550,1148522921024987298),(1553,99135754523024077261185092),(1554,9445881483161414942880),(1555,38388006895682649101434911),(1556,136904499298400),(1557,119688342092277903713206338),(1558,8228216247351033626654),(1559,8818336396986193051784),(1560,111225787599528250737033264),(1561,77078245336349749439611014),(1562,707147614802550920),(1563,1711436585125765173),(1564,16979877940),(1566,70126220933327874010955926),(1567,9297978721614351212598),(1568,9408884439714383716527),(1569,1878069770600489028),(1570,1148555360108077278),(1571,66195625320336024197562508),(1572,38388006895682650913603616),(1573,76473782561661418051313829),(1574,77380661375804228358594766),(1575,5192923329947888899567644306800796),(1576,66498484090639526938181777),(1577,9445881521099398168751),(1578,72845455265533977341075596),(1579,53198639737299335484866695),(1580,37783101282034714451451940),(1581,15053002578593220976646),(1582,1004404982089474194),(1583,7674638256168252850309),(1584,851280947035054242),(1585,981886983952621719),(1586,14362771508),(1587,9408979025751919280290),(1588,138003139248311),(1590,1153058410181042407),(1591,5192923331761572848961157552636064),(1592,139104932995301),(1593,117659019452456),(1594,139104932995303),(1595,1130507972356915350),(1596,56825417196149820615712908),(1597,1121528809709142152),(1598,235303877705788),(1599,76775645023141754001875113),(1600,123706333405224),(1602,37783101295547713162223689),(1603,720662262109577349),(1604,15385039451826013151252),(1605,1144031963700273247),(1606,1044961020786016365),(1607,136350716846120),(1608,36574175444404036694376480),(1609,9335047913926496157736),(1610,37782510954692559136620573),(1611,131404995559591),(1612,140204713033918),(1613,1589824000480419869),(1614,3579091735397427052573),(1615,111225344855152483302244369),(1616,2109620691987628867296612329979912),(1617,279807698175895011507852148768),(1618,824251651279978631),(1619,17047535737),(1620,136350716583976),(1621,126455112196136),(1622,126455112474664),(1623,140203907219615),(1624,12618036868861838041110),(1625,1139514620848177180),(1626,76473782561666368001245357),(1627,76473782561661418051346605),(1628,756693258620698640),(1629,138550679928953),(1630,7674566198024459092103),(1632,4685909890617405841428),(1633,1589839395522650204),(1634,963883583378350223),(1635,140204712829085),(1636,7637744768020833730696),(1637,8191322751510859112615),(1638,77380661434358717948068013),(1640,725132322269470741),(1641,9408979022453518598306),(1642,1148557009375109289),(1644,549711270910478344306795102350),(1645,1878091761571397733),(1646,981897982156013608),(1647,1035925232349929606),(1648,4612122919272316141597),(1649,12544240884268099248148),(1651,4612122919272316133405),(1652,8744747577974843482260),(1653,12987016787982039638033),(1654,136901412061238),(1655,8707908163811694452869),(1656,1031427680908943508),(1657,136352932200500),(1658,12282257558),(1659,117659824758836),(1662,761196308493156485),(1663,819735405523927161),(1665,2924853),(1666,1121499673456427156),(1667,30528956037008634526957641),(1668,8523395679382683246727),(1670,66498779238544706290983045),(1671,8560320671284534255752),(1672,954875284611965077),(1674,1387190602873372725),(1675,67405252188283597323616392),(1676,235303609368632),(1677,1481750805442273336),(1678,616563963369094323335022846103),(1679,107599010140684363212816420),(1681,118209647952019),(1683,1008892638194090080),(1684,72845344589573134576918664),(1685,99135754568056224505733137),(1686,1085481869137510536),(1687,9335169515514951745656),(1688,1040432131183288470),(1689,1148557009375502524),(1690,1148554810553671849),(1692,1157562008867946598),(1693,89619996655748),(1694,140204444549301),(1695,140204444541157),(1696,42540468476322859470383818767812706438),(1697,1144037465621373086),(1698,1531292599292960788),(1699,626464157218677831915835392145),(1700,139102516601013),(1701,125906632220841),(1702,13577880060690827116624),(1704,118209782366374),(1705,131957302001805),(1706,614085967227608355171843883156),(1707,163),(1708,9261364524271848161428),(1709,140750240481425),(1710,614081130122143145027645145104),(1711,140204713033911),(1712,1896106160080879717),(1713,139101711269940),(1714,1693419987928686648),(1715,76775645027646455489872070),(1716,9408852888124954845344),(1717,896320791733649543),(1718,105015642783906),(1719,9371648620262064889941),(1720,1531292599292960836),(1721,1148557008569884834),(1722,1040432131384615062),(1723,1008928926440464542),(1724,1148555360645005502),(1725,118210252169382),(1726,999917328870719649),(1728,4503148070659668846165739286274198),(1730,1040435979809603753),(1733,1148557009576755357),(1735,69823804943402543954854023),(1736,824254400864469142),(1737,9187564016281567674422),(1738,1153022121263513757),(1739,824248351939559476),(1743,9150296695278269636637),(1744,1098978926540275860),(1745,1153018273308360861),(1746,5172633491494854327299237135769750),(1749,1607906569784827977),(1750,1040432130780577942),(1751,77682892794679635771465878),(1753,1153024871183458464),(1754,5172628528852888790480358472859768),(1755,7637744766371566289032),(1756,633902378470284645024900022392),(1757,16980287575),(1758,1139543209158131871),(1759,38093241262727706014243065101012853215571116204073),(1760,8486403073003550941265),(1761,131953610137712),(1762,92362802389045),(1763,123157517115488),(1764,12987070831177568526416),(1765,5192923328738667914020240177209365),(1766,67102725648525156399890567),(1767,1139543209560907938),(1768,1153061704957296799),(1772,981902930092851320),(1773,1044935730206654600),(1775,136354877866039),(1776,1080995317645107374),(1777,126458870366295),(1778,15385147562959034818633),(1779,9298167940976408625307),(1781,279805582297411222430007156758),(1784,547233879157993619320214716549),(1785,995412629462950021),(1786,995397782834733202),(1787,170158797070203461017491916287379673071620),(1788,628946084066479757325248159910),(1789,7932924209393097015348),(1790,4612194980717128228937),(1795,4612122919273994256444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5cc6bb87831479 0x118c46083e910ca 0x17f42b987bb1af2 0x117c45083fb0c06) (w 0x17443f0868d07ca 0xbe466643fb862a 0x1b0605488b68ae7 0x2e22379c1cf1bb5)) (q (w 0x1c3e1858d6d0d86 0x138a396cc97088d 0x1e0e201875f82ca 0x257426c8a710bad) (w 0x175e3a287330e8e 0x33da3f3c63509f9 0x78c41687ff88a6 0x78403988311056))) (q (q (w 0x1f9c67987e7107a 0x16c46af884091df 0x1bdc39b86e70c42 0x358c4158255138a) (w 0x60c34f8b648e6f 0x20b41ad87370eca 0x33dc6b184531056 0x20f416188ef107e)) (q (w 0x78403988310fce 0x46405b842c8587 0x2e6402580fd0306 0x1d1c1ad89550dee) (w 0x114c31b882d0e7e 0x151427784931062 0x33dc6b1882b0586 0x10b641f8819107a)))) (q (q (q (w 0x1cde40c87ff1079 0x20b41ad8d1b1389 0xb0c21687650e6e 0x358c4158819107a) (w 0x206441e8825107e 0x20b424089da885b 0x10b44a7882f08a6 0x18da216c42d158a)) (q (w 0x151421687550e82 0x2ffa161c4fd0586 0x9ac12f442d86ee 0x5041e8813c84bf) (w 0xeac1da849e84d7 0x2254225885e87a3 0xfcc1bb89ea89fb 0x13ce0d184f28e6f))) (q (q (w 0x20a21f7c5fd07dd 0x2d9441e476583b2 0x185465a47ff8fce 0x156c0d28af49033) (w 0x73c5ea87fe9053 0x156c41486ae9057 0x73c13081fc9053 0x20bc02f8b80905f)) (q (w 0x68c5c0482f9056 0x1a0a417c82b105e 0x86425285c5089a 0x3614301860704fa) (w 0x1ffc3e5882f0e3a 0x2e02226c82b039e 0x11342b386af09e6 0x73c3ff87cb1056))))) (q (q (q (q (w 0x8642f58a0c889b 0x113c291868289e7 0x148c2d28b6a8a47 0x36b430185fd0362) (w 0x1f2c0c68b2317aa 0xb0c41984eb0ffe 0x3f422688051076 0x1a3c2ef42c398ca)) (q (w 0x114c41682c30cda 0x1b9a161cc650ffe 0x9fc3b2444d8b62 0x37ec3ff818d17aa) (w 0x1ffc18a8c650586 0x113c301872c8587 0x3f4591818d17aa 0xc545b645a5862a))) (q (q (w 0x1abe47888868bbf 0x141c28781ab0af9 0x20f416188348a0f 0x164c12942c38fce) (w 0x164e347898684a7 0x1c7607b831b11f1 0x2092396c3b51899 0xb0e3f3883d0586)) (q (w 0x36a1f3c3e713ed 0x2a923b2c6351036 0x26a23e5c13d023a 0xf740aa47658eca) (w 0x28404d83c7081e 0x34120aac07f00a2 0x5523f3c27b0182 0x2d743ea81190196)))) (q (q (q (w 0x5cc19983310fce 0x1f84391869b0eca 0x1f23b2c1470f4e 0x91c5c780a1078e) (w 0x1f638882f1079a 0x1a34123cc8b1771 0x34c4508483016e 0x32c3ca87b302c6)) (q (w 0xf1c4c98246878f 0x3045ae807d016e 0x228424187e10306 0x1d943d9816301a6) (w 0x32c3ca88b3019e 0x2aec425407d88c6 0x247c5ac868d048f 0x1f543f0818300fa))) (q (q (w 0xd0203ec0c1019e 0xd121e3c2f50d2a 0xf3634d83410fe2 0x1d962f68ac31409) (w 0x186417a83d7074a 0x18643b243a5830e 0x274a1ebc26f05ea 0x57c5dc80b717d2)) (q (w 0xd1c0b98c8b1186 0xcfc17f83a51166 0x1f8434b82f507ae 0x117c2e088be8ecb) (w 0x1d963b288a11a92 0x1d92013c979004d 0xbd434b802708ee 0x271c1208ab68ecb)))))) (q (q (q (q (q (w 0x2ee444680b700d2 0x228445a8483125a 0x322c3b2808b0472 0x1e5417f815f02e6) (w 0x22cc4e5833f068e 0xbd434b83a507ae 0x242a034c7e10c32 0x1b0211cc503072e)) (q (w 0xbfe45f80db0c46 0xb0a1d2c7e30585 0x1a416146c18e22 0x1d966a582c280d3) (w 0xa723d3c2f50585 0xc5c45d8711035e 0x1fc624188ae8fcf 0x5623ffc31711c9))) (q (q (w 0x20164ce82671176 0x2eea40dc6251119 0x20a463f48258992 0x26c2414c1cf056a) (w 0x119444f482b8902 0xacc3098b50905b 0x18cc4d542b38d36 0x20b43458892905f)) (q (w 0x26ac44c862b0c5e 0x1482416c63508ca 0x30429040ed81da 0x6a44574831942e) (w 0xf5c1a348339182 0x130c396483585ea 0x20ee64d84da8e5b 0x3b241ec4b91771)))) (q (q (q (w 0xa740d38d550fa2 0x251c5cd829c81db 0x240a3e8c2f517be 0x189445e483f8c42) (w 0x225631188e69083 0x22f2473c27f0a41 0x20b447f862508ae 0x239c15b48999132)) (q (w 0x55c1f5815291cf 0x3be077852082a7 0x22da27dc92b09f5 0x1e52477c6250c46) (w 0xdc15d490f8c4a 0x165c2bd40378072 0x22322bdc5f30be2 0x165e230862508aa))) (q (q (w 0xc542f9c621113d 0x2f143a84921867e 0xb7417c82f1113a 0x1e4424182691242) (w 0x13ee4c284fa9243 0x17ca495c0fd1035 0x36b4490892d8d1e 0x188c44949218fb2)) (q (w 0x24864958921129f 0x5ec517868f1365 0x24863ec888f1242 0x3d418e82690679) (w 0x165c490492b8626 0x2262490c82d1132 0x1a64510492d925a 0x226449685f30d33))))) (q (q (q (q (w 0x12a45c2492d8fb2 0xc543598bf3113a 0x5ec3c88621113e 0x1cd23b6c1830eda) (w 0x9dc54f8711065e 0x1e443b682c28f23 0x223c3ec8899125a 0x253c490888b0b2e)) (q (w 0x36606c82c28b2f 0x28aa1a6c27f0699 0x121c3c941ad835a 0x284466f476d8902) (w 0x2d3a3c8c33f130a 0x329c0c987e3021e 0x64c3888d6d0e6a 0x27720c9c2f104ee))) (q (q (w 0xbc40c98af91006 0x115c186419384ee 0x1de43c845978b2e 0xc543478acd15f2) (w 0x226431081930b2e 0xcfa0c9c2c304ee 0x189445a459784ba 0xd6c2a185e68e6b)) (q (w 0x23144098b330b1e 0x1a342e745e7911e 0xfb454e47798d36 0xf7e10483df0b9e) (w 0x1e4669f862b10b9 0x1e443ecc4591095 0x7fc1f787768f23 0x155c605875b0bca)))) (q (q (q (w 0x35ac52b41ff89d6 0x347415143ef83b2 0x17962d688268547 0x217c15184fd1bf1) (w 0x155c275860f039e 0x1dde64b8df889fb 0xe4a08fc4c7023d 0xe9c41443ef87de)) (q (w 0x2b6a1d3cd570aae 0x1164210800508ca 0x179410582a50c16 0x26d43bc83ab076a) (w 0xe9c22f868d0152 0x24bc34a84eb0162 0x2a5a152c60f0aae 0x8ac0da83ab0006))) (q (q (w 0x183c51d89df11b2 0x2022210c55709d6 0x46466c815f1916 0xfb429482b1055a) (w 0x1de456583b507d2 0x179428482090b1a 0xdac01580290042 0x13ac05880a90c1e)) (q (w 0x24bc34686950aae 0xa613e827f074e 0x21e41d587ef0b9d 0x1194210802915b6) (w 0x117c3468d570152 0x134427580b1074e 0x183c2ab892f0d2a 0xfa46654029854a))))))) (q (q (q (q (q (q (w 0xa43bb85291ace 0xe9c22f82a50376 0x2c42b4892f0d1a 0xa63c8855709d6) (w 0x171c688849f0fb9 0xae01283ab076a 0xac43783ef1acd 0x15a46ab855709d6)) (q (w 0x24bc346869d0d2a 0xe4c1e881448057 0x149447281d91a4e 0x2d5c0158acf0a4e) (w 0x108401289430f2e 0xe6422f84590376 0x155c2758635127e 0x15a46ab80a90586))) (q (q (w 0x24d4346869d0d2a 0x118c468402b925e 0x355c43c88e68163 0xa40158790854b) (w 0x20a41c383648053 0x29ac0ff8d5709fa 0x13ac2ab87910052 0x112c68e40298c1e)) (q (w 0x17e42fe89591a62 0x112c151402b8aca 0xad40ffc60712b2 0x18fc0e78daf0ce6) (w 0x7fc15d42a38aca 0x7fe2b281cf056a 0x34c4156c1110de5 0x92456589590c0e)))) (q (q (q (w 0xac0ff85650546 0x1594156402b88ca 0x15940e7802b1462 0x7fe51b8cec8057) (w 0x2122151c68d0cd5 0x213c0ff82ad88be 0x120415643658052 0x215c426885b06ca)) (q (w 0xae23185dd0056 0x7fa1b2c04f0da1 0x213c16c81a90902 0x118c42641ff8052) (w 0xab43ec885703fe 0x1e4c16c879483ff 0xbd46138294855b 0x3f4548436b85ba))) (q (q (w 0xbb441880cf1b42 0x355c0fa861304ee 0x22aa1c9c2770c26 0x25a21d3c2d91b76) (w 0x2bc45aa43ed8846 0x152c519870b07df 0x22ac240819f1132 0x236c1d3890107da)) (q (w 0xe4c161881d119a 0xa401581ff08c6 0xe9e1f786d68727 0xe4e1c984591179) (w 0x18fa1f6c3150ae5 0xadc15d85fd0a36 0x1c42210c68d062a 0x131e13b878f1832))))) (q (q (q (q (w 0x1aba27ec1831559 0x18ac44f851b8d1a 0x12043668bc502f6 0x108c16c88330b1e) (w 0x22341428d571272 0xb646dd81ba8a53 0x14a629488908ae7 0x23c412783650ee1)) (q (w 0x1e522e3c17b1396 0xb6434a85c71506 0x108c601835b1066 0x117c0dd45c7833e) (w 0x29a46ab85c70bcb 0x15cc26845c78a52 0x78c2f244d183fe 0x116429485c709a2))) (q (q (w 0x7fc014802b0726 0x514111827483c7 0x355c472833d1a1a 0x18d443344d181ae) (w 0x322c02789e68ae7 0x256c1ec84770ee2 0x183434a82f91662 0x6ec601835b1182)) (q (w 0x15ce1fe8dad0ae6 0x120c59882fb0f29 0x183434a8d0708ee 0x19bc1fe8c031182) (w 0x15ce2b980f51916 0x1dc40278ca10cdd 0x57c0b981831916 0x171c0f183fb0ae6)))) (q (q (q (w 0x14a41fe8a691aae 0xa401581ff08b2 0x1f4c3cc41e38726 0x1edc44384b311e2) (w 0x117c07a810f0376 0x2b94470868d0842 0x355c01481e3116a 0x119422c81ff0056)) (q (w 0x20446dd80ae83c7 0x203c6fe875287f7 0x20541fd882108be 0xe4c015802903c6) (w 0x131c41841e388b2 0x9dc3098d5705da 0xa40f182c307f7 0x2b9a0f1c1ff0056))) (q (q (w 0xbb44184421922e 0xfd461142ed84ee 0x2ae40c584890752 0x22cc2f387f3084e) (w 0x1ca437b870d08b2 0x21ac1cc835b1a3e 0x204c0cf85451192 0xfec161893d118a)) (q (w 0xb6422c88b287f7 0x228a1fdc3fb11a2 0x7fc1c983fb08be 0x78c23180290056) (w 0x78e6fa813c8057 0x228c45289430f2d 0x31d463680b10c22 0x21343f2802b0d36)))))) (q (q (q (q (q (w 0x2c44de82c28163 0x2c6231802b0aba 0x144c6c9862b0fb1 0x73c52541ff8056) (w 0x1e521c9c1ff0052 0xfee31587b31582 0x23842c487271045 0x20b45c988a507f6)) (q (w 0xb0c2e880290376 0x17f41c981ff146a 0x157405885f91706 0x183430888330056) (w 0xa42328b448053 0x31b422c802b0aba 0xa6015869b0056 0x4f2015c55d1379))) (q (q (w 0x18cc46140b19bce 0xa20ffc4590052 0x340c68f43938c66 0x10fa1fdc19f10d2) (w 0x27ea244c0e906fe 0x2af4014447b88f6 0x22d2263c45f08b2 0x18b40ff45299bfa)) (q (w 0x19522aec0290a8b 0x1e542d883fd05c6 0xb0c1ed88b51356 0x34f42fc860f130e) (w 0xe4c2ae82a30d1a 0x108c2ee88330c6a 0xf6e2b28d57098e 0xf6c1c9868b1179)))) (q (q (q (w 0x2d9a1edc0290a8a 0x261c3cb45738b1e 0x171e3468d5708c6 0x171c2b984631199) (w 0x34f430782c31852 0xf6c2ae82a30d16 0x108c2b285dd1066 0xffc41542a3898e)) (q (w 0xa8e22c82a287b7 0x14822aec68d0a89 0xeec2b1456581f6 0x153454d8a0f009a) (w 0x1b2c35a8a990b0e 0x13e405c80bd0e56 0xaa4421858f07f6 0xfee2a5819f06b6))) (q (q (w 0x118c22c83931165 0x210c1708df689f3 0xa4437845c78552 0x37140cf83648bbb) (w 0x2ddc56e82c30ee2 0x127463786030c8a 0x272c17d824f1662 0x22f445a87e102f6)) (q (w 0x17966e28a8286cb 0x13643b887311915 0xa443788717138a 0x19b41ad83fd0fc2) (w 0x1f4403e87708bcf 0x179c37881ff138a 0xb0c17a84830522 0xd6c1b282ad0bca))))) (q (q (q (q (w 0x26ac45a88bd14d2 0x31d423280af125e 0x20cc306869505b2 0xa431a84c70846) (w 0x7fe22c84f90546 0x22d42ab8d3d0a89 0xa401588bd1bfa 0x13e422f84591142)) (q (w 0xa42ae892e8057 0x22f43458544855b 0x371415688b507f6 0x22e4450802b0586) (w 0x116415180291022 0x307448f402b88be 0xae1c9802a8547 0x7fa151c2a31325))) (q (q (w 0xa431a882f0056 0xae29488bc8053 0x7fe05c80bd0b8d 0x2a3a156c1711979) (w 0x341416142f5844a 0x75e0eb84a486cb 0x26621c9c0090779 0x27b21dec013001e)) (q (w 0x1dea1fdc5c30992 0x245421644c78a32 0xe4a1bbc4af06ee 0x11a41de4393801e) (w 0x1a14306824b0cca 0x12741de424b8c82 0x125c1de442d8922 0x5bc623448d891a)))) (q (q (q (w 0xb6451381a889f3 0x14a60148caa8a33 0x15160b680f5190d 0x262212fc25f18bd) (w 0xbcc16145579926 0x15762618cdc85e7 0x11dc2418cb30ccd 0x6bc178829e8b8f)) (q (w 0x14a62948a5e8bcb 0xfde1fb84af09b1 0x93c2018cb90685 0x1d7a2e9c5d50ba6) (w 0x3fc35245d587fe 0x5bc07fc31b099a 0x1a0c2c78d4c8bcf 0x2fe41b685f7102a))) (q (q (w 0x120440780d706d2 0x14a4654436988ee 0xe4552806a86db 0x46419088e509a2) (w 0x33407a89511632 0x12cc3d4816f066e 0x1e2423b83150f8e 0x2084240880f090e)) (q (w 0x134640384a90cc2 0x1c0c3a2873306d1 0x11fc66e80411aca 0x2b5c47c815b103a) (w 0x41407f83370e7a 0x203418a87c709d2 0x121c3c48529103e 0x2084240880f082e)))))))) (q (q (q (q (q (q (q (w 0x121c3c4816f0cc2 0x1fe207fc6611042 0xda629781971442 0x12a426885a51021) (w 0x2a044104417900e 0x207c403815f0d3e 0x9cc6ad447f8a52 0x11fc648881d0d1e)) (q (w 0x105c18a88730ec6 0xda431b874712ba 0x203427487c7100e 0x31ca20bc529103e) (w 0x11fe294881f1782 0x3fa268c529191d 0x2044266833714ca 0x2084243878909a2))) (q (q (w 0x1f1c20b87a908fe 0x2ba07fc80d100e 0x199c2ab859b0aba 0x190434487c70b7e) (w 0x1d1439985d2815f 0x168417d84050c6e 0x120c2e387890b1a 0x130c66e8451101e)) (q (w 0x1a24294881f09d2 0x16c40578c73103a 0x207c32686611932 0xcde23b83150a52) (w 0x2084240845d101d 0x3fe40380ff066e 0x1d8c40e868f11e1 0x12a426c887307fa)))) (q (q (q (w 0x257407f817b0b4a 0x201c1b486370e8e 0x115c40684e90f8e 0x169219bc529103e) (w 0xcdc1b4c7a9099a 0x1f4c1614337900e 0x125c1e7880f17da 0x101623f87a90d12)) (q (w 0x203c2288c911019 0x2bc161881d0fa6 0x33740b18405128e 0x11fc25484c30f52) (w 0x207c274864d0cc2 0x2a465640af8a52 0x2a2416184f1102a 0x12a4229880f0d56))) (q (q (w 0x207c057882109d2 0x2be3c485a50a52 0x1e24057816306d1 0x2be07f8807066e) (w 0x31ca07fcb910585 0x2be294881f015e 0x2ba19bc4cf0b15 0x204a057c82306da)) (q (w 0x14a440f80af1902 0xa8e15182c2815f 0x2ba1b4c5f71ab1 0x2be294881f0c42) (w 0xdb61a28dcf0681 0xb0a05ac5fd0169 0x242c16140cb8196 0x9ee13d82c2880b))))) (q (q (q (q (w 0x167220bc5f716dd 0x68416144518d2e 0xa7e14f82c28343 0xb0a150c2a10585) (w 0xbc416142e585ca 0x34e06982c285e3 0xb0a14ec29d0585 0xa1406e40d581aa)) (q (w 0x30606082c281bb 0xb0a067c0cf0585 0x1864161447f8c26 0x134630f82c2892f) (w 0xb0a274c61d0585 0x9dc16141a7834e 0xc16142830484ef 0xb0a13cc2790585))) (q (q (w 0x6cc16141af835e 0x6d614281b48367 0xb0a0dbc285036d 0x24cc161429b8536) (w 0x14a64e182c289e3 0xb0a2abca4f0585 0x280416142eb85d6 0x162e5a782c28abb)) (q (w 0xb0a2cdcafb0585 0x1dac161459d96c6 0x174e58682c28b8f 0xb0a306c9110585) (w 0xa145b44613923e 0x18765d682c28c33 0xb0a30fca790585 0x1f7c161463f90e2)))) (q (q (q (w 0x19565f482c28c8b 0xb0a335cc0d0585 0x2eac161468b9336 0x1a764a382c28d37) (w 0xb0a352c7eb0585 0x2d6416146af8e46 0x1b5e67882c28da3 0xb0a196c32d0585)) (q (w 0xa9c16146f39a46 0x140628082c2854f 0xb0a045c08b0585 0x27fc16147039a7a) (w 0x140e28182c28e23 0xb0a180c3010585 0xd24161472390aa 0x1cc66d082c28693))) (q (q (w 0xb0a3a9cb4d0585 0x2e54161475f98c2 0x1dae60d82c28ec7 0xb0a3bbcd750585) (w 0x309416140a7814e 0x1dee5b082c28ef3 0xb0a17ec2fd0585 0x335416147858f0a)) (q (w 0x1e3e3eb82c28f13 0xb0a3c8cb210585 0x2a7c161479392c2 0x12ee25d82c28f33) (w 0xb0a0cac1950585 0xa1448647a9959a 0x1f1e41b82c28f6f 0xb0a1aec28506b9)))))) (q (q (q (q (q (w 0x143416142cf859e 0x2a605482c28a1b 0xb0a2b7c56f0585 0xf2c1614295852a) (w 0x1f5e51582c28797 0xb0a11cc2390585 0xbfc16140ed81da 0x1f6641a82c285ff)) (q (w 0xb0a1e6c3cd0585 0x1f416147dd963a 0xbb617682c280fb 0xb0a3efc7e70585) (w 0x6b416143c7878e 0xf5e1eb82c2835b 0xb0a013c0270585 0xdac16142b38566))) (q (q (w 0x1f463e882c286d7 0xb0a142c28505e9 0xa445342c38bca 0x18c445b42f5915a) (w 0x1f8e24985c08bcb 0x1dae477876b0619 0x130418247e780e6 0xd7c24a83450c32)) (q (w 0x1a444928d69062a 0x1f8c3f087e7061a 0x12562e08073030e 0x2ff2260c51d0681) (w 0x184c44347e7897a 0x249448747eb862a 0x1f8434887eb0d56 0x61c3f188331142)))) (q (q (q (w 0x1fae2e885c1092a 0x1fbe0f58aeb0741 0x1fae0f087eb0619 0x17043f5876b1021) (w 0x243c4df830c8ed7 0x1fac408876b0d56 0x12543f188331142 0x604487476b8b82)) (q (w 0x1dac45e877b0d56 0x20cc0c384950b82 0x6063f088a10fc6 0x12641de445b88b6) (w 0x92c33f448f891e 0x19046b987e9163e 0x92e34a87e11186 0x230a22dc45b1165))) (q (q (w 0x116c46b44958c52 0x126626b845b9166 0x19fe17a82d9116d 0x182e32482790c15) (w 0xa7204ac6bb0129 0xb74210476b99b6 0x1482210c58f0ed6 0xad406a80ad0086)) (q (w 0x355c3c28277080a 0x22fc5c389a08ed7 0xbac062876b01aa 0x23a40e380430a62) (w 0x9dc25d8405056a 0x31647f8d570f0a 0x357206ac1750d81 0x1df20bac3f10806))))) (q (q (q (q (w 0x1fec20181750582 0xf0c43a417582de 0xb4a175c4690583 0x1a0a25dc48709be) (w 0xe9226fc67b066a 0x130c33d45318306 0x18c4424467b8c8e 0xa445381bb8376)) (q (w 0x6a616c81a88ed7 0x108c21e84d708cd 0x58c1b547858732 0x1d8c34589070f42) (w 0xdae13b84e90f26 0x233c3fd892503c9 0x250c0d447638f0a 0x1d8e3b187a10fc7))) (q (q (w 0x6343f5c629120d 0x2a428188e910fa 0x1e82054c76304ee 0x1d8e23b848b0692) (w 0x23fc2a18177146e 0x61c3fd81a90ef6 0xd7c47f417791ba 0x1e843938573103e)) (q (w 0x7940c387fb124a 0x2a446e81770352 0x189442c8785119e 0x1fec16782388153) (w 0x233a0bbc8590152 0x7a421880730902 0x1cac39486cb0e1a 0x3304467407383c2)))) (q (q (q (w 0x3f40c6890708aa 0x1cc5aa423984ee 0xa5408c81990096 0xc040bd80cb0f22) (w 0x1c441ad82390f42 0x3f42b781bd0ff6 0x2a72039c8dd0a96 0xe8c1e883f10126)) (q (w 0x12c01c806b08aa 0xe640bd83490232 0x3f41db856f0e22 0x294a11cc65504ee) (w 0x1154467435f82c6 0x1c5c11c87a106be 0x2f0c3b18a0b0de2 0x2dc32a80a7052a))) (q (q (w 0x108c0f0854b00e6 0x5dc46e835b028e 0x1c4436083b7035a 0x3f40c689070ff6) (w 0x216413b80a9117e 0x268406080a680e7 0x1cc40f8b390342 0x1c441db86c1035a)) (q (w 0x2a445f87fb01fa 0x1f4a039c85904ee 0xb0454e41778972 0x2a7211cc2090126) (w 0xe2422783dd07d6 0xd3403a81450472 0x107c07e811500d6 0x269408c42399342))))))) (q (q (q (q (q (q (w 0x1e8417b82390583 0x233c0c6890702ee 0x4040ee814708aa 0x268413f83b70412) (w 0x2694436417781fa 0x5dc133806b0232 0x115446784b9076e 0x9fc0c689070732)) (q (w 0x2c520bbc0fd1342 0x63448381771a62 0x5de07e89a104fe 0x57c0bd8c9d0f41) (w 0x115446784b902ee 0x268413f818d120e 0x12e441d417781fa 0x136a11cc48307fe))) (q (q (w 0x241c2d284a9176e 0x1df41ff815f0472 0x1e8424180bb0306 0xd360c388cf02f6) (w 0x2b0411586631209 0x241c19a832f03fa 0x15fc3018d9111f6 0x7346048bd5131e)) (q (w 0x1e841a68b390cee 0x1fec0c3817b119e 0x241a197c00b01fa 0x1445ea877d0472) (w 0x58c06e81190072 0xd3600584230266 0x143c26d8bdb11b9 0x4f41b784770462)))) (q (q (q (w 0x31746a187b70282 0x1df422783ff02ca 0x108c08a80510076 0x19b400581470732) (w 0x8c622a88cf0972 0x19a459985a311b9 0x11dc2408955120a 0x5944398bb90e2e)) (q (w 0xbac0a145438972 0x36dc020844f18ba 0x2e9403a809b0146 0x46405b85430efa) (w 0x17f430382f70462 0xaec15c8d6d0c06 0x3f40a38aaf042e 0x5dc22a88cf0016))) (q (q (w 0x2e945e742178ff6 0x2c52118c20b0efa 0xd343d0821703b2 0x5dc1978455119e) (w 0xa1446e421781fa 0x23fc5eb857d1bfa 0x74c3478d9111ca 0x2d7c48285fd03b2)) (q (w 0x1a7c0c68bd50fce 0xe6410b8907062a 0x233c1a687a10ff6 0x3f40bb832f08aa) (w 0xf7c2228576842f 0x8c405180410bd2 0x150c0d282290efa 0x17d448380b703fa))))) (q (q (q (q (w 0x9f46c888e511f6 0x15fc6ca86030c0e 0x7346048bd5194a 0x1e8410b8b390cee) (w 0xcbc22a88cf069a 0x1fec1cc81770016 0x78c0a2404181fa 0x23720bbc20b05ee)) (q (w 0xd6c2c6868f0a0e 0x309c53186a3120e 0xb7417d89050902 0x23a44eb85fd0a7e) (w 0xedc3f38b5f0576 0x5dc6b68dad1b22 0x8400d83ff02ca 0x207c08c877d0096))) (q (q (w 0xe6467e89a5190e 0xc00287fb028e 0x18643278ac883c7 0xaec47484bd13ae) (w 0x1fec6b68dad1b22 0x1a3c5e8882a842f 0x2b044838315068a 0x58c17c8221120a)) (q (w 0x24141ed8ba48443 0x241a118c69f0166 0x82c1108231107a 0x2ec0b18483042e) (w 0x115446781e30f42 0x2d7a0f1c04101fa 0x105c331850f066a 0x23744c081b10b46)))) (q (q (q (w 0x25542188ce306ae 0x2b0426d89050e2e 0x120c05d815f0972 0x88634483ec842f) (w 0x884118c82b1209 0x85c483818d0bfa 0xffc0bd87a102be 0x61c46781830efa)) (q (w 0x85c17c8230842f 0x60c3be83ff02be 0x61c467817b0f42 0x19f4415894a842f) (w 0x9143018239120e 0x35b46c883b70576 0x1df43d083ff042e 0x61c0c1817b119e))) (q (q (w 0x3f402081e302be 0x2a442c88bf0ff6 0x113c07b8c628083 0x2fc1d640a985ae) (w 0x100445e41e38192 0x1bdc3a486cb0c6a 0x154c3a287330e8e 0x12040c088b2842f)) (q (w 0xe5c2c542318846 0x96c0c1833c8473 0xbae3478596850b 0x1a5c1b68a0911e9) (w 0xcd6318884a865f 0x10ba1a6c0290bc9 0x3214337436d8a6e 0x22dc29b875b116a)))))) (q (q (q (q (q (w 0x103c11e43b78052 0x1bc49183b5075e 0x1400180c90a8a 0xe5c4c143db82f2) (w 0x1a2c13b80cf0fba 0xf7e3f0847f0ebe 0x1f8415881f50929 0xfb645f8029116e)) (q (w 0x1b0c2fa863d067d 0xfb438782b504fa 0x22fc3f0839700be 0xad45778494856b) (w 0x22fc01488b71322 0xadc13f8bdc856b 0xedc19d83310232 0x1f8433b88fd1182))) (q (q (w 0x119444684991166 0xad445f8991117a 0x83e34a820e8677 0x83c30c817b0f91) (w 0x1b0c0fe81a30432 0x17c13e82af0562 0x1e540b184ba841f 0x23f44728c8b1182)) (q (w 0x1ecc1078a1d03ea 0xad419d839701ea 0x264444688bd07fa 0x126445987e108ca) (w 0x26aa107c8bf07be 0x22fc01488b706da 0xac657884f6855f 0xd6c299819915aa)))) (q (q (q (w 0xabc45e882d18f6 0xabe45f8029116e 0xa445b818d0929 0x365215ac8bf0bfa) (w 0x17c15787950c72 0x230445a82b5072e 0x18442dc860f1142 0x22fc1ef87e1041e)) (q (w 0x3241578794841f 0x230445a83970216 0x16e430782b51142 0x83c45f83df0c22) (w 0x1a5408989708217 0x22d41308d0e855f 0x18f46fe86771b22 0xedc3378115021a))) (q (q (w 0x1f8410782af1182 0x11944468991117a 0x22fc24c88b30216 0x83e0148ad08217) (w 0x1a3424a42af9186 0x22dc0858334856b 0x22fa085c8bf0052 0x60c3b8433b869a)) (q (w 0xc0c39486f71a56 0x14bc45a835b0e62 0x19bc4d58113021e 0x1264459869318e2) (w 0x212c2dc810b1022 0x7ca1a6c8bf0676 0x1dc44d583ff04aa 0x22f429c85b30306))))) (q (q (q (q (w 0xa445b84b9069a 0x204424c88b3117e 0x20ea1a6c15f0216 0x1e9c5cf836d8952) (w 0x120c1ff824b1ae6 0x19bc4d589a90af2 0x60c4dc87950ee2 0x22cc01487e102f6)) (q (w 0x1a140af810b0932 0x23041a688bf1186 0x23041a688c307a6 0x2d0a125c8bf0fc2) (w 0xd361ff835b0bba 0x15a441688b50a7e 0xede01488b70ba2 0x274404b81350ca1))) (q (q (w 0x1c5c35d8955122e 0x138c537804f0e42 0x95420185391356 0xedc1efc8bd07a7) (w 0x1e543b888a10eda 0x22dc0bd818308be 0x204424c88b30052 0x92c45f815f0216)) (q (w 0x92c0b987b28497 0x22cc240866e8497 0x8621dbc8bf0932 0xd1c2e3823b148e) (w 0xf1c03487a700fa 0x42c3f082a70d2a 0x22da034c8bf0496 0x42c408802907be)))) (q (q (q (w 0x228403488c1076e 0x1f43b8816701a6 0x1f645f84991166 0x212c03e83a51575) (w 0x1f841a08347065a 0xad445f847f0496 0x1f645f8029116e 0x1f423f868b13a5)) (q (w 0x36cc45f868d1186 0x1f41b2829d04f2 0x91a03ec8bf0496 0xf4a11dc3190622) (w 0x184c45e877102ce 0x117c450823b079a 0x12644598029116e 0x22fc125810b1022))) (q (q (w 0x1b0403488c1076e 0x22fa034c07d0fc2 0x22fc034868d055e 0x1f633788be80d3) (w 0x26aa107c20f117d 0x21941f288c10056 0xcec425820f1186 0x126445987e10ba2)) (q (w 0xae03e88bf0496 0xb8c36a8569178d 0x212a107c0bb0906 0x2304516823b8676) (w 0x1f401588bd041e 0x126445987e100d2 0xae45f824b0216 0x1f8445e88a50669))))))))) (q (q (q (q (q (q (q (q (w 0x1e5445f8029116e 0x146c24a40698056 0xac3ca80690ba2 0x22dc3f0810b0496) (w 0xae11d88bf0052 0x9ec15040698c4e 0xac31a82fe80fb 0xcfc16e83908217)) (q (w 0x1acc254815f02f6 0x1f845f986991422 0x23bc18a845b0d1e 0xac2e0802b117a) (w 0x230417186b0841f 0x10641c9423b8f2a 0x1a3c62942478836 0xc601886ac8497))) (q (q (w 0x462153c3fd1b91 0x1f5a157c05101f6 0xf2405842b58366 0x10aa058c4a3004a) (w 0x32c445f42ff8776 0x18cc015432d9136 0xa7219ac62708aa 0x924195433b834e)) (q (w 0x14cc158870a8657 0x1992158cce306b6 0x4c21c8c6631766 0x4c60a1809b00fe) (w 0xe8c1ce80190061 0xc62f585d68033 0x1e8a1c9cc3f1091 0x21221d1c76d0fe2)))) (q (q (q (w 0x2c40a243b79526 0xf1e2018a128163 0x5ac0a982d10d79 0xcd4249884a82a7) (w 0xe7e019839e866b 0xf363f0865911dd 0x2504246864d01b5 0x18d42e883cd0c2e)) (q (w 0x2a1c3ca43cd841e 0x1cfc4aa88a11166 0x153c19a83cd0c6e 0x1cd219ac2c5041e) (w 0xb146c58c890c2a 0x25544508335179a 0x153c1e686370e7e 0x212a19ac2c5041e))) (q (q (w 0x1e540bd869f00d2 0xf3445083350176 0x2160b88084866b 0x18d406d810f0b15) (w 0x1e520b8c02b1186 0x8c424388a101b2 0x1d546b080a681b3 0x9dc47786531832)) (q (w 0x2304067858f01b2 0x212c22d869f0472 0x1f8410780690a82 0x5c408588b50056) (w 0x36601586211186 0x1f42085c627119d 0x231a0b8c4970d4a 0x81405743cd8c46))))) (q (q (q (q (w 0xf7e2028dc6840b 0x1c17888970222 0x46407e8dc687cb 0x10be46780cf07db) (w 0x10bc1efc10f07bd 0x225c22c88cf07ca 0xfb21f2c00705e2 0x225c1ef80cf0b36)) (q (w 0x233c00383e5035a 0x1164467812708b2 0xf7e06c845501b2 0xa721f2c6210e99) (w 0x8e46e343ed85e6 0xf7c22a862111a6 0x116446743df81b2 0xf7e06c845507be))) (q (q (w 0x1e9c34e83cf17bd 0x181c150442f892e 0x107c5ce44318bf2 0x6e426c837501e2) (w 0x257437b83fd14ba 0xfb606583ec8373 0x153c2a98193108d 0x1ac2988c04891b)) (q (w 0x59c4fe44938f9e 0x1db43c6849587fe 0xfb416e84530ece 0x7e00f859b00b6) (w 0x143416e81b918f9 0x30442b8dfd109e 0x1fdc24983931092 0x193c423801f08a6)))) (q (q (q (w 0xfba00fc0af0096 0x28cc053870b0332 0x1d3445888e10182 0xe8a0dcc48d0c42) (w 0x4540dc847705fa 0x256c35085d10326 0x166c3cc806b0306 0xc4418a82cf05e2)) (q (w 0x9dc07e84051ada 0x18d426b801f16b6 0x200200fc64f015e 0x56a035c8471492) (w 0x188406587df17f6 0x59c0b2878d0f5a 0x16c412a8ca302be 0x13ac59f852d10ae))) (q (q (w 0x21420dcc3ff0ade 0x1ac0dc82fd8c46 0xe4c424876707fe 0xd401d856f108e) (w 0x3ec22980510072 0x2bc246801f001a 0x189c22b804b0c9e 0x36200fc3df01b2)) (q (w 0xbc40d6403988ae 0x188c6a288a6835b 0x21420dcc71712aa 0x189c3118ca70472) (w 0x22c411c88488623 0x34c06786210c4e 0xfbe07e858a8473 0x30406787f70e9a)))))) (q (q (q (q (q (w 0x2ec42028bfa8927 0x124c07d820d02c6 0x2edc26e86270c42 0x2dc06c84a90472) (w 0xf7c06580d30eda 0xc540558ca68473 0x12ee07d8277080a 0xcf4341824f0899)) (q (w 0x215c50f82c3112e 0xe9430085fb0c12 0x1c2c089844f0e66 0x1b346028d45071e) (w 0x3407d84bb0622 0x1d4416e80cf01b2 0x32c069876d016e 0x1884249400d87be))) (q (q (w 0x12ec00688468927 0x3631380d90926 0x1fc0aa833302b5 0x25fc0dc835e82ab) (w 0x101418a80ab0f62 0x189c42482770d36 0x344b5850101f6 0x32c069876d0472)) (q (w 0x2bc1ef80d9016e 0xc54596400d8072 0x114c42480fd080a 0x29f426340ab8c4e) (w 0x211c1fe88568373 0x6e40c1811901fa 0x29c1e580c68473 0x6b442788970366)))) (q (q (q (w 0x215c3fb88511bfa 0x3c407d8449108e 0x29e5d3811901fa 0x3f407d850d143d) (w 0x9540278096818f 0x162c1068767026a 0x215c16e866d018e 0x1c845db891b0d76)) (q (w 0x5ec0c184e313fa 0x120411c80a702be 0x27a2053c3ef108e 0xffc027806b12da) (w 0xe94298815f0ece 0xfbc4238851014e 0x2ac2408ba70c46 0x1ae0578627091a))) (q (q (w 0x2002053c1730a2d 0x1e045bd83ff009e 0x60c2f986210902 0x3f42028119059e) (w 0x12340358b0716b6 0xe400680ab0c4e 0x2bc1ef80d9003e 0x1e9c089868a801b)) (q (w 0xbb4188401f892e 0x9dc07f801f145a 0xa5461c87a7092e 0x301201ccc05001a) (w 0x1954602406b8602 0x30146b684048157 0x155c60240c7835e 0x30429080fb018e))))) (q (q (q (q (w 0x30e43d38497019e 0x36400682950072 0x2ae00682950156 0x10dc1e1832b0af5) (w 0x313c19f8173003e 0x16543ec87c5004e 0x1ac055869707ae 0x18d41ef84d70072)) (q (w 0xa5461c87a7092e 0x55200fc423001a 0x114c59640278306 0x115c00f403981b2) (w 0x31ba00fc0d90072 0x15b463381710226 0x1a74320842f0dfa 0x114c00f86a50d12))) (q (q (w 0xa5424b87a71872 0xf7c26b80d9001a 0x4640568564801b 0x7dc13c864905b6) (w 0x68444b833d0d86 0xbcc0bd83ed0676 0x1a0a00fcd570196 0x11243608339185e)) (q (w 0x17c19d88970796 0x3ec29081ad034e 0xe66ab877901e2 0x113c2e285c90729) (w 0x11ac511406b8d06 0xef2055c4a9099a 0x1ac239812d0e3a 0x1ec2d483d50156)))) (q (q (q (w 0xbc417286c10662 0x104c14a8d5705ba 0x1484379841f09ae 0x225c19e406b88ae) (w 0x1ac14e81a103ee 0x194290861f06e6 0xe408c805700be 0xa5400f876d0946)) (q (w 0x115c6ab87790f1e 0x13b201cc4d70116 0x192413c860b0a3e 0x3ac441804880d7) (w 0x1a0c03586050886 0x130c095406b8c92 0x7e4035407b899a 0x1ae13c829f03de))) (q (q (w 0x113c1c5838f0b99 0x1ec341806b0bf6 0x1d9413c864905b6 0x355c19e86c304ae) (w 0x13a430482c280d7 0x7440238577089e 0xccc0d0852903fa 0x11e31a851d0cea)) (q (w 0x1b0414d83390391 0x3ec02b804700d6 0xe406780c10a42 0x7c6ab84570ef2) (w 0x189c21588488073 0x138c38b8955008f 0xb744fe406b8372 0x189c50f407b82be))))))) (q (q (q (q (q (q (w 0x2dc03d86d71236 0x57c0dc84e300d6 0x1db401c818308ae 0xfbc3c78295003e) (w 0x2aa00fc4d70116 0xe64fa876d05ba 0x684298859313c6 0x7c3c482950322)) (q (w 0xc42035c4d70116 0x7c03589bb0ac2 0x1ae1ef800d01b2 0x33fc00881170749) (w 0x7c1f7806b00ae 0x4606c800d07be 0xcec29885930071 0x4400380cf035a))) (q (q (w 0x36400f8789052a 0xf7c26b800d0116 0x329c07e8776800f 0x3640068007180a) (w 0x3651b88dc800f 0x463df862d00e5 0x7e0a3862d0c39 0x1f2013c0270d5d)) (q (w 0x12543be40398182 0x1ae24380a700b6 0x2682039c0fd1605 0xd3203dc0f101f6) (w 0x7c483407d8a96 0x226c008800701b2 0x241c22988ad08ae 0x36422c800701b2)))) (q (q (q (w 0x27f40358d9e8023 0x1e8406783fd090e 0x1df200fc45911fe 0x58c0b387bf058e) (w 0x7c03d89fd02be 0xb744fa88ff07fa 0x1fec17888970d82 0x116417987a1090e)) (q (w 0x338200fc7a7052a 0x2ba035c1630952 0x1efa055c8dd00fa 0x26ac00f84cd00d6) (w 0x1e9c17982950f42 0x4422c83df05ba 0x86200fc00701b2 0x6bc305889705d6))) (q (q (w 0x1c5c14888dd09d2 0x57c254844109b6 0x120414e83ff0862 0x14c43be86a5052a) (w 0x22b43fd83a50226 0x2aa035c45908a6 0x1ac4fa81a1035e 0x44c3be8481053a)) (q (w 0x1a941d28531052a 0x116422988ad0ff6 0x2f7c115839080d7 0xa54278894b0c82) (w 0x2ae336819918b2 0x252c320842f18dd 0x2b14336829509e2 0x1d54055829d0226))))) (q (q (q (q (w 0x23fc46e835b0e12 0x1efc013877c8157 0x9e254816302ce 0x138a056c9550ba5) (w 0x1fec26b82a7004e 0x9e3d088ff07fa 0x32c01380ad0e2d 0xad427480391342)) (q (w 0xdd40eb4027915a 0x59c1e989e911d2 0x13c3fd821907fa 0x317413540ad9356) (w 0xec22784cd104a 0x2b43d0817b0232 0x225c10c82850efa 0x2bc0cb860904f2))) (q (q (w 0x10c436b82a1035e 0x115c3fd8027053a 0xe44d0807b11fe 0x1ac05582b509d2) (w 0x116422988ad1356 0xf7c003801101b2 0x35cc5de4027803e 0x13a401382951296)) (q (w 0x22b43fd866d0156 0x26ac035845908a6 0xf7c0038011003e 0x1a7414a401f81b2) (w 0x22b400f84770902 0x1c008845908a6 0x6a2003c0d907be 0x2c9400340119ae2)))) (q (q (q (w 0x10f434580da803f 0x2c42013c4e9000e 0x18ac483803b8f52 0x13a401c89a1000e) (w 0x25bc0ad4039856a 0x10f406a825f0762 0x20c17282f3000e 0x1fec30986a10d82)) (q (w 0x3122035c7a702e6 0x1e840b3848705ba 0x1e9c48282f3000e 0xfc44fd40ab920e) (w 0x121c055877d00d6 0xbc448287a11176 0x1fec16e87a705e6 0x241c00384b109ae))) (q (q (w 0x2ae0f2800680d7 0x2b7a056c0f3132d 0x22c0d080ed04de 0xa740c88007087a) (w 0x31c0138bc2818f 0x5cc055831b067a 0x53427e4027853a 0xfc413c87c705b6)) (q (w 0xf1c2ec877d174a 0x121c5cb87170e5e 0x2ebc0b9833d049e 0xad446e858f015e) (w 0x1cbc64f877c81ab 0x3543d084210f96 0x23745d781190b1e 0x9c15a859b0046)))))) (q (q (q (q (q (w 0x2bc0cc88cf11fe 0xa740c883a5018e 0x1a2414a833d049e 0x2ac0b9831b0682) (w 0x17dc30182a0804f 0x3563128006818f 0x6a424081631239 0x2ebc27a40d98966)) (q (w 0x3143aa80af0e4a 0x3643d080db158a 0x12043df88dd0b1e 0xa84467802709d2) (w 0x1c8c0cc843d06ca 0x6a42e8829d0322 0x2cdc19f40c5800e 0x15e206cc8970432))) (q (q (w 0x119406c81af0342 0x3ae01487030d1a 0x31413c82771622 0xa740c880c7000e) (w 0x64407540c58ba2 0x163c49440eb84f2 0x2ebc2018255052a 0x1e843be817111ba)) (q (w 0x57c0bd8183035e 0x12cc13c8db301b2 0x233c00380270f7e 0x3ac456808b015e) (w 0x1c8c06280c70ba2 0x1372076c29d0322 0x58c2438b970e2e 0x2ebc46780070966)))) (q (q (q (w 0x23742c7808b015e 0x4f46fa834881e3 0x2dcc07887a102f6 0x9c3df829d0332) (w 0x3b44a580390116 0x9e413d80eb115a 0x644391866d018e 0xe606285d1053a)) (q (w 0xe41b287991159 0xc5406d4039818a 0x1a3c21e8a05067e 0x11bc1f488748117) (w 0xb6c5a3867d1aee 0x1a3c045820b061e 0x10f41b2802711fe 0x64439180c7000e))) (q (q (w 0x7a013c039053a 0x1042045c02704ee 0x137c2f88d7707ba 0x1d741d1807c818b) (w 0x11d41ea8bef144a 0x31433c85bd0bc2 0x8ac11480af0252 0x2afc19f876b0946)) (q (w 0x1a942988a4d1ba2 0x36cc06c8d350ad2 0x20b42b885e308be 0x22c381868d01d6) (w 0x17f4304827904f6 0x1c21e8039004e 0xa740c88723018e 0x189c424402781aa))))) (q (q (q (q (w 0x1eb43c187668073 0x18ac003408b909a 0x1c1b281e4818b 0x9dc52040c7804e) (w 0x9c05580c70052 0xa45204027800e 0x1dca00fc01f000e 0x11ac3da879702c2)) (q (w 0x1ae03588ce8157 0x378a063c45f0ed9 0x1c3f286c11832 0x3ae00f8277004e) (w 0x1a8c470858f1205 0x119405581b91892 0x90c159810f0136 0x18fc4ee8ae316e6))) (q (q (w 0x7d45c9855d080a 0xbcc3b682dd08fe 0x1b0460c82f11ada 0x1e9c14a801f04ee) (w 0x2ae0758007004e 0x365c3608c191435 0x9c003801f04ee 0x2ae00f8d970156)) (q (w 0x1e4c1b5806b0f7d 0xa54075876d003e 0x3ae01382f30f4e 0x101436882b301dd) (w 0x35b4055850301d6 0x7c01382f11b2e 0x9c6cb86c1143a 0x2ae06a801f04ee)))) (q (q (q (w 0x37c3df84b3087d 0x1c0fa858b0b3a 0x31c3d040eb84ee 0xd7c3df40c7890e) (w 0x25740758c0f00d6 0x195c3a787571226 0x65421182dd0f42 0x354063801f09a2)) (q (w 0xbcc3d382950156 0x1ae003837d004e 0x24ea063c45f0155 0x3ae06a80ab0846) (w 0x3064063806b11d1 0x9c05581950d82 0x3ac06a801f04ee 0x1ae06a80c7119e))) (q (q (w 0x2c6c34887790ea5 0x9dc01386c11832 0x1ac23181871b2e 0x7e0038625003e) (w 0x2ba013c62f000d 0xec4d0405780ae 0x7c31280c1019e 0xee00381e5000e)) (q (w 0x118c01d406b88ca 0x370450987748157 0x34e447681130546 0x1c5c05588c7018a) (w 0x122c035851912aa 0x19fc453879b052a 0xec01486350d9e 0x2dc06580d3004e)))))))) (q (q (q (q (q (q (w 0x1e003843d003e 0x146c520401f9286 0x7c3cd898702f6 0x9e01486cf0d1a) (w 0x5ec0138a2f13e1 0x1a34367801f0f36 0x2ba200fc62f0052 0x7e00f80290c5e)) (q (w 0x7c013c4590055 0xf84049401f8c6a 0x82413386d30146 0x255a015c05b0306) (w 0x6a4013403b816e 0xbd200fc635003e 0x7e31a801f0376 0x7a013c4b110cd))) (q (q (w 0x804057401f88be 0x2ae014810a80d7 0x132447b85ff1889 0x2ae055884c8183) (w 0x31a405540c5862a 0x3142db868f0cfa 0x22cc01481fa8157 0xa4c05740c58156)) (q (w 0x3f430640c786c6 0x1a3c44b83428197 0x34e3208962819f 0x35626184c90779) (w 0x2f9a075c4170cd1 0x1482076c49d0922 0x1d0c45440ef8d2e 0x188c3108bf50e9a)))) (q (q (q (w 0x3bc31387f7072e 0xeb41dc83b30a42 0x5427b8dab0c4a 0x1c7c063835b0176) (w 0xecc31287d508ae 0x67c2a483ad0772 0x1f544c580af0e26 0x114c3ea40158c4a)) (q (w 0x3be6ab834e818f 0x2684063c625018d 0x15d405740f1803e 0x3fe311880a81f7) (w 0x148430a85951072 0x1d2a077c74b01de 0x560778d3b002a 0x1d2c290832319fd))) (q (q (w 0x54310874d1a76 0xee407884ff1bb2 0x34ec1d983ad0e96 0x1a63198068802b) (w 0xba2077ccd1000d 0x85409240f19aae 0x43e0b9871c8217 0x152089c179190d)) (q (w 0xc64125405582da 0x4960bf88f0822f 0x319a094c615086d 0x5cc495412b8c82) (w 0x53667a8d90825b 0xaa0aac5830b69 0xa4222402b8006 0x5862a383848053))))) (q (q (q (q (w 0x20120b8c06f1be1 0x12bc39b418782de 0x40e04481028323 0x2ba0b6c16d0f95) (w 0x98c057419584c2 0x68613280ae832f 0x2ba0d1c1a3015d 0x9b405741a784ae)) (q (w 0x6be13780ae835b 0x2ba0d9c55b015d 0x159c05741bb8ac2 0x75e13880ae8393) (w 0x2ba0f7c259015d 0x17c057406580ca 0x17602e80ae80bf 0x2ba029c053015d))) (q (q (w 0x72c05741c7838e 0x7460e880ae8397 0x2ba0e7c1cf015d 0x6ac05741a5834a) (w 0x18e03180ae8357 0x2ba0f8c1f1015d 0x7f405741cd839a 0x2be10180ae83eb)) (q (w 0x7720edc1e103b5 0x7840da41dd83c2 0x6de0f081b6836b 0x4c20f0c1e104e9) (w 0x174420041318016 0x5600a800683ef 0xd44290840b07c9 0x11644d041f981fe)))) (q (q (q (w 0xb1400341f983f2 0x7f618a84fa83f7 0x202a100c68f0bbd 0xd5429086231742) (w 0x3fc0dd83e506a2 0x76a07fcd570a42 0x355c0fc42038482 0x7e638986250faa)) (q (w 0x83631284550fa9 0x1cfc14884570e3d 0x83442284810c6e 0x7e42a486250faa) (w 0x31c39d8015058a 0x268200ac0ff000e 0xaea00ac015003e 0x71c47240c7839e))) (q (q (w 0xc4c3d782bb067a 0x143a07fc2a9020a 0x40400a41f98c36 0x174051420d80be) (w 0x148a10ac071032e 0x2c8c5ea818d0c06 0x6840f782188473 0x1341cf81e88343)) (q (w 0x25a0f7c6f10d8a 0x241204bc167026a 0x1f4456849b17b2 0x252a09ac54b08ee) (w 0x2414120c7fd0c5a 0x25c3d081351862 0x1ae439c8869016e 0x1b2436582dd133e)))))) (q (q (q (q (q (w 0x95453089650d8a 0xffc02782bf0ba2 0x25e2a5819f09de 0x17fc30083e70151) (w 0x36940ad81570bee 0x5ac07b84cd023e 0x47e0e78af88153 0xd60518035013d)) (q (w 0x7e2011c0230369 0x9246bd409f8ec2 0x73c27588d50a4e 0x9260d181f4826b) (w 0x41e0e681070575 0x231a090c1210501 0x812062c623018a 0x7345ea41d783ae))) (q (q (w 0x7c126424b81f2 0x2162658084849b 0x3544057827d0341 0x8360e7820c8343) (w 0xaec15c838d015d 0x47440b801484af 0x9660ab815b0236 0x922015c0710055)) (q (w 0x13cc00a819500be 0x17f4303860904fe 0x1c608f824b039e 0x129429381c91865) (w 0x8442e286030c0e 0x47c12581cf0412 0x2942038c31500e2 0x14c62b41c98366)))) (q (q (q (w 0x1ae12b806a8493 0x2fba02ec05d03ad 0x185409580d30986 0x75e3f2865907f6) (w 0xb1414980ef0d3d 0x17f430b811f1146 0x130c5f7842f01a6 0x1f9432c83fb0cc2)) (q (w 0x3be1b881d7118a 0x1b6208fc5bf1a65 0x75e16280bb0906 0x1baa12bc5bf03f9) (w 0xc54083425f8c4e 0x108c4198cbb04c3 0x237c0eb829484c7 0x29d431188ea84cb))) (q (q (w 0x98e3d1826304ca 0x2fca132c625041d 0x16dc0ee426b8636 0x63430181170cfa) (w 0x45e18a8d7b01fa 0x16ec4bc80f10251 0x3c62f685550b2a 0x108c0eb88e116f2)) (q (w 0x130c3308dc28253 0x189c0c7885684db 0x22520c7c0d30bfa 0x9b41de818f0cb2) (w 0x3c0098014831f 0x3e32380098012 0x1422009c59f0be1 0x9b630a85a3034a))))) (q (q (q (w 0x15e02b805f0029 0x8a466489d90135 0x1940cb8205015e 0x73402981f48137) (w 0x2be266895280a7 0x65e05c84250031 0x310a114c9f90e5d 0xfcc25b426f86ae)) (q (w 0x1dc04083bc84e3 0x144201ac0350142 0x654260408181e6 0x2afc17d817b0143) (w 0x9146bd40f38d12 0x19346af83150b9a 0x188c475824590a2 0x15c55042758c4e))) (q (q (w 0x98456380fd002a 0x188c428879b02f6 0xc213bc0071286 0xcf41278195034e) (w 0x2a618d80a88063 0x9d613a862704ed 0x1a3c46882571099 0x23ac12b885084ef)) (q (w 0x9d46ab868f0c46 0x12a46a042798c4e 0x98407e8163192a 0x21443dc879b062a) (w 0x355c55f898d000e 0x189c311868f035e 0x9d4062827904ea 0x26188aa))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,25691666153878105062809606),(3,52),(4,14631420108),(6,614087172869493162724177911881),(7,140204578554060),(8,1531277205459083332),(9,77380144857950869467300013),(10,9798992004),(12,8296317647994327530687072294838290),(15,249),(17,774709855079800873),(18,116561655931021),(19,959336547672137823),(20,594283158466672309414565298359),(21,95118360191109),(22,5111761501465224958596606862622853),(24,4204037589510260213450387962679298898751258664),(26,4868318109604165922084120947654791),(27,104465886683271),(28,116560447348820),(29,5497566634812522537040),(32,74957828417530803249389599),(34,126457260597399),(35,12544740833307176697876),(41,6752301054681798467624),(42,7564070381167729320071),(43,9799016488),(46,8892375568811239186472),(47,9195003944),(49,110510113595432),(50,9731907624),(52,1753143),(53,8560113500202573299752),(54,14315015698960621871108),(56,9408879926765820330024),(57,1117010915222347896),(61,1117010915222388856),(62,30528956027997586175893521),(64,1076447732250574991),(66,7933032301282249064593),(69,871577494218132623506589581366),(70,69823804974946434722029711),(71,927845989125062799),(74,130869171668525777130995720),(75,337586694979655611489160575942016268312593),(77,8560068460908301656104),(79,71335072956957909446852756),(80,77380661141587906515640360),(83,118208171507848),(84,77077876473534115690569885),(85,9408924972110694768736),(86,905311496703213703),(87,1153061706769293471),(88,41875225651923098187490784342059417740),(89,1148521271354851488),(90,9039850436711890976915),(96,9408924972660920344783),(98,1148550411164000352),(99,1040435979809374248),(101,9408807852128613974068),(103,77077913177849636404347040),(105,9445881522748867059900),(106,1148549861341847756),(108,77380661420817132471812258),(109,16644751542),(110,7822122130718134927413),(117,626471413061293559543624073380),(118,9335047910076594757686),(119,5192928284427944667764973961478217),(120,77380587593332083373277346),(121,9408978977368574992424),(125,132506789158952),(127,64986515105338801855373352),(128,118209782268051),(129,42207857213995476752897974104795373703),(131,968378385771323432),(132,963870386419851397),(133,986391135013683357),(135,140202162643103),(137,86321730297989),(139,77380661380299579030814761),(143,1148557009375502498),(144,7748474770410060284051),(146,1153022120793710737),(147,139653010104416),(148,2854841154338435264138553616985242138881368093),(149,1148557008570138786),(150,1085494516407263391),(152,299484708166864559185074212738830611579015),(154,628946084066479765022903296040),(166,100616992293014),(169,57430138360374167539466384),(170,38085258954455229361668140),(172,67102393593621030745907342),(176,4464566979983315640376),(180,262460819450183661710485979152),(182,470474040419427630577121108108),(184,66801010639403517983391877),(186,41209293161217884968948253855138455633),(187,52291945368091361583186060),(192,1013427578130604118),(194,67),(195,67101913865684573723173006),(196,7181353014),(197,15089819494550180372486),(198,140200014921878),(199,5192928284428276668638551222460528),(200,31435650370187261385113608),(201,824225259779063860),(202,11879686184),(203,67963434172373460583078148600001634325),(208,596757224566015142690764685352),(209,95118829854760),(210,125905692565544),(211,11879702568),(212,8322211925),(213,125905155432488),(214,11879456808),(215,16174686248),(217,128108608659496),(218,774709854475821097),(219,1026915284113858601),(220,1080973871396167761),(221,132506789404712),(225,9335169516062693638264),(226,262474118076966323544475885574),(227,100617059360808),(228,1040457421292879912),(229,127005338427432),(230,100616522227752),(231,127005875298344),(232,127004801294376),(235,36573732722541318520512541),(237,819750800901324841),(238,1035923583015108649),(239,13577312602189103489072),(240,8855234388183684874281),(241,923326994590113926),(242,17047683159),(247,1029997547450277279399946780679),(248,91820295004200),(249,279807698175895012607363776544),(250,792724804889280552),(251,4103783616181501415114183365229335972248100881),(252,8707894651364685938852),(253,8120639529),(254,77380661380307825703968930),(255,2535563669436711720926666868187157),(256,1148550412104032422),(257,860287595594170409),(258,1044931881580167208),(259,1783483730447679532),(262,8523364136588206456872),(263,140202094755926),(265,140204712902815),(266,7674624745369370665000),(267,513186355638991988933281928833891565903889),(268,102266259734690),(270,15385147558008480768045),(271,9003042556542897758381),(272,1148557009576452269),(276,202868284686396),(280,7895769480027804713045),(284,77077544396111991228784790),(285,1032518162986551943276192505876),(286,515045321926098099812703469702),(287,633902378359568160581247025340),(288,344405636788797412576405828051358696013879),(290,77078356133924275755991094),(291,117112150016204),(292,53198639737299335484858408),(293,140200014569512),(294,15034138720),(297,111225787599515054718165033),(299,77380661434357071364939938),(300,4503165401215386987793049950797956),(303,9408979013656820785252),(304,77077507471090395449565224),(305,5172638443554512413751630929600597),(306,140202094829680),(309,1148550411634589855),(310,9335097462319832473640),(311,1878109354898235477),(312,12986944727638216351775),(315,631422266302686890898018271286),(321,1148548761762881695),(322,104466222538897),(325,126034354072502719222325301),(328,1878056576125411401),(329,30528513220555479965835284),(330,16912449588),(331,8523242539399945379985),(332,139654621479032),(338,8855324468973063422084),(339,106390084321065885277790281),(342,936836143399403655),(343,968361890748178567),(344,31133566511757490439618580),(352,74959304481358209885454456),(356,87421107708039),(360,113260906021007),(361,1711436584387518493),(362,8560329705974398378119),(363,1099002567986733211),(364,16979255381),(375,76473782525628771802038429),(382,126456051998774),(383,119998431797099967476572166),(385,13134536690777708732457),(386,9298010295745312423989),(390,17047404665),(398,1040432130780553366),(399,9371648620261259255829),(400,77077212197062438848536726),(403,631424986754742959874925396127),(404,9408965504507206557855),(406,846825948168123464490605592598),(407,1139543207748829343),(410,77078356016770753403199529),(411,77078245304819051872379030),(421,30225949719762040749342724),(425,950348591616016516),(428,262470492295739760873408970758),(430,76171477175631088907124789),(432,11953940565911115702276),(435,1139547059529613432),(436,1130524467044843668),(438,552150577366989016877402161181),(439,954875284611965060),(443,31435650370187261385031688),(448,6653437518339196800118881595760708),(449,9408884439714182586569),(451,8560329705973458854023),(457,9298113876332685008950),(458,1035941177416278150),(459,100615448461398),(461,6003850756274581760990178428919846),(467,11400556267444791484452),(468,15053020595190753755202),(475,7822239228153448603702),(477,14647097636781151133702),(478,131956026753228),(486,126458870571104),(488,1135030266232471759),(492,140750106321055),(493,4868332968512300352789636749262981),(499,126457260597391),(507,12987016787981905879119),(509,9445881522747994726607),(515,8892371093253319286929),(517,1148550411634647238),(521,1080987069898621072),(522,9408956492908697215096),(532,29319919527918515213860884),(534,1139542661952815261),(535,140204712763444),(547,9408965508355027689662),(550,111229993457173206344794153),(552,139104395952301),(557,14362083414),(568,614084757342323854930804260984),(572,123314344747336099095494722),(573,4612122919274396909628),(574,1711436583985127484),(580,12617996332615961337863),(583,1080985420899664029),(588,15101247574),(594,631419243840446821342454792354),(595,36573843403009610880581664),(610,9150589481488032718968),(636,8080520668436440973452),(637,77380144821912175702892706),(642,1144046262788145329),(645,1062977070777794724),(654,140200551743609),(656,131951194325124),(661,126035128889807458126962729),(666,1711436585461522509),(669,9371981927318366920809),(678,2150098843603716459575852614696964),(687,67103426624814251550957703),(689,14610330271413866733609),(693,4949474988141426546028659145416852),(704,8855337975369738035254),(706,119688268305299409180672066),(707,11363757331797856657444),(708,9445876949321391718428),(725,1080994217999302828),(726,1135039063399170220),(727,9224412494277075681458),(735,1148557009375174818),(736,14362787961),(741,8191340761509711290518),(743,1144046262788145326),(746,12986944727637813354513),(747,62645041934840539475104434952243642416),(749,1076464776828543126),(755,1148536113151058067),(757,1148555905367113890),(759,66498484090646673965162644),(761,139651399491656),(780,1135011021691519029),(797,118209782268063),(802,64986477986650878703484980),(805,9408681751339047633058),(806,140204712779959),(812,1148557008704086178),(814,77682819061743790233108658),(815,140203907473567),(816,140204712902839),(819,1153060608667254972),(821,1148557009375043636),(829,1153061708313092311),(835,77078356138423477673304226),(847,140204712583328),(851,14352044320389790793794),(852,1787965337157812228),(853,562996686424023069),(857,1148557009375518910),(858,3547445),(859,855787295105851537),(863,3547421),(867,3481897),(869,3547433),(870,563009333223923732),(873,95117487751301),(874,4612100382582011887636),(877,1697887849401319444),(881,37783101282034715055530057),(882,3252549),(883,111225344864155832655675433),(884,3252551),(887,2810185),(890,3481929),(891,3514697),(893,139104395829405),(895,14610298737421724516418),(896,262470492037476332793191841836),(898,1080995317645164711),(899,563000536661000252),(902,3514709),(906,140749770711199),(911,900800198816596040),(918,9445881515601102069975),(921,3481969),(926,1148538315798208669),(928,3449209),(934,1143994578694602878),(948,990895282651799685),(950,954848891298914397),(961,12987016787981905420305),(963,99136086609449551411879953),(965,1153054006630932637),(974,1148550411634647206),(981,9408924963310440538269),(989,1153061709118423223),(998,9408924972109419585698),(1001,3579091735397427044381),(1005,633902378470284644474674446456),(1009,47834460495901),(1011,77378263042332079800164502),(1012,1153061709319626942),(1013,139654620708967),(1014,9408979022454189777058),(1015,3657725146430675257152621967115432327750426632),(1018,1035953266741813289),(1022,5192923328738667914020240177209492),(1023,860291443549528221),(1036,9335178527112722612397),(1037,117661166936136),(1042,9408956492909435781240),(1049,138552828133500),(1055,139654083846256),(1056,131955757621360),(1065,139652339015766),(1072,69822476692270190467137681),(1073,626471413061253001856599474333),(1075,14295171158),(1079,1144046262788145343),(1082,1117012568181407864),(1083,571993285661066193087746924678),(1085,614085967227608350223437562001),(1086,1116993323036344440),(1088,1116992766971650089),(1090,1950091627758788644),(1092,37783101282014371540017193),(1098,131956831363184),(1099,140200551743650),(1117,105014904504479),(1125,1153018272503029917),(1130,76775645027646455489609894),(1137,136354542321748),(1138,103915527094429),(1143,15436791929),(1146,9445818436614452674719),(1147,9408884439714182652111),(1150,139100905914530),(1163,3416445),(1164,4612122919271846379549),(1165,194072191795292),(1171,1148557009375371469),(1176,981885336094474395),(1179,74961924036119613473325176),(1181,8053751880),(1185,68725181423645),(1186,1148505326489878670),(1188,279805582297442755326731616278),(1189,141295700902008),(1190,9445881521099398504638),(1194,3416405),(1195,3579091739247865626644),(1198,3514721),(1203,10805813278),(1209,8191070527389791600782),(1210,66498484090646673965162650),(1213,905311496569012357),(1214,139104663568468),(1222,140754602557599),(1226,139654620708951),(1230,102266460979345),(1232,1116972980930379896),(1233,1153060607593439420),(1234,1116979029250982008),(1235,3136252768095167610900),(1237,8053768264),(1239,9150666049822886010953),(1243,29319845709414273399390228),(1248,116010759012502),(1250,12101573059248096878609),(1254,9445818464106941358256),(1255,3121509),(1256,1711436584387575837),(1258,11363649245956555579433),(1260,113260906135695),(1264,4612122919272316117009),(1266,3449161),(1267,257520848090887012944982867976),(1269,257520848090832965900962103304),(1271,1148550412103983266),(1273,139654620708919),(1274,1148550411030200482),(1277,4612122919274464018492),(1278,4612122918174146920480),(1282,132503634845858),(1283,1139531116677685405),(1288,1148550411634221218),(1290,1531277205324603421),(1293,16644882519),(1296,9408924972660920082594),(1297,4612122919274463854624),(1300,1117003218305491064),(1302,1139543209158131872),(1303,9445818433865673605277),(1305,1531279404817883209),(1308,4612100382582213353492),(1311,66497856833787026402918545),(1313,208919893876828),(1316,8412616117598292582454),(1322,130870057148278909912268808),(1324,9408825870374541697174),(1326,99136086609449551411879944),(1331,99136086640987943144570948),(1334,6715317451105015078933),(1337,99136086627470547662479430),(1338,1148550411634647175),(1339,41210530509533317509903960959219826808),(1341,1148555358832672879),(1349,117661972242516),(1350,1126003273486491802),(1356,11363757330148387823657),(1357,732891031327367257607480066056),(1361,1153054008040243357),(1362,7010609527005029589137),(1363,103669558433004410817028104),(1364,9335151509363181977757),(1366,7674566190327676371077),(1368,4868332964281059952614886513688712),(1375,1153061704151875741),(1378,1711436585461653596),(1379,17114259603),(1385,1148557009039884445),(1387,8191322758108935544991),(1389,41875631369449486008200261808541991044),(1391,846773498512949407),(1398,1040455769877504071),(1401,77078245444448234050519202),(1403,75564874335441879278280861),(1406,5131994375935777747448446611333268),(1407,309519165997544756919495245870),(1409,136351656697976),(1410,139654621216888),(1412,1035937873579024425),(1416,136351656640599),(1417,136353804181624),(1418,136354877923448),(1419,136353804632184),(1420,8191178623676855869590),(1421,139654621610104),(1425,118211661512887),(1427,136351656640615),(1428,136354878374008),(1430,139652204798036),(1431,136353804124215),(1432,77380587606836832189563040),(1433,1531279404348022804),(1437,136354877866071),(1438,136354878636152),(1445,824246703410544776),(1449,6494006103054195196039),(1451,10805313564),(1454,963850594338021462),(1455,124807321936022),(1469,9371972920119111884869),(1470,139650191573113),(1471,9371972920119112179817),(1474,4612122919271846354961),(1477,59243416400319521383055493),(1478,1144032512986611838),(1484,99136086640987943144554504),(1490,1116994974048518160),(1492,118209782366367),(1495,1117018059497611305),(1496,105011816611870),(1498,229254349103124),(1503,41210571034729980558821460444955312248),(1504,140204712845471),(1508,9003096605238333579428),(1509,140204712902846),(1513,4462669911486872350414054800662668),(1514,140200014823574),(1520,111225344864159682557190192),(1521,1148557009375387855),(1522,1148557009375445182),(1525,9298163434072474353694),(1528,141295700902000),(1529,1148550411634589886),(1531,9408924972111030313161),(1533,8228216230858358964254),(1537,309519165702428380786294431785),(1538,17047142521),(1541,8892375605650314944687),(1544,257520848090832965900827885576),(1545,1148548762098712766),(1546,89466672332408328242364424),(1547,9335169515514481582200),(1557,119688342092277903713206338),(1558,8228216247351033626654),(1560,111225787599528250737033264),(1562,707147614802550920),(1563,1711436585125765173),(1566,70126220933327874010955926),(1568,9408884439714383716527),(1569,1878069770600489028),(1573,76473782561661418051313829),(1576,66498484090639526938181777),(1578,72845455265533977341075596),(1580,37783101282034714451451940),(1581,15053002578593220976646),(1582,1004404982089474194),(1595,1130507972356915350),(1596,56825417196149820615712908),(1606,1044961020786016365),(1608,36574175444404036694376480),(1612,140204713033918),(1617,279807698175895011507852148768),(1619,17047535737),(1623,140203907219615),(1627,76473782561661418051346605),(1633,1589839395522650204),(1634,963883583378350223),(1635,140204712829085),(1636,7637744768020833730696),(1637,8191322751510859112615),(1641,9408979022453518598306),(1644,549711270910478344306795102350),(1649,12544240884268099248148),(1651,4612122919272316133405),(1652,8744747577974843482260),(1653,12987016787982039638033),(1655,8707908163811694452869),(1667,30528956037008634526957641),(1668,8523395679382683246727),(1670,66498779238544706290983045),(1674,1387190602873372725),(1675,67405252188283597323616392),(1676,235303609368632),(1679,107599010140684363212816420),(1683,1008892638194090080),(1684,72845344589573134576918664),(1685,99135754568056224505733137),(1686,1085481869137510536),(1687,9335169515514951745656),(1698,1531292599292960788),(1699,626464157218677831915835392145),(1704,118209782366374),(1705,131957302001805),(1707,163),(1711,140204713033911),(1718,105015642783906),(1719,9371648620262064889941),(1721,1148557008569884834),(1723,1008928926440464542),(1725,118210252169382),(1726,999917328870719649),(1728,4503148070659668846165739286274198),(1733,1148557009576755357),(1735,69823804943402543954854023),(1745,1153018273308360861),(1750,1040432130780577942),(1754,5172628528852888790480358472859768),(1756,633902378470284645024900022392),(1758,1139543209158131871),(1759,38093241262727706014243065101012853215571116204073),(1761,131953610137712),(1765,5192923328738667914020240177209365),(1766,67102725648525156399890567),(1775,136354877866039),(1776,1080995317645107374),(1778,15385147562959034818633),(1781,279805582297411222430007156758),(1785,995412629462950021),(1790,4612194980717128228937),(1795,4612122919273994256444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c5f085eb14f5 0x9d619e824f032a 0x98413cc623114d 0x164432d426191de) (w 0x9ee2c2847d0dfe 0x982140c1ad0d6d 0x8c4562426188ae 0x23ba118c9170c4a)) (q (w 0x18940c0426184c2 0x30b4675876e8303 0x8cc1e2840e8537 0x28e03a80a31992) (w 0x73c07e820d00d5 0x1ae0d984eb05aa 0x213452483930e0d 0x58c4db420d8c9e))) (q (q (w 0x29b43c683b70f5a 0x216c1fe80f31782 0x355c42b88471492 0x93c0b18ca2853b) (w 0x1e341db87ad0b62 0x35cc32c8c99067e 0xff434480f31782 0x211c2c0885b053a)) (q (w 0x3ce1308d5710ae 0xa7618a81cf1af5 0x3ba079c26101e6 0x223c42688d10d12) (w 0x3162077c26101e6 0x213c1068161050e 0x3ce42388570902 0x8a44aa8289008d)))) (q (q (q (w 0x19c433982750e5e 0x28455f41619aae 0x355c2e288e502c2 0x111a050c17b04c2) (w 0x58619e81950bd6 0x1c5c48d826f1919 0xc6c0d2809b0116 0x6cc0bd84810a3a)) (q (w 0x23940b0408b84c2 0x5ec29385250396 0x239401886368137 0x22c04d85c50142) (w 0x5ec07984eb0366 0x16041fe89430f1a 0x9846ab8857108e 0x98414e80ef0902))) (q (q (w 0xc414e884c8063 0x5ec19e403184c2 0x24041fd818e8117 0xc204dc66d17e2) (w 0x10b425040318c4e 0x4ac66980d30986 0xfec6ab86590c2a 0x115c01840a18d12)) (q (w 0x18d403880da8063 0xc601882611aae 0x1a3c33d80c10011 0x174413240c18b6e) (w 0x16dc34789cd0182 0x98401881af0376 0xc422a81808063 0x3064e680c08063))))) (q (q (q (q (w 0x6bc34785b70376 0xc6018800681df 0xc540e78d7b00e1 0x355c130803901e7) (w 0x12cc67540318062 0x63e6ab8a2082c3 0x2bca079cd5701e5 0x83610483250bb6)) (q (w 0xadc3418de11995 0x2f52114c20d0576 0x912130cd5f0e0a 0xb6419a86270c46) (w 0x102411e42458062 0x267416e80b284cb 0x63443d827d1a2a 0x175a13ac17b1aae))) (q (q (w 0x180c3b882550806 0x18d407a818d04ea 0x153c31b87490d6a 0xa1e18a8031058a) (w 0x224c11484a9054d 0x3f40c684570c06 0x214445b88eb062a 0x18941228d570c46)) (q (w 0x153c31b874712ba 0x22543138031058a 0xa2622a8245879a 0x602121c24303b9) (w 0x36fa122c2450512 0x75c3c6817b01da 0x284344884f07f6 0x1cfc1228d570cb2)))) (q (q (q (w 0xc4162854f0c6e 0x9440f64289909a 0x1bfc17f8701009a 0xa760c28271095a) (w 0x77c0f3823502a9 0x9540b441df8dce 0xa3414e81df04a2 0x94c253865705be)) (q (w 0xff429a82a7008e 0x144c3368457108e 0x245c4aa87490d96 0x1ccc3a3895d0e7e) (w 0x6242a786370e8a 0xb1442d86ab087a 0x914144884d0726 0x5a633080478062))) (q (q (w 0x1a7a0efc17918a1 0x17f406942898306 0x2432c8689031a 0x355c0b484c90986) (w 0x5a602380fd048a 0x8e607e83150471 0x2f5408981d90029 0x1f4c3bf87a3158e)) (q (w 0x8e42548beb19d6 0x914336816911a2 0x153c31b874712ba 0x11c07e8031058a) (w 0xb7c146829c82d3 0xff412986571a8a 0x1d243658535054e 0x257439f891712aa)))))) (q (q (q (q (q (w 0x18dc3a287330e8e 0x94e24082c50a9e 0xfd4026837b0741 0x6e4369871e853b) (w 0x36b422b81d913b2 0xa9c26c8ac717aa 0x4f20dcc0fd0902 0xbdc03c8d2718ba)) (q (w 0x6346d681d904fa 0x1e5c5ab8ac717aa 0x133426180090372 0x1aac11c84a90992) (w 0x355c02380fd02d2 0x18dc3a3895d048a 0x189c01882c50a9e 0x9146ab809a808f))) (q (q (w 0x78c09e409b808e 0x7640048c5d00f2 0x1324261827d05ee 0x6340bd8dad17aa) (w 0x355c07e8239158e 0x26c355879f048a 0x51c0238031058a 0x8e204dc0471b86)) (q (w 0x1ef46e18169899a 0x115402382450136 0xc43128335008f 0x93c1f885d68137) (w 0xac0598aad0bd6 0xe5c472809300de 0x9d46208383070e 0x1e0c44687710ab2)))) (q (q (q (w 0xc5414387b304a6 0x1ad445c8d570c6a 0x12043a3895d0e92 0x13ac355879502f6) (w 0x1cfc4598231116a 0x1894162854f0c6e 0x26c41980db0062 0x60402382450c6a)) (q (w 0x1c0238841008e 0x33ac144876e808f 0x153c31b874712ba 0x198425480471156) (w 0x354018842f058a 0x11c3368661185a 0xc5411c82288127 0x26e07e818d0c06))) (q (q (w 0x44c4ce8b530029 0x1db414d818180ee 0x35464884d902be 0x222c1fe809b0952) (w 0x9f43a3895d08ae 0x3f4162818d0c6e 0x19b40038ac71af6 0xc4455854f1aae)) (q (w 0x11c04988af062a 0x11c42480471146 0x12fc6ab809a8127 0x24e04980471092) (w 0x540d8805b0145 0x179c472899d0432 0x56c03f80830642 0x1fe0b980f70636))))) (q (q (q (q (w 0x2ca049c6270125 0x9f4106899d11ca 0x26e0c1818d0c06 0x11e04980471515) (w 0x31dc049c03f0485 0x28e07a815b064e 0x11c58486b31139 0x237a06ac0310aa6)) (q (w 0x152402387f50d66 0x13ec3c641838062 0x1f4c00485bf0df6 0x2f945f184a90986) (w 0x19b45f88d570d66 0x6a402385d1041e 0x7f447282628363 0x45c6bd81d303b2))) (q (q (w 0xc46ab81b110b6 0x1744107866d17e2 0x9da0d8c1a9008e 0x83c6ab81b10156) (w 0x2ae02385d10352 0x60c5fb811f11d5 0xc46ab853d01aa 0x19ac06540d5808e)) (q (w 0x83c6ab8645052a 0x11c2e8866d0352 0x2be05787c08197 0x211c4288bf7109d) (w 0x284452183428307 0x1e6c3478aa28363 0x216c05580ae8373 0x11c2e8866d17e2)))) (q (q (q (w 0x2ac5fd40af8196 0x2bc5f280cb0cda 0x2bc3598257008e 0x17446ab866d17e2) (w 0x6e442840ab808e 0x355c16286ab0c46 0x1c0238bf30062 0x188c0dc40af8156)) (q (w 0xb1435580471aae 0x57c0d882fd0062 0x1d1c48b895d09ba 0x355c16286370e7e) (w 0x11c34784a90062 0x2bc06280070902 0x2ae31380470156 0x27d43c680ed08a1))) (q (q (w 0x47c12f81d7062a 0x11c0188d5717c6 0xc5442d40af8196 0x1bec3e9878c81db) (w 0x130c00483151762 0x32c33680af0952 0x2be02380ed17c6 0x2ac05783151099)) (q (w 0x32e0268358815f 0xc643c682691b45 0x1aac347831513ea 0x11c0188d57058a) (w 0x27bc00940ed800e 0x355c26c83f10a3a 0x19e433a84a9008e 0x4e26184c90012))))))) (q (q (q (q (q (q (w 0x1c643a081fb0c6d 0xc424080ed0026 0x2ac02380af018a 0x1e7453a82028027) (w 0x83c31380128157 0x4e31280470ba2 0x11c2e88455041d 0x6e2009c0130c4a)) (q (w 0x354057c2c50d56 0x60c51083150326 0x14bc02385d11aae 0xc42a485530a7a) (w 0x21440578192818b 0xc42a9853d1aae 0x1744062820f0352 0xf8c00740af808e))) (q (q (w 0x2fcc3e6840b129a 0x2ac423884f0d1e 0x355c0578a21109e 0x15242a9852f008e) (w 0x3e31380310026 0x4f2009c2df0cad 0x3c13c40ab829e 0xe60078038815f)) (q (w 0xe410081d9022d 0x2bc2db868f0062 0x3e0078a8b008e 0x2c097403188a6) (w 0xf9c022839502ba 0x27d41058ad70f56 0x16f45f987bb0c8e 0x355c34783150d02)))) (q (q (q (w 0x11637483808073 0x329a023c1791a51 0x312c0fa40af8062 0x4040ca85fd00ae) (w 0x3f40e78dad1aa2 0x10b417d862710ba 0xed401889090c86 0x31605786211aae)) (q (w 0x330c06ac06b11c1 0x22c424084e3180a 0x20fc1fe86210062 0x31601880af018a) (w 0x2dea076cd6f1161 0xc7c4db8c0500d6 0x45e01888b101da 0x45a08fc1cf0c75))) (q (q (w 0x20fc05783fd0c42 0x1d32062c031018a 0x14b205fc0bf0192 0x2704303844f07d2) (w 0xe2407e81cf1aa2 0xc40578c05022f 0xc42f980c50012 0x1bdc1458d18818b)) (q (w 0x113c1ba8a670de2 0x1ac4e088e116f6 0x301465380fd039e 0x47c26a412f8062) (w 0x22c46028ca7025e 0xebc1d584d70062 0xc4c08340c5818a 0x20fc31080c4820f))))) (q (q (q (q (w 0x31601885f30062 0x73c0d0810100ad 0x3014653811f8376 0x31409ecd570062) (w 0x57601885f2818b 0x240a0c1c0311659 0x4f42548031025e 0x4c42fe8aa8825f)) (q (w 0x14c03a822b1aa2 0x1946b6830b039a 0x355c17d8281035a 0x2e3408c80bf16fa) (w 0x5943c080650ed2 0x242417d847702be 0x2bf2029c0310902 0x41c0ca81a7017e))) (q (q (w 0x8ca07fcd5701fe 0xbec56f80790b4e 0x3fc60240799aae 0x120448480530f86) (w 0x14e018815f08ee 0x21746538a3301a9 0x136438b89550c4e 0xc448183fd00a6)) (q (w 0x15a029c12f027a 0x35605381410236 0x17cc062862100a5 0x14e0188b2d0062) (w 0x35ec19e81c711f9 0x1e045d881ad01ff 0x250c0b181671212 0x57c01887a510ba)))) (q (q (q (w 0x31402986211aae 0xc4c07f40538c4e 0x14c59640c59aae 0x1ac5bf40538062) (w 0x1884018853b10ba 0x4740a9405380a6 0x6b40d388d50432 0xbec1368adf1176)) (q (w 0x14a07fcd5709d6 0x66436d40538c4e 0x99c2d180750466 0x1e0407e82fb1b5a) (w 0x1d14399861503ee 0x227c3a386f71206 0x18dc3a486cb0c6a 0x4be6ab8031058a))) (q (q (w 0x51420f827f0cb9 0x44c15780750e9a 0x2dc17d8dad024a 0x13ac07e8179025e) (w 0x1ccc30a81f70f02 0x1d1c37b89030e8a 0x1d243658635113e 0x355c01882c50c6e)) (q (w 0x1f9a097c03110ba 0x1f0c0af81051762 0x1a84240825309c6 0x257426b86351212) (w 0x14c16286370e8e 0xff442e843d0312 0x355c018889f1206 0x12c07e8c348263)))))) (q (q (q (q (q (w 0x27145cc80b70f02 0x4bc4708b7b0526 0x227c42e89030262 0x18dc3a386f70062) (w 0x4be0578053058a 0xcf430185fd196d 0x355c1898dad1752 0x4be310812e8263)) (q (w 0x1cfc076831f1769 0xb1431b80310c42 0x3052076c12f00a6 0x1d3408c81010096) (w 0x142c16a8199017e 0x13ac2aa859919de 0x9bc47080af1b5a 0x5ec2c48bf11bca))) (q (q (w 0x1cfc3a486cb01fa 0x217409985d10c6e 0xc402982c501da 0x3aa05fc6211aae) (w 0x17fc012856b0046 0x8e30a8669028a 0x32e1ce80cb0741 0x4a205fc0bf02b9)) (q (w 0x1e944a1890917e2 0x2fc3108d570ba2 0x14e018805301da 0xef408d84cb19b1) (w 0x259c07b81df0282 0x281c6a382110106 0x21421640839aae 0x14a041c0f70106)))) (q (q (q (w 0xc4c3f340538c4e 0x60a042c10502de 0x355c08f405380a6 0x1a1c4938824817f) (w 0x2f4c3fe40ed9aae 0x21208fc6671aa6 0x131412c40859aae 0x42c43a41299176)) (q (w 0x1bec41289f4825f 0x28fa09ecd5708a2 0x2b5a0a9c2f702fe 0x317409f415d9b9a) (w 0x5fc686806f05ce 0x345a002c0d7000a 0xda434140d787d6 0x4d209fc5b106ae))) (q (q (w 0x1bd43f741358366 0x219c45641798d8e 0x3fa0c1c43d02ff 0x2c0a07fc1b301ee) (w 0x18546c5890700d6 0x11dc0c184830f42 0x654199825880d7 0x5ec081800900f2)) (q (w 0x266ab8a0701ee 0x1e40ca81a710c5 0x1e66ab86150b42 0x25cc0c381390491) (w 0x21d400483e10826 0x2cc46c58079098a 0x3dc0bd82fb0c2a 0x355c4d280c9140e))))) (q (q (q (q (w 0x1e62d084c48013 0x22ec0d3825910c6 0x32400481a515be 0x5ec17d80f701aa) (w 0x11dc0c184830f42 0x266ab8615119e 0x1efc081c62d0081 0x241c03580090273)) (q (w 0x120c3d086151b16 0x233c23b89050306 0x2621e89ab08ae 0x1ae4748bc10fd5) (w 0x16ac1d5830f047d 0x2b4c396811f032a 0x241c4a58abf0c82 0xbec474806b0c52))) (q (q (w 0x60c24187a102f6 0x244678477120a 0x53c0a1406b9aae 0x18143348d091aa6) (w 0x173c29685ff0bf2 0xe3c0248089010e 0x3544d2811503a2 0xbec23b8bc101ee)) (q (w 0x120c3d0813902f6 0x12621e89ab0306 0x65406c830f0681 0x241c4a58abf0c82) (w 0x240358049010f 0x120c3d0817b05f6 0x355c46789050306 0x241417d80868013)))) (q (q (q (w 0x1faa024cd5702f6 0x120c3d086151b16 0x233c23b89050306 0x96403c80ea80d7) (w 0x355c30a821f036a 0x1be40de8a5480f3 0x141402789c50a5a 0xf0415683ab0efa)) (q (w 0x1e41ab802506de 0x5ec17d833d049e 0x3dc23b86151b16 0x32447f855109d6) (w 0x25d203cc9a5071e 0x180468484c502a2 0x269403c88bb1032 0x355c0bd82fb08ee))) (q (q (w 0x16842d1812880f3 0x29c0a280230036 0x3dc0bd82fb08ee 0x220403c40239aae) (w 0x115c4d580230262 0x5ec17d8477087a 0x108c03588e901ee 0x240c184830f42)) (q (w 0x26aa011c905119e 0x362c483843d0206 0x241424187a10c2a 0x60c01187bf08ee) (w 0x65c5994023919e 0x1c34539837908f2 0xff418187290dee 0x23cc21e81851356)))))))) (q (q (q (q (q (q (q (w 0x20c18b8d4680d7 0x25c4d3877d016e 0xbec47f8477057e 0x67c24187a102f6) (w 0x51c21e89ab06b6 0x4c442c40799aae 0xbec23b80f700f2 0x23a424187a102f6)) (q (w 0x902035c8ff00d6 0x10415f89a7016e 0x26ac1ad806b0f7e 0x241417d8477087a) (w 0x67c24187a102f6 0x60c01188dd175e 0x2646788ff0012 0x5ec09e8a2f1609))) (q (q (w 0x1a5c0c184830f42 0x233c23b89050012 0x12040bf40099aae 0x115421e88cf0012) (w 0x18c1024009803e 0x1a9c03681368047 0x12d435f83f907fe 0x24643ac89fd0956)) (q (w 0xe2031c2e305a6 0x226c0318907099a 0xe643f88f30012 0x86c01c80fb0045) (w 0x5410c80170346 0x182413f827d038e 0x41c1898ba90576 0x8e6ab81af020a)))) (q (q (q (w 0xe65f18d2f01d9 0x2b5c30480930579 0x57443b406387ce 0x355c44b406b82b6) (w 0x1e66ab821880db 0x232a041cd571175 0x355c2f540879aae 0x24e6ab88e48113)) (q (w 0x23f204bcd5711e9 0x355c4ce40d99aae 0x3b66ab835281d7 0x284207dcd571409) (w 0x355c51641059aae 0x4a66ab8a2e823f 0x129209bcd571549 0x355c6c041439aae))) (q (q (w 0x53e6ab87ec828f 0x35ca0a8cd570cb1 0x355c669415d9aae 0x6166ab8dbc82ff) (w 0xa5a0c4cd571b59 0x355c55f41939aae 0x4966ab8124832f 0xbba095cd570255)) (q (w 0x355c3c541a19aae 0x5b66ab816c8363 0x1ffa0c3cd57030d 0x355c19741b99aae) (w 0x33e6ab80ce837b 0x1c20e3cd5704b1 0x355c3d540719aae 0x3c66ab80f0839b))))) (q (q (q (q (w 0x6020e9cd570c95 0x355c03f41819aae 0x26e6ab809a80ff 0x3140ca81a70299) (w 0x3f402087bf02e6 0x2846ef40c58552 0x21642118b03120e 0x75e44d8183018a)) (q (w 0x10744d180d30941 0xbe41a38d7d0bf6 0x12a45e5806d032a 0x2f043df816309b6) (w 0xdd431689071296 0x255437a871714e6 0x75c46e8ce30e16 0x108c05d80c510b2))) (q (q (w 0xff43d080090306 0x193c46788ff1136 0x87c1e484c480db 0x2064430833d00d6) (w 0x18540c481d505f2 0x2ea4301831316be 0x18e031815a81a7 0x2c8c6bd80d31629)) (q (w 0x3f43df81730626 0x226c31688590082 0x1efc17c819281a7 0x1df425c80fd0312) (w 0x1f4683888111d2 0x23740cf82930562 0x240c180bb01a6 0x226c47f88cf07fa)))) (q (q (q (w 0x60e21e886681a7 0xa4c46e836d0255 0x22b405d8041057e 0x2f043df81630306) (w 0x2403680d3120e 0x23fc44d83fd0f42 0x250c482406d919e 0x1b43d08183115a)) (q (w 0x27ca036c45508ae 0x27ca069c06d01de 0xe603688ad0072 0x2ec078829311b9) (w 0x1e8434b80390846 0x22b201cc89b00da 0xe448281830d56 0x216459480d31102))) (q (q (w 0x17a402e40398f42 0xc143be81a3042a 0xcf41a28167002a 0x31448281070046) (w 0x1e8405d806d035e 0x9f413f831302e6 0xaa402087bf1752 0x7741168b528047)) (q (w 0x2e1430c83050efa 0x3ec48284a9067a 0x9f4011818500c6 0x5cc1898ba91af6) (w 0x60c45680410f7e 0xaa444d806d0f42 0x67c36a402381fa 0x89c2fe8bc911ba)))))) (q (q (q (q (q (w 0x2ea448282dd045e 0x1043df8185025a 0x6240c188ad0176 0xaa407e8023017e) (w 0x1e8400488cf0072 0x115c22a889b00da 0x24c04183408047 0x1a8404381a7032a)) (q (w 0x17617d81368073 0x114c4568ddf0081 0x226c01180a90f7e 0xffc703406d9636) (w 0x241c3478196810f 0x2a601181af162a 0x2ee26285cb10e9 0xcf43be82dd010d))) (q (q (w 0x12a426280fb0302 0x35ec031827d04fe 0x18c442c83131752 0x23a407b81bd120a) (w 0x2a4011817b1136 0x22b409c8453115a 0x4f2031c89b08a6 0x2c9a043cbe3182e)) (q (w 0x18c483868f0252 0x18e474802302f6 0x2a616481131341 0x115c467806300d9) (w 0x39407086a880c7 0x18e22a806280db 0x29c4d281d11b1d 0x113c302841f00ae)))) (q (q (q (w 0x8c26288750712 0x1bd402240c580c6 0x10a438584b51856 0x127406a80b719c6) (w 0x26bc1ad80c5077e 0xbec50380ff11ba 0x23cc43f8009087a 0x23fc1fe80630a26)) (q (w 0x114c456802302f6 0x5ec4678039120e 0x114c45681390046 0xe64838073120e) (w 0x4ec0e381950115 0x55c02b80a70192 0x5ec266831b0bce 0x37f446e40458046))) (q (q (w 0x7441c78c3d0366 0x1b8c0e488dc80e7 0xe3c0e880730952 0x2b6c09180b480e7) (w 0x33a4285408b90ea 0x6cc0e581f100f2 0x24c2f78078814f 0x13ac05385270b8a)) (q (w 0x171403c40a78366 0x142c0f881a50a4e 0x23dc04580a7079e 0x9bc46e84eb0366) (w 0x1df42ea87171bca 0x17c032841f0242 0x1cc4d2811900ae 0x18c00480450f7e))))) (q (q (q (q (w 0x193c22988ad02f6 0x226c01c866d0092 0x11647f88cf0046 0x171401280930161) (w 0x6cc0d58525005a 0x1ec225800d09d6 0x193c022810d0222 0x22b401c866d0092)) (q (w 0x8c004817b08a6 0x3647f889b00c6 0x3bc48380bf1605 0x1c02006c00d00c6) (w 0x9648b80130a6a 0x174035849d0989 0x9f410482f70262 0x2ea418e8b230d42))) (q (q (w 0x27cc42c80850626 0x3dc011817b00c6 0x22b448381030f7e 0x2bb4373402d88a6) (w 0x1b2c37b87390f0e 0x351201cc2550d92 0x245c009854d0172 0x11343f7404592aa)) (q (w 0x15441fe86f10e5e 0x7b40cd819d008a 0x13c12a803903d6 0x13ac03f877d05a2) (w 0x300c42c888111ba 0xc6c482816902b6 0x3dc5e084cd021e 0x18c479887f0012)))) (q (q (q (w 0x5ec47f8551119e 0xb422988ad0046 0xa4a01cc89b001a 0xfec46e842d1b96) (w 0x18c0a886890142 0x116456802302f6 0x32c128839b0031 0x9c425687010752)) (q (w 0x1b1c37a895d054e 0x15441fe86df0dc2 0xa9c0a484e28033 0xa340f386c912ba) (w 0xaac03686570ac6 0x2f405c854d0032 0x8740098535176a 0xafc2a883fd122e))) (q (q (w 0x1b3416f8afe8033 0x316c06540499472 0x70402480b90316 0x12b40a482ab037e) (w 0x1c5c153827109c6 0x15441fe86dd0de2 0x2421e8019057e 0x18c28988f310fe)) (q (w 0x3445688cf1136 0x12b40124019920a 0x1bdc4ae829d054e 0x195c14681e90d92) (w 0x2e41dd854d009a 0x874103842b017a 0xafc2a88955122e 0xa9c0a584e2804b))))))) (q (q (q (q (q (q (w 0xc1c18480250e2e 0x23cc43f80090032 0x226c46783fd001a 0xafc0228905115a) (w 0xb401c87bf0082 0x3444d8453115a 0x16c40bc401991fe 0x3dc05d40258e36)) (q (w 0x1d44d284f8805b 0x10740dc80831a12 0xb62628875005a 0x3154054809318f1) (w 0x11c2068077022a 0x5ac2038273005a 0x302c049402d81ee 0x2c0c2758555025a))) (q (q (w 0xb43be807d11ba 0x18c0048453115a 0x241c00688cf1136 0xb600c8023039a) (w 0x5ec08f80871609 0x16dc06040398046 0x34b2022c1050d1e 0xe0403a804b07e2)) (q (w 0x9c437680cf1536 0x62c3be82dd03fe 0x1b14378871703de 0xa4c03e83a7051e) (w 0x23740cf835b0522 0x414022852f0aaa 0x2421e862d120e 0x18c28988f310fe)))) (q (q (q (w 0xe4482802302f6 0x114c4568041057e 0x3400c802d0f7e 0x2622a889b119e) (w 0x22006c9cf1a3d 0x299a004c01f08ae 0x661bf84890dde 0x8e0b780930679)) (q (w 0xd02016c0090531 0x5cc18d81a701b2 0x2c4201cc689131a 0x1efc6f588e901e6) (w 0x22fc482802d0072 0x1efa022c89b0012 0x22fc25484b30426 0x57446e40478012))) (q (q (w 0x1ad469787e913aa 0x1384474872102fe 0xb434480471292 0x24144be8367008a) (w 0xff400488bf0352 0x11447f40479136 0x12a401381c2808b 0x19340a887da804f)) (q (w 0x252447481e50d12 0x11c0228881004e 0x2445f890506ce 0x2c4a013c8ff1136) (w 0x2403440458012 0x1260048b2e808f 0x2e940d081670f41 0xbe4301833d044a))))) (q (q (q (q (w 0x6240ea82b70416 0x241c15d862911d2 0x216434f80f50626 0x2448283670092) (w 0x2652026c02702be 0x1efc0b187a1198e 0xd9c45f8027009a 0xd9c22e8009120a)) (q (w 0x286a013c009120a 0x22fc0228907029e 0x6a44be80270012 0x9e00488bf120a) (w 0x22fa022c0091679 0x232026c0090c5e 0xd202ec3290bfe 0x106c076824707ba))) (q (q (w 0x2406d40358832 0x17c0388b3a80bf 0x18e00488bf0532 0x594675802503e5) (w 0x15441fe804f04aa 0x5041658142804b 0x276466285af02a6 0x134c558864708de)) (q (w 0x35dc275803501ae 0x1c540494035800a 0x4345df406587b2 0x23a035c0c301a2) (w 0x119c301806b066e 0x3d40c6811902b6 0xc6c254804710b2 0xb426b800902e6)))) (q (q (q (w 0x24c4236843a80d7 0x842fe860908ce 0x14840c68157003a 0x216456380f5006e) (w 0xc6c254806b008e 0x135c004802d02e6 0x4640668466803b 0x24023885901ea)) (q (w 0x512035c17309ae 0x24c01180790446 0x4440ad832100ba 0x1b6066831b02e6) (w 0x6340ad805d03b5 0xdd4296855f0222 0x195c3aa89e514ba 0xa0c60986830c06))) (q (q (w 0x1b423b848f0b86 0x5cc47f889b0e7a 0x119c02ec04b0636 0x12a4022801d00d6) (w 0x18c01684d70012 0xff44fd401d804e 0x2402e804480db 0x2a9c196405d805a)) (q (w 0x1ce45f889b06fa 0x3d40c482f714ed 0x1cc474804710b2 0x1ac025805d099e) (w 0x121c45687a1019a 0x7403684770902 0x23fc44d800902e6 0x760138063005a)))))) (q (q (q (q (q (w 0x594608813f03e5 0xf6c3be804f04aa 0x12442c831510fa 0x33408c855107fa) (w 0x1e840bd8481115a 0x12cc0368477090e 0x22fc47f889b09ae 0x17601687bf0012)) (q (w 0x5040fc843505ad 0x3ac04981b50b5a 0x1df401a825b04ce 0x2374275861b004a) (w 0xaa415f81091112 0x12cc44d88ff0c9e 0x5ec06688bf0f7e 0xd626b80091aee))) (q (q (w 0x1ccc3728c3106c1 0xddc608871b0dfe 0x13c12a816519d6 0x21f400b80050efa) (w 0x23a402e803510b2 0x23cc43f8119009a 0xff423d802d0aa2 0x22b4066848508ee)) (q (w 0x121c3d0817b0902 0x226c3df84b300da 0x1600488bf11fe 0x1aa437c819d1109) (w 0x10ec1ab80191732 0x16c29080a50836 0x186c012877d00a2 0xafc44488dd09d6)))) (q (q (q (w 0x12cc47f855110fe 0x5e0258009117e 0x6c0bb81110311 0x2b1c18a80370a42) (w 0x1bfc474801710b2 0x14025837700e6 0x22b43d080cd02f6 0x11dc2428481090e)) (q (w 0x1efc259847b00da 0xff42a8802d003a 0x9c479887f1136 0x2445f88ff00c6) (w 0x5e1cc893a800b 0x2854386875713a1 0x269200cc0170f42 0x296415d83210abe))) (q (q (w 0x11c42c80f50232 0x2445f81e50952 0x255c01f81748037 0xaec05b89a5003b) (w 0x1a442c80f50232 0x12040f2831b0036 0x22fc47f80170032 0x2c5a00bc1730012)) (q (w 0x1484004802d158e 0x5e00b806100b2 0x268400dc1d91435 0x9645f897b0576) (w 0x8f403c8409025d 0x13ac2ac83831882 0x196c1ab800c806b 0x6dc2c7819f1716))))) (q (q (q (q (w 0x11401a88dd175e 0x3e4064806f0056 0x5943be802510fa 0xc5456387a102be) (w 0x17c0f287d31446 0x12cc22e88ad0902 0x363df8009117e 0x288c012c4811275)) (q (w 0x19c3be81650966 0xe6400b87bf001a 0x2445f88ff000a 0x241a002c063004e) (w 0x2cec25484b104d6 0x1df2006c009117e 0x6c413987a113c2 0x34016868f195e))) (q (q (w 0x65c67387a0801b 0x1a3c02688e9020a 0x343df84b3005a 0x9c0028009117e) (w 0xc4c0638044800b 0x1406f804710b2 0x23a407981e4801b 0x216400488bf009a)) (q (w 0x22fc00687bf01ce 0xb02006c0050012 0xfdc13d401782f6 0x310c38687170eae) (w 0x982008c4810022 0xb4110864d0312 0x6a44be804910b2 0x37c00488bf120a)))) (q (q (q (w 0x841524027800a 0x33408c843b006e 0x121c45687a102f6 0x17f418a84770902) (w 0x24c201ac18d0c12 0x25140ad84691be6 0x16c01082d10876 0x76429080d10232)) (q (w 0x2b1c0b983371676 0x17f4301831517aa 0x1b2010c18d0c12 0xde44d88ff0966) (w 0xdc3df802108cd 0x11c42c802d006a 0x135c00488bf004e 0x2cea010c00501be))) (q (q (w 0x1efc4f98caf020a 0x9e00488bf01ce 0xde1be853f13d5 0xc54301894d1675) (w 0x2164016868f031a 0x2445f8021004e 0x24ea010c00501be 0x9e1cc88bf0352)) (q (w 0xd2c08d83bf1b69 0x25ec05680111342 0xd7405b83bb017a 0xc6c22e88ad1472) (w 0x3a43df888902e6 0x21fc07382bf01c6 0x193c00488bf11e6 0x4606f8399004a))))))))) (q (q (q (q (q (q (w 0xcdc047809b0031 0x12cc3df817302b6 0xc5400488bf0952 0x72022c18d0c06) (w 0x148401780590002 0x1efc0b9801912f6 0x22b41cc802511fe 0x1482000c0df08ba)) (q (w 0x1e840bd897b0036 0x22b402280010fa6 0x21645638bd508ba 0x22fc47f80270022) (w 0x3400280df0012 0x372000c02d0042 0x2c00180ad08ba 0x97416689450122))) (q (q (w 0x6c404b827301f6 0x1a3c0b98caf0cbe 0x180c4a68a1a8007 0x39c42c818d062a) (w 0x434780030f7e 0x1406f8021005a 0x36e2000c009117e 0x416e866d1296)) (q (w 0xb4482800906ce 0x1a0c04081588007 0x2a3406d40058642 0x6540448079023a) (w 0xb7418d833d034e 0xb8c3d0817b005a 0x2e00480010006 0x1df406f81651291)))) (q (q (q (w 0x15c140801711d2 0x2b1c18a824b00e2 0x2c3df84b300be 0x1e84016889b05ba) (w 0x23fc000800305c6 0x5b2005c009117e 0xc8401e8099134a 0xc6c19e8137030e)) (q (w 0x180c19b400d82f6 0xaec0c6815b05a2 0x34023885901ea 0x12a425987bf0636) (w 0xb416e8009117e 0xc17187a102f6 0x123c21d40118002 0x119c1ab8337019a))) (q (q (w 0x279c30185fd0c12 0x135c07a8035031a 0x226c47f83fd02f6 0x8dc04a4017862a) (w 0xdc0f9872102aa 0x1efc0b281610322 0x22fc336804f002e 0x23fc44d855107fa)) (q (w 0x16bc0db8b8a802f 0x10445684330872 0x26940ee876900b6 0x2bdc021887d0f7e) (w 0x19240e9827d029a 0x1df45d2828504ce 0xc54059824f002e 0x2c008804710b2))))) (q (q (q (q (w 0xb444d82dd0012 0x1e840bd82e105be 0x2e000800305c6 0x46347812901b5) (w 0xb8c3d0817b0016 0x4004802d0006 0x1e400287a08017 0x69c0ca82e30112)) (q (w 0xe419e8905035a 0x1618d817305ba 0x2ebc618852b0e5d 0x25ec49b401791ba) (w 0x2b1c05180f50576 0xb8c3d0804710b2 0x5cc18d8005004e 0x12c425989070f7e))) (q (q (w 0x400488bf0952 0xec05640058016 0x25ec01a85211276 0x12442c8ac701ea) (w 0x23fc00583990806 0xb8c3d08173000a 0x6601680010006 0x15404e89a50155)) (q (w 0x3420a80770812 0xb400c877d00ce 0x5cc00182e30f42 0x36005800105ba) (w 0x16346208cef03c1 0x286c43e86530ab2 0x245c21383570232 0x255c38b80b712aa)))) (q (q (q (w 0x1df42018161002e 0x2445f824f11fe 0x99424f40178902 0x3e43b4806f07a2) (w 0x3ac0a6810b10fa 0x28a400b828504ce 0xc54059845d1276 0x18c0238859158e)) (q (w 0xb8c3d0817b005a 0x343df80030c9e 0x416e84d7000a 0xb2002c00b0732) (w 0xb8c3d0817b0022 0x2400080050006 0x447188ce8003 0xfc11184708007))) (q (q (w 0x56c04981470046 0x19415d84e51632 0x17c07a817d0626 0x22fc00187e30f42) (w 0x1600088cf0012 0x17c15480411135 0x1427380648017 0x446787e30f42)) (q (w 0x2c3df8009117e 0x233c230805f0006 0x189c000c01f0002 0x1631080008007) (w 0x2172004c20f1185 0x230a005c84b0062 0x360dd818f017e 0x464468031113d)))))) (q (q (q (q (w 0x11dc0cc858d013d 0x1ad40098587186e 0x4e39f89170e92 0x7d41c781a30029) (w 0x21bc02b81950052 0x35ec08081890c0e 0x3f422b81171aa2 0x560008031039e)) (q (w 0x5200bc6250001 0x3cc00688c3026a 0x400180170016 0xc32001c0010c42) (w 0xc477400b801e 0x5c41ed400d8002 0xc057800c802b 0x114c02940038002))) (q (q (w 0x49a006c4570002 0x115400680010062 0x154c3108010801b 0xc21e8457001a) (w 0xcd4461400d8002 0x342e080008023 0x340028008802f 0xc00280108013)) (q (w 0x1600688c10002 0x96c23b80890bad 0xac00a83db049e 0x2d7408c80f5072e) (w 0x4943508ac7062a 0x1744002864f0c6a 0xb1431b817b019a 0x22341fe80010006)))) (q (q (q (w 0x34126801708ba 0xcc00981c48023 0xd5c28a88b5046a 0x1e1c6188be103d6) (w 0x1dc412a804f1a56 0x1bdc3998a990022 0x1d1c3a286cb0d6a 0x223431b83fd0e92)) (q (w 0xc16280cd08ba 0x22e400b82a90002 0x341268795000a 0x3c42940118012) (w 0x126400680010022 0x2d2c3d9400f801a 0x57c0b180b716ba 0x129c11d8771158e))) (q (q (w 0xff439f82171186 0x186c44686370c42 0x174444488b508ba 0xb1422d84870012) (w 0x5c00680010006 0x3c17181330c9e 0x34000800b000a 0x206a002c0010c4a)) (w 0x142a9800d08ba 0x3400580030002 0x70002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  intro h58 h59 h64 h76 h92 h96 h108
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),Z2030,(R u121 Z2940 121)⟩,⟨⟨Z333,Z4098,Z333,Z333⟩,(R u121 Z1280 121),Z2341,(R Z3262 u123 123)⟩,⟨⟨Z554,Z4163,Z554,Z554⟩,Z1545,Z2583,Z3668⟩,⟨(R u96 Z819 96),Z1791,(R u37 (R u21 Z2710 21) 37),Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),Z2112,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z404,Z4114,Z404,Z404⟩,(R Z1337 u92 92),Z2377,Z3311⟩,⟨Z650,Z1595,Z2636,Z3764⟩,⟨Z920,(R Z1843 u44 44),Z2796,Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R u108 Z2197 108),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z488 76),Z4131,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1398,Z2416,Z3473⟩,⟨Z720,(R u96 (R Z1655 u92 92) 96),Z2658,Z3860⟩,⟨Z944,(R u101 Z1932 101),Z2842,Z3979⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4080,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u96 Z1219 96),(R u108 (R u76 Z2267 76) 108),Z3205⟩,⟨⟨Z524,Z4147,Z524,Z524⟩,Z1518,(R (R Z2460 u44 44) u64 64),Z3578⟩,⟨Z779,Z1737,Z2680,Z3899⟩,⟨Z989,(R u101 Z1988 101),Z2891,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),Z2050,(R u121 Z2944 121)⟩,⟨⟨Z344,Z4102,Z344,Z344⟩,Z1300,Z2346,(R u96 Z3294 96)⟩,⟨⟨Z564,Z4167,Z564,Z564⟩,Z1570,Z2589,Z3710⟩,⟨(R u96 Z823 96),Z1808,(R u101 (R u85 Z2745 85) 101),Z3943⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),(R (R Z2139 u41 41) u44 44),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,Z2382,Z3321⟩,⟨(R Z665 u69 69),Z1599,(R Z2644 u123 123),Z3782⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z2801,Z3963⟩⟩,⟨⟨⟨Z139,Z4054,Z139,Z139⟩,(R u85 Z1170 85),(R u108 Z2203 108),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z496 76),Z4135,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1475 85),Z2425,Z3514⟩,⟨Z731,Z1659,Z2662,Z3864⟩,⟨Z968,(R u101 Z1936 101),Z2852,Z3983⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4084,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u96 Z1223 96),(R u101 Z2304 101),Z3209⟩,⟨⟨Z532,Z4151,Z532,Z532⟩,(R u96 Z1530 96),(R u108 Z2478 108),Z3635⟩,⟨(R (R Z798 u12 12) u32 32),Z1756,Z2684,Z3904⟩,⟨Z1013,(R u101 Z1998 101),Z2902,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),Z2059,(R u121 Z2975 121)⟩,⟨⟨(R Z349 u69 69),Z4106,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1311 u25 25) u58 58),Z2365,(R u96 Z3300 96)⟩,⟨(R u108 (R u76 Z600 76) 108),(R u96 Z1584 96),Z2593,Z3716⟩,⟨(R u85 (R u65 Z862 65) 85),Z1812,Z2767,Z3949⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R (R Z2143 u44 44) u58 58),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u65 Z449 65),Z4123,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1381,Z2388,Z3331⟩,⟨(R Z670 u69 69),(R u96 Z1636 96),Z2648,Z3828⟩,⟨Z928,(R u101 Z1892 101),Z2806,Z3970⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4058,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1189,(R u108 Z2251 108),Z3178⟩,⟨⟨(R u76 Z500 76),Z4139,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u85 Z1484 85),Z2429,Z3525⟩,⟨Z766,(R u101 (R u65 Z1698 65) 101),Z2666,Z3874⟩,⟨Z972,(R u101 Z1940 101),Z2859,Z3990⟩⟩,⟨⟨⟨Z285,Z4088,Z285,Z285⟩,Z1227,(R u101 Z2320 101),Z3245⟩,⟨⟨(R u76 Z542 76),Z4155,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1537 96),Z2553,Z3653⟩,⟨(R u76 Z808 76),Z1761,Z2690,Z3908⟩,⟨Z1018,Z2011,Z2909,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4028,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨⟨Z382,Z4110,Z382,Z382⟩,Z1320,Z2373,(R u96 Z3306 96)⟩,⟨(R (R u76 Z612 76) u92 92),(R u96 Z1588 96),Z2626,Z3760⟩,⟨Z883,Z1818,Z2792,Z3953⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u108 Z2154 108),(R u108 Z3090 108)⟩,⟨⟨Z469,Z4127,Z469,Z469⟩,(R (R Z1391 u92 92) u123 123),Z2392,Z3397⟩,⟨Z702,(R u96 Z1647 96),Z2654,Z3832⟩,⟨Z932,(R u101 Z1898 101),Z2838,Z3974⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4062,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1215,(R u108 (R u76 Z2259 76) 108),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z504,Z4143,Z504,Z504⟩,(R u85 Z1493 85),(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨Z774,Z1723,Z2676,Z3879⟩,⟨Z982,(R u37 Z1972 37),(R Z2885 u64 64),Z3994⟩⟩,⟨⟨⟨Z293,Z4094,Z293,Z293⟩,(R u121 Z1268 121),Z2330,Z3257⟩,⟨⟨(R u76 Z546 76),Z4159,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u96 Z1541 96),(R Z2567 u58 58),Z3660⟩,⟨(R u76 Z814 76),Z1771,Z2696,Z3913⟩,⟨Z1028,Z2022,(R u121 Z2932 121),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),Z2031,(R u121 Z2941 121)⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,Z1282,Z2342,(R Z3263 u123 123)⟩,⟨⟨Z556,Z4164,Z556,Z556⟩,Z1546,Z2586,Z3670⟩,⟨(R u96 (R u76 Z820 76) 96),Z1797,(R u37 (R u21 Z2716 21) 37),Z3940⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1105 85),Z2117,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z405,Z4115,Z405,Z405⟩,(R Z1338 u92 92),Z2378,Z3317⟩,⟨Z651,Z1596,Z2639,Z3776⟩,⟨Z921,(R Z1844 u44 44),Z2797,Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u108 Z2198 108),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z489 76),Z4132,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1403,Z2420,Z3501⟩,⟨Z721,(R u96 Z1656 96),Z2659,Z3861⟩,⟨Z945,(R u101 Z1933 101),Z2849,Z3980⟩⟩,⟨⟨⟨Z183,Z4081,Z183,Z183⟩,Z1220,(R u108 (R u76 Z2268 76) 108),Z3206⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,Z1519,(R (R Z2461 u44 44) u64 64),Z3582⟩,⟨Z781,Z1750,Z2681,Z3900⟩,⟨Z1000,(R u101 Z1995 101),Z2892,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),Z2052,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z345,Z4103,Z345,Z345⟩,Z1302,Z2348,Z3295⟩,⟨(R u76 Z593 76),(R u96 Z1580 96),Z2590,Z3712⟩,⟨Z830,Z1809,(R u101 (R u85 Z2746 85) 101),Z3944⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u65 Z441 65),Z4120,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1362 u25 25),Z2385,Z3322⟩,⟨(R Z666 u69 69),Z1605,(R Z2645 u123 123),Z3783⟩,⟨Z925,(R u101 Z1889 101),Z2802,Z3964⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R u85 Z1171 85),(R u108 Z2205 108),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z497 76),Z4136,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1478 85),Z2426,Z3515⟩,⟨Z734,(R u37 (R u1 Z1666 1) 37),Z2663,Z3866⟩,⟨Z969,(R u101 Z1937 101),Z2854,Z3984⟩⟩,⟨⟨⟨Z190,Z4085,Z190,Z190⟩,Z1224,(R u101 Z2310 101),Z3210⟩,⟨⟨(R Z533 u12 12),Z4152,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1532,(R u121 Z2516 121),Z3645⟩,⟨(R u76 Z804 76),Z1757,Z2685,Z3905⟩,⟨Z1014,(R u101 Z1999 101),Z2906,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4025,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),Z2062,(R u121 Z2976 121)⟩,⟨⟨(R Z352 u69 69),Z4107,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1312 u25 25) u58 58),Z2367,Z3301⟩,⟨(R u108 (R u76 Z604 76) 108),(R u96 Z1585 96),Z2594,Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),Z1813,Z2768,Z3950⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,(R u108 Z2144 108),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1384,Z2389,Z3333⟩,⟨Z671,(R u96 Z1641 96),Z2650,Z3829⟩,⟨Z929,(R u101 Z1894 101),Z2811,Z3971⟩⟩,⟨⟨⟨Z173,Z4059,Z173,Z173⟩,Z1195,(R u108 (R u76 Z2253 76) 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u76 Z501 76),Z4140,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1487 85),Z2430,Z3564⟩,⟨Z771,(R u101 (R u65 Z1703 65) 101),Z2667,Z3875⟩,⟨Z979,(R u101 Z1941 101),(R Z2880 u64 64),Z3991⟩⟩,⟨⟨⟨Z286,Z4089,Z286,Z286⟩,(R u96 Z1228 96),(R u101 Z2322 101),Z3246⟩,⟨⟨(R u76 Z543 76),Z4156,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1538 96),(R (R Z2562 u49 49) u58 58),Z3654⟩,⟨(R u96 (R u76 Z809 76) 96),Z1762,Z2691,Z3909⟩,⟨Z1021,Z2016,Z2910,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4029,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨⟨Z400,Z4111,Z400,Z400⟩,Z1331,Z2374,(R u96 Z3308 96)⟩,⟨Z645,(R u96 Z1589 96),Z2627,Z3761⟩,⟨Z894,Z1822,Z2793,Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),Z2168,(R u108 Z3092 108)⟩,⟨⟨Z478,Z4128,Z478,Z478⟩,(R (R Z1392 u92 92) u123 123),Z2401,Z3399⟩,⟨Z703,(R u96 Z1648 96),Z2655,Z3854⟩,⟨Z934,(R u101 Z1901 101),Z2839,Z3976⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4063,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u96 Z1216 96),(R u108 (R u76 Z2262 76) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z505,Z4144,Z505,Z505⟩,Z1496,(R Z2457 u44 44),Z3570⟩,⟨Z775,Z1726,Z2677,Z3881⟩,⟨Z983,(R u101 Z1985 101),Z2886,Z3995⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4095,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1271 121),Z2332,(R Z3258 u123 123)⟩,⟨⟨(R u76 Z547 76),Z4160,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1542 96),Z2568,Z3661⟩,⟨(R u96 (R u76 Z815 76) 96),Z1772,Z2697,Z3914⟩,⟨Z1031,Z2023,(R u121 Z2933 121),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),Z2043,(R u121 Z2942 121)⟩,⟨⟨Z335,Z4100,Z335,Z335⟩,Z1288,Z2343,Z3291⟩,⟨⟨Z557,Z4165,Z557,Z557⟩,Z1551,Z2587,Z3707⟩,⟨(R u76 Z821 76),Z1799,(R u101 (R u85 Z2736 85) 101),Z3941⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),Z2135,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,Z1339,Z2379,Z3318⟩,⟨Z654,Z1597,(R Z2641 u123 123),Z3778⟩,⟨Z922,(R u108 Z1846 108),Z2798,Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u108 Z2200 108),(R u121 Z3138 121)⟩,⟨⟨Z491,Z4133,Z491,Z491⟩,Z1409,Z2421,Z3509⟩,⟨Z723,(R u96 (R Z1657 u92 92) 96),Z2660,Z3862⟩,⟨Z962,(R u101 Z1934 101),Z2850,Z3981⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4082,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1221,(R u108 (R u76 Z2269 76) 108),Z3207⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,(R u96 Z1527 96),(R u108 Z2467 108),Z3620⟩,⟨Z786,Z1754,Z2682,Z3901⟩,⟨Z1003,(R u101 Z1996 101),Z2894,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),Z2053,(R u121 Z2973 121)⟩,⟨⟨Z346,Z4104,Z346,Z346⟩,Z1305,Z2361,(R u96 Z3297 96)⟩,⟨(R u108 (R u76 Z595 76) 108),(R u96 Z1582 96),Z2591,Z3713⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,Z2753,Z3945⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,(R u85 Z1110 85),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u65 Z443 65),Z4121,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1378,Z2386,Z3327⟩,⟨(R Z668 u69 69),(R u96 Z1634 96),(R Z2646 u123 123),Z3825⟩,⟨Z926,(R u101 Z1890 101),Z2803,Z3965⟩⟩,⟨⟨⟨Z151,Z4056,Z151,Z151⟩,Z1180,Z2214,Z3155⟩,⟨⟨(R u76 Z498 76),Z4137,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u85 Z1481 85),Z2427,Z3521⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),Z2664,Z3868⟩,⟨Z970,(R u101 Z1938 101),Z2855,Z3985⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1225 96),(R u101 Z2311 101),Z3211⟩,⟨⟨(R u76 Z539 76),Z4153,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1533,Z2537,Z3651⟩,⟨Z805,Z1758,Z2686,Z3906⟩,⟨Z1015,(R u101 Z2000 101),Z2907,Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),Z2063,(R u121 Z2977 121)⟩,⟨⟨Z378,Z4108,Z378,Z378⟩,(R (R Z1313 u25 25) u58 58),Z2369,(R u96 Z3303 96)⟩,⟨(R u108 (R u76 Z606 76) 108),(R u96 Z1586 96),Z2613,Z3758⟩,⟨(R u85 (R u65 Z873 65) 85),Z1814,Z2790,Z3951⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),(R u108 Z2145 108),Z3052⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R (R Z1389 u92 92) u123 123),Z2390,Z3339⟩,⟨Z688,(R u96 Z1642 96),Z2652,Z3830⟩,⟨Z930,(R u101 Z1895 101),Z2832,Z3972⟩⟩,⟨⟨⟨Z174,Z4060,Z174,Z174⟩,Z1201,(R u108 (R u76 Z2256 76) 108),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z502,Z4141,Z502,Z502⟩,(R u85 Z1488 85),Z2432,Z3566⟩,⟨Z772,(R u101 (R u65 Z1704 65) 101),Z2674,Z3876⟩,⟨Z980,Z1957,(R Z2881 u64 64),Z3992⟩⟩,⟨⟨⟨Z287,Z4090,Z287,Z287⟩,Z1231,Z2325,Z3247⟩,⟨⟨(R u76 Z544 76),Z4157,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u96 Z1539 96),(R (R Z2563 u49 49) u58 58),Z3656⟩,⟨(R u96 Z811 96),Z1765,Z2692,Z3911⟩,⟨Z1022,Z2017,Z2911,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨⟨Z401,Z4112,Z401,Z401⟩,(R Z1335 u92 92),Z2375,(R u96 Z3309 96)⟩,⟨Z647,Z1591,Z2630,Z3762⟩,⟨Z897,(R Z1839 u44 44),Z2794,Z3956⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),Z2170,(R u108 Z3095 108)⟩,⟨⟨Z479,Z4129,Z479,Z479⟩,(R Z1393 u123 123),Z2411,Z3424⟩,⟨Z718,(R u96 (R Z1653 u92 92) 96),Z2656,Z3858⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z2840,Z3977⟩⟩,⟨⟨⟨Z179,Z4064,Z179,Z179⟩,(R u96 Z1217 96),(R u108 (R u76 Z2264 76) 108),Z3187⟩,⟨⟨Z510,Z4145,Z510,Z510⟩,Z1500,(R (R Z2458 u44 44) u64 64),Z3574⟩,⟨Z776,Z1727,Z2678,Z3896⟩,⟨Z985,(R u101 Z1986 101),Z2887,Z3996⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4096,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1274 121),Z2335,(R Z3259 u123 123)⟩,⟨⟨(R u76 Z548 76),Z4161,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1543,Z2580,Z3663⟩,⟨(R u76 Z816 76),Z1773,Z2698,Z3915⟩,⟨(R Z1036 u92 92),Z2028,(R u121 Z2934 121),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2047,(R u121 Z2943 121)⟩,⟨⟨Z343,Z4101,Z343,Z343⟩,Z1299,Z2345,Z3292⟩,⟨⟨Z558,Z4166,Z558,Z558⟩,Z1565,Z2588,Z3708⟩,⟨(R u96 (R u76 Z822 76) 96),Z1801,(R u101 (R u85 Z2742 85) 101),Z3942⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u1 Z408 1),Z4117,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1340 u92 92),Z2381,Z3319⟩,⟨Z657,Z1598,(R Z2642 u123 123),Z3780⟩,⟨Z923,(R u108 Z1853 108),Z2799,Z3962⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R u108 Z2201 108),(R u121 Z3143 121)⟩,⟨⟨Z495,Z4134,Z495,Z495⟩,(R (R Z1417 u12 12) u32 32),Z2424,Z3512⟩,⟨Z724,(R u96 (R Z1658 u92 92) 96),Z2661,Z3863⟩,⟨Z967,(R u101 Z1935 101),Z2851,Z3982⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4083,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u96 Z1222 96),(R u108 Z2270 108),Z3208⟩,⟨⟨Z531,Z4150,Z531,Z531⟩,(R u96 Z1529 96),(R u108 Z2473 108),Z3632⟩,⟨Z792,Z1755,Z2683,Z3902⟩,⟨Z1011,(R u101 Z1997 101),Z2898,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4023,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),Z2058,(R u121 Z2974 121)⟩,⟨⟨(R Z348 u69 69),Z4105,(R Z348 u69 69),(R Z348 u69 69)⟩,(R (R Z1310 u25 25) u58 58),Z2362,(R u96 Z3299 96)⟩,⟨(R u108 (R u76 Z598 76) 108),(R u96 Z1583 96),Z2592,Z3715⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z2764,Z3948⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u85 Z1111 85),(R (R Z2142 u41 41) u58 58),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1379,Z2387,Z3328⟩,⟨(R Z669 u69 69),(R u96 Z1635 96),Z2647,Z3827⟩,⟨Z927,(R u101 Z1891 101),Z2804,Z3968⟩⟩,⟨⟨⟨Z160,Z4057,Z160,Z160⟩,Z1182,(R Z2222 u123 123),Z3158⟩,⟨⟨(R u76 Z499 76),Z4138,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1482 85),Z2428,Z3524⟩,⟨Z765,(R u101 (R u65 Z1692 65) 101),Z2665,Z3873⟩,⟨Z971,(R u101 Z1939 101),Z2856,Z3986⟩⟩,⟨⟨⟨Z284,Z4087,Z284,Z284⟩,(R u96 Z1226 96),(R u101 Z2317 101),Z3241⟩,⟨⟨(R u76 Z541 76),Z4154,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1536,Z2541,Z3652⟩,⟨(R u96 Z806 96),Z1760,Z2688,Z3907⟩,⟨Z1016,Z2009,Z2908,Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,(R u85 Z1073 85),(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨⟨Z379,Z4109,Z379,Z379⟩,Z1319,Z2372,(R u96 Z3305 96)⟩,⟨(R u108 (R u76 Z609 76) 108),(R u96 Z1587 96),Z2621,Z3759⟩,⟨(R u85 (R u65 Z875 65) 85),Z1815,Z2791,Z3952⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1145 21),Z2152,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,(R (R Z1390 u92 92) u123 123),Z2391,Z3372⟩,⟨Z697,(R u96 Z1646 96),Z2653,Z3831⟩,⟨Z931,(R u101 Z1896 101),Z2837,Z3973⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4061,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u96 Z1213 96),(R u108 (R u76 Z2258 76) 108),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z503,Z4142,Z503,Z503⟩,(R u85 Z1490 85),Z2435,Z3568⟩,⟨Z773,Z1712,Z2675,Z3878⟩,⟨Z981,(R u37 Z1960 37),(R Z2884 u64 64),Z3993⟩⟩,⟨⟨⟨Z288,Z4092,Z288,Z288⟩,(R u121 Z1265 121),Z2329,Z3252⟩,⟨⟨(R u76 Z545 76),Z4158,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u96 Z1540 96),(R (R Z2565 u49 49) u58 58),Z3658⟩,⟨(R u96 Z813 96),Z1770,Z2694,Z3912⟩,⟨Z1027,Z2019,(R u121 Z2931 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨⟨Z403,Z4113,Z403,Z403⟩,(R Z1336 u92 92),Z2376,(R u96 Z3310 96)⟩,⟨Z648,Z1592,Z2632,Z3763⟩,⟨Z898,(R Z1842 u44 44),Z2795,Z3957⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R (R Z2192 u41 41) u44 44),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨(R u76 Z486 76),Z4130,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1396,Z2414,Z3458⟩,⟨Z719,(R u96 (R Z1654 u92 92) 96),Z2657,Z3859⟩,⟨Z941,Z1905,Z2841,Z3978⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4079,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1218,(R u108 (R u76 Z2265 76) 108),Z3193⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,Z1507,(R Z2459 u64 64),Z3577⟩,⟨Z777,Z1735,Z2679,Z3897⟩,⟨Z988,(R u101 Z1987 101),Z2889,Z3997⟩⟩,⟨⟨⟨Z331,Z4097,Z331,Z331⟩,(R u121 Z1277 121),Z2340,(R Z3260 u123 123)⟩,⟨⟨Z551,Z4162,Z551,Z551⟩,Z1544,Z2581,Z3665⟩,⟨(R u96 Z817 96),Z1774,Z2699,Z3916⟩,⟨(R Z1037 u92 92),Z2029,(R u121 Z2939 121),Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
