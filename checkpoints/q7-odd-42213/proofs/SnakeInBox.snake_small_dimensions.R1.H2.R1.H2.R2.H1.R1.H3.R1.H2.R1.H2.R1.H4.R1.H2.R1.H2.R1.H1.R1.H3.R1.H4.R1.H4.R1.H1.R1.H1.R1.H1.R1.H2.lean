import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2696278 : Store4 := (node (node (node (node (node (lf 1106053) (lf 6863008549520194945170) (lf 130307766132901) (lf 15302311990)) (node (lf 6493974569610265067656) (lf 9371810785588483047582) (lf 1974385) (lf 17047715966)) (node (lf 837756402579759250) (lf 15906480269) (lf 9445881518900173848766) (lf 837756402579759250)) (node (lf 125906229436549) (lf 598041) (lf 117657945423896) (lf 125906229436549))) (node (node (lf 11074183301) (lf 12282405033) (lf 9076870068535266394278) (lf 1736899)) (node (lf 117108257235091) (lf 125908377215173) (lf 2056439) (lf 117108257235091)) (node (lf 105014166282391) (lf 132505178595529) (lf 3457297) (lf 105014166282391)) (node (lf 1333091880732508168) (lf 139103053766813) (lf 139648446742556) (lf 1333091880732508168))) (node (node (lf 84122371432583) (lf 106115557187765) (lf 1941739) (lf 14363033686)) (node (lf 30238650343447) (lf 118210990497927) (lf 16577650871) (lf 30238650343447)) (node (lf 35736342732817) (lf 14430150867) (lf 3539303) (lf 35736342732817)) (node (lf 15906349229) (lf 123710025195735) (lf 14362632278) (lf 15906349229))) (node (node (lf 112710479126669) (lf 35738356211743) (lf 69826572574823) (lf 126458870415456)) (node (lf 118209782145159) (lf 1044949476249747592) (lf 1153060609606910140) (lf 118209782145159)) (node (lf 123705863905425) (lf 6376054807) (lf 105562780467216) (lf 123705863905425)) (node (lf 62126769446929) (lf 9371954918371161194654) (lf 12886376512) (lf 62126769446929)))) (node (node (node (lf 1204359) (lf 103915996881045) (lf 1062977070778040484) (lf 13087801408)) (node (lf 7674638256168252850312) (lf 11806208975238779502624) (lf 1657386792527724592) (lf 7674638256168252850312)) (node (lf 1286173) (lf 16040730831) (lf 141304359002305) (lf 1286173)) (node (lf 56628540153895) (lf 14967070931) (lf 15771828248) (lf 56628540153895))) (node (node (lf 10134560903) (lf 12953493657) (lf 9076870067985174806694) (lf 16107724912)) (node (lf 86321931657349) (lf 117111747289221) (lf 2056419) (lf 86321931657349)) (node (lf 7010483411371519295630) (lf 132505178595473) (lf 3424567) (lf 7010483411371519295630)) (node (lf 1433773) (lf 139103322218701) (lf 13087522846) (lf 1433773))) (node (node (lf 110512261111943) (lf 139100906021021) (lf 1941613) (lf 1925332)) (node (lf 118207768879251) (lf 127007486173319) (lf 17114816731) (lf 118207768879251)) (node (lf 53330676293649) (lf 14430134419) (lf 3482023) (lf 53330676293649)) (node (lf 12819243183) (lf 140202833862871) (lf 16107462768) (lf 12819243183))) (node (node (lf 918828892453707908) (lf 140200686117051) (lf 140203907735759) (lf 139653010145376)) (node (lf 1253401) (lf 1794253) (lf 2089087) (lf 1253401)) (node (lf 8265006124671624773776) (lf 1108007568553951430) (lf 131951059927056) (lf 8265006124671624773776)) (node (lf 132503030849681) (lf 1843297) (lf 14362771542) (lf 132503030849681)))) (node (node (node (lf 1597587) (lf 170428463505430) (lf 1892455) (lf 123158187999296)) (node (lf 12013707411) (lf 17248559265) (lf 141303419347153) (lf 12013707411)) (node (lf 103914386186381) (lf 16040845519) (lf 141304224686273) (lf 103914386186381)) (node (lf 127005338427527) (lf 16846119067) (lf 86871887822876) (lf 127005338427527))) (node (node (lf 11208351879) (lf 12685107355) (lf 128108608430249) (lf 117661166649416)) (node (lf 117108257235077) (lf 8412634141899923931268) (lf 1859763) (lf 117108257235077)) (node (lf 8191210140627843072142) (lf 132506252353741) (lf 3473729) (lf 8191210140627843072142)) (node (lf 1925295) (lf 121510330736797) (lf 123155906297886) (lf 1925295))) (node (node (lf 110511187435657) (lf 139101174472861) (lf 139104396091597) (lf 123159664394326)) (node (lf 118207768879239) (lf 8486466157489704943750) (lf 141304224768221) (lf 118207768879239)) (node (lf 106113677910169) (lf 121510330671253) (lf 3383707) (lf 106113677910169)) (node (lf 16040452263) (lf 140202833862815) (lf 109962437656616) (lf 16040452263))) (node (node (lf 113809185431687) (lf 140200551866527) (lf 140203773452463) (lf 2064612)) (node (lf 10805780629) (lf 1053962173398220994) (lf 1720444884026638398) (lf 10805780629)) (node (lf 1859747) (lf 1108007568553853078) (lf 10939990040) (lf 1859747)) (node (lf 8855301943827497320616) (lf 1013431976714698912) (lf 1925300) (lf 8855301943827497320616)))) (node (node (node (lf 11074084997) (lf 16577388695) (lf 1612349146650951718) (lf 131954281152576)) (node (lf 14161207443) (lf 1859779) (lf 8892402629997261095088) (lf 14161207443)) (node (lf 8117414157133615939732) (lf 1712209) (lf 1157564758318907584) (lf 8117414157133615939732)) (node (lf 8486285992611741450374) (lf 139103322218715) (lf 14228357148) (lf 8486285992611741450374))) (node (node (lf 13356032135) (lf 12550824091) (lf 132506789159081) (lf 15772221512)) (node (lf 117110136348821) (lf 118211393167559) (lf 17114783959) (lf 117110136348821)) (node (lf 35736342749209) (lf 123709085524113) (lf 3375457) (lf 35736342749209)) (node (lf 12685025453) (lf 9298167940976811278492) (lf 12886237248) (lf 12685025453))) (node (node (lf 7379454317793767399556) (lf 139100905906333) (lf 130307497500845) (lf 131955757547606)) (node (lf 118209782145171) (lf 128107132035271) (lf 141304224653533) (lf 118209782145171)) (node (lf 88521223381137) (lf 990909030104334484) (lf 83572547584016) (lf 88521223381137)) (node (lf 1450033) (lf 140202699579599) (lf 15302197288) (lf 1450033))) (node (node (lf 113811198828687) (lf 140200551768223) (lf 9372026984762366017710) (lf 16108052592)) (node (lf 120407194837147) (lf 14832738501) (lf 9445881521099734106334) (lf 120407194837147)) (node (lf 125905424130181) (lf 712777) (lf 105563317338136) (lf 125905424130181)) (node (lf 12550840499) (lf 1153045214430625952) (lf 109963377180726) (lf 12550840499))))) (node (node (node (node (lf 1204357) (lf 12685058213) (lf 128108474179749) (lf 15772074038)) (node (lf 7674566190327676371080) (lf 1581121) (lf 1657386792662171728) (lf 7674566190327676371080)) (node (lf 981886983952629915) (lf 8707854109071898083468) (lf 9408965512754617893054) (lf 981886983952629915)) (node (lf 6641602578041397330052) (lf 14967087323) (lf 123155503644696) (lf 6641602578041397330052))) (node (node (lf 13221666949) (lf 12282405017) (lf 8781695141208057757862) (lf 14362894422)) (node (lf 99516339626131) (lf 117111478853765) (lf 2023651) (lf 99516339626131)) (node (lf 122606352326807) (lf 114912858284177) (lf 3375401) (lf 122606352326807)) (node (lf 1333091880732491784) (lf 123709890928845) (lf 10940039198) (lf 1333091880732491784))) (node (node (lf 110510650499207) (lf 139101174472891) (lf 1958123) (lf 15034122336)) (node (lf 47832447049751) (lf 127007083520135) (lf 17114833147) (lf 47832447049751)) (node (lf 53330676293661) (lf 14698586323) (lf 3375473) (lf 53330676293661)) (node (lf 15906218125) (lf 140202833862875) (lf 15033720928) (lf 15906218125))) (node (node (lf 112710479093893) (lf 69823350956087) (lf 140203907735783) (lf 15772418144)) (node (lf 6715326495144419672198) (lf 1044949476249731208) (lf 1153060609606779068) (lf 6715326495144419672198)) (node (lf 123708011454617) (lf 1540282755446259734) (lf 14228258832) (lf 123708011454617)) (node (lf 132503030849705) (lf 9371954918371161129118) (lf 1597620) (lf 132503030849705)))) (node (node (node (lf 1335431) (lf 846776247694688404) (lf 1044961022799544484) (lf 109964048269376)) (node (lf 7674638256168252833928) (lf 1441187619047604256) (lf 132507192107241) (lf 7674638256168252833928)) (node (lf 88521223397525) (lf 14966972615) (lf 141304358904033) (lf 88521223397525)) (node (lf 127004935774343) (lf 16846151899) (lf 131951596797976) (lf 127004935774343))) (node (node (lf 11208302727) (lf 12148088985) (lf 132506789404901) (lf 2064579)) (node (lf 99516339658901) (lf 125907840311429) (lf 2056403) (lf 99516339658901)) (node (lf 8191075032088930599054) (lf 123709085556937) (lf 3522871) (lf 8191075032088930599054)) (node (lf 1417379) (lf 123709890863261) (lf 109961766567966) (lf 1417379))) (node (node (lf 84122371432581) (lf 106115557138605) (lf 139104396091621) (lf 16107864176)) (node (lf 87421443301511) (lf 127008023044231) (lf 17114816699) (lf 87421443301511)) (node (lf 88521357631633) (lf 14698569875) (lf 3539313) (lf 88521357631633)) (node (lf 16040468655) (lf 123710025162911) (lf 2064547) (lf 16040468655))) (node (node (lf 1171471) (lf 140200686117039) (lf 140203907735727) (lf 15436906598)) (node (lf 10805780631) (lf 1695939) (lf 210015244632158) (lf 10805780631)) (node (lf 1351843) (lf 999917328870719638) (lf 16912613392) (lf 1351843)) (node (lf 132503030833321) (lf 12986944728738600452128) (lf 15033860192) (lf 132503030833321)))) (node (node (node (lf 873787397950718084) (lf 1396149973036613654) (lf 196819964190790) (lf 15302393920)) (node (lf 14161191059) (lf 1614019) (lf 141303419314353) (lf 14161191059)) (node (lf 121508719730843) (lf 14966972559) (lf 141304224555201) (lf 121508719730843)) (node (lf 127005875298439) (lf 9224371956933029675162) (lf 12080873500) (lf 127005875298439))) (node (node (lf 13355835527) (lf 16845873339) (lf 132506789388489) (lf 123158724870216)) (node (lf 117110136316053) (lf 8412670172895966150788) (lf 1728691) (lf 117110136316053)) (node (lf 1318945) (lf 123709085556881) (lf 3522881) (lf 1318945)) (node (lf 1532067) (lf 139103053717661) (lf 15302115358) (lf 1532067))) (node (node (lf 110512261243017) (lf 103915996946589) (lf 139104396091565) (lf 15302574166)) (node (lf 118209782161559) (lf 1646665) (lf 139105067180253) (lf 118209782161559)) (node (lf 123705863954585) (lf 120960574963908) (lf 3441023) (lf 123705863954585)) (node (lf 16040583343) (lf 140202699612375) (lf 14228455464) (lf 16040583343))) (node (node (lf 96217938927759) (lf 105015642808479) (lf 131407143362735) (lf 17047519358)) (node (lf 720660063086346376) (lf 14027432133) (lf 141304358985967) (lf 720660063086346376)) (node (lf 1351717) (lf 9076798001593970114710) (lf 92369177608216) (lf 1351717)) (node (lf 8855301943827497287824) (lf 1153045214564941984) (lf 16107602032) (lf 8855301943827497287824)))) (node (node (node (lf 13221568645) (lf 105015642742935) (lf 128108608413863) (lf 16913006656)) (node (lf 14161240211) (lf 117111747322053) (lf 9445818464107209818288) (lf 14161240211)) (node (lf 8117414157133615939724) (lf 62127843385361) (lf 1157563658807279808) (lf 8117414157133615939724)) (node (lf 1384489) (lf 123709890977949) (lf 117658213859356) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 16845856923) (lf 1080992019110461608) (lf 131954818023496)) (node (lf 117110136283269) (lf 127007486189767) (lf 17114783927) (lf 117110136283269)) (node (lf 35736342749201) (lf 132506252353681) (lf 3359079) (lf 35736342749201)) (node (lf 12684992677) (lf 1826911) (lf 1597603) (lf 12684992677))) (node (node (lf 1155085) (lf 7084401006900703232156) (lf 8855504637150434525356) (lf 16913186902)) (node (lf 100615985488007) (lf 1044949476249747652) (lf 141304224522429) (lf 100615985488007)) (node (lf 123705863938201) (lf 120960574849172) (lf 85771570872336) (lf 123705863938201)) (node (lf 35737416572945) (lf 122609976598687) (lf 15771959336) (lf 35737416572945))) (node (node (lf 82209907429036952849072136) (lf 7084410014100092207262) (lf 8855513644349823500462) (lf 2064619)) (node (lf 120407060603027) (lf 15906480325) (lf 9445881521099734106302) (lf 120407060603027)) (node (lf 99517413499013) (lf 712729) (lf 13087473688) (lf 99517413499013)) (node (lf 12148170899) (lf 15504023779) (lf 14228570166) (lf 12148170899))))) (node (node (node (node (lf 1335429) (lf 12685058197) (lf 130307497435301) (lf 16912924726)) (node (lf 7674638247921714299016) (lf 1441187619047702576) (lf 1657386792662171696) (lf 7674638247921714299016)) (node (lf 981886983818403986) (lf 14027448519) (lf 141304359002353) (lf 981886983818403986)) (node (lf 8412490009117514285188) (lf 16846135515) (lf 15302066200) (lf 8412490009117514285188))) (node (node (lf 13221798021) (lf 12953510041) (lf 9076843046387410583718) (lf 15033983072)) (node (lf 117108525670547) (lf 125907571875973) (lf 2023635) (lf 117108525670547)) (node (lf 87421577519247) (lf 132506252353743) (lf 3424553) (lf 87421577519247)) (node (lf 11879653543) (lf 139103322218709) (lf 12080889886) (lf 11879653543))) (node (node (lf 92919001325703) (lf 103916399665309) (lf 1925347) (lf 1867988)) (node (lf 87421443301523) (lf 127008023109831) (lf 16980599003) (lf 87421443301523)) (node (lf 35736342700049) (lf 14295916691) (lf 3441009) (lf 35736342700049)) (node (lf 8707709976289488437388) (lf 123710025195679) (lf 1867939) (lf 8707709976289488437388))) (node (node (lf 774704907479523460) (lf 69823350956063) (lf 132507192058063) (lf 131956428636256)) (node (lf 7895918115861830975622) (lf 1695949) (lf 1139548160517701820) (lf 7895918115861830975622)) (node (lf 123708011454609) (lf 122609976533143) (lf 117657408552976) (lf 123708011454609)) (node (lf 106114751783057) (lf 9371954918370892693662) (lf 13423247432) (lf 106114751783057)))) (node (node (node (lf 1597575) (lf 1499191) (lf 1062975421309026468) (lf 14228652096)) (node (lf 10134659219) (lf 1441187618913386528) (lf 141303419363565) (lf 10134659219)) (node (lf 103914654638235) (lf 16040714439) (lf 141304358772929) (lf 103914654638235)) (node (lf 100617059360903) (lf 14967070875) (lf 16912678936) (lf 100617059360903))) (node (node (lf 13355786375) (lf 105565331456152) (lf 128108608659657) (lf 17047249022)) (node (lf 117108525703317) (lf 125908377182341) (lf 2056371) (lf 117108525703317)) (node (lf 8191210140627843104918) (lf 132505178579145) (lf 3375425) (lf 8191210140627843104918)) (node (lf 1532077) (lf 139103322218653) (lf 14228373534) (lf 1532077))) (node (node (lf 110510650499205) (lf 139101174472885) (lf 132507057823949) (lf 2064596)) (node (lf 118208171548823) (lf 7896134315035445444742) (lf 16846119099) (lf 118208171548823)) (node (lf 123705863954589) (lf 8043744303020015894674) (lf 3449251) (lf 123705863954589)) (node (lf 12819226791) (lf 140202833862863) (lf 17046986878) (lf 12819226791))) (node (node (lf 87420906365063) (lf 105015911309471) (lf 132507191861423) (lf 1925348)) (node (lf 10268893321) (lf 1794255) (lf 210015244632126) (lf 10268893321)) (node (lf 1368227) (lf 1108007568553951382) (lf 85772107743256) (lf 1368227)) (node (lf 106114751766673) (lf 123710025212065) (lf 1867956) (lf 106114751766673)))) (node (node (node (lf 9463472261) (lf 12819292327) (lf 196819964190758) (lf 126456722931776)) (node (lf 10403111059) (lf 1630403) (lf 9445818464107210014928) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 16040714383) (lf 141303419248833) (lf 6936696433977169445004)) (node (lf 6715398561535624495238) (lf 1810525) (lf 100066027552796) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 12819325083) (lf 132506789388457) (lf 15302459464)) (node (lf 99516339626117) (lf 1630279) (lf 1126035161941164210) (lf 99516339626117)) (node (lf 35736342749213) (lf 132505178579089) (lf 3547567) (lf 35736342749213)) (node (lf 1053944579064430754) (lf 139103053652125) (lf 16912728094) (lf 1053944579064430754))) (node (node (lf 6198790635083801870468) (lf 139100905971885) (lf 139104127590605) (lf 126458199326806)) (node (lf 100615985488019) (lf 114912455614661) (lf 139105067180221) (lf 100615985488019)) (node (lf 123705863954577) (lf 120960574963860) (lf 3473791) (lf 123705863954577)) (node (lf 16040452239) (lf 122610245099679) (lf 117659019165736) (lf 16040452239))) (node (node (lf 113810124972175) (lf 140200551833775) (lf 140203773255855) (lf 15772467302)) (node (lf 87421711769747) (lf 14832771277) (lf 140204578824415) (lf 87421711769747)) (node (lf 125905692598437) (lf 794711) (lf 12080840728) (lf 125905692598437)) (node (lf 8855301943827363070096) (lf 9445746397716005126304) (lf 2064564) (lf 8855301943827363070096)))) (node (node (node (lf 11074117765) (lf 9076653868811560468630) (lf 131407143297191) (lf 139650862661696)) (node (lf 7748434236364146507923) (lf 125907840344261) (lf 9445818464106941382832) (lf 7748434236364146507923)) (node (lf 8117414157133615890572) (lf 62128917192721) (lf 3547567) (lf 8117414157133615890572)) (node (lf 1333091880732508196) (lf 139103053766869) (lf 123155772080156) (lf 1333091880732508196))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 1049465172316979368) (lf 16913072200)) (node (lf 6641530511650192507012) (lf 113812943986823) (lf 16577781975) (lf 6641530511650192507012)) (node (lf 53330676293663) (lf 8855378520966094717072) (lf 3424615) (lf 53330676293663)) (node (lf 11611185293) (lf 69825498701855) (lf 13423108168) (lf 11611185293))) (node (node (lf 86321394720901) (lf 9298023808194401632412) (lf 9298240007368015970476) (lf 139652339056726)) (node (lf 118208171532423) (lf 936859236700815496) (lf 139104127525053) (lf 118208171532423)) (node (lf 123705863938193) (lf 1761367) (lf 86871082516496) (lf 123705863938193)) (node (lf 62126769446953) (lf 140202699579551) (lf 16912810024) (lf 62126769446953))) (node (node (lf 82209907429036952849055752) (lf 9371810785588751548590) (lf 9372026984762365821102) (lf 17047576702)) (node (lf 102815008776339) (lf 13758931085) (lf 9445881521099733975230) (lf 102815008776339)) (node (lf 125906229502117) (lf 794697) (lf 109961363914776) (lf 125906229502117)) (node (lf 12550856883) (lf 8634112179769926238370) (lf 117659958689846) (lf 12550856883))))) (node (node (node (node (lf 1597573) (lf 12148056213) (lf 1062977070778040516) (lf 139650191573046)) (node (lf 7674638256168252850316) (lf 1441187619047702560) (lf 1657386792661942320) (lf 7674638256168252850316)) (node (lf 981886983952621714) (lf 14966989007) (lf 141304359002337) (lf 981886983952621714)) (node (lf 1368103) (lf 14832853147) (lf 126454038577176) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 12953493673) (lf 9076870068535266164902) (lf 1867971)) (node (lf 117110136283283) (lf 125908377247941) (lf 2023603) (lf 117110136283283)) (node (lf 122606218076311) (lf 123709085573265) (lf 3359031) (lf 122606218076311)) (node (lf 15637749897) (lf 123709890928797) (lf 105563719991326) (lf 15637749897))) (node (node (lf 110511187370119) (lf 139100906021045) (lf 2056427) (lf 15436775526)) (node (lf 100615582834835) (lf 118211393151111) (lf 16980598971) (lf 100615582834835)) (node (lf 53330676293657) (lf 14698602707) (lf 3457393) (lf 53330676293657)) (node (lf 11879702695) (lf 123710025162959) (lf 1925283) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 69823216672799) (lf 132507192058031) (lf 16913268832)) (node (lf 7896026205551422750854) (lf 1679555) (lf 1153060608667254972) (lf 7896026205551422750854)) (node (lf 7084274890716363292816) (lf 135804653068439) (lf 123154966773776) (lf 7084274890716363292816)) (node (lf 132504104607919) (lf 9371950412022486253726) (lf 1736884) (lf 132504104607919)))) (node (node (node (lf 1335443) (lf 170428463505446) (lf 1062977070777794724) (lf 117660629778496)) (node (lf 10403094675) (lf 12953559201) (lf 132507057856689) (lf 10403094675)) (node (lf 86322065875085) (lf 13893165199) (lf 141304224686305) (lf 86322065875085)) (node (lf 127005875364007) (lf 14698569883) (lf 139648178307096) (lf 127005875364007))) (node (node (lf 10134610055) (lf 12819341499) (lf 132506789404873) (lf 14228717640)) (node (lf 99516071190661) (lf 7822338331541218279556) (lf 1859795) (lf 99516071190661)) (node (lf 8191210140627843104910) (lf 114912724066449) (lf 3440961) (lf 8191210140627843104910)) (node (lf 1532079) (lf 139103053717709) (lf 117658348077086) (lf 1532079))) (node (node (lf 110511187370117) (lf 139101174472877) (lf 132507057823917) (lf 17047388286)) (node (lf 100615582834823) (lf 8486430125394151096454) (lf 9372081034554964132026) (lf 100615582834823)) (node (lf 88521357598865) (lf 117112149942421) (lf 3359103) (lf 88521357598865)) (node (lf 11745419407) (lf 123710025097375) (lf 12080971816) (lf 11745419407))) (node (node (lf 96216999387271) (lf 140200551866551) (lf 140203773452495) (lf 16107995248)) (node (lf 88520954912905) (lf 1794243) (lf 210015244501054) (lf 88520954912905)) (node (lf 1466531) (lf 1108003719927611542) (lf 86871619387416) (lf 1466531)) (node (lf 132503030833297) (lf 1153045214564942032) (lf 15436513382) (lf 132503030833297)))) (node (node (node (lf 10000343173) (lf 12282290327) (lf 196819494158374) (lf 15772155968)) (node (lf 12013723795) (lf 1728707) (lf 9445818464107210014896) (lf 12013723795)) (node (lf 8117288054694580748428) (lf 8781650092566125265038) (lf 1157564759124345024) (lf 8117288054694580748428)) (node (lf 8486322024707362447522) (lf 123709890978005) (lf 105563585773596) (lf 8486322024707362447522))) (node (node (lf 13355901063) (lf 16845889723) (lf 128108474212521) (lf 126457259802696)) (node (lf 117108525670533) (lf 56630687899719) (lf 17114783975) (lf 117108525670533)) (node (lf 53328528793629) (lf 132506252353737) (lf 3539287) (lf 53328528793629)) (node (lf 11879686309) (lf 8265136760400524181660) (lf 1474723) (lf 11879686309))) (node (node (lf 7379454317793767399558) (lf 139100905971869) (lf 139104127590573) (lf 15772336214)) (node (lf 118208171532435) (lf 110514274869385) (lf 139105067049149) (lf 118208171532435)) (node (lf 123708011454623) (lf 117112082825364) (lf 3539327) (lf 123708011454623)) (node (lf 8781505959783715618958) (lf 140202699612319) (lf 123156577386536) (lf 8781505959783715618958))) (node (node (lf 113810124955783) (lf 140200551833759) (lf 9372026984762366017742) (lf 16913317990)) (node (lf 102815008792731) (lf 15906513101) (lf 140204578824383) (lf 102815008792731)) (node (lf 125906229469349) (lf 6510272537) (lf 100065759117336) (lf 125906229469349)) (node (lf 12282405043) (lf 1153045214564843680) (lf 17047126142) (lf 12282405043)))) (node (node (node (lf 13221601413) (lf 12953510069) (lf 9076870068535266394310) (lf 13423370312)) (node (lf 99516071190675) (lf 112713432342661) (lf 9445818463007429755056) (lf 99516071190675)) (node (lf 88521357615255) (lf 123709085573321) (lf 3440913) (lf 88521357615255)) (node (lf 1333088032240467976) (lf 121510733455517) (lf 16912711708) (lf 1333088032240467976))) (node (node (lf 40134926016521) (lf 1548349) (lf 1080992019110232232) (lf 139651399532616)) (node (lf 1237015) (lf 127008023060679) (lf 16577781943) (lf 1237015)) (node (lf 35736342732825) (lf 8855446076609906966672) (lf 3457383) (lf 35736342732825)) (node (lf 15906218149) (lf 69825364418591) (lf 1736867) (lf 15906218149))) (node (node (lf 95118293082253) (lf 1564735) (lf 1957999) (lf 15302656096)) (node (lf 118209782210711) (lf 1044945627757707400) (lf 1153060609606910172) (lf 118209782210711)) (node (lf 123708011454621) (lf 6376054855) (lf 12080775184) (lf 123708011454621)) (node (lf 62125695639569) (lf 140202699514015) (lf 12215287862) (lf 62125695639569))) (node (node (lf 114910844559501) (lf 9371810785588751548574) (lf 9372022478413690945710) (lf 16913399920)) (node (lf 120407194820755) (lf 15906611405) (lf 9445881521099197104318) (lf 120407194820755)) (node (lf 125905692565637) (lf 794649) (lf 14228324376) (lf 125905692565637)) (node (lf 12282388627) (lf 130307766132933) (lf 123157516910646) (lf 12282388627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a0e09a8261050d 0x190a342c37d0c5d 0x6d2343c64106ea 0x19a134c26904d6) (w 0xf641b4468985fa 0x1544293468b8972 0x1a3623084ec8a4f 0xbc403480710109)) (q (w 0x129425584f8810b 0x112c01182b08d1f 0x131426f835306aa 0x23c08046918686) (w 0x8c4083410b8216 0xd52349c117023a 0x1a5e26f86958956 0xdb234cc4c309bd))) (q (q (w 0x1a76066869b8972 0x45234fc5510a9d 0x4a350c0f50146 0xdc2351c0c50196) (w 0xae41b5c36b094a 0xa8c1ab4371878e 0x112c2f646a58176 0x112c32246a78bea)) (q (w 0x138a354c64b0c9a 0xd52355c4c30a12 0x130c27146ad8166 0x1ac612686aa8d5f) (w 0x101a01dc2c10075 0xafc1b746b3886e 0x1ade1e5836c8d6b 0x138235cc29b06a5)))) (q (q (q (w 0xb041b546bb8986 0x1afe13184ee8d7b 0x1aba360c5510a59 0x149c29646af8a0e) (w 0x164c05985988d87 0x1b1614d835a8b27 0x173a363c33707f1 0x150a364c5d30166)) (q (w 0x112c27346cb8aa2 0x17dc059864e8d9b 0x17cc059864a8d9f 0x1b4e16080128da3) (w 0x4c236ac24d09c5 0xd041aa415182a2 0x1b6612b84e28daf 0x179a34ec3dd0d39))) (q (q (w 0x164c36dc0ab015a 0x1b761d983548b27 0x1b7e16f82f305c1 0x153a137c26f0369) (w 0x1b8614586c18d82 0x1832369c2950da5 0xdaa371c64302c6 0x154429d46e58796)) (q (w 0x154622584948a77 0xfba373c4c50725 0xf441fb46e98752 0x1b2c2a746eb82a6) (w 0xfca243c4f1090e 0xeb436c454f870e 0x11fe186847e8d97 0x3ee1a580fb0725))))) (q (q (q (q (w 0x16a62d185a90025 0x18842df86a30b59 0x1bb636182868d47 0x1b12377c3850969) (w 0x14407946c58762 0x1bce15683568de3 0x83a37ac263041d 0x14ba376c2630dda)) (q (w 0x102a37bc5250a9a 0x133425a46f98542 0x1bf609e856e8df7 0x4f437fc2650515) (w 0x1c0e26184f88e03 0x14a62a9854d0a51 0x1172382c4ef041e 0x1c1e203840b037e))) (q (q (w 0x1492384c2550369 0x91c38445258a9a 0x3e41d083928e13 0x1c2e22a84068743) (w 0x92612482590369 0x12d212cc1fb0139 0x131425a470d83fa 0x71c0d281948e1f)) (q (w 0x1c4626581b4834b 0x1bea389c0f70259 0x147429546fb868e 0x83c12f85028a3b) (w 0x90612081b48a57 0x91612982450369 0xe4a2a3c5490a8d 0x1c5626483d701f2)))) (q (q (q (w 0x102238bc05d0239 0x111c388471988ae 0x1c6e26184fa8e23 0x102a0d2c16d0349) (w 0xab41ad471d855a 0xd140ff84b48e3f 0x1c8e02580828e43 0xdb2392c0f90231)) (q (w 0x8e425a47278682 0x92c12042398476 0xa2c36182128477 0x102c17d84088427) (w 0x92e1a083568483 0x1b0e1df826509dd 0x13aa394c079025d 0x15342a944eb88c2))) (q (q (w 0xc00080e48e57 0x1cbe02f811c8e5b 0xda2398c4710369 0xf041b44733878e) (w 0xd241b74735868e 0x8ea39bc4c101b2 0x11f211dc24d0cf6 0xfec2104739861a)) (q (w 0x12142a685448e77 0xfe22a2c4150a7a 0x14f239ec3a90656 0x824206472b8e56) (w 0x14fe2a4853e8413 0x75a39fc3cb07ed 0x3dc11e474180e6 0x1d1607b81188e87)))))) (q (q (q (q (q (w 0x73410d80350329 0x86e22584e0839b 0x1d1e32584610c8d 0xd5a3a4c02d0849) (w 0x1d361a0874b8166 0xdaa3a7c3c106d5 0x1cc09847518792 0x9be13a826e8ea7)) (q (w 0x118414486c109e1 0x1b0616182e08513 0xa261df82650511 0x15a2242c4610909) (w 0x12d22b4c1dd03b6 0x14d429947558466 0x15640ef858a8a67 0x14f62a6853c8a6b))) (q (q (w 0x101a2a6c3a506a9 0x6d23abc44d053a 0x107a3acc24f0486 0x77c30c475b87f6) (w 0x9c427e41df8ac2 0x14022b0c711036a 0x39a27fc4ff0942 0x612073c1f703f6)) (q (w 0x1a22280c01d037a 0x5b40e64689803e 0x14060b58500839b 0x8020cbc16d032d) (w 0x111c267420182de 0x11de2218476899f 0x11ea168c29505a1 0x110c23c447b8886)))) (q (q (q (w 0xb3e14a82ce88f3 0xb321fec29907f9 0xa5c1a642cd852a 0xace14982b2869b) (w 0xac2157c293055d 0x5b40ca42b18526 0x6660b68198832b 0x116a23ec44308f9)) (q (w 0x110422e445b8882 0x6160b5818488bb 0x11fa0c1c16b0305 0x110c39c447f8886) (w 0x1a4617786908e73 0x1482042c00d0109 0xbac00945218a92 0xa5e14b801285d7))) (q (q (w 0x4a149c2930025 0xa640094295852a 0xb9e17380128533 0x4a177c2ef0025) (w 0x187c00945498c4e 0x188631080128c3f 0x4a304c6090025 0x18b400946278c56)) (q (w 0x18a631480128c57 0x4a311c6230025 0x1894009457b8af6 0x4e2f180128c4b) (w 0xbc2008c01105e1 0x1c17845bb8b76 0x3600682f0800f 0xff2178c5c70b75))))) (q (q (q (q (w 0x5c414c43fd82e2 0x15262e285488533 0x18822ddc5bd0c3d 0x16e430445c78b7e) (w 0x18262e586268bc7 0x18a22e6c5cd0c55 0x1704311461f8b92 0x15ee2b8857a8c43)) (q (w 0x4a311c5c30c49 0xba434840138b6e 0x21600080848c4b 0x189e0068007052d) (w 0x18a61a2868f08d2 0x114431483cd0c4d 0x1a5c1a283430882 0xa5a313c3a506aa))) (q (q (w 0xd541ad83450546 0xa941714629874a 0x842315c433066e 0x1a46130862d8186) (w 0x323aec4bf0849 0x138a3afc3c3079a 0x1d8e22d87618382 0xd541ad82fb0956)) (q (w 0xb823b2c3a50d2e 0x18ba21cc3370872 0x74c13d476786f2 0x1da6261870309fa) (w 0x1dae2f984610bdd 0x181e13282610c0d 0xfba3b1c76309bd 0x1dbe1e6876d864a)))) (q (q (q (w 0xd6c35683450525 0x16ac13085f88ee3 0x1dd60df845a8ee7 0x6d23bbc4c309f9) (w 0x171a0f2c1ed03ca 0x12ac1b741ed8146 0x1d0e0fc87428ef3 0x13141ea83470741)) (q (w 0xd2406b809c8743 0x1df625c87768ef7 0x138a3bfc2ff08b5 0xbf40344781898e) (w 0x1e1615e82dc8f07 0x1a2a3c3c2ff09c5 0xebc35c47898572 0x3400885e28f17))) (q (q (w 0x342e645e3800e 0x1af22e6c67d000e 0x1a7c27746bd81ba 0xac229cc5390f1b) (w 0x4741ac82fd003e 0xf6c1b542fd8172 0x1e4628486ba8f1f 0x1e4e10581f70459)) (q (w 0x1e5625e82bf06d1 0x1c0a3a0c2730e81 0x9dc3bb47978a0a 0x82c25684e28f33) (w 0x1e7615f841e8f37 0xd623cfc463085e 0x9414947a18682 0x4400685488f47))))))) (q (q (q (q (q (q (w 0xd0435a47a5800e 0x9342e5823a8f4f 0x1e8e0b587a28477 0x178a3d4c0df0439) (w 0xbe41dc45e38c2e 0x11a438147ab86ae 0x95422986ba8f5b 0x1d419480868f5f)) (q (w 0x1ece00882948f63 0x1ed6233818f0841 0x44003800d0c41 0x1bdc0d047b78cae) (w 0x3841b746f78516 0x8423dcc4c10582 0xd043ca47bb8a4e 0x2fc15a836a8f7b))) (q (q (w 0x10bc15f82e08f7f 0xd5c17c82b08f83 0xc05387c386aa 0x1f1e26384e08f8b) (w 0x1df438181d30ac1 0x114c27047af8f5e 0xac23e4c1b50e12 0x14742a047cb800e)) (q (w 0x19f400885cc8a83 0x193c1ee85ac8b9b 0x1f3e165836e8f9b 0x1ece15c82c10f65) (w 0x1f4610585010229 0x187a3e9c1e9010d 0x187e33c8011001a 0x1a923eac0a70529)))) (q (q (q (w 0x10c17047d78682 0x1f6e13187ba8fb3 0xb6a1fec44507f9 0x84a3eec2e10036) (w 0x1f7e13082138312 0x1bda3f0c0a706ad 0x74c23d47e38312 0x1df63be87030fcb)) (q (w 0x133a3f3c02905b9 0x3841b547e9870a 0xd2414b47eb8582 0x1fbe030811c8fdb) (w 0x1fc622883af0d31 0x1fce0f48073010d 0x140628084b30415 0x21a1a8c3510415))) (q (q (w 0xda23fac089002a 0x12e43cf47f787a6 0x1fe615081848f3f 0x21c044801500d1) (w 0x1a618f83f6802b 0x6bc14047fb879e 0x12ec38d427f84fe 0x1ff628784de8503)) (q (w 0x137a3ffc3a506b5 0x33435b48018896 0x1d2601587488d6f 0xa5a38dc5090e35) (w 0x11842784803808e 0x1fe615187f889e3 0x2016227817d0811 0xdba403c3fb0811))))) (q (q (q (q (w 0x1fe41ad48098682 0x9441d986aa8ff3 0x202e15083528d57 0x139a406c1c70331) (w 0x384404480f874a 0x48c09381169023 0xfbc14883f08247 0xfda148c3c7063e)) (q (w 0x8c1aa4813866e 0xcdc1f7481586a6 0x2dc151835a902f 0x206e19d83f49033) (w 0x11bc40ec2bb083d 0x1e4098481f896e 0x1a761a0869c9043 0xfc2411c0630d25))) (q (q (w 0x13fa412c3c7063e 0x20a62348827879a 0xdba415c2a505b9 0x6fc0c1482d897a) (w 0x1ad625e86b4905f 0xd62418c25109c5 0xa841ab4833880a 0x20861e78820906b)) (q (w 0x13fa41bc3d109fd 0x139241cc46907be 0x93c270483b8766 0x1b2a127c4570986) (w 0xc9c1fb483d8986 0xdb4185836e907f 0x1bc60a786f09083 0x210e1aa82f906ad)))) (q (q (q (w 0x1a2a3d5c7ab06a9 0x76c1454845858a 0x1cae3958412908f 0xdb2424c3a306b5) (w 0x116a425c369006e 0xb1c1b5484d85f6 0xa2a427c0dd058f 0x1022428c261027a)) (q (w 0xabc20548538896 0x215e01a836e90ab 0x216622584510561 0x1f9627c87e509f9) (w 0x92a42dc2a1080d 0xd043c5485d8542 0x218605686dc90bf 0xe1c1aa48638682))) (q (q (w 0x12ac2714865871e 0x1284255884a90cf 0x21ae131868c90d3 0x21b6289816307e5) (w 0x153a437c3cb0d79 0xd04405438d871a 0x21c61a086ac8a9f 0x2cc439c2a106b5)) (q (w 0x7ec1a4809c90eb 0x1f1a04ec0c9013e 0x72424d47c78896 0xb1e06882c68937) (w 0x1172315c04f0c55 0xd1441a48778386 0x1b9e1e086e690f3 0x3ca43dc5130da9)))))) (q (q (q (q (q (w 0xa1243ec0bf007a 0x13241c9487f84c6 0xc2427f48818786 0x212c14a4883860e) (w 0x221e15d82da910b 0xd4c444c4ab09bd 0x109a445c2f305ee 0xf9a446c4bd057e)) (q (w 0x5341f8488f82a6 0x70422e48918756 0x1ad61a486b49127 0x225626182570435) (w 0x125a3d7c5050f5d 0x66c21e489788da 0x11c18382dc9133 0x1bca44dc0d106d6))) (q (q (w 0x97c10e46f38162 0x227e1a3836c913b 0x101a450c4af080d 0x20be257840b105e) (w 0x21e2451c33705c5 0x143c36648798142 0x2296260821c8d9b 0x1a62453c3a506a5)) (q (w 0xf8a454c3a50a0e 0x130439348ab85d2 0x1eb61e687ac915b 0x22be25d82770439) (w 0xaca458c04d05b9 0x22ce16d87dd05f6 0x3400380110b8d 0x9c43a148b58c92)))) (q (q (q (w 0x6d438882450e87 0x171a45bc1ef03d2 0x1fb204fc09f015e 0x12f41b5836d0596) (w 0xeac0308116815f 0xc3401682d08fdb 0x1e9a45cc2db05c6 0x12fc38647a7897a)) (q (w 0x22ee01281828e1b 0x15ea37ec1470df9 0x1624003800d0022 0xd140538258917b) (w 0xe641a386e6917f 0x41611a81048dcf 0x8d618f832b0019 0x12bc255820909c9))) (q (q (w 0xa0613782808413 0x137c0e0822f0369 0x1c30f48c189c6 0xd1c3fb461f8cf2) (w 0x41409547f78972 0x4ae069836a820b 0x11ea35cc3a30d71 0x4aa0eac1d5062a)) (q (w 0x63c39d412b8792 0xcec0b0808888f7 0x230e1d288708e77 0x1e72462c17d0e31) (w 0x14a4276479d87f6 0x232617d82ae918f 0x13aa465c4ab06d9 0x70c22d48cd8776))))) (q (q (q (q (w 0x12ac1ac445b8602 0xe94433854c919f 0x234618383f890cf 0x11ea469c265050d) (w 0x32435a447b897e 0x58419d83f68d6b 0x235e1a0854c91ab 0x93a180c30110ed)) (q (w 0x2cc04f424f8a12 0x1dbe285876e813f 0x204243bc2f51115 0x141444a48118982) (w 0x1fb60ae87ec9117 0x189a312c39d0c49 0x2cc3b846278a16 0x1df625c877c8ee3))) (q (q (w 0x15e02b800100b1 0x1660f981a903e9 0x7ce1f082ed07c9 0x7d621184a3084d) (w 0x1eba1f0c3450f89 0x12ac41943e58972 0x108e27184e70f36 0xecc05c86950db1)) (q (w 0x116e22d811c884f 0x206a36cc5070e05 0xbec273479b8a16 0x1e6625d87988f5f) (w 0x12d23d2c66d0f49 0x139a3e2c4c30976 0x1f5240dc45304aa 0x20ce1aa87d58176)))) (q (q (q (w 0x1cc244ac4710a05 0x110e25b84290886 0x1cc61ba837d0c61 0xfd2468c8d107e5) (w 0x1ca246cc3310756 0xe41b5472984f2 0xb41b548db806a 0xafc39a48dd8052)) (q (w 0xa8c4584735897a 0xccc19380069163 0x1e66283879891bf 0x23863b1845709bd) (w 0x238e1a082a1114d 0xc2c472c38307c5 0x10b43ce48e786de 0x6fc0db84988f3b))) (q (q (w 0x1c0068622836f 0x12520dfc6630022 0x15fa474c451065a 0x23ae1ba8583074a) (w 0x1ddc1c183111179 0x1ac417f85090e36 0x1602284c24d0f22 0x1ac428484b911d6)) (q (w 0x9a412785848a13 0x14262b885890a12 0xd2426080d906d9 0x1e4617c87ae8e37) (w 0xea3d7c16307f1 0x236e06888db11ba 0x1092456c0d31159 0x62e25e818b0596)))))))) (q (q (q (q (q (q (q (w 0x1902475c26f0a05 0x2c41ad48ed8ece 0x5c16e48ef8546 0x216a478c2a306b6) (w 0x11162228441085a 0x216e220844709c1 0x19220d0c1890341 0x8ec42d48f3874a)) (q (w 0x101a0d8c67b0362 0x1ada11dc4091176 0x111433646b78682 0x23c14a44458c72) (w 0x1e34296408f8046 0x110422384de8f1b 0x22ee1a088a690b7 0xe9447ac3411029))) (q (q (w 0x23e61dd870491ef 0x215a47dc3a50ce1 0x98c3f148578072 0x23f619c83f08fc7) (w 0x23fe1d2854f0cd9 0x18e242dc3a510b5 0x16241c0864911fe 0xdec2c448ff8cae)) (q (w 0xdfc33d866311fe 0x23fe11185898b12 0x6c633d85130361 0xa1411f88f309c9) (w 0x176a220c441088e 0x14cc22081dd0456 0x6c430b867b0b12 0x192422286748883)))) (q (q (q (w 0x11042ab886b06f2 0x185c47f860304c6 0x216c32441b18362 0x6c433c850f0883) (w 0x230c32441b18cf6 0x19ec2c481b10cae 0x1c7a0d8c6630be2 0x61c20c40b7816e)) (q (w 0x19ec28384408833 0x6c60d8867d0cc6 0xa84336444186ea 0xdf431c86490e9a) (w 0x110432b81b10b12 0x52442341b18be2 0x11161e887988883 0x662223c5070eed))) (q (q (w 0x9dc0988031039e 0x1b2a2c4c14d115e 0x22bc2c845db8a1e 0x16222cac5950b42) (w 0x142c27f458987a2 0x141c41e45a184ee 0x160c2c7856d0b1a 0x11c30445f18aea)) (q (w 0x112c219849e8c07 0x18e611185fe8c2f 0x15d42c685090b1d 0x19260c984248a13) (w 0x195e2c682230c09 0x1b1a331c4570819 0x12ec10e466d82b6 0x19e626e840c8ceb))))) (q (q (q (q (w 0x19ee2da83ad0b21 0x19a42f586b10ccd 0x1b2e01881988cfb 0x1842336c3ad0cd9) (w 0x1822288c50f0a22 0x195c2fa40cf819e 0x20f631c85828f33 0x101a42dc4a9080d)) (q (w 0x115c0c148f38856 0x12260ee848891ff 0x9a2479c3fb11e5 0x6c40da42698362) (w 0x2160d88084836b 0x912124c1b10491 0x6c438342458362 0x9be0d8826e8e0f))) (q (q (w 0x1c223acc1b10eb1 0x6c42b047098362 0x1e0d880068ac3 0x320f2c1b103c9) (w 0x6c4008400d8362 0x1d7e0d8875e8023 0x1f221f2c1b107c9 0x6c43e547c98362)) (q (w 0x1ece0d887b28f97 0xa02460c1b11181 0x6c445b42818362 0x8d60d88234916f) (w 0x23aa46fc1b111bd 0x31430441b18362 0x20f641e85ea91d7 0x1842480c0070025)))) (q (q (q (w 0x44304467d8cfa 0xc7c11a80071207 0x3448049058656 0x9e40da49018022) (w 0x129c0fc8768920f 0x1dc08281308ed3 0x3448140778196 0x5142ad4105800e)) (q (w 0x240e13c84fe8ab7 0x225625b82791129 0x78e0f181eb0369 0x7ae139826d0369) (w 0x138424f81cb0e11 0x9b6228832d11d2 0x15b405180b50af5 0x33e0678604893f))) (q (q (w 0x92612487450369 0x6d23a2c08d0025 0x36c31148e9847a 0xc941fa490981aa) (w 0x1c4c0da43f58a1e 0x112c42d471383d6 0x9a42dc801086a 0x75409743018602)) (q (w 0x5d60ba871883ab 0x1d0a38cc4670841 0xfd23a1c1b50e22 0x143c40043f5879e) (w 0x112c21a84089217 0xbe617c82ae921b 0x243e20588c90811 0x102c20480231191)))))) (q (q (q (q (q (w 0xe6c1d580109193 0x244e23a85029223 0x245623784b70db1 0x13aa475c0cb11d5) (w 0x128c205435f86be 0x9ce139821c922f 0x1aea48cc33107f1 0x24342e4491b88ae)) (q (w 0x93c134490d82d6 0x13ec1888776849f 0xe0c48042698986 0x1c2448d8560923b) (w 0x7d22b0c77704f2 0x1314271477788ca 0x6ee0dd81829237 0x102a48fc4650939))) (q (q (w 0x102a47fc40711fe 0x185a152c2a50302 0xaec3bb4617866e 0x1c2e14e870a8eef) (w 0x207248fc321123d 0x11b424a481d88ca 0x248e09f859c9243 0x6d2138c271120d)) (q (w 0x241e25484c70f6a 0x137a403c42b100d 0x1d8a492c455076a 0x574044492785ee) (w 0x24ae0ad83f89253 0x137a496c22f04b5 0x63c1394927924e 0x24be238847a84e7)))) (q (q (q (w 0xed419780610605 0x1c5a181c455053a 0x12fc13940a98152 0x26c1c7834c84e7) (w 0xcbe2a384888137 0x7f4386809b0479 0x8f600f878283fb 0x1dda1c7c4bd0f39)) (q (w 0x141c3d643b5885e 0x1c361ef87288a8f 0x23f2336c50f0cd9 0x5c4486471782c2) (w 0x185e28786168e53 0x20723bbc4bf0f69 0xf741f24783885e 0x6c625d81b087cb))) (q (q (w 0x1da23a1c2450e85 0x2403b476983ee 0x14940ce407785da 0x15861e885608f3b) (w 0x15123d6c1530ff5 0x11b424e45458892 0x12523dac321093b 0x12b410e47fb9172)) (q (w 0x11c170481d8942 0x7ac3a987129173 0x83c2a084168ea7 0x1e1e3c386ba8a83) (w 0x1f603e85210a61 0x4b2290c2fb05c5 0x51c2b648fd81f2 0x9e4489490d8286))))) (q (q (q (q (w 0xe0c27f491387be 0x9b424b83b70392 0x222c400844b0866 0x130c10d870908d6) (w 0x147410741c98a0a 0xbcc157426d8a6e 0x11ac24a42d585aa 0x72410d83370e12)) (q (w 0x72622584c30a0a 0x19c38b81270de1 0x95c1d68119023a 0xfca033c1530156) (w 0xb0c14a40ab878a 0x1c243c081b4824f 0x125600885a8876f 0x3400880070531))) (q (q (w 0x14de2628762892f 0x1be447f80210ffd 0x1c5e1fd842d0542 0x1b723b1c32707e1) (w 0xd6a052c0a5068a 0x1d8434c40218042 0x237c04146998986 0x4c236ec0f9024a)) (q (w 0x1e061e7876180ea 0x222e1cc83a91169 0x24c61fd842d0df1 0x24ce22a82a70819) (w 0x5e61fd81790e39 0x24d61d283ad0b31 0x1b7602e814d0db9 0x12ac1a288310179)))) (q (q (q (w 0x144c1d2880b06b6 0xc9c45a49378542 0x14742ab84ee9273 0x3400882929277) (w 0x24f615682a705e2 0x1f2c008829706b1 0x1f2e178800d000e 0x240249fc3431279)) (q (w 0x96a4a0c39d075e 0x6c04149438462 0xdec2ba4945803e 0x1c8c18983f0928f) (w 0x7c15688df0f96 0xd541a1835b0552 0x28405886228e47 0x1be03780809293))) (q (q (w 0x20617983090019 0xbc414b8293114d 0xcc400680070022 0x1b1c1fc88d10c4a) (w 0x229a4a5c50f074a 0x11c3c242b18562 0x10cc4508834929b 0xd4a450c44b0542)) (q (w 0x10324a7c39d0686 0xd0c25a435186a2 0x25460b7817105e2 0x254e0d481ad04f5) (w 0x3414b80bd06b1 0x24f41788011000e 0x12a410d495588aa 0x20c61d988308437))))))) (q (q (q (q (q (q (w 0x200442d84c51279 0x255e1ce88bc90b7 0x252a4acc0110179 0xde4319495b82c6) (w 0x1f2c003895892bb 0xfe446886250662 0xe94128828f0d8e 0x12ac1a947cb92b6)) (q (w 0x189c3b7895092b3 0xbec3398951874a 0x1ffc34b84a50956 0x8b41d280b30d5a) (w 0xc84170495f841a 0xe741d781be92c3 0x78c44b81b492c7 0x112c25484c702ea))) (q (q (w 0x9ac4134175886a 0xdec1bc857c83c7 0xe9440a82b084d7 0x209e1bc860a8563) (w 0x19f20bac17510b5 0x25344a4467d92c6 0x160c31982a1106a 0x220c252837b06f2)) (q (w 0x170c127867d04d2 0x229a127c6110cd2 0xbc40038011052e 0x21b41e1875f127a) (w 0x19f64548455074a 0x25541a1880b04d5 0xe9435586b10cfa 0x21844a1467d9152)))) (q (q (q (w 0x1abc1a188810d5a 0x10403746ab874a 0xcf405081e505de 0xd5411e82430eb2) (w 0x20c4470880b102a 0x13141a1894f09c6 0xfe443b85c90c3e 0x2342037c3a502c6)) (q (w 0x11d40f141e582c6 0x78c2db875883c7 0x78e1d286af0d62 0x220c34786ad1259) (w 0x23441f7815b0612 0xb242144243879a 0x64623981910b93 0xe940f2837b0b15))) (q (q (w 0x1d6618f83ee8c3f 0x138c22884ab0561 0x1f2e1d287cb101e 0x249c418c28f07f1) (w 0x20c43c8485b89c6 0x12ac158835310ee 0xac61d287cb10b6 0x24f44aa8889114d)) (q (w 0xbc414b47cb874a 0x12ac492800d1063 0x1f2c45380a5016e 0x2452052c3a5127a) (w 0x206c1db40b7879a 0x1f2e1ba895c876f 0x560d481e90029 0xd5407983451005))))) (q (q (q (q (w 0x314149481b91de 0x23bc40d835b0196 0x32e217891e818b 0x197a40dc29b037d) (w 0x7a40da485b86ea 0x160c05988a090db 0x22262f5837b0f96 0x87244bc37510b6)) (q (w 0x97c13185ff1212 0x6e60dc81f09143 0x3248ac95909c5 0x11d4481491f8322) (w 0x17aa492c7091207 0x18b42ff492d849a 0x244c140825f0b62 0x258c252847504d2))) (q (q (w 0x160c15088750e96 0x954384837b0f96 0xa3429685270bd6 0x9a6261823f0b86) (w 0x160c2f588750f95 0x19940ee8269027e 0x216c44b824f0bae 0x17aa140c3750cd2)) (q (w 0xdd4140859d084e 0xf7c49285ea8503 0x258c2ce81350b62 0x77413482810766) (w 0x170c334885b049e 0x225c1ba86650bae 0x9a61ba892c849f 0x160a140c3750bd5)))) (q (q (q (w 0xa041bd87cb10ea 0x160a316c3750cbe 0xa342ff813f0446 0x2284346487f90fe) (w 0x10b40ce8661030e 0x19e420381730302 0x16c425284b3095e 0x160c15086c30e96)) (q (w 0x1a7c292837b0f96 0xa0443f852d0a5e 0xecc26e859d0cbe 0x9a430881dd0c5a) (w 0x19942eb823f049e 0xb7a127c89706ea 0x6043118047057a 0x1d2c259820b0802))) (q (q (w 0x160c15088790166 0x17ac42d837b0f96 0x130c27189630d76 0x9a61ba824f0cd2) (w 0x2cc200c37b0b05 0x8a420044238846 0x18b61ba86110bd6 0x1f2c150842d110d)) (q (w 0x122424283190cc2 0xd8435f448983ba 0x147434f821106c3 0x98c244854b0a86) (w 0x18e420044898892 0x20d43e544898912 0x138425584010166 0x17ac21189630912)))))) (q (q (q (q (q (w 0x19943168269049e 0x216c1ba85d7112e 0xbf4280811c849f 0xecc22d883a84d3) (w 0x5603980148847 0xa8443a88ef11fd 0x14c21b82e288b7 0x12bc38544898542)) (q (w 0x18b621b86f88a03 0x21e4150812705bd 0x24c40b5817900a6 0x34280878a824f) (w 0x253c16f830505a2 0xb4615080530912 0x251a244c007052d 0x49e498812702ee))) (q (q (w 0x225c2c2895b0c25 0xde431a450186f6 0x13143da83e68cf3 0x1b5435881e702ae) (w 0x205c2f683b70c26 0x144444b83a50d8e 0x79e33c837506ba 0xd0c45c82bd07cd)) (q (w 0x1ab40a986290c4e 0x205c36383370166 0x216c116850f074a 0x19e40f382830bda) (w 0x16120f3c5c506ba 0x1bb44af46b186f6 0x61c30082830a1e 0x123c1f3831303ae)))) (q (q (q (w 0xd0c13f823f0916 0x54c43386970c4e 0x4cc1ae80b30d5a 0xe9428783b70506) (w 0xe9440b86c7045a 0x10f428085ed0506 0x171442d850f03ce 0x79c1ba888883cf)) (q (w 0xede1bc85e484ff 0x112c3fe84ab1016 0xf9e13f81e7074a 0xf9c21ec6ad04d5) (w 0xe943fe84ab1016 0x79e0f3844b04fe 0xdd414082230801 0x3c434b427f83ce))) (q (q (w 0xe944a585ed0896 0x3c613f826b0a1e 0x79c078822304d5 0xa8421987fa81e3) (w 0x88c35842818896 0x3c419b82810bda 0xd740f3827f0a1e 0x78e0f1867c81e3)) (q (w 0x115412186ab0bc5 0xe9445486af0d32 0x9fe1bc863683cf 0xe9443d84ab0879) (w 0xa0641383b70f96 0x17b413580b30ec9 0x16aa1f3c7cb01e2 0x18fc09981530512))))) (q (q (q (q (w 0x95449e824311a2 0x219c3ff8343047e 0xa0c1d280b30d5a 0x174431d81dd04d6) (w 0x3c41f383b706f2 0x20ba144c2810f96 0xd7c20943e78162 0xd7e230853b0d3e)) (q (w 0x112427282030811 0x12bc1af8543090a 0xe942f286ad0956 0x9ac31d863f03ba) (w 0x141c33c83790ba2 0x1f2c078843f0512 0x173a13fc27f0502 0x175c1d285d910ea))) (q (q (w 0x15ca140c27f06ea 0x17aa140c28106f6 0x17aa144c37510ea 0x10f61ba86110452) (w 0xb7418383090a55 0x148c02382bd0a4e 0x5cc0c0819d0c46 0x129425984af06a2)) (q (w 0x17ac31c874b0312 0x10f414181dd0a32 0x258c26c84db09a2 0x216c15088790512) (w 0x93c140827f0b06 0x6761ba80f10cca 0x672144c3430e29 0xaf43d2419d86f6)))) (q (q (q (w 0xd0c11a829b1172 0x2cc35687710ffe 0x17142c288ef0bda 0x10ec13f819d074a) (w 0xb416d443d81e2 0xdec21e443f85c6 0x144c30f806e887b 0x15e2037c6190b16)) (q (w 0x17320f1c1e303ce 0x79e30e858f03ca 0x122e242835f0a85 0x3bc2bc887b126d) (w 0x104c15a88f105ba 0xeec27585530a7a 0x120c18c83ef07f2 0x79c230835f0a86))) (q (q (w 0x137c224845503c6 0x202c25582a1129e 0x1be03783a510e6 0x144c2bc88750bc1) (w 0x1be1bd83a500de 0x2402077c6d10b15 0x1d620f1c8750486 0x253c0f188bd079a)) (q (w 0xa8448a81c10506 0x202c25584df08aa 0x1b3c2c741e3874a 0x77424581e303cf) (w 0xa04037887301de 0x12ac26f844901e2 0x6741d2827f1016 0x21ca0f1c37b087a))))))))) (q (q (q (q (q (q (q (q (w 0x6ec27240ef81de 0xaf400684551266 0x4c023823505ba 0xa844a788ef10ea) (w 0x202c1a284af0956 0x112424541bb874a 0x79c0dd85750412 0xa8443980ef03ba)) (q (w 0x1be03783a51016 0x1ba077c0db0439 0x10f40f1850706f6 0x9fc0788281033a) (w 0x161a078c66b00df 0x198407881bb06f6 0x1be1ba827f00de 0x17b2078c0c30fb5))) (q (q (w 0x15ea0cec06f0456 0x6742c241e38176 0x5d4485419d86f6 0x5d62408729074a) (w 0x5d2121c43705a1 0x90c3e541758a1e 0xdd4037819d0b06 0x8ac2f2427f86ba)) (q (w 0x6741ae824306f2 0x12bc316424380de 0x15d40bb826b1016 0x1bc13f83a50486) (w 0xb72037c37b033a 0x2544447419d8646 0x143c4a588170f06 0x90e3ff829b074a)))) (q (q (q (w 0x139413fc7750415 0x18a448f87088503 0xa6c12182810b8a 0x12cc25783430cf2) (w 0x1ab43ff84a50956 0xe94037835d0166 0x90e358885b0bda 0x82a077c19301dd)) (q (w 0xb462728281880a 0x1c221afc2ad0819 0xd7a0c8c2930322 0x644168435f8302) (w 0xd0c3ff893d055a 0x129425584b3068a 0x16f41db86ad0166 0x90c1fd837904d6))) (q (q (w 0x6463e583a500de 0x93e22d84d9049d 0xa8420389470e2e 0x1bc216812707f6) (w 0x93a168c1910486 0xfec15084070376 0x90c037842d024e 0xdd420041bb8322)) (q (w 0xb0c16d41bb8376 0x253c0538297046a 0x6ec1d287f91016 0x49c22b82d10302) (w 0xa84216816b080e 0x90c1fd81911262 0xd041b4406f80de 0x646232875a824f))))) (q (q (q (q (w 0xfc20ddc7dd0525 0xd4a121c3c5072e 0x1d8a127c35b07ce 0xe40ca42d1879e) (w 0x1df21dbc421083e 0x43408043e78a0e 0x100608f80950462 0xba417686250679)) (q (w 0xcdc4058926880b 0xd0c1cc84c5080a 0x115e1bd857e887b 0xe042bf445b80de) (w 0x1014245c62f0907 0xfbc1f9815302aa 0xa942f344058732 0xdac25182d9124e))) (q (q (w 0x3fc08f82ef113e 0x16fc32086e710de 0xfcc0a9845b098a 0xe641f78405066e) (w 0xfcc1f78155087a 0x6cc080411f8732 0xdac00482ce85b3 0x138c11884010202)) (q (w 0x1b9c08684e2880b 0x116e1cc84c507e6 0x12f444f840109c5 0xfcc26282ed080a) (w 0x116c373811f0732 0x1834037860e8803 0xe4c123810a880b 0x1bc1a1854d0bd2)))) (q (q (q (w 0x138c4768399098a 0xe641f9811f098a 0xcbc298410b8802 0xcbe115828d0ba6) (w 0x59c306825b03c2 0x8fc2b18133051e 0xfcc1c98231021a 0x10f4325811f0632)) (q (w 0xcdc17488e10672 0x112427183ef0216 0x436262839909be 0x1b8c0f0832f0bcd) (w 0x4341a3864108ae 0x138c26f823f0892 0xfcc09983e9098a 0x10f432585630632))) (q (q (w 0xfbc08583370672 0x4e42ae410b8732 0x3c16c410d828a 0x78601c821c823f) (w 0x144c12dc3c10215 0xcbe03785e685b3 0x17a2200c06f0b8d 0x144c26283990daa)) (q (w 0xe6436a832f05b2 0x191216cc513098a 0x87c197443d80de 0x123e15c836888b7) (w 0xd0447b80bd0a99 0x1e4446882f0817b 0x2f41d2825102be 0x3c2e085bf1176)))))) (q (q (q (q (q (w 0x1cdc14940bd8a26 0xac442f87b90f66 0x144c1a088bb11ee 0x2f432285e905b2) (w 0x57e16c845b043e 0x179a128c3c70eb1 0x1c6c44242b1843e 0x23dc05283c7024e)) (q (w 0xb642f484c10682 0x2f40af82b10a26 0x29622d82d9043e 0x1a205ec3c7091d) (w 0x8940524069878e 0xda42578428814b 0x12e436c415f897a 0xc1400682ce844b))) (q (q (w 0xb661d285e68563 0x4417882931175 0xccc46f88b5001a 0x252c43b833c88b7) (w 0x23441e0845b0bce 0x144c16c87af07e6 0xf1c41f445b82c6 0x116e114845a891f)) (q (w 0xa4c268c8a71169 0x3400882f1052e 0x1a412d873d000e 0x116e289816308b6) (w 0xbac289825b09a1 0x93416c44d18526 0xb8415983ff09c2 0x21a416cc8dd05ba)))) (q (q (q (w 0x3412883c7074a 0x96c3d984d1046a 0x55c07144d18a26 0x2c178806906e2) (w 0x9441e382d889d7 0xd0414b8235001a 0x13ac3d984d10956 0x144c12d845b014a)) (q (w 0xb74147879084a3 0x144c39e832b0052 0x12843bc428f8582 0xb6443d85e685b3) (w 0xa3c16083a910be 0x946128885f0b8e 0x38a147c011000e 0xe241f142d98002))) (q (q (w 0xa221c4c36b06de 0x3641494289873e 0xf2422344d181c2 0xe8c1a944478972) (w 0x2e436b44eb927a 0xa5414b83688a03 0x152415085ba8a33 0x14b2295c37d0b8e)) (q (w 0x23407245318f76 0x150e037864281cb 0x15260b681710849 0x15762e084bd057e) (w 0x16f61ec83d31201 0x1ad416d88570375 0x17a20ddc2bf097a 0xf24112432f865e))))) (q (q (q (q (w 0x2c20085ca844b 0x9722e0c005001e 0x14ac2e183a5074e 0x27c438874b0416) (w 0x6ac2e383410b6e 0x18840d9816b02de 0x17040058005001e 0x1154206416f8ae2)) (q (w 0x6ce11485b68357 0xfda12ec16f0ae2 0x902295c50d0792 0x9720b8c17102d6) (w 0xe9c1ad424186fe 0x17361e487268b83 0x16ea0abc1570e7d 0xe942a785e38702))) (q (q (w 0x100431085c70b8a 0x5bc005800f000a 0x171612085c30506 0x6cc2bd82510bc5) (w 0x9042e185c50b72 0x3c00284010c42 0x1402005c5cb0016 0x37c3a941b3874e)) (q (w 0x140606686e48483 0x171a2dcc74d0025 0xdfc30481bf114e 0xb9c175829305de) (w 0x171a2e2c00b052e 0x171445e82930b72 0x2c17782eb05ce 0x1edc20086088b73)))) (q (q (q (w 0xb9c17582ef0b72 0x54c03b44018016 0xf1c4254077879e 0x178e1e0884a8b8b) (w 0xb1425a83910021 0xd1411c45e987f6 0x141c0854619917e 0x187e05883568c3b)) (q (w 0x212c06486f30531 0xa6625784a306da 0x148e291853b082d 0x820c8c2c50321) (w 0x11342034021804a 0x18961ea889e8c43 0x19a434088c30bed 0x189e1c0837d0b1e))) (q (q (w 0x79c45d837f0cd1 0x18fc42e82a10d02 0x24f20f3c64f0c4e 0x2bc1b783830616) (w 0xda2185c4bd0682 0x189e25e841f0622 0x18a6186831106d5 0x18b61d8839f000d)) (q (w 0x18e625e82c50e65 0x6da0f3c1e70ce5 0x246223fc1a908fe 0x25408a46798746) (w 0xe1c083467d811a 0x1a5e1a287e0820f 0x8f234cc06f0d01 0x1a6432e41bd837a))))))) (q (q (q (q (q (q (w 0x227a0f3c64f03ce 0xa8c30f423d8782 0x1a661cf83548c3f 0xfc2056c0ad0b81) (w 0x29c1aa45c1874e 0x9b41b146ab868a 0x30c1df85dd0312 0x4ec423426d856e)) (q (w 0xd8e064836e856f 0x1a19fc307067d 0x24021dfc7b30572 0x1abe1c1830705ea) (w 0x208a358c2a71091 0x4a363c2e90756 0xfaa367c0d10192 0xebc1a943eb8a72))) (q (q (w 0x1b4609083f68a73 0x146236bc7db0a59 0x1b8e05780dd01ae 0x1bfa20ac53d0829) (w 0x37c39346e58272 0xe042f246e78982 0x1bce16588108ddb 0x105627684150aa5)) (q (w 0x107c21080390349 0x2104226891c834b 0x4c48b840f1096 0x2c405086cf0306) (w 0x60e1a08357049e 0x2402127c2a10159 0xe2c25a440f89d6 0x234048836d09d7)))) (q (q (q (w 0xc2c04b84b48123 0x2441aa8357070a 0x2461fd84bd0682 0x23ca04bc4bd0321) (w 0x20543a24191889a 0xe5c11e85e306aa 0x12f41a08639081e 0x103e00180908617)) (q (w 0x12d423e81af0401 0xe2c2de84291022 0xd0442b884b0596 0x15d2100c2e9097a) (w 0xab41ab80b106fe 0x16dc20782010026 0xc2c2f583fb0682 0xe2e1be85e48403))) (q (q (w 0xbfc203840f885a 0x804480893d06a6 0xc2c2f583fb0682 0xb1420786268403) (w 0xd0418585eb0402 0x24f41ab420187f6 0x2461a080a10122 0xc2e1bf830b0bd5)) (q (w 0x5e400980910aea 0x25c1fd85b70316 0xbba0bcc2010856 0x24f436780910f9e) (w 0x12f41a085b7055a 0x23cc22781828123 0xc2c2ba80910856 0x804215809702f2))))) (q (q (q (q (w 0x5e62de869a8123 0xcec0c1c37d0bd5 0x148c0cf803f0abe 0x8ec0c4817308fe) (w 0xa6415a85df0812 0x2442f7836b115a 0x1b3c0bc86a70b9e 0x17941a082a7055a)) (q (w 0xe2c2f5418b8542 0x24f4150818b0782 0x62c1c085748317 0x1bb20c5c2a10bca) (w 0xac41b5419f8542 0x102411d81b7060e 0x1a9c42086290946 0xbb40cf85750d9e))) (q (q (w 0xab404883410316 0x60a0c5c2a1054e 0xa842f285f502ea 0xf1c0c141758316) (w 0x1b3c1a0861e8317 0xdfc1b585750bce 0xcbc357831f0bd6 0x23dc367419f860a)) (q (w 0xdac2ba85eb0bce 0x1794197838106fa 0x67e3578305033e 0x67e0cf89410bcd) (w 0x17d20dbc4bd024d 0x754281419f833e 0xc14347868a83ab 0x1a7c34642018612)))) (q (q (q (w 0xa6624884e48477 0xac6272848d09c5 0x1092185c2b50825 0xafc1fd842d03a2) (w 0x103e23b847d097a 0x113619788e30bcd 0xefc200804705b9 0xe7443c819f0162)) (q (w 0x153c42e885f0542 0x17ac1bf85e70aea 0x67e19785b7089a 0x200a1f3c3c907cd) (w 0xb94455444d809e 0xf6425c879688ef 0x67c2f6446988d2 0x25e2158096833f))) (q (q (w 0x20b2120c14b0481 0xab42f6447f8596 0x1b3c058834106ae 0x17d449e853886af) (w 0x5e442083d30bda 0xd5c1a084b90d36 0x17d40cf838a82f3 0xd4c49e83c10bd6)) (q (w 0xd042fa89410bda 0x173c21a81748717 0x105c20981890ed6 0x5d62f680910bde) (w 0x17942f6890b0305 0x169220bc5f5033e 0x178412f826702a2 0x1dac0a8c86b09da)))))) (q (q (q (q (q (w 0x14fc2aa84170be6 0x177c15a803302ea 0x13141c588ad06d6 0xd4c050893d0026) (w 0xd044a0881506aa 0x17d40bc85f706ae 0x4e2f680910bde 0x104c29f855502a1)) (q (w 0x62c1b582b5061e 0xce2f785f30ed6 0x179420b83a50305 0xcc25085f5033e) (w 0xd0442084c10bbe 0x17d40cf85e50026 0x5e42fb85ed0122 0x12f41b6401386ae))) (q (q (w 0xd4c04783928067 0x2460368086811f 0x1e820a8c4c90fc9 0x14143f84175855a) (w 0x23040e9870282f3 0x14140c1c4c309fa 0x1a2405680648317 0xd5e0e9847c80cb)) (q (w 0xe2e15184d10f4d 0xda43a8834901c5 0x1ea220bc4b90792 0xdac25982b50832) (w 0x15fa20cc0df06da 0x193432185990cda 0x1632246c64b0c5e 0x19c4333859f049e)))) (q (q (q (w 0x93e246806f0c7a 0x123607482610f31 0x14b429386910f31 0x1244246828a8923) (w 0x19fc2ee81dd01d2 0xb0c324448d80de 0x1e0c0824523897e 0xd6417f845d070a)) (q (w 0x29c390840702fa 0x12fc1508931068a 0xfec29182a50c12 0x14fe1a586ee8a73) (w 0x14e621685390c99 0x85413783570841 0x9622aac4bf03fa 0x14e4487455f842e))) (q (q (w 0x8722d2c3fb02fa 0x12fc0c7847b03a6 0xb343ab85548b6f 0x874186822f0022) (w 0x7dc1fd84bf0eba 0x12ac0d6800f0012 0xd2c04c8349068a 0x11743c180108aab)) (q (w 0x102417d82af0b7b 0x7f412382030816 0x6b400183fb097e 0xd2c1a483450956) (w 0x8542aa842083fb 0x7f61fd84bf03fa 0x36400887570599 0x108410e830d0e72))))) (q (q (q (q (w 0x8dc26680090eba 0x7dc0fe84b50e22 0x6bc00784bf07f6 0xbec2de41af835a) (w 0x81c464840b0812 0x13340d7855f014e 0x7f425a8239098e 0x7dc1fd84bf035a)) (q (w 0x82c05385a4835f 0x5f446284090382 0x7dc1fd818f036a 0x7f60d7800f0006) (w 0x13dc204844f06ad 0x87425a81b5040e 0x7dc04680930b6e 0x1d7418681af001e))) (q (q (w 0x12fc1fd81fd0842 0x10240e0820a8127 0x131400841c182fa 0x20cc32642078e16) (w 0xb3425a82070fd2 0x24bc2db80d90132 0xc3404981c1036a 0x6bc0fe875d0842)) (q (w 0xfec25f8009001e 0xd343aa400f83ee 0x113c176820b036a 0xa9420482cd1192) (w 0x101a049c0010302 0x112c48382b105f2 0xb242db847d0e12 0x64c3ae8421006e)))) (q (q (q (w 0x23140fb84bf0a46 0x6be00785c707f6 0x11ec23982cd0eb9 0x23241058709031e) (w 0x6bc0008181054a 0x19340d7c1f707f6 0x91c0da41fd8016 0xaac0e0820b08ba)) (q (w 0x24c20584091192 0x64c14a8181054a 0x108420f847b02da 0x3c0fb83fb097e) (w 0x26c38488e88127 0x1f14261847104de 0x7dc1fd88c5035e 0x148c157409b8126))) (q (q (w 0x1c1c20481810f46 0x12d41a682e908ba 0x7dc1fd84bf0e22 0x24c231809b001e) (w 0x232429182928137 0x5f40e0840b0046 0x6be00781f707f6 0x26e0d7809b03f9)) (q (w 0xdc14a82a50599 0x63c23985b70eba 0x3c0fb83fb0136 0x32049c5bf0126) (w 0x12d41a1893d0c42 0xb3401b821d046e 0x20140da81f7083a 0x24c00583fb0eee)))))))) (q (q (q (q (q (q (q (w 0x182204dc465097e 0xa4a0fec1930302 0x7f2103c40b0e3a 0x10940c982070896) (w 0x2c1fd800f0136 0x1e8c20384bf0126 0x26c2128193040e 0x24c005800f07f6)) (q (w 0x604103409b897e 0x108420f8193052a 0x24c005800f07f6 0x60420041fd897e) (w 0xd3c2054215840e 0x9bc25a817d0382 0x16dc10e873909ee 0x8540c9875d006e))) (q (q (w 0x2c00781f707f6 0x7060fe84bf0126 0xa84203844b0a71 0x24c0fe81c10136) (w 0x157410a409387f6 0xd7400783fb0a46 0xe042bd409b8126 0x6043d185bb0e9a)) (q (w 0xfec049800f040e 0x192204dc00b0136 0x11720e0c4bf0596 0x1024003824708ca) (w 0x8c3d182ab0416 0x171a0fec3fb0526 0x1bec0fe840b0302 0x15240c781af036a)))) (q (q (q (w 0x7dc25f8425083e 0x24c0e0809b001e 0x135422e41fd87f6 0x6d425a818f0e32) (w 0x82c00386fb068e 0x102c20488c90556 0x12fc0d782950302 0x70404d800f03ee)) (q (w 0x7f416282bf07f6 0x5c442a400f8126 0xafc007800502d6 0x24c0e0809b03fa) (w 0x9bc267400f87f6 0xba411b845908aa 0x26e1a3870e8127 0x60400382ab0355))) (q (q (w 0x5c6199892882d7 0x10b431782230905 0xe04318418f801e 0xa520d7c5810357) (w 0x7ac10e803701aa 0x7060fb818102fa 0x3c111842d04d5 0x3c111842d035e)) (q (w 0xe1417f800683fb 0x40a103c17506be 0xd6420683b10382 0x17a41c882a70126) (w 0x36445f8619114a 0x1f5425a8207052a 0x7f416582c50682 0xfec25f841b031e))))) (q (q (q (q (w 0x24e007800b03ee 0xbfc449418f8e6e 0x6041af820b09a6 0x13d41ab417582ea) (w 0xdcc21488a50622 0x64e25f80e10326 0x16e20bac0bb02e9 0x12d40c98175031e)) (q (w 0x7dc1fd84bf0682 0x24e049800f0856 0x5d60be82550415 0x7f20c7c26b0355) (w 0x132c22140938126 0x6ae1d784e48327 0x1642077c4bf01dd 0x10b424541c18272))) (q (q (w 0x3e111800f0126 0x24e05180b50801 0x77a0fec17d0cc5 0x24f420341df8ad2) (w 0x28405882ea840f 0x8de03785dc842b 0x123a0f1c0a703c5 0x5743cd416582ca)) (q (w 0x95625c85cc8473 0x258a135c3a51115 0xf2c37342ab874a 0xac61e1861c855f) (w 0x78a164c0e9031d 0x56405441e38166 0xb2e0aa87808153 0x178a166c1630a55)))) (q (q (q (w 0xd241b142f9868e 0x8061ec820085f7 0x1b8a17fc0030d8d 0x12a40c94347897a) (w 0x72621981c88327 0x1c8a0ddc16d0375 0x2e4134434b91de 0x64614e819084d3)) (q (w 0x126421081c7076d 0xd5e0038400869b 0x1baa1b1c0f901ea 0x1b5c46943738a16) (w 0xeb412b811c870b 0x3240688622876f 0x12e41e4884a880f 0x102e287880e8813))) (q (q (w 0x6040bb82d50699 0x201c1fd84bd083e 0x211a16ac42b11e6 0xcec3e9434d8282) (w 0x107603786468837 0x107e19383c707e1 0x234a20ec41d0ca9 0x174a210c2650f1a)) (q (w 0x412212c5dd00de 0x4b441c8679071a 0xe361e881530a16 0xfda221c20107ed) (w 0x92a1f9c3f305ea 0x113e338864d055a 0x1166338885d0c99 0x11ce1a183971015)))))) (q (q (q (q (q (w 0x75626480f903a9 0x1bda027c04f0c05 0xf5c27e447b83b6 0x31c067447d8992) (w 0x10430440c78c0a 0x324304404b8096 0x6f410540cf81a2 0xbc30480e70d2e)) (q (w 0x76419d873b0116 0xd34145823f0ad6 0x14c424686670d06 0x177407580ed06ea) (w 0x33c32d822b0c9a 0x23ac2da8261026a 0x31e08480bf018e 0x144073c3790c79))) (q (q (w 0xd342b5816101e6 0x195c2ee82610922 0x146114861b01d2 0x3f400a827d0595) (w 0xd1412c86b1020a 0x12c1f083730486 0x8a411186f10676 0x1a0200ac15301e6)) (q (w 0x3f612f8263071a 0xde432d84bd0d6d 0x19dc0b989310c7a 0x14940d081a30ce2) (w 0x13c43c867082c3 0x1ac03d831b0c7a 0x98c34083d10262 0x14bc0a0834d04be)))) (q (q (q (w 0x19fc0ee81610a3e 0x3cc01e82290c36 0x8ac2ee80b302a6 0x39a027c0e90cae) (w 0x6cc1d3865b018a 0x2cc2e5804f0b3e 0x5f4105404f82a6 0xa14138823f00d7)) (q (w 0xb2c1fb825f0a2e 0x3fc49e8327079e 0xd140fd869704b2 0x15ac378804b07c2) (w 0x7740b0852f009e 0x3a432b85cb0cfe 0x8ac2ee82290c36 0x2cc0a980f3007a))) (q (q (w 0x541d386aa809f 0x2cc0a980f30096 0x12cc0358064802b 0xd5400d811d04d2) (w 0x8fc2cf80ad074e 0x5842978285069a 0xf400a856b03b6 0x3a432b80f301fa)) (q (w 0x8ac2ee82290c36 0x196a032c1530166 0x18f403280cd06f2 0x1eb4249873a80cb) (w 0x22c408288a3061e 0xd2c03283a30546 0x5412188eb01da 0x560a980b30676))))) (q (q (q (q (w 0x14bc298887d02c1 0x1a042cf8263069a 0xcdc0628373074e 0x1940ed81530b96) (w 0x3a432b80150ad6 0x8ac2ee82290c36 0xc041af40158166 0xb8c15d843b0302)) (q (w 0x12bc082890505ba 0xa8c35283a3072e 0x2cc11585cb018a 0x13c07688eb02a6) (w 0x33432d80e7002a 0x145a00ac015009e 0xf1c05f83f704aa 0x1234145865b0a62))) (q (q (w 0x195c00a85b504c2 0x186c33f81dd01d2 0x13e11585dd0452 0xfe43b8875f0a2d) (w 0x167c1d3834b07e2 0x13c09d81350ad6 0x8a430d85cb05ca 0x13e00a85b50166)) (q (w 0x19605986b10ce1 0x1ae1a183970d59 0x2cc028c0c700a1 0x8a430d88710cb6) (w 0x1ee00a85b50456 0x93c340826d0ced 0x1dbc1888493034a 0x13c1f8873b0902)))) (q (q (q (w 0x15ac025832700e2 0x56c4688491056e 0x172c3b8807b0b3e 0x1aac0358065020a) (w 0x196c35684af094a 0x8ac2ee822310e2 0x195c00a85b504c2 0x199c114861b01d2)) (q (w 0x12c15686708097 0x19c2025c0b306b6 0x1441bc863d0c56 0x4d411580b3091a) (w 0x8a430d80150b6a 0x199c02583a70b3e 0x13e0c485408097 0xad41b5844f019d))) (q (q (w 0x18e41e38677009e 0x984025865b0682 0x5430d85dd0b6a 0x3a432b82290456) (w 0x1ac03281050166 0xdf431e40158cce 0x116432d404b802a 0x54059804b06ea)) (q (w 0x20ea025c64d002b 0x1b1425584b304fe 0x2e41d9825706aa 0x19615e82e080a3) (w 0xd6a035c2c30fb1 0x7bc43640718552 0x2b6030808680f7 0x542062c32f0be9))))))) (q (q (q (q (q (q (w 0x4c2f340c785da 0x67c2f283810aea 0xefa009c0c50bea 0x143c2a840c585e2) (w 0x39e1268012819f 0x3b61e183cd0f6d 0x3f613181890829 0x3207fc3810c79)) (q (w 0x2012082c2f90b8a 0x1fca0a8c3fb0856 0x1cc0a5812f0222 0x58623185a082a7) (w 0x1c920bec50f0dd1 0x1ab4009419f873e 0x68e068847e8343 0x191a059c0b30025))) (q (q (w 0x3ec36941a58312 0x227a07dc4c907a6 0x4a0dec4b907a6 0xaf416d42298452) (w 0xef449d82108487 0x4a126c0c104ce 0x87c0094227844e 0xe401582dc843f)) (q (w 0x38406c84008073 0xae41e38316849f 0x9a61bd864084b3 0x15f2136c7c90025) (w 0x8414b427186fe 0x1632010c3550d56 0xdfc2c0427d8096 0xa161bf857e84ff)))) (q (q (q (w 0x1942154c01705d5 0x10f432942bb8a86 0xbe61eb88fc8587 0x11fa180c33307f1) (w 0x41c08a430f81ba 0xeac1cd8006865f 0xd2e122811c868b 0x7b62cc80b503d9)) (q (w 0xdce0fd80a70415 0x1c6003862d00e1 0xb7c0fa808105c1 0x7d606884008103) (w 0x2ba1c6c06f0b59 0x32405741f583ea 0x3343c741f583ea 0xf861a1869887af))) (q (q (w 0x16421fcc7490d81 0x105614587010286 0x4be0398279025d 0x4bc08a805f0e85) (w 0xc7c11a848884f3 0x1c418442b8656 0xa401a8080889f 0x12cc1a78280806b)) (q (w 0xa0600683568103 0xd3e1d589110736 0xc02140c0110501 0x17419e415d82ba) (w 0xc060008363022e 0xa0219ec00d089d 0xa021abc39d075e 0x1b44314432b8656))))) (q (q (q (q (w 0xf241f382250402 0xe6e09f855a86c7 0x196140823500c9 0x1d40dc834f0239) (w 0x6c4a2808b00e6 0x8e02e814b0046 0xd5203ac4b9018d 0x22e262839d011e)) (q (w 0xd4a047c233099d 0xba429b40c7927a 0xc34381414b873a 0x6e625c83d90d16) (w 0x1d82119c37d0ba1 0xe042b9423587be 0x109621285d48757 0x2232227c2b907ad))) (q (q (w 0xae444d4459885e 0x175c1bf85728913 0x176442e88e30d92 0x6cc009448d8bba) (w 0x123e05c80128367 0x23ca0bec33102f9 0x13ea198c44b127a 0x4a235c46b0936)) (q (w 0x2e41a541fb83f6 0xd2e19989388173 0xb4414083030c89 0xf140aa8109126a) (w 0x115a181c3cb11da 0x4c12b81190b26 0xd2c07c83a10c82 0x554084893507e2)))) (q (q (q (w 0x143410041558606 0x3443d342cd859a 0x94e12980128607 0x4a0bdc17b0025) (w 0x1a84009420b8416 0x2d605a80128697 0x4a051c0a30025 0x81400940a7814e)) (q (w 0x2ee05d8012840b 0x4a115c22b0025 0x88c00942218442 0x7de0fb80128447) (w 0x4a0fcc1f90025 0x5dc0094247848e 0x6060c0801282ef 0x4a101c2030025))) (q (q (w 0x914009425784ae 0xe863a58012848b 0x4a1f8c74d0025 0x1dc400944918e12) (w 0xf961f280128927 0x4a24dc7930025 0x1a9400942fd85fa 0x131e3e88012897f)) (q (w 0x4a266c8750025 0x27400944cf8daa 0x134e4618012813b 0x4a04fc09f0025) (w 0x1f5c00942098412 0x13d6438801289ab 0x4a27bc8b70025 0x109c00944fd9066)))))) (q (q (q (q (q (w 0x14363ea8012884f 0x4a28fc5db0025 0x127c00945238ed2 0x14963a18012893f) (w 0x4a295c5610025 0xa940094537918a 0x19e0338012854b 0x4a0e4c1c90025)) (q (w 0xd7c009435186a2 0x14e6355801286bf 0x4a2a0c6970025 0x5d4009416b82d6) (w 0x78e0f1801282eb 0x4a049c0930025 0x3c00941fd83fa 0xb5616a8012801f))) (q (q (w 0x4a1dbc3b70025 0x54009404b8096 0x1460288012802b 0x4a13ec27d0025) (w 0x7b4009437386e6 0x86010801283db 0x4a0a8c1510025 0x204009427984f2)) (q (w 0x4e05c80128103 0x2e61cf83b10501 0x125600680070929 0xacc1ff84910d75) (w 0x446e806505ba 0xd8c12d83c9082e 0xf9c186831f05ca 0x8940e9800b0a0e)))) (q (q (q (w 0xc7c1954065888e 0x91439785248657 0x40e1c3810286c7 0x204c195873500e9) (w 0x31a03ac3c907ee 0x212c28c40c78682 0xd0447b854d011a 0x95612a83c90972)) (q (w 0x10c40af81cd0a05 0x12ac1b5881f08de 0xafc25e8369095e 0x9e4097824482bf) (w 0x7361a08788825f 0x1002058c0b10e3d 0xd043dc827991ea 0x153c33543878a72))) (q (q (w 0x18e433544178e6a 0xa0228cc54f0682 0xd0435c8519082e 0x14663f38808882f) (w 0x8b22a1c3410d71 0x145416088dd0872 0x8f4062836e8873 0x31605e810501c6)) (q (w 0x47c17883c10725 0x1284071829306e2 0x1d3c00640e3818a 0x205a08fc2c106e2) (w 0x19c2178c3870872 0x6b4118884d09ca 0xa440b341018202 0x11e40d481cb010a))))) (q (q (q (q (w 0xa04195882504b2 0xbc17881010726 0x38c08f83670052 0x128425c881506a6) (w 0xe1c2a78341018a 0x3162a184170822 0x14e4062886f04f1 0xa4c068811e818b)) (q (w 0x23bc050825d06a6 0x2862a1834101d2 0xd5405081b30189 0x217447d40a18682) (w 0xe5c0088371011a 0xaa2046c0a10746 0xa8441a82dd11ba 0xf1c00586710682))) (q (q (w 0x2c140832b077e 0x2841d18397074a 0xea41df408d811a 0x53446c40a18732) (w 0x38e07a8400818b 0x406320822908ad 0x102c47b88591175 0x8f449e411f811a)) (q (w 0x5361a088bb1082 0xdaa12cc40f071d 0xf2422140eb81d6 0x9e6197811c84bb) (w 0xa4602380d101e5 0x14421184ab05f9 0x14612b848f0766 0x1172154c2290c1d)))) (q (q (q (w 0xcdc32842f189ba 0x63e2c0818f06fe 0x5fc20681c3004d 0xd7c178820a82ff) (w 0xa54439817f0302 0x12cc17282bd042a 0xb8c21982dd095e 0xa8443c800b089a)) (q (w 0x13341d7801482ff 0x21e40bf8343067a 0x70e17a83b882ff 0xb7c17b83050679) (w 0x12bc15084370d66 0x21e4005844d0686 0x1bc00a421582fe 0x118407e85fc85c7))) (q (q (w 0x195432c865d0446 0xb8e17182a90baa 0x14bc0b981890f39 0x110420685fd03be) (w 0x13640d885d50aca 0x7f4037841d0576 0x146a0b9c2830a36 0x5cc154806f0452)) (q (w 0xb8c27c850304be 0xc1418382df085a 0xcf419083090646 0x10ac10a84cd05ea) (w 0xd0c1a0844d02fe 0x2c25284ab095e 0x1e120b9c8790542 0x5cc1d0417f8646)))))))))) (q (q (q (q (w 0x112c10341738542 0xaea0efc3b9092e 0xc8412141fd874a 0xa941754207801a) (w 0xf84257833d040e 0x2c24786c5106a 0x85615085410866 0xb6c1a9833703bd)) (q (w 0xa5417382eb052e 0xa842a084330016 0xcb421f41df842a 0x12bc25f4207840e) (w 0x81c0ef4215854a 0x77e21982150542 0x63e2c6837b031d 0x63c16088dd05bd))) (q (q (w 0xbbc1a98383087e 0x8540ef8343129e 0x5cc150800b0a82 0xdc0f0418f8866) (w 0x7860fd84b483bf 0x81e26d89210921 0x10020bfc04302fd 0x85642e84d5014e)) (q (w 0x90e255848f1085 0x17441d584d30029 0x142c4144015811a 0x5600a8424852b) (w 0x1ec2154c17b0415 0x175a16dc4f700ba 0x175200ac0150466 0x5600a8237091a)))) (q (q (q (w 0x174a119c32b07dd 0x2d408e4015802a 0x130420c423780ba 0x143c12b84e685c7) (w 0x141c158823285cb 0x52c14042338792 0xe940b981e51296 0x40428981630e7a)) (q (w 0x52e037857e8203 0xda2080c1010b02 0x139c25084ab07da 0x116c2bf416389c2) (w 0x1912080c101011a 0xb9e22a81e5811a 0xa3e289825b051d 0x2416e81a700a9))) (q (q (w 0x144c0b282510566 0xa3c18f82b91166 0xc16c41a7811a 0xb741ff82e08007) (w 0x69c004822700aa 0x5940ab800304a2 0xa3c15c831f06e2 0x3a4289820d05ce)) (w 0x38202 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76473302860744360776441911),(3,119860593524869),(5,163),(6,119860593524871),(7,15504023735),(8,119860593524883),(9,66498779175495411220848780),(10,1376296),(16,8117526749873414766726),(17,39881403930750900836600231248417398917),(25,1040453574143393942),(26,70126220915305778919956615),(28,936859236566360199),(29,64987179143083960426365063),(37,2064537),(39,463909248687333417),(40,9335133490566223102109),(43,900812294652559497),(44,1080969475564830864),(50,42374274409554657715039705481042378904),(51,5132006764404184204552635950506116),(52,9445746393866841956512),(53,8560329696077853892743),(55,16980287575),(56,8043739796118229385349),(58,9445881507353758081184),(59,8301967165713808564359),(61,1085469776657268881),(62,97019248719316160239206408),(64,8744788132365145252028),(66,4422080338314117699579800034803847),(69,626464763342024317485643481222),(70,123709488275657),(71,1144052860663316669),(72,62870636594538024132509831),(73,10537312390),(75,1085494519158989007),(77,9335160511064878801074),(78,118207836004499),(79,10268876934),(80,76472860120872193237770402),(81,10537312403),(82,139103321989303),(83,14295408787),(84,8117414155484079988869),(85,9445746396616425996447),(86,62871706577752443885592718),(87,8523395679379461947524),(88,1031445275242340485),(89,14295441557),(90,10537312389),(91,1148557008704381135),(92,121510330744989),(93,14295408773),(94,9076811512392852299977),(98,77380144799411770892738717),(99,8449599697538193727694),(101,9445818460256972906672),(103,76473450493253093336817872),(113,716158662817661060),(114,7895918115861831000198),(115,16980123837),(117,999917328065110169),(118,9408852910117939150934),(119,8523251546600273862791),(120,15237582609869884022815),(125,5172559208745083154613084496306308),(126,4685968447310448222249),(127,16913072153),(128,1139534414273323032),(129,995397782834741403),(130,9076811512392852275335),(131,995397782834733202),(133,1153060607929073883),(134,711647910324084761),(143,9335137992516717682876),(145,67405731727066671241920652),(147,1108007568553976006),(149,9408852905718818726041),(151,5172564143276018035603335671873681),(165,139098422173720),(166,76473634920157584555679894),(168,132506655170733),(169,4888610422728648514998616997470353),(170,9335065927772095619217),(174,9445746396615486447761),(175,9408879931166014693577),(176,77077913371531361771774111),(177,633901773380081956961507573921),(181,9335083949871146320005),(183,12886237208),(184,68009641311112967805321352),(185,125908377215129),(186,1139536611752910996),(187,15369314469),(188,1148557009375371469),(189,11611185285),(190,1139543211977195725),(191,932355636938809479),(192,15369281669),(193,77380661434359819607441570),(194,1026915284316102788),(197,77078356160951921304895650),(199,132506520821961),(200,1085494519158907081),(201,77078282306397989200248994),(202,819750800968704134),(203,1035927981531660455),(204,1035923583082487942),(206,7637857378905661513864),(207,66196547783641049131622548),(208,120960574963865),(209,1040449725516685447),(210,1035944466219081767),(213,9335178530960543686844),(215,117661167190102),(216,77078245444448234050519202),(217,123709488275613),(218,102266259734690),(219,1040453574143418566),(220,9445881522746920943823),(221,574474001627545014367587459225),(222,140202431144086),(223,1008926177124515936),(224,5829873724570430832665),(225,9298167940976811319452),(228,77078356138427325427032226),(230,1148536116775346377),(234,42374132432687432042684275709155991709),(239,9076694405056833142919),(240,1126035161941164179),(241,117107988676632),(242,125359426822345),(243,2080894),(245,860288145685758111),(246,116558232862748),(249,1144037465621446814),(250,8523395679379461972100),(251,1499315),(252,1532083),(253,1466515),(254,1139532216122646624),(256,1153061706769506511),(257,1548453),(258,1548437),(259,5132046388157991812474359244103842),(260,76473265985273361317003413),(261,103366039732372),(265,255035295425001063863829135382),(266,1031442526463664262),(269,9445872508951536099516),(271,1581239),(272,1499305),(273,1499289),(274,1148557009174143191),(275,1581225),(276,1581209),(277,1384601),(281,9408979012007419896009),(282,77076658808251026444042385),(283,8117414157133615865989),(284,77077913344508114605678737),(285,1860056472676524094),(286,1108009218089869462),(288,549710363957796167558068674705),(289,138003005153437),(290,103915527094429),(291,16980091067),(292,5131994375935777747448446611333268),(293,118211795779732),(294,572010482681241625),(295,118209782145156),(297,12684992669),(298,9408979012007084335266),(299,16980091037),(300,76775645023141755612676297),(301,1153060607929049303),(302,9445881507353758130336),(308,14363033625),(309,139103322218702),(310,77380587633869974691758242),(311,1148522920622260386),(312,109961364119624),(313,8523220018653901873302),(316,465521675725584822268471689356),(318,2064408),(319,117657945514070),(320,14631420108),(322,14228324449),(324,1148538315798208669),(327,76472860093845647872565441),(328,7933005263191407755399),(329,887298196832829572),(330,1148550411231813822),(331,950348591616016516),(332,77682819088773634267422908),(338,1044961022799585413),(340,846774598091571333),(341,1139532216055480416),(343,1013428127954034847),(344,140204712927451),(345,1026937276964839556),(347,11806208975237504294929),(349,139103255052384),(353,16980410582),(355,999917328669024391),(356,14362935321),(357,8301967182756440096913),(358,9408852905719422787737),(359,1035941177416278150),(360,8302025738897511932049),(362,596759038729724023150615363766),(365,5172611198598000142199354232545413),(369,886432171444276624987261878375),(370,9335137998564702781597),(380,77077101530108795473338518),(381,1108003719121936531),(383,68009641239055924328562821),(384,326707630253518710233325391745822972084357),(385,8523364153085175996551),(389,196825936937063),(391,1040449725516734599),(405,123709689569481),(408,76473450461726245939486926),(415,8855446084306689687696),(418,1013431426018943109),(419,8523395679379462021252),(421,6936696435076882391180),(422,11806208975237504278545),(423,123709890871453),(424,584376917884796161217611055268),(427,139103053717710),(432,14093884477299891822615),(433,5172559195142712144407117778026641),(437,122060220711062),(440,1013428127551529110),(441,117110606168211),(450,38385793119740274898362390),(452,628947897159989211547749826710),(453,69823399142073764716929186),(454,139098824826910),(455,1071983720276877513),(461,702640711069343769),(474,1085494517682479270),(475,9335065899184659005580),(479,8043748802220925706402),(491,968387732626989209),(496,120410818715796),(498,9408979020803176939679),(499,77078356133924276428005582),(501,38386973864503723826855968),(504,118211795779737),(505,1153045214564819104),(506,76473450434699699634307231),(508,74357498236005668173193351),(510,15436906723),(512,9798992004),(514,139102583783488),(515,8265109703064537825376),(516,1148541614467727495),(519,76775645059170552631640265),(522,792329383468474315268573085744),(525,72846082454832482526281868),(526,139103657705574),(527,8302025743298712567953),(528,4685896368825353633823),(531,140754468642973),(542,16980410455),(546,1148557008301383839),(547,1148557008301646014),(550,7785431311701242953865),(551,968387732828315801),(555,14228324439),(556,8892402627247341117606),(564,1148557009375387855),(565,633902378359595188228338614447),(569,1031448024424554697),(571,1144037465621373086),(573,19647332149671341664116744),(574,9445881518898898518175),(575,1040449725516660871),(577,14228324425),(578,13577375657532561612848),(579,38387564232372776082063408),(580,7933032307332046069895),(581,14228717720),(583,14295474325),(584,139100905914530),(585,8117526748223543230596),(586,981897982155931678),(587,124809201172684),(589,7084396493404397306004),(590,77380144830929271837294767),(591,684629065969401880),(607,117112082866309),(611,564557483995452875874678030484),(615,1153060609606779073),(616,7932987261437885997188),(617,1139534415213011097),(618,118211795820677),(629,9076816020391130185906),(632,14093884491596093440062),(634,120960709206169),(635,77077913128302343049420945),(638,8117526774614909534342),(639,1153061708313116862),(640,1013428126947205273),(644,106113073659928),(646,959376132909736070),(648,1157564208629153856),(652,609131486950461216205479379079),(654,3547447),(655,1139548160853287069),(656,8744801640414845673608),(657,77380661434346623454306462),(658,9408623198495906717853),(659,3383607),(660,3137847),(661,633902378470275646072787583135),(664,176475777458198),(665,3547457),(666,8855121781692070961176),(667,1139538264443338925),(668,14765695123),(669,3383655),(670,3449191),(671,9076816019291618295955),(672,14295793811),(674,8744265658176272465958),(675,9408979023553701355727),(678,1139534415078768788),(679,1031445275377049801),(701,684627416702812184),(708,5172583969358076896419974768468118),(713,10268876828),(714,440756830163169145189180882972),(724,711649014467035166),(736,8302034749398522790045),(739,116558031536260),(740,74357719596934552620417159),(760,684616419035545624),(771,1144014365272825887),(779,9335137994716411928752),(785,1008886589873487968),(786,1108005919286091926),(788,131406069620886),(790,995412629462950021),(796,1040455223410835663),(826,9408695262138332397718),(829,1013431422796677148),(830,6936696433976968110220),(834,14228717665),(835,15034138836),(840,1396163717603188767),(841,544759509646406076895413289100),(842,138003474981012),(846,1148536116774953113),(847,3383679),(849,954847243776589854),(852,15906537584),(856,1031448024021835924),(858,1040449724912705683),(861,1153061709319864508),(862,999917328266420359),(863,1720444882952658999),(865,1720444882482896927),(869,1035923583082487951),(870,9335137994716412084412),(873,7933005284632488460420),(876,9408979023553500029150),(877,10537345173),(878,557121078272726585324201902213),(879,1044947826982305928),(880,1724914395571945504),(882,11806488200064138469401),(885,9445881507353287975065),(888,7416307274094698725521),(889,1040449725718257799),(890,1396185707835744294),(892,8560320698775009566884),(894,711652310518341665),(898,572008833883758630),(901,9335097462319832735945),(902,9408771818932743168154),(905,4503148070659668846165739286274198),(909,122060220588179),(917,210563859537990),(918,963857191877664901),(920,14362935393),(923,118210789040275),(926,9445872500153832251552),(928,71937838568131166416920721),(931,1080990368634232943),(936,1148541614467629206),(943,1148541615004549255),(945,8302034753246746378385),(947,14228717655),(950,9445818456959444811983),(953,7379517371482253041727),(957,7932901679850289528979),(959,1080994217999442092),(963,9445881522749269713084),(966,176480139853886),(968,1153060606586691772),(970,1040453574143393993),(975,9408924972110828986569),(977,108312969494662),(979,1040449725718405270),(981,76170591758968490734878868),(987,981902380337037398),(988,968389382095954055),(990,1040453574143418569),(991,122060219670551),(992,8892371093253386739848),(993,8412674679794329354372),(995,9445872508951535780027),(997,15034024023),(998,1004420928631717918),(1006,1044949476249747589),(1007,255035295166715117785609134102),(1009,314467902216666120478404116488),(1013,999917328266616967),(1014,8301958157414907936913),(1015,66498484090639526938181777),(1018,7674638256168252850309),(1019,140202431144134),(1023,1139534415078654100),(1024,9445872513900143747292),(1028,1108003720128938134),(1029,1031445275242807497),(1030,1035925232349929606),(1032,968391031162069127),(1034,120960574963845),(1036,990909029500035205),(1037,67707889638215354966122592),(1038,1130507972356915350),(1040,68009715161149554038136982),(1045,8449545644995674964101),(1051,9445881514501254660255),(1053,9335178530960543547549),(1054,123151745204248),(1055,9445746397715132317841),(1056,1108003719927685270),(1057,117112082899092),(1058,1148544913002610895),(1061,1108007568553951367),(1063,999917328669073543),(1064,11806353092075787255839),(1065,9335137996365948010660),(1070,1031442526463664276),(1071,1139528917520589001),(1072,1139527817807241369),(1073,1139528917520195737),(1074,120410818699412),(1077,14093884491596093202487),(1081,1031445275242733716),(1088,9408852908469007302810),(1089,1153061706366836926),(1096,8302034746649542385821),(1098,9408965504507206557855),(1100,1049465172316979241),(1102,9076622340864584368191),(1107,1139534415078768836),(1110,999917329071923353),(1111,9408663734191356371094),(1114,119860996194508),(1117,1139534415213011140),(1118,981897982155882520),(1123,170982581846078),(1125,1130538761300140182),(1126,1720497661725778023),(1127,1130524467044843668),(1130,9445818456959444263057),(1131,1139534415213011092),(1133,8191322753158112985223),(1135,1013429776952729733),(1138,9371954918371362455710),(1139,5152341173534926836467689682354326),(1142,14363033800),(1147,1139534415213011077),(1148,1004372540053184550),(1153,9445881505703953555615),(1156,8264965591174996852832),(1158,702645111263600673),(1161,9408965512752537133215),(1162,9445872497405590012092),(1165,1153060607593504956),(1169,8264843959344669401113),(1173,9445746396615687774361),(1178,139103322218524),(1182,1031444175731146949),(1183,1031441426817859781),(1188,8265100695865148883040),(1191,139102919499972),(1193,864796144030818462),(1195,76472712510885858941009944),(1200,8892375592454497812616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696278,get4 s2696278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xae403480e702c5 0x139a02ac0030a26 0x15414783a901ce 0x402001c5130006) (w 0x194a02ac00304d2 0x2454150800300de 0x15428983a501ce 0xc114848a8007)) (q (w 0x8a400181ae80ab 0xa4a001c05500de 0x23dc3c88539020a 0x12ac00580031176) (w 0x1541d284cf0942 0x194a001c0e70a26 0x1dfc271405586f2 0x52c2c6406989c2))) (q (q (w 0x52e00785848203 0xa4c1ce83bf0e6d 0x84421857d0546 0x82c2c1837d0496) (w 0xd040fb8571023e 0x78c2c581010b02 0xff415684d08043 0x135c45e84b51082)) (q (w 0x92c1aa8843073a 0x841a084c10ae2 0x16040a581f703c6 0x21044ab40218202) (w 0xd0426083551086 0x4042c0802101c2 0x47c1be85828297 0xd043dc857d040a)))) (q (q (q (w 0x16042c580210296 0x1cac27840218202 0x161c1dd825f08c2 0x1bcc42582b503be) (w 0x13040fb81e31022 0xdf42be411f8682 0x210412784d50297 0x235c2c1835506ae)) (q (w 0x163c1a08021023e 0x8608085810982 0x5200bc0170495 0x2942fe411f8442) (w 0x6842c041578006 0x20040c784ab0592 0x194c0b1c50f074a 0x58e0b1864082cb))) (q (q (w 0x146c48141a78ca6 0x520d7c2db06c6 0xcfc16e417782ee 0x18ca102c36508ee) (w 0x52125c643031e 0x5cc2fc4045808a 0x5cc3e542518c02 0x1a1c16cc65f051f)) (q (w 0xf540df42e18ca2 0x85435e82e787b6 0xaec321865f10be 0x217c04583be85d7) (w 0x662045c2c10682 0x90409881a900da 0x146a120c27707ba 0x71c04384fb066a))))) (q (q (q (q (w 0x90c009807303a2 0x15fc03780878762 0x22f403082410b02 0x7dc10e82f9046a) (w 0x90e13b816f0976 0xa243a0847500e1 0xf7c316812285df 0x82c00c80828247)) (q (w 0x6bc28d81131106 0x4bc092807105b6 0x15fc03782890246 0x160424f857b00ba) (w 0x90c06f80db01aa 0x156448682770442 0x50c0a482230dfa 0x5bc09981f707d2))) (q (q (w 0x111413e40718506 0x2b2092c0710b06 0xf8400640ad8666 0x2260b88089064e) (w 0x6a40e583910361 0x4c08b86930ebe 0xe9c004807f0666 0x13240064009891e)) (q (w 0x7c40e583170362 0x17c030875f0472 0x123c04480090106 0x13a42f84009874e) (w 0x4942b7813500ff 0x19f413c407180e2 0x20e0d6825300be 0x1b2a038c22300e1)))) (q (q (q (w 0x9dc098822100e6 0xe6c2c8859507a2 0x13a409981f7041a 0x226038813f0272) (w 0x125208bc6d90b69 0x45c1e183cd015a 0x66440681cf03a2 0x2b60fb85890976)) (q (w 0x472009c0130b59 0xe9c2d641178126 0x94c02f8117024b 0x4cc056867504de) (w 0x2242c485a3021a 0x2b6038813903ee 0x9d402f867b0025 0x7dc2c485a304de))) (q (q (w 0x2600485ac8027 0x8740ef802b0062 0x4342d180ad0026 0x4cc14181f70b12) (w 0x1c409f81390976 0x190a009c2210112 0x6fc15d8061010e 0xbe411a82210482)) (q (w 0x159c2d88277115e 0x7dc009859d0b86 0x51425d81330506 0x1c409f8139028e) (w 0x72c28d84fe8027 0x9dc05a82ef09ee 0x149412282a88057 0x190c091802b0063)))))) (q (q (q (q (q (w 0x170c0fb82170576 0x37c484805d016a 0xae2ce85670b62 0xa54062847d000d) (w 0x1a043c3d10a16 0x11d4018408987e6 0x141e888370112 0x1b7402c4031816a)) (q (w 0x1494263807903ae 0x82c0bd80190302 0xb4200cc0b5000a 0x75c38680590226) (w 0x13cc00c824500f2 0x5ec24d4019800a 0x644898525048a 0xc414180b5000a))) (q (q (w 0x3a41e8808703aa 0x15c01340058266 0x2d4448833305e6 0x1342b1401980c6) (w 0xcac2e0829f004e 0x18c08e82030032 0x85c0028007068a 0x75405a822103ee)) (q (w 0x36c06a8401010e 0x4c01583d10976 0x5140a38139027e 0xa0c099807101d2) (w 0xf343b1400584ee 0x2643f68881092a 0x1cb42d480e5012a 0xdc0148008800f)))) (q (q (q (w 0x8842d18007005e 0x16b2003c283024a 0x43400380098366 0x4fc009802b000a) (w 0x3a40a281470272 0x16141813300e2 0x142c884450b3d 0x4e409f80130056)) (q (w 0xa0c0388145028e 0x111409f859e800b 0xd8a003c44504fa 0x237c01188cf112a) (w 0x19342b583a70512 0x3bc049800b07a2 0x58413b822103ee 0x514141844507a2))) (q (q (w 0x354200800704fa 0x7dc13b80ef088a 0x16ba009c0050266 0x17c4009813906f6) (w 0x88c08483e909d2 0x4fc09a856e8033 0x8c0e0856c8047 0x4c00c8223004f)) (q (w 0x11bc26585028033 0x8dc08a8345020e 0xb14140402b80ba 0x11c428184c90326) (w 0xae10b802b048a 0xfa427481390be1 0x4c00c80d30046 0x20c137802a8047))))) (q (q (q (q (w 0x16a408680b505fe 0x9c011856f0b46 0x34c1e480d901c2 0x12ec09980130032) (w 0x4e42c14013800a 0x37c00cc6fd0b62 0x51c32f402381a6 0xae0028013001e)) (q (w 0xac2c083751079 0x88c0098023041a 0x50c09e85908027 0x243449185828047) (w 0x1e01380070057 0x24c07a82a90801 0x5b40968713048a 0x3bc13988af07a2))) (q (q (w 0x4c2d981f704ee 0x1400781390266 0xfa4084807e805f 0x15fa017c007005e) (w 0x8d41b188bd0762 0x160c24f81490ab2 0x6409982f90212 0x188c05a82a88063)) (q (w 0x51c2b3805f0696 0x14941228031028a 0x3bc13988af02da 0x1c017801904ee) (w 0x14009813303ee 0x5042ce40058446 0x4e06d81ec800f 0x159a017c1010b01)))) (q (q (q (w 0x160a018c559028e 0xc0201bc1450292 0xc9c1998339069e 0x2d402e87f50836) (w 0x1bc2cc405780e6 0xabc2cc40598b36 0xac09f859f00b2 0xabc2bf40598446)) (q (w 0x88c02c802b005e 0xeb422982e4805f 0x9f4010857e80b3 0x142010c223000a) (w 0x158a02ec48f02ea 0x16402e806382aa 0x840a2813303ee 0x11540d54059805e))) (q (q (w 0x20840c68281103a 0x18c247819f0492 0x7ac06d83ad04ae 0x174028806280bb) (w 0x46400e80e280a3 0x95c04983b70936 0x22d200ec051075a 0xfd42628451084e)) (q (w 0x7428f82e50a1e 0x88c099828300b2 0xeb401081450442 0x46200ec00b005e) (w 0x4a2028c0f50146 0x123c0f6801300da 0x242009c1090232 0x42424781ed021e))))))) (q (q (q (q (q (q (w 0x36c165800c80b3 0xa5c1ac85c680bb 0x474030805d0526 0x3e407b807b00b2) (w 0x14411b833b0026 0x47402c811a8027 0x4c0f5805f03de 0x86425a40138676)) (q (w 0x23c0948011052e 0x444030800d092e 0x106c02b83cf078a 0x7ac0f4815300e6) (w 0xcec0fb8253048a 0x4c1d3864c801b 0x4cc017801d001a 0x840a2856b000a))) (q (q (w 0x3600e85cb003a 0xd3c055815d0501 0x441e7883e8023 0x1428b802f0266) (w 0x15ac141801d001a 0x160108145003a 0xe0431982eb0ccd 0x160108147000a)) (q (w 0x16d41c680090b5d 0x6401380210272 0x33a002c223000a 0x246a004c3370866) (w 0x1e1a006c3e311ca 0x1bc2fd40118986 0xf6414040138bfa 0x8a4284401987a6)))) (q (q (q (w 0x861e480ec803b 0xb9a013c3db109d 0xdc018402f8796 0xde1ec815e8063) (w 0x7d2028c18f0391 0x141c29540578016 0x17626e820680b3 0x5202fc4350029)) (q (w 0x10c400a4061886e 0x1b6113801480c7 0x52029c0530029 0x8ac00a40498092) (w 0x1c60cd8196802b 0x612039c19b0329 0x66c11640798336 0x1fe0cd843a80f7))) (q (q (w 0x16b2041c20503e5 0x18ba043c6410796 0xe5c140408980de 0x246185836a811f) (w 0xc241fc87dd0801 0xe3c21683fb081e 0x6fa049c2bf097a 0x63c32f40958fee)) (q (w 0x13542a086228133 0x7fc27583be8147 0xdb4311880907fa 0xa8c14d84d10716) (w 0xd043dc84c10b86 0x2b631688188157 0x2b43fb839f01f5 0x217c33340ad839a))))) (q (q (q (q (w 0x73405681bf016b 0xe0432186510c66 0x197a056c5c306f6 0x190c056858302e6) (w 0x190c4318666818b 0x160c06287cb0ca2 0x25241aa40ad815a 0xd0442281a30556)) (q (w 0x1f7c2ff40c58cce 0x199445680bf03ba 0xaac23483d91082 0x4d406286610cce) (w 0xd0434e84f50b62 0x8a4308859d0972 0x31416c8650818b 0x31600a8643015a))) (q (q (w 0xa6c1a981c305b9 0xd043fb81bf10be 0xff429f40cf839a 0xaac0fd87ab057e) (w 0x13f4369850d042a 0x170c25f80cf0582 0x33e0e683410972 0x73414d82d70129)) (q (w 0xb040148808812b 0x33c25c80950146 0x33e1c08632812b 0x3142c180ad012a) (w 0x2b60678582812b 0x254067c37b0ca1 0x25632180c50b06 0x18cc04cc0990cc9)))) (q (q (q (w 0x188a062c6430702 0x35635e836b01ae 0x99c06088c70421 0x1dec432881a8183) (w 0x28c15c850d03f6 0x170c35e80d50c46 0x2d401740d589aa 0x194406085b101aa)) (q (w 0x11841c0863306f6 0x28a05ac0950cd2 0x87c2ff40ab8156 0x190c30880c5016a) (w 0x23940ce8082818b 0x28c1a9830f0052 0xafc3d38341012a 0xa8432f40838f7a))) (q (q (w 0x1ca041c4810106 0xed40658035038e 0x39c006806d05da 0x1ef415f80950a22) (w 0x87c0418665085e 0xdec32886110f4e 0x19841c086330c86 0x1ef40178667018a)) (q (w 0x18cc321837b0ca2 0x1ce06286610702 0xba414d80350145 0x20c332842f00e6) (w 0x194431987a7057e 0x314330837b0702 0x8a42c140358c86 0x1a1a01ac611006a)))))) (q (q (q (q (q (w 0xd42039c651051e 0x128c25384990806 0x112c42086290652 0x77433386650556) (w 0xa2c2b3823f03b2 0xd0401a82b7050e 0x4cc03984f507e2 0xeec05786608147)) (q (w 0x1a7c37a84ef0312 0x54051852d0a4e 0x2cc1f880f3055a 0x17fc13185c30b62) (w 0xd404a86690446 0x1f8c33040a380e6 0x159c05781db007e 0x54099814f005e))) (q (q (w 0xfc40798843055a 0x19a401a85c30166 0xd0411185ff012a 0x28c0b9863300e6) (w 0x6fc1df89608147 0x1ad404940c58b86 0x28e05186428197 0x190c06ac2ad07e1)) (q (w 0x197c0518073080e 0x2b405a809880e7 0x26603985830c86 0xd043dc82150155) (w 0x131414c800c8147 0x8fc0628321073a 0x16c41c2842f0f82 0x20c01780bf0cca)))) (q (q (q (w 0x26433087950f4e 0xd0404a866910be 0xdec32880a30bfe 0xac05685830c86) (w 0x363338073006a 0x34247885d0cbd 0x2b41bd86430ca2 0x13b2006c0730b06)) (q (w 0x8ec296402b8dc2 0x5e00d8016805f 0x160a00dc2150cbd 0x1ce31983810446) (w 0x62415a88f906d5 0x210425e8661009e 0x1f0c04e8865127a 0xfc400b8623080e))) (q (q (w 0x160c4a48341001a 0x17fc13186330702 0x254334801b00e6 0xe042c18015006a) (w 0x1a00bc01b0c66 0x76c33387e310c2 0xf402280410ace 0xa41a0847f0cc2)) (q (w 0x3401688110bfe 0xd404a8669002e 0x159c018847a800f 0x18cc02480430312) (w 0x98c00385830702 0xb433088110bfe 0xd0400b802908fe 0xf401a80950cd2))))) (q (q (q (q (w 0x363218007801a 0x341704017819e 0x199a006c0170b06 0xbd423540178576) (w 0x114400884df0922 0x8bc03440118986 0x100200dc27b12a6 0xd2446d844d1056)) (q (w 0xc61e3876c805b 0xd600180a50bf1 0x183400180a50bf5 0x4ac016801a807b) (w 0x8040e984c3059a 0x89413583150372 0x2843a881210792 0x1d4223800b0466))) (q (q (w 0x17410d88528037 0xb6005805f02ee 0x106225800f05a9 0x14341aa8843011d) (w 0x11634280948087 0x89412e830d01d5 0xf24025850707ce 0x1902034c48b008a)) (q (w 0x1a6317806906f2 0x9aa039c17d0501 0x15203ac1830a8e 0x9ac0c1405582c6) (w 0xf2428580748107 0x114034864d0972 0x1932022c8ed0b7e 0x141c00d4069807a)))) (q (q (q (w 0xf4c291809a8037 0x14400883fd0502 0x12e41f284690a0a 0x6c08f80648023) (w 0x2c0228011008a 0x190c00a82848037 0x11400d864c808b 0x190400a84568037)) (q (w 0xa0200dc06d0036 0x14c3fb80370dbe 0x20a022c2bf00c6 0x20a032c3c90a0e) (w 0xf2425b8507016e 0xa14022868480db 0x11634386430036 0x6c2df806d0c99))) (q (q (w 0x148445a4075808a 0x9ac15884df0656 0x11428384c3016e 0x15fc029801b00c6) (w 0x193403a88ed04d2 0x1160ac87ee8037 0x14e1fd842d0e15 0xfda031c2c506d5)) (q (w 0xac439e832b0042 0x88c14240758a0e 0xa12041c6430bf6 0x18a4032408f8452) (w 0x34c32684b9044a 0x19604185fb0b7e 0x59c03f804d1055 0xeb405087dd016e)))))))) (q (q (q (q (q (q (q (w 0x1d4119832b04d6 0x10041ae84450562 0x19341e4871b0fd6 0x20c14180650916) (w 0x1a42df801b0bf6 0x5ac322404d8106 0x12bc1a486d30572 0x16fc1b681bd06d6)) (q (w 0x98429840658972 0x2fc06685ad10a2 0x14c0d2820e80ff 0x98429685270c8a) (w 0x1943e6801910a2 0x134274868500fe 0x6c32581dd0c86 0x19632182850c9a))) (q (q (w 0x19403fc2290c19 0x1aea032c643050a 0x191c24881890a8a 0x1b40ee845f03a6) (w 0x141c01e8225088e 0x13432585bf0c9a 0x1a1c026c0650036 0x166449a892a80cb)) (q (w 0x30c298828a80db 0x4d411185fb04c2 0xcac37585ad00da 0x9a43b382b10afe) (w 0x1934283803d03ba 0x19402686410c96 0x42c039401b8036 0xf2425c850b0a8e)))) (q (q (q (w 0x1361148584807b 0x1fdc0dd832d0501 0x6c2df801080cb 0x190c342864d0506) (w 0x12bc03240118d0e 0x10bc22c879f057e 0xa143428687006e 0x6c321801108c6)) (q (w 0x6c01e864c8023 0x1914028864c806f 0x442df803711da 0x23c32140118036) (w 0x4403480110c1a 0x6404583688023 0x2c1a084b910be 0x100402482dc8033))) (q (q (w 0x150405c81c30da6 0x2c1a084d506a6 0xa0200dc2810536 0x5e4234818b073a) (w 0xff40f040378972 0x6c10a86d30992 0x542be401b89aa 0x44003837f06fa)) (q (w 0x1b6407f827c807b 0x212c167830d007a 0x12e4008834106d2 0x73400c801a807b) (w 0x212c1b4803d011a 0x2c00883410972 0x21141ab88148033 0x9c200dc34100ae))))) (q (q (q (q (w 0xdfc003403d86fa 0x540a58582800f 0x1c00880190f7a 0x18e402140518022) (w 0xd0425c8409024e 0x4400c80510016 0x18dc05f82128033 0x218c3b9802306da)) (q (w 0xd0425c869d0036 0xdc31d81dd0bf2 0x18f4305803d0016 0x6600c801106fa) (w 0x4400c88ad0079 0x13a41bf801c8033 0xdfc13e40198032 0x12e400c83690116))) (q (q (w 0x25400580110682 0x235c1c0827c8033 0x49c1a084090a1a 0x2c00884b90032) (w 0x7600582548037 0x74046801b0c79 0x1a00cc0110032 0x2cc421401b8792)) (q (w 0xdf404a401d8682 0x15f201bc0190792 0x169a01ec58d10be 0x8e0118597026e) (w 0x78c36981c30a31 0x210c2a08353091e 0x15f426a885f0536 0x441a084b9003a)))) (q (q (q (w 0xf641e982810792 0x6c00580370032 0x1c200cc0190022 0x14cc372401b838e) (w 0x96c0188280806f 0x31a018c50f02fa 0xa02021c3c1078e 0x8f414040518c4a)) (q (w 0x2c0da406586e2 0x1ce005849080db 0x2ba041c00b04d9 0x2c02c408b8016) (w 0x23e00584d080b3 0x60a04ac00b068d 0x2c24940998016 0x2e005805c8137))) (q (q (w 0xc61d280430061 0x17613383bd07d5 0xb8a017c02f0515 0x118429d869f119a) (w 0x253c0bf82808143 0x29612885768147 0x2ae40084a910a5 0x1612056c3770019)) (q (w 0x32057c57d031e 0x107433b40b586fa 0x196c0ab860e816f 0x23dc047814c8173) (w 0xa02047c4c11176 0x4c30240c38782 0x120c46b80b48027 0x25e04b8330818b)))))) (q (q (q (q (q (w 0x190a05cc0b90ca1 0x217432340c780d2 0x33e31b80b70cd6 0x34e33980190ca5) (w 0x18dc05b808d0c8d 0x18ca06bc37f001a 0x196201ac60b006a 0x23c31a40d982c6)) (q (w 0x18c206dc62f0bf2 0x6431f40898112 0x4432740e18c62 0x3961bf800c81c7) (w 0x39e06f84c100c9 0x96404983490179 0xd0401940eb897a 0x33422780508067))) (q (q (w 0x12241c782b280a3 0x22c1c484770622 0x12f400080d10606 0xb141eb4001857e) (w 0x16ac0b985b28117 0x1ffc49f854c81db 0x3b41de870481df 0x62402782b507ae)) (q (w 0x2cc12880cf04c6 0x33e02584f506ae 0x640f380ed86fa 0x3cc1be860a81e7) (w 0x8a404b801501e7 0x12c27a839d02e6 0x3602584d3001a 0x68c16282fb0801)))) (q (q (q (w 0x8a40794097897a 0x198423080fc81e7 0x18442ff86690cca 0x5cc114800d01e6) (w 0xd5c04b801509a6 0xd0406a804b09ea 0x2d2006c2230032 0x1bc0b9808902ca)) (q (w 0x20ea06ac00d0096 0x95c04040f384ae 0x61c2e4408181e6 0x117c230820f016e) (w 0xa2c296802b0a4e 0x262079c13504c6 0x3cc32e85070042 0x2042cd80770b5e))) (q (q (w 0x129425780ef0d62 0x2c434a835b0136 0x1cc400b81fd0342 0x4c06a865903ba) (w 0x1bc20280150446 0x5cc02582290166 0xdfc2c6400d801a 0x23407f4017801a)) (q (w 0x199c006858d0cb6 0x342c6837b002e 0xb0402482de802f 0x86150821500c2) (w 0x842be80310169 0x104a024c06f0b02 0x147429e82110f7e 0x21ac025c5570aa6))))) (q (q (q (q (w 0x41425e858708c2 0x15e4153804304c6 0xc45383a503c6 0x163c1a080b5018a) (w 0x162c03785810032 0x842be80490007 0x3400b806f0b02 0x12408f85768093)) (q (w 0xdfc1254049801a 0x5c02480778062 0x37429e80908103 0x30443585ab0aa6) (w 0x41425e80d708c2 0x29c15380430802 0x229c01a88f7074a 0xd041bf80070a9a))) (q (q (w 0x18ec00b806f01c2 0x840248081006b 0x17e2021c0490702 0x84021811f0702) (w 0x229c07240218092 0xa8403086f9095e 0x8402481770112 0x860248381002e)) (q (w 0x118413383bd090d 0x15642c3856f063a 0x28c04980270a6a 0x162c2c180a706ae) (w 0x21742a782a1042a 0x15f4057803d011a 0x6400b800d0b1e 0x9e04680e48033)))) (q (q (q (w 0x5c00c8077006a 0x1ee410a40198042 0xd61a0857d014a 0xd401380db01c9) (w 0x6600b8019001a 0xc2bb402786fa 0x9c2c1808f0062 0xe0400c8017001a)) (q (w 0x1bc13f80038032 0x1ea00cc00d002e 0x19440ab800d041a 0xc00b806f0032) (w 0x21cc16440278042 0xa444e4031891e 0x159429982dd069a 0x1edc051854b057a))) (q (q (w 0x112422a8039090a 0x2ec10484a50802 0x21cc405832b0a82 0x3640ee82a108e6) (w 0x28c0b3402983ee 0x100422a805900ea 0x2ec10484a50cba 0x21cc40580290a82)) (q (w 0xc42cd82c90542 0x9c009800f016e 0x194405c81fd02ae 0x8400185810032) (w 0xe00b806f001a 0x5dc287805f0155 0x4e12387c6801b 0x15fa00bc3bd0841))))))) (q (q (q (q (q (q (w 0x100200cc003002a 0x1ad415280510002 0x10cc1fd84bd0322 0xdac06685ac8003) (w 0xad438283bb077a 0x191c1318189009e 0x4400080218c9e 0xc2fd83e90006)) (q (w 0x400186848003 0xfa400186870032 0x82000c0030afe 0x15fc00180110196) (w 0x1a1c00080030032 0xc34283e90006 0x1fa000c0030bf6 0x15fa000c0010006))) (q (q (w 0x61bf80010006 0x2fc2b18531056d 0x14041b588d50b5a 0x24317837900aa) (w 0xeec15a827d0a1e 0x3f4382804f08be 0x38c13180190312 0x8a430680010c86)) (q (w 0x69a008c0030afe 0x119c02080090ece 0x9f4287801300da 0x4432381510006) (w 0x4001864b0c86 0x11406180568023 0x4e20f86db0152 0x8600080030c85)))) (q (q (q (w 0x3413583250059 0x84001864d0a1e 0x122c004864c801b 0xa0c03d40098006) (w 0x36008800d01d2 0x4008c003018d 0x36001864b001a 0x3600680030bf5)) (q (w 0x30443580870095 0x35c131835d08c2 0x3401080c705a6 0x9e00c80010006) (w 0x3a4014c0030915 0x9e013802d8032 0x8427480eb0059 0x9e013800d0902))) (q (q (w 0xb6323874701f9 0x9c00684810006 0xc60008003018e 0x22c04a862502d5) (w 0x12f41fd80cd0796 0x3ac001862e806b 0x34240802109d2 0xadc09d807c8073)) (q (w 0xf60ee803f0636 0x16c01e80130ac5 0x24d40ad8257023a 0x4e24185930b32) (w 0xeec02b806302d5 0x1a7c05f86bf047a 0x4d4145852d0a62 0xfec00184830026))))) (q (q (q (q (w 0x840ee8263097a 0x9f401c8027001a 0xd42d640138062 0x15fc01080310006) (w 0x4e13e80030026 0x8427480eb0051 0x4c074800d0902 0x600080110062)) (q (w 0xc320837b0031 0x14a434840118002 0x1ac04f40138d86 0x158c00cc3390de2) (w 0x1a8c0338599069a 0x98c29680130b5a 0x4e320837b0afe 0x158c1a683610a61))) (q (q (w 0x1a8c03385990032 0x4c34f80f10b5a 0x14c2168537054a 0x98c016857f07f6) (w 0x1204326806906f6 0x1904008800d0042 0x36001862f0002 0xb4c000800311d9)) (q (w 0xc0714001801a 0x600185fb0002 0x88c000400d823e 0xc32182850023) (w 0x12ac05e848a8027 0x130436684e104d6 0x4c008850f0002 0x72c30b40198006)))) (q (q (q (w 0x1cc00180090916 0x1aa400980110032 0x26001864d0c96 0x39c2a580370b59) (w 0x19342248455090a 0x4c008857f03ba 0x191c00480e3001a 0x660018001001e)) (q (w 0x822010c2650055 0x39c1b683a9053a 0x842d6808701be 0x1934260835d000a) (w 0x122c00c846103ba 0x38c00680130022 0x400786470012 0x232c27240218006))) (q (q (w 0x19413283a9010e 0x82c0c0824f005e 0x7dc24580190042 0x1934260835d000a) (w 0x34009801103ba 0xc323800901c6 0x14b2008c001001e 0x99414685ad0142)) (q (w 0x44015823f04be 0x77400280e308c2 0x3c00186470012 0x15fa002c00d0002) (w 0x9a400080030446 0x1832002c003000a 0x140008003043e 0x6c0d480848003)))))) (q (q (q (q (q (w 0x11c01d816900e2 0x1e41b940038522 0x27408181ad0462 0xa002c00109ea) (w 0x100406882c70626 0x2cc26a8321000a 0x1743004003803a 0x20a002c0010632)) (q (w 0x11b40364009893a 0x2426c8499038a 0x1e3420a40098016 0x12b40fc800903b2) (w 0xef4002800b0416 0x22641ca84e90c0e 0x7c2d980010822 0xd5c00187c3004a))) (q (q (w 0x13d41f88015073a 0x10441a080230166 0x2d431b40058002 0x1c142fc40038006) (w 0x11942148187016a 0x25c25e83bb09aa 0xd5c16281b70682 0x8fc00b400989ea)) (q (w 0x2cc00484b10416 0xfc417d81a30f46 0xd5c1628341097a 0x26274860709ea) (w 0x9f2005c0010c25 0x2a006c4f50766 0xdf42d54005800a 0xc04b84d50012)))) (q (q (q (w 0xe7401180150682 0x182a001c4f506ae 0x185404b84d5016a 0xd041ab80050006) (w 0xe006827d09ea 0xc002c0010b09 0x194a001c0010cde 0x197c00180098002)) (q (w 0xe00086450002 0x2e2fe824d0b5d 0x1c2fd824d0b59 0x432f80030016) (w 0x1e00086708007 0x541ab808b01d9 0x1c2c2800b89ea 0x2400086450002))) (q (q (w 0xc1bf80010c26 0x1612001c0010cbe 0x1e07280010446 0x239c01940038006) (w 0x33c27a8341097a 0x26002801509d2 0x2142005c00b04f9 0x16ac2fc87730a62)) (q (w 0x344064840109aa 0x7740058009017e 0xdf40018005002a 0x194c000864501ca) (w 0x184c000865f0002 0x132001c0070002 0xe00180e50002 0xc13e80010879))))) (q (q (w 0x19c2001c003015a 0x1912002c0010586 0x1e000800309a6 0x41c081e50c69) (w 0x2400385848013 0x432980010006 0x12001c0010ce2 0x19c2001c00306ba)) (w 0xc00080d3087a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h59 h60 h64 h92 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u65 := Z2
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u58 := (R (R (R u60 (R (R (R Z3074 u28 28) u52 52) u59 59) 60) u64 64) u188 188)
  have u44 := (R (R (R u60 (R (R (R Z3077 u28 28) u52 52) u59 59) 60) u64 64) u188 188)
  have u69 := Z3894
  have u108 := (R u44 Z2223 44)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have good : Claims4 f s2696278 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1282,Z2580,(R Z4057 u50 50)⟩,⟨Z400,Z1604,Z2859,(R Z4167 u62 62)⟩,⟨(R Z665 u69 69),(R u101 Z1941 101),Z3262,(R Z665 u69 69)⟩,⟨Z929,(R u60 (R u44 Z2243 44) 60),Z3930,Z929⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1422 92),Z2642,(R Z4082 u42 42)⟩,⟨Z489,Z1752,(R u121 Z2935 121),Z489⟩,⟨Z756,Z2043,Z3395,Z756⟩,⟨(R (R Z1014 u28 28) u52 52),Z2365,Z3960,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z172,Z1527,(R u101 (R u85 Z2736 85) 101),(R Z4114 u42 42)⟩,⟨Z518,Z1800,(R u121 Z3041 121),Z518⟩,⟨Z791,(R u121 Z2093 121),Z3792,Z791⟩,⟨(R u85 Z1111 85),Z2409,Z3998,(R u85 Z1111 85)⟩⟩,⟨⟨Z288,Z1559,Z2811,Z4134⟩,⟨Z558,(R Z1869 u108 108),(R Z3206 u122 122),Z558⟩,⟨Z821,(R u44 Z2177 44),Z3903,Z821⟩,⟨Z1202,Z2431,(R Z4035 u26 26),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1331,(R Z2589 u122 122),Z4066⟩,⟨Z404,(R Z1630 u64 64),(R (R Z2885 u52 52) u64 64),Z404⟩,⟨Z671,(R u101 Z1987 101),Z3294,Z671⟩,⟨Z945,(R u101 Z2313 101),Z3935,Z945⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1432 92),Z2646,Z4096⟩,⟨Z496,Z1756,(R u121 Z2939 121),Z496⟩,⟨Z771,Z2047,Z3575,Z771⟩,⟨(R u85 Z1060 85),Z2369,Z3968,(R u85 Z1060 85)⟩⟩,⟨⟨Z177,Z1536,Z2753,(R Z4119 u42 42)⟩,⟨Z542,Z1810,(R u121 Z3143 121),Z542⟩,⟨Z797,(R u121 Z2106 121),Z3830,Z797⟩,⟨(R u85 Z1157 85),Z2414,Z4010,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1583,Z2840,Z4140⟩,⟨Z565,(R u101 Z1891 101),Z3211,Z565⟩,⟨Z827,(R Z2217 u108 108),Z3914,Z827⟩,⟨Z1218,Z2435,(R Z4040 u26 26),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2594,Z4070⟩,⟨(R u65 Z440 65),(R u92 Z1651 92),Z2899,(R u65 Z440 65)⟩,⟨Z705,(R u101 Z1998 101),Z3305,Z705⟩,⟨Z981,(R u101 Z2322 101),Z3940,Z981⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1481 85),Z2683,Z4104⟩,⟨Z500,Z1761,(R u121 Z2943 121),Z500⟩,⟨Z775,Z2051,Z3617,Z775⟩,⟨(R u85 Z1068 85),Z2373,Z3972,(R u85 Z1068 85)⟩⟩,⟨⟨Z185,Z1542,Z2793,Z4124⟩,⟨Z547,Z1817,Z3187,Z547⟩,⟨Z809,Z2161,Z3881,Z809⟩,⟨(R u85 Z1168 85),Z2418,Z4022,(R u85 Z1168 85)⟩⟩,⟨⟨Z333,Z1595,Z2850,(R (R Z4146 u50 50) u62 62)⟩,⟨(R u92 Z603 92),(R u101 (R Z1904 u69 69) 101),(R (R Z3236 u59 59) u64 64),(R u92 Z603 92)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2221 u108 108),Z3921,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1230,(R Z2483 u108 108),(R Z4045 u26 26),Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u92 Z1377 92),(R (R Z2619 u52 52) u59 59),Z4075⟩,⟨(R u65 Z447 65),(R u101 (R u65 Z1704 65) 101),Z2908,(R u65 Z447 65)⟩,⟨Z720,Z2011,(R Z3315 u124 124),Z720⟩,⟨Z985,Z2358,(R Z3950 u42 42),Z985⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1490 85),Z2692,Z4109⟩,⟨Z504,Z1796,(R u121 Z3037 121),Z504⟩,⟨Z783,Z2055,Z3758,Z783⟩,⟨(R u85 Z1104 85),Z2379,Z3988,(R u85 Z1104 85)⟩⟩,⟨⟨Z193,Z1546,Z2798,Z4129⟩,⟨Z554,Z1850,Z3198,Z554⟩,⟨Z814,(R Z2168 u122 122),Z3895,Z814⟩,⟨Z1182,Z2425,(R Z4026 u50 50),Z1182⟩⟩,⟨⟨Z346,Z1599,Z2854,Z4155⟩,⟨Z648,(R u101 Z1936 101),Z3258,Z648⟩,⟨Z925,(R u60 (R u44 Z2231 44) 60),Z3925,Z925⟩,⟨(R u121 Z1268 121),(R Z2487 u108 108),Z4053,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1325 92),Z2583,Z4060⟩,⟨Z401,Z1606,(R (R Z2880 u52 52) u64 64),Z401⟩,⟨(R Z668 u69 69),Z1957,Z3263,(R Z668 u69 69)⟩,⟨Z930,(R u101 Z2304 101),Z3931,Z930⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1423 92),Z2643,Z4084⟩,⟨Z491,Z1753,(R u121 Z2936 121),Z491⟩,⟨Z757,Z2044,Z3508,Z757⟩,⟨(R (R Z1015 u28 28) u52 52),Z2366,Z3962,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z174,Z1530,(R u101 (R u85 Z2742 85) 101),(R Z4115 u42 42)⟩,⟨Z531,Z1801,(R u121 Z3132 121),Z531⟩,⟨Z793,(R u121 Z2096 121),Z3826,Z793⟩,⟨(R u85 Z1112 85),Z2411,Z4000,(R u85 Z1112 85)⟩⟩,⟨⟨Z291,Z1560,Z2837,Z4136⟩,⟨Z559,(R Z1870 u108 108),(R Z3207 u122 122),Z559⟩,⟨Z822,(R (R Z2196 u41 41) u59 59),(R Z3907 u42 42),Z822⟩,⟨Z1215,Z2432,(R Z4037 u26 26),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1339 u122 122),(R Z2591 u122 122),Z4067⟩,⟨Z405,(R (R Z1631 u28 28) u64 64),Z2886,Z405⟩,⟨Z698,(R u101 Z1995 101),Z3298,Z698⟩,⟨Z972,(R u101 Z2316 101),Z3936,Z972⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1434 92),Z2674,(R Z4100 u62 62)⟩,⟨Z497,Z1757,(R u121 Z2940 121),Z497⟩,⟨Z772,Z2048,Z3579,Z772⟩,⟨(R u85 Z1061 85),Z2370,Z3969,(R u85 Z1061 85)⟩⟩,⟨⟨Z178,Z1537,Z2790,(R Z4120 u42 42)⟩,⟨Z543,Z1811,(R u121 Z3144 121),Z543⟩,⟨Z805,(R u121 Z2109 121),Z3832,Z805⟩,⟨(R u85 Z1159 85),Z2415,(R Z4014 u62 62),(R u85 Z1159 85)⟩⟩,⟨⟨Z300,Z1588,Z2841,(R Z4141 u50 50)⟩,⟨(R u92 Z597 92),(R u101 Z1894 101),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u92 Z597 92)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2218 u108 108),(R Z3916 u62 62),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1221,(R Z2459 u64 64),(R Z4041 u26 26),Z1221⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1366 u28 28) u59 59),(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z4071 u50 50)⟩,⟨(R u65 Z441 65),(R u101 (R u65 Z1692 65) 101),Z2903,(R u65 Z441 65)⟩,⟨Z707,(R u101 Z1999 101),Z3306,Z707⟩,⟨Z982,Z2325,(R Z3944 u26 26),Z982⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1482 85),Z2685,Z4105⟩,⟨Z501,Z1763,(R u121 Z2944 121),Z501⟩,⟨Z777,Z2052,Z3619,Z777⟩,⟨(R u85 Z1069 85),Z2374,(R Z3973 u50 50),(R u85 Z1069 85)⟩⟩,⟨⟨Z187,Z1543,Z2794,(R Z4125 u50 50)⟩,⟨Z548,Z1818,Z3192,Z548⟩,⟨Z810,(R (R Z2164 u108 108) u122 122),Z3883,Z810⟩,⟨(R u85 Z1170 85),Z2420,(R Z4023 u42 42),(R u85 Z1170 85)⟩⟩,⟨⟨Z334,Z1596,Z2851,(R Z4147 u50 50)⟩,⟨(R Z613 u108 108),(R u101 Z1932 101),Z3239,(R Z613 u108 108)⟩,⟨Z883,Z2222,Z3922,Z883⟩,⟨Z1233,(R Z2484 u108 108),(R Z4046 u26 26),Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1384,Z2630,(R Z4077 u62 62)⟩,⟨(R u65 Z450 65),Z1749,Z2909,(R u65 Z450 65)⟩,⟨Z721,Z2030,(R Z3316 u124 124),Z721⟩,⟨Z989,Z2359,Z3951,Z989⟩⟩,⟨⟨Z139,(R u85 Z1493 85),(R Z2695 u124 124),Z4110⟩,⟨Z505,Z1797,(R u121 Z3038 121),Z505⟩,⟨Z785,Z2057,Z3784,Z785⟩,⟨(R u85 Z1107 85),Z2382,Z3992,(R u85 Z1107 85)⟩⟩,⟨⟨Z247,Z1547,Z2802,(R Z4131 u62 62)⟩,⟨Z555,(R Z1865 u108 108),Z3200,Z555⟩,⟨Z816,(R (R Z2169 u108 108) u122 122),Z3896,Z816⟩,⟨Z1199,Z2426,Z4029,Z1199⟩⟩,⟨⟨Z378,Z1600,Z2855,(R Z4159 u62 62)⟩,⟨Z651,(R u101 Z1937 101),Z3259,Z651⟩,⟨Z926,(R u60 (R u44 Z2233 44) 60),Z3927,Z926⟩,⟨(R u121 Z1271 121),(R u121 Z2516 121),(R Z4054 u42 42),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u92 Z1326 92),Z2586,(R Z4063 u62 62)⟩,⟨Z402,(R (R Z1628 u28 28) u64 64),(R (R Z2881 u52 52) u64 64),Z402⟩,⟨(R Z669 u69 69),(R u101 Z1985 101),Z3292,(R Z669 u69 69)⟩,⟨Z932,(R u101 Z2310 101),(R Z3932 u50 50),Z932⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1426 92),Z2644,Z4086⟩,⟨Z492,Z1754,(R u121 Z2937 121),Z492⟩,⟨Z761,Z2045,Z3510,Z761⟩,⟨(R u92 Z1020 92),Z2367,(R Z3964 u26 26),(R u92 Z1020 92)⟩⟩,⟨⟨Z175,Z1532,(R u101 (R u85 Z2745 85) 101),(R (R Z4116 u42 42) u50 50)⟩,⟨Z539,Z1808,(R u121 Z3137 121),Z539⟩,⟨Z794,(R u121 Z2100 121),Z3828,Z794⟩,⟨Z1128,Z2412,(R Z4002 u50 50),Z1128⟩⟩,⟨⟨(R Z294 u69 69),Z1563,Z2838,Z4137⟩,⟨Z560,(R u101 Z1889 101),(R Z3209 u122 122),Z560⟩,⟨Z823,Z2214,Z3908,Z823⟩,⟨Z1216,Z2433,(R Z4038 u26 26),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1341,(R Z2592 u122 122),(R Z4068 u42 42)⟩,⟨(R u65 Z434 65),(R (R Z1632 u28 28) u64 64),Z2887,(R u65 Z434 65)⟩,⟨Z700,(R u101 Z1996 101),Z3300,Z700⟩,⟨Z979,(R u101 Z2317 101),(R Z3938 u62 62),Z979⟩⟩,⟨⟨(R u65 Z118 65),(R (R u92 Z1445 92) u124 124),Z2676,Z4102⟩,⟨Z498,Z1758,(R u121 Z2941 121),Z498⟩,⟨Z773,Z2049,Z3614,Z773⟩,⟨(R u85 Z1062 85),Z2371,(R Z3970 u42 42),(R u85 Z1062 85)⟩⟩,⟨⟨Z180,Z1539,Z2791,(R (R Z4122 u42 42) u62 62)⟩,⟨Z545,Z1813,(R u121 Z3150 121),Z545⟩,⟨Z807,Z2112,Z3861,Z807⟩,⟨(R u85 Z1166 85),Z2416,Z4016,(R u85 Z1166 85)⟩⟩,⟨⟨Z331,Z1591,Z2842,(R Z4143 u50 50)⟩,⟨(R u92 Z599 92),(R u101 Z1895 101),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u92 Z599 92)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2219 u108 108),Z3918,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1222,Z2465,(R (R Z4042 u26 26) u50 50),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u92 Z1372 92),(R (R (R Z2616 u49 49) u52 52) u59 59),Z4072⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1698 65) 101),Z2906,(R u65 Z443 65)⟩,⟨Z718,(R u101 Z2000 101),Z3310,Z718⟩,⟨Z983,Z2329,Z3945,Z983⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1487 85),Z2686,(R Z4106 u50 50)⟩,⟨Z502,Z1765,(R (R u121 Z2945 121) u122 122),Z502⟩,⟨Z780,Z2053,Z3620,Z780⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2375,(R Z3979 u62 62),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z188,Z1544,Z2796,Z4126⟩,⟨Z550,Z1845,Z3193,Z550⟩,⟨Z812,(R (R Z2166 u108 108) u122 122),Z3884,Z812⟩,⟨(R u85 Z1171 85),Z2421,Z4024,(R u85 Z1171 85)⟩⟩,⟨⟨Z335,Z1597,Z2852,Z4149⟩,⟨Z645,(R u101 Z1933 101),Z3251,Z645⟩,⟨Z922,(R u60 (R u44 Z2229 44) 60),(R Z3923 u26 26),Z922⟩,⟨Z1234,Z2485,(R (R Z4048 u26 26) u62 62),Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1393,Z2639,Z4078⟩,⟨Z455,Z1750,Z2910,Z455⟩,⟨Z723,Z2031,Z3339,Z723⟩,⟨(R (R Z1011 u28 28) u52 52),Z2361,Z3952,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z141,Z1496,(R Z2697 u124 124),(R Z4112 u62 62)⟩,⟨Z506,Z1798,(R u121 Z3039 121),Z506⟩,⟨Z787,Z2060,Z3787,Z787⟩,⟨(R u85 Z1108 85),Z2392,Z3994,(R u85 Z1108 85)⟩⟩,⟨⟨Z284,Z1550,Z2803,Z4132⟩,⟨Z556,(R Z1866 u108 108),Z3204,Z556⟩,⟨Z818,Z2170,Z3897,Z818⟩,⟨Z1200,Z2427,(R Z4032 u62 62),Z1200⟩⟩,⟨⟨Z379,Z1601,Z2856,Z4161⟩,⟨Z656,(R u101 Z1938 101),Z3260,Z656⟩,⟨Z927,(R u60 (R u44 Z2240 44) 60),Z3928,Z927⟩,⟨(R u121 Z1274 121),Z2537,Z4055,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u92 Z1328 92),(R Z2588 u122 122),Z4064⟩,⟨Z403,(R (R Z1629 u28 28) u64 64),(R (R Z2884 u52 52) u64 64),Z403⟩,⟨(R Z670 u69 69),(R u101 Z1986 101),Z3293,(R Z670 u69 69)⟩,⟨Z936,(R u101 Z2311 101),Z3933,Z936⟩⟩,⟨⟨Z87,(R u92 Z1431 92),Z2645,(R Z4088 u50 50)⟩,⟨Z495,Z1755,(R u121 Z2938 121),Z495⟩,⟨Z763,Z2046,Z3572,Z763⟩,⟨(R u92 Z1035 92),Z2368,Z3966,(R u92 Z1035 92)⟩⟩,⟨⟨Z176,Z1533,(R u101 (R u85 Z2746 85) 101),(R Z4117 u42 42)⟩,⟨Z541,Z1809,(R u121 Z3138 121),Z541⟩,⟨Z796,(R u121 Z2102 121),Z3829,Z796⟩,⟨(R u85 Z1156 85),Z2413,Z4008,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1572,Z2839,(R Z4139 u62 62)⟩,⟨Z564,(R u101 Z1890 101),(R Z3210 u122 122),Z564⟩,⟨Z824,Z2215,Z3909,Z824⟩,⟨Z1217,Z2434,(R (R Z4039 u26 26) u42 42),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2593 u122 122),Z4069⟩,⟨(R u65 Z437 65),(R u92 Z1644 92),Z2898,(R u65 Z437 65)⟩,⟨Z702,(R u101 Z1997 101),Z3304,Z702⟩,⟨Z980,(R u101 Z2320 101),Z3939,Z980⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1475 85),Z2679,(R Z4103 u42 42)⟩,⟨Z499,Z1760,(R u121 Z2942 121),Z499⟩,⟨Z774,Z2050,Z3616,Z774⟩,⟨(R u85 Z1066 85),Z2372,Z3971,(R u85 Z1066 85)⟩⟩,⟨⟨Z182,Z1541,Z2792,(R Z4123 u42 42)⟩,⟨Z546,Z1814,Z3155,Z546⟩,⟨Z808,Z2152,Z3880,Z808⟩,⟨(R u85 Z1167 85),Z2417,(R Z4017 u26 26),(R u85 Z1167 85)⟩⟩,⟨⟨Z332,Z1592,Z2849,(R Z4144 u50 50)⟩,⟨Z602,(R u101 Z1898 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z602⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2220 u108 108),Z3919,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1224,(R Z2482 u108 108),(R Z4043 u26 26),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1375 92),(R (R (R Z2618 u49 49) u52 52) u59 59),Z4074⟩,⟨(R u65 Z446 65),(R u101 (R u65 Z1703 65) 101),Z2907,(R u65 Z446 65)⟩,⟨Z719,Z2009,(R Z3312 u124 124),Z719⟩,⟨Z984,Z2356,Z3946,Z984⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1488 85),Z2689,Z4107⟩,⟨Z503,Z1773,(R u121 Z3036 121),Z503⟩,⟨Z781,Z2054,Z3724,Z781⟩,⟨(R u85 Z1103 85),Z2377,(R Z3984 u26 26),(R u85 Z1103 85)⟩⟩,⟨⟨Z192,Z1545,Z2797,Z4128⟩,⟨Z551,Z1848,Z3194,Z551⟩,⟨Z813,(R (R Z2167 u108 108) u122 122),Z3886,Z813⟩,⟨Z1180,Z2424,Z4025,Z1180⟩⟩,⟨⟨Z344,Z1598,Z2853,(R Z4152 u62 62)⟩,⟨Z647,(R u101 Z1934 101),Z3252,Z647⟩,⟨Z924,(R u44 Z2230 44),Z3924,Z924⟩,⟨(R u121 Z1265 121),(R Z2486 u108 108),(R Z4049 u26 26),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1421 92),Z2641,Z4080⟩,⟨Z488,Z1751,Z2911,Z488⟩,⟨Z751,Z2042,Z3394,Z751⟩,⟨(R (R Z1013 u28 28) u52 52),Z2362,(R Z3959 u62 62),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z160,Z1500,(R Z2698 u124 124),Z4113⟩,⟨Z512,Z1799,(R u121 Z3040 121),Z512⟩,⟨Z789,Z2061,Z3789,Z789⟩,⟨(R u85 Z1109 85),Z2401,(R Z3996 u42 42),(R u85 Z1109 85)⟩⟩,⟨⟨Z287,Z1553,Z2806,(R Z4133 u50 50)⟩,⟨Z557,(R Z1868 u108 108),(R Z3205 u122 122),Z557⟩,⟨Z819,(R u44 Z2175 44),(R Z3901 u26 26),Z819⟩,⟨Z1201,Z2428,(R Z4034 u26 26),Z1201⟩⟩,⟨⟨Z395,Z1602,Z2858,(R Z4163 u62 62)⟩,⟨Z657,(R u101 Z1939 101),Z3261,Z657⟩,⟨Z928,(R u60 (R u44 Z2242 44) 60),(R Z3929 u42 42),Z928⟩,⟨(R u121 Z1277 121),Z2579,Z4056,(R u121 Z1277 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
