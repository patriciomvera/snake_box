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
private def s2755658 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 86871082516496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 9445602264933595480224) (lf 123710025212113)) (node (node (lf 112709673787525) (lf 14362591262) (lf 112709673787525) (lf 112709673787525)) (lf 4094042157) (lf 12175328519692063703106) (lf 1925347)) (node (node (lf 7822230218758660702340) (lf 125356405981236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 14430150867) (lf 16443547829)) (node (node (lf 122608365592719) (lf 123159530176596) (lf 122608365592719) (lf 122608365592719)) (lf 139101174472891) (lf 16846151899) (lf 3522841))) (node (node (node (lf 11074117765) (lf 17046831120) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 125908377215173) (lf 9445746397715736690848)) (node (node (lf 113811198713999) (lf 12886237248) (lf 113811198713999) (lf 113811198713999)) (lf 16040468655) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 119307817394313) (lf 1491051) (lf 119307817394313) (lf 119307817394313)) (lf 104465954169010) (lf 121510599237781) (lf 139105067180253)) (node (node (lf 53330676293663) (lf 125359358771296) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401697948) (lf 139103053766869) (lf 3408193))) (node (node (node (lf 891803995215036551) (lf 15436283928) (lf 891803995215036551) (lf 891803995215036551)) (lf 101716168335525) (lf 113812943986823) (lf 8707908163813707907236)) (node (node (lf 10403094675) (lf 1925155) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 16040714383) (lf 9372022478413690945710)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 118761685926086) (lf 1153061709118554334)) (node (node (lf 106113677910169) (lf 16108052592) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309471) (lf 9298167940976811278492) (lf 3473749))) (node (node (node (lf 110510650499205) (lf 116558702215196) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123428) (lf 12101460473106039078920) (lf 128108608659657)) (node (node (lf 99516339626131) (lf 123156577386536) (lf 99516339626131) (lf 99516339626131)) (lf 8855234388183685070992) (lf 123709085556937) (lf 9445818463007429755056)) (node (node (lf 103914386186389) (lf 16107724912) (lf 103914386186389) (lf 103914386186389)) (lf 12819325083) (lf 119311441764505) (lf 1157564759124345024)) (node (lf 8264866511433774596240) (lf 106115691421873) (lf 122610245099679) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 565315) (lf 123710025113761)) (node (node (lf 95118293049477) (lf 10604077086) (lf 95118293049477) (lf 95118293049477)) (lf 11879686285) (lf 1925325) (lf 68727060930605)) (node (node (lf 17044108140551) (lf 131953475846196) (lf 17044108140551) (lf 17044108140551)) (lf 101716973625493) (lf 14430134419) (lf 16980599003)) (node (node (lf 8191210140627843104910) (lf 15772319828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557138605) (lf 9224371956933029675162) (lf 3408169))) (node (node (node (lf 13221798021) (lf 10939990040) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 117111747289221) (lf 1876069)) (node (node (lf 927837190414786694) (lf 13422362659) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 14832738445) (lf 140203907735783)) (node (node (lf 972878685320454292) (lf 2080950) (lf 972878685320454292) (lf 972878685320454292)) (lf 1515577) (lf 9003002018649834406084) (lf 9445872513900345131196)) (node (node (lf 35736342732817) (lf 131956428636256) (lf 35736342732817) (lf 35736342732817)) (lf 1564735) (lf 139103322218709) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 138548666662936) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 127008023109831) (lf 128108608643239)) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 62127843418185) (lf 141303419363565)) (node (node (lf 837756402579759250) (lf 14227767363) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 53332287332425) (lf 1148555359906676926)) (node (node (lf 123708011454623) (lf 138554572243056) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833775) (lf 53332690034719) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 119311039013063) (lf 128108608430249)) (node (node (lf 99516339658901) (lf 15771959336) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 123709085556881) (lf 2007219)) (node (node (lf 8117288054694580748428) (lf 2080963) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029082) (lf 123709622493385) (lf 3227907)) (node (lf 319523) (lf 106115691323553) (lf 140202699579551) (lf 3539313)))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (lf 8412526037914533249156) (lf 1728707) (lf 123709890961569)) (node (node (lf 918828891648401540) (lf 17046945822) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 1794243) (lf 139104396091597)) (node (node (lf 84628054252200188107210772) (lf 1491011) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9002857885867424759972) (lf 51133264076821) (lf 16846119099)) (node (node (lf 18144022470681) (lf 15034138720) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472877) (lf 68725987057749) (lf 3195179))) (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 7822338331541218279556) (lf 1603340847750348836)) (node (node (lf 114910844559497) (lf 1753123) (lf 114910844559497) (lf 114910844559497)) (lf 1450033) (lf 14966989007) (lf 140203907735727)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 9003002017000365523092) (lf 9445872510601273245884)) (node (node (lf 53328528744465) (lf 15772450916) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405471) (lf 139103322218653) (lf 3424585))) (node (node (node (lf 84122371432583) (lf 10940022812) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289445) (lf 8486466157489772093634) (lf 131407143526599)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 62127843385361) (lf 132507057856721)) (node (node (lf 981886983952621714) (lf 15033172035) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288604825) (lf 48933972287513) (lf 141304358904033)) (node (lf 106113677893777) (lf 9371810785588751483038) (lf 123710025195679) (lf 3514795))) (node (node (node (lf 6198790635083801870468) (lf 92369580261406) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532077) (lf 119310502109321) (lf 132506789159081)) (node (node (lf 117110136316053) (lf 12215287860) (lf 117110136316053) (lf 117110136316053)) (lf 6863008549520194945170) (lf 132505178546321) (lf 1859795)) (node (node (lf 8117414157133615890572) (lf 125357748158536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221977645) (lf 1008925627905638600) (lf 3449251)) (node (lf 1859747) (lf 106115557171361) (lf 9371950412022486253726) (lf 3391869)))) (node (node (node (node (lf 10000343173) (lf 125353990062096) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 55531042021381) (lf 9445746397716005191888)) (node (node (lf 87420906365063) (lf 12080930868) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 14027432133) (lf 139104127590573)) (node (node (lf 119307817394325) (lf 1753270) (lf 119307817394325) (lf 119307817394325)) (lf 9002857885867424645268) (lf 12544200349672429617172) (lf 208915598770236)) (node (node (lf 35736342749209) (lf 1925334) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 68725718556701) (lf 3424565))) (node (node (node (lf 13355786375) (lf 116558433779736) (lf 13355786375) (lf 13355786375)) (lf 10920724715757726105608) (lf 1630279) (lf 128108474179749)) (node (node (lf 7674638256168252850316) (lf 15301640227) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446953) (lf 16040714439) (lf 131407143362735)) (node (node (lf 102815008792731) (lf 15436611648) (lf 102815008792731) (lf 102815008792731)) (lf 4362543145) (lf 122610110881991) (lf 140204578824415)) (node (node (lf 88521357631633) (lf 1925350) (lf 88521357631633) (lf 88521357631633)) (lf 140200686117047) (lf 139103053652125) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 105563585773596) (lf 110511187370119) (lf 110511187370119)) (lf 128105521225897) (lf 1646665) (lf 1044962122311188646)) (node (node (lf 46732801187861) (lf 13087604776) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 114912858284177) (lf 9445818464107210014896)) (node (node (lf 51131384569869) (lf 1884227) (lf 51131384569869) (lf 51131384569869)) (lf 12819341499) (lf 6510288921) (lf 141304224686273)) (node (lf 123705863905425) (lf 11806208975238779568160) (lf 140202833862863) (lf 3457381))) (node (node (node (lf 7379454317793767399558) (lf 10603749406) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1925295) (lf 8560226109437932765320) (lf 1080992019110232232)) (node (node (lf 117110136283269) (lf 109963242962996) (lf 117110136283269) (lf 117110136283269)) (lf 31339638464533) (lf 8855378520966094717072) (lf 16980549861)) (node (node (lf 105014166282395) (lf 131954818023496) (lf 105014166282395) (lf 105014166282395)) (lf 68723839311901) (lf 14832853203) (lf 3522833)) (node (lf 95119098552453) (lf 106115288670369) (lf 12986944728738600517664) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 9445602264933327044768) (lf 123710025212065)) (node (node (lf 95118293082253) (lf 123155906297886) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 1695949) (lf 2056427)) (node (node (lf 7822230220957683957892) (lf 15436513332) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608667668) (lf 14698586323) (lf 16443416757)) (node (node (lf 855771900802187406) (lf 125358553464916) (lf 855771900802187406) (lf 855771900802187406)) (lf 103916399665309) (lf 14967070875) (lf 3490077))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 117111478853765) (lf 9445746396616225063072)) (node (node (lf 96217938911367) (lf 1597475) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 119309428072601) (lf 1925302) (lf 119309428072601) (lf 119309428072601)) (lf 101167352135846) (lf 119311307415701) (lf 139105067180221)) (node (node (lf 18143888220177) (lf 15436873824) (lf 18143888220177) (lf 18143888220177)) (lf 9298023808194401632412) (lf 121510733455517) (lf 3440961))) (node (node (node (lf 1122313) (lf 10201423896) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 127008023060679) (lf 9003056068993060733092)) (node (node (lf 12013707411) (lf 1925283) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 1712209) (lf 1974385)) (node (node (lf 120407194820755) (lf 17047224384) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974297) (lf 122060287959238) (lf 1153061709118554302)) (node (node (lf 123705863954585) (lf 16913358972) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866551) (lf 9298154428528259072156) (lf 3490133))) (node (node (node (lf 92919001325701) (lf 14362574876) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 119310502125765) (lf 128108608659625)) (node (node (lf 117108525670547) (lf 125355600674856) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497320592) (lf 132505178579145) (lf 2056437)) (node (node (lf 121506572230797) (lf 16912449603) (lf 121506572230797) (lf 121506572230797)) (lf 16845889723) (lf 123709622509769) (lf 1157564759124213952)) (node (lf 8265006124671624773776) (lf 106115691421857) (lf 140202699612319) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 12214992912) (lf 1204359) (lf 1204359)) (lf 6641602578041397330052) (lf 581699) (lf 141302345490593)) (node (node (lf 112710479093893) (lf 15771877406) (lf 112710479093893) (lf 112710479093893)) (lf 15906250925) (lf 1695939) (lf 139104396091621)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 134702591025301) (lf 14698569875) (lf 16980598971)) (node (node (lf 999903581619609742) (lf 131955623329876) (lf 999903581619609742) (lf 999903581619609742)) (lf 106115557138589) (lf 1810525) (lf 3424553))) (node (node (node (lf 7231862348606289805445) (lf 92369177608216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6715398561535624495238) (lf 125907840311429) (lf 195720318328900)) (node (node (lf 927837191354318991) (lf 13423108168) (lf 927837191354318991) (lf 927837191354318991)) (lf 16040583343) (lf 15906480269) (lf 132507192058063)) (node (node (lf 972878684850651272) (lf 12885450816) (lf 972878684850651272) (lf 972878684850651272)) (lf 35737953542185) (lf 8117540287063797563540) (lf 9445872513900345000124)) (node (node (lf 53328528777233) (lf 138553498501216) (lf 53328528777233) (lf 53328528777233)) (lf 35738356244511) (lf 123709890928797) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 17046896664) (lf 40133852274697) (lf 40133852274697)) (lf 101716168335497) (lf 118211393151111) (lf 131407277777095)) (node (node (lf 945853788618653843) (lf 16912769148) (lf 945853788618653843) (lf 945853788618653843)) (lf 106114751766697) (lf 62128917192781) (lf 132507192107217)) (node (node (lf 981871590655615122) (lf 14228676692) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 6510288981) (lf 141304359002353)) (node (node (lf 88521223381137) (lf 17047617648) (lf 88521223381137) (lf 88521223381137)) (lf 140200551833759) (lf 53332689936415) (lf 3440993))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318609442) (lf 114912455614601) (lf 132506789388489)) (node (node (lf 117108525703317) (lf 131952670539816) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 132505178579089) (lf 2056419)) (node (node (lf 8117414157133615939732) (lf 116561655005256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 123709622493337) (lf 3252619)) (node (lf 1351843) (lf 141300197744817) (lf 140202699514015) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 109960827043856) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 1859779) (lf 141302345474257)) (node (node (lf 918828892453732493) (lf 11274616867) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906349229) (lf 1925339) (lf 139104396091565)) (node (node (lf 84628054252196339615170568) (lf 1597622) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9002857885867424759956) (lf 1531274456747122756) (lf 9372081034554964132026)) (node (node (lf 18144022470673) (lf 15302574180) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472861) (lf 53332555767837) (lf 3244331))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (lf 31339370061861) (lf 8412634141899923931268) (lf 130307766132963)) (node (node (lf 6493974569610265067656) (lf 1753251) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 16040730831) (lf 132507191861423)) (node (node (lf 32437673631771) (lf 14362869824) (lf 32437673631771) (lf 32437673631771)) (lf 3825639465) (lf 9003002018649834291348) (lf 141304358887647)) (node (node (lf 53330676293657) (lf 131956697071716) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 139103053717709) (lf 3457353))) (node (node (node (lf 92918464454791) (lf 92369446043676) (lf 92918464454791) (lf 92918464454791)) (lf 101716168319113) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 46731190542357) (lf 12215189544) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 62128917192721) (lf 141303419314353)) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (lf 864792845495992488) (lf 5973385241) (lf 141304358904001)) (node (lf 123705863938193) (lf 9371806279240076607646) (lf 123710025162959) (lf 3539297))) (node (node (node (lf 7379382255801213173892) (lf 98966650126366) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1925293) (lf 128106595131529) (lf 1080992019110461640)) (node (node (lf 99516339626117) (lf 105565196386356) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 132506252353681) (lf 1859763)) (node (node (lf 1302559) (lf 15436677192) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 977398781112287384) (lf 3514795)) (node (lf 1351717) (lf 106115557105825) (lf 1843297) (lf 3416479)))) (node (node (node (node (lf 11074084997) (lf 15436218384) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 117111747322053) (lf 8302034753247350751392)) (node (node (lf 96216999387271) (lf 1490979) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 14832771277) (lf 130307497500845)) (node (node (lf 101715094446217) (lf 15033876576) (lf 101715094446217) (lf 101715094446217)) (lf 101717107957927) (lf 119311307530389) (lf 208915598639164)) (node (node (lf 53328528793625) (lf 16107880560) (lf 53328528793625) (lf 53328528793625)) (lf 139100905906333) (lf 123709890978005) (lf 3473717))) (node (node (node (lf 11208351879) (lf 14362542104) (lf 11208351879) (lf 11208351879)) (lf 10920724719606218145800) (lf 1468216364241534982) (lf 130307497435301)) (node (node (lf 7674638256168252850312) (lf 15302156388) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 13893165199) (lf 140203773255855)) (node (node (lf 120407194837147) (lf 12885778496) (lf 120407194837147) (lf 120407194837147)) (lf 4362543129) (lf 122609976631495) (lf 140204578824383)) (node (node (lf 106113677910173) (lf 16108011632) (lf 106113677910173) (lf 106113677910173)) (lf 106115691307167) (lf 9298167940976811344076) (lf 3293515))) (node (node (node (lf 110512261111943) (lf 10469531676) (lf 110512261111943) (lf 110512261111943)) (lf 128104984289417) (lf 12101460473106039095364) (lf 1071984270166769830)) (node (node (lf 86321931657363) (lf 109962437656616) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 132506252353743) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736280084) (lf 1884355) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107379) (lf 5973286937) (lf 141304224555201)) (node (lf 123708011454617) (lf 11806208975238511067168) (lf 123710025097375) (lf 3506533))) (node (node (node (lf 7379454317793767399556) (lf 13087522846) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1532067) (lf 8560262138234951729288) (lf 1080992018976014504)) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674337476644) (lf 8855446076609906966672) (lf 16980549845)) (node (node (lf 122606352326811) (lf 138551887888456) (lf 122606352326811) (lf 122606352326811)) (lf 68723570810909) (lf 16846135515) (lf 3408153)) (node (lf 125905692598437) (lf 7121298999747529801888) (lf 12986944728738600452128) (lf 3539325))))) (node (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 9445602263833815416992) (lf 141302345490649)) (node (node (lf 112710479126669) (lf 125354929586206) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 1679555) (lf 1941613)) (node (node (lf 7822230220957885309060) (lf 12080472116) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916265447589) (lf 14295916691) (lf 720952)) (node (node (lf 999887088878043278) (lf 15436775508) (lf 999887088878043278) (lf 999887088878043278)) (lf 139100906021045) (lf 14698569883) (lf 3522847))) (node (node (node (lf 11074183301) (lf 86871619387416) (lf 11074183301) (lf 11074183301)) (lf 100617059360903) (lf 125907571875973) (lf 15504023779)) (node (node (lf 113810124955783) (lf 1335363) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 828750302635262088) (lf 16107618416) (lf 828750302635262088) (lf 828750302635262088)) (lf 104465954168998) (lf 134705007206597) (lf 141304224522429)) (node (node (lf 35736342732825) (lf 15033262176) (lf 35736342732825) (lf 35736342732825)) (lf 9298010295745849426076) (lf 139103053766813) (lf 3473729))) (node (node (node (lf 22541666164743) (lf 15771828248) (lf 22541666164743) (lf 22541666164743)) (lf 128104447402149) (lf 118210990497927) (lf 9003074083391570215076)) (node (node (lf 14161191059) (lf 16107044899) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 62127843434569) (lf 1657386792661942320)) (node (node (lf 120409073901723) (lf 13422362691) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 122060220809414) (lf 1153061709118423230)) (node (node (lf 106113677910161) (lf 2080875) (lf 106113677910161) (lf 106113677910161)) (lf 140200551866527) (lf 9298167940976408625308) (lf 3539285))) (node (node (node (lf 110511187370117) (lf 123155772080156) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 128106595147973) (lf 132506789404873)) (node (node (lf 117110136283283) (lf 15436415016) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 114912724066449) (lf 2007267)) (node (node (lf 121506572181645) (lf 16913031292) (lf 121506572181645) (lf 121506572181645)) (lf 12550824091) (lf 123709622509721) (lf 1157564758318907584)) (node (lf 1335331) (lf 141300197744829) (lf 140202699579599) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 105562780467216) (lf 1335431) (lf 1335431)) (lf 8412526040113757855906) (lf 1614019) (lf 123709890961617)) (node (node (lf 112711552835717) (lf 131951999451166) (lf 112711552835717) (lf 112711552835717)) (lf 12684992677) (lf 1794255) (lf 132507057823949)) (node (node (lf 31338296188949) (lf 17047126068) (lf 31338296188949) (lf 31338296188949)) (lf 103915996881045) (lf 8043744303020015894674) (lf 17114816731)) (node (node (lf 999903581552459918) (lf 138552693194836) (lf 999903581552459918) (lf 999903581552459918)) (lf 139101174472885) (lf 68725987057755) (lf 3457321))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 125908377182341) (lf 195720318328868)) (node (node (lf 927837191354310790) (lf 14227767331) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452239) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 972878685320454280) (lf 13087801408) (lf 972878685320454280) (lf 972878685320454280)) (lf 35737953542169) (lf 9003002018649834406036) (lf 9445872513899808129212)) (node (node (lf 53330676293661) (lf 17047486560) (lf 53330676293661) (lf 53330676293661)) (lf 35738356146207) (lf 139103322218701) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 86871887822876) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222821) (lf 127007486173319) (lf 131407277777063)) (node (node (lf 1220629) (lf 2080803) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 62128917192777) (lf 132507192107185)) (node (node (lf 981886983952629915) (lf 1753155) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 53332287332377) (lf 141304359002337)) (node (node (lf 106113677893785) (lf 17047715964) (lf 106113677893785) (lf 106113677893785)) (lf 140200551768223) (lf 123710025195735) (lf 3473761))) (node (node (node (lf 110512261177481) (lf 17046929436) (lf 110512261177481) (lf 110512261177481)) (lf 1433773) (lf 128106595147913) (lf 132506789388457)) (node (node (lf 99516071190661) (lf 138549740404776) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 132506252353737) (lf 2056403)) (node (node (lf 8117414157133615939724) (lf 14362935368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222026805) (lf 119311307448473) (lf 3293443)) (node (lf 1368227) (lf 141300197744801) (lf 8265145767599913156766) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 14362476560) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1613893) (lf 141302345441489)) (node (node (lf 918828892453707908) (lf 11275624488) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 84628054252200188107210760) (lf 13423263816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9002839869819446395028) (lf 1531274456747122708) (lf 2072701)) (node (node (lf 35736342749213) (lf 1884374) (lf 35736342749213) (lf 35736342749213)) (lf 103915996946589) (lf 68725987057741) (lf 3309867))) (node (node (node (lf 9597689991) (lf 13087473688) (lf 9597689991) (lf 9597689991)) (lf 31338833158153) (lf 8412670170696942895236) (lf 130307497681093)) (node (node (lf 7674566190327676371080) (lf 15033172003) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446957) (lf 14027448463) (lf 140203773452495)) (node (node (lf 50029859676187) (lf 123158187999296) (lf 50029859676187) (lf 50029859676187)) (lf 3825639449) (lf 122610110882003) (lf 141304358887615)) (node (node (lf 53330676293649) (lf 17047519332) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372719) (lf 121510330736797) (lf 3490121))) (node (node (node (lf 110510650499207) (lf 98966515908636) (lf 110510650499207) (lf 110510650499207)) (lf 128105521160357) (lf 8486430125394151096454) (lf 1071984270166999238)) (node (node (lf 46730922074117) (lf 105564391079976) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833297) (lf 123709085573321) (lf 141303419117745)) (node (node (lf 33537050976269) (lf 15301640259) (lf 33537050976269) (lf 33537050976269)) (lf 864792845495894168) (lf 6510288969) (lf 141304358772929)) (node (lf 123708011454621) (lf 1581121) (lf 140202833862871) (lf 3391845))) (node (node (node (lf 7379454313395251101828) (lf 12215107614) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433763) (lf 8560262142083443769540) (lf 1080992019110461608)) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (lf 33538930286629) (lf 8855446076609906966728) (lf 1728691)) (node (node (lf 86441664369572614550798358) (lf 13422649416) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311925) (lf 1008925627771322520) (lf 3547567)) (node (lf 55528894308389) (lf 141300197728433) (lf 53332555800657) (lf 3441021)))) (node (node (node (node (lf 13221568645) (lf 131951059927056) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 125907840344261) (lf 9445746397716005191840)) (node (node (lf 96217938927759) (lf 1491107) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 15906513101) (lf 139104127393965)) (node (node (lf 119307280490633) (lf 15302312036) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091751) (lf 117112149942421) (lf 1711436585126035516)) (node (node (lf 35736342749201) (lf 16913186940) (lf 35736342749201) (lf 35736342749201)) (lf 7084401006900703232156) (lf 139103322218715) (lf 3506485))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 10920724719606218129416) (lf 118211393167559) (lf 9003074085041039229124)) (node (node (lf 7674638256168252833928) (lf 1884195) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 102814874558611) (lf 15772155968) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 999917878962176198) (lf 140204578693311)) (node (node (lf 123705863954589) (lf 16913318012) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117039) (lf 8265136760400524181660) (lf 3391829))) (node (node (node (lf 84122371432581) (lf 13087506460) (lf 84122371432581) (lf 84122371432581)) (lf 128105521160329) (lf 12101460469257547055112) (lf 1071983720075411622)) (node (node (lf 99516071190675) (lf 116559507521576) (lf 99516071190675) (lf 99516071190675)) (lf 7084346957107568115856) (lf 123709085573265) (lf 9445818464107209818288)) (node (node (lf 88521223397525) (lf 1925187) (lf 88521223397525) (lf 88521223397525)) (lf 12685107355) (lf 123709622509781) (lf 141303419248833)) (node (lf 123708011454609) (lf 11806208974138999439392) (lf 140202833862815) (lf 3539301))) (node (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430754) (lf 8560262142083443769480) (lf 1941739)) (node (node (lf 7822122132367603810436) (lf 14362771508) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674337476628) (lf 8855446076609906933904) (lf 16980549813)) (node (node (lf 122608365609119) (lf 17047289928) (lf 122608365609119) (lf 122608365609119)) (lf 106115557187765) (lf 14832853147) (lf 3424537)) (node (lf 99517145063557) (lf 9445602264933595545776) (lf 12986944728738332016672) (lf 83572547584016))))) (node (node (node (node (node (lf 1335429) (lf 92368640737296) (lf 1335429) (lf 1335429)) (lf 125905692565637) (lf 1597507) (lf 123710025179297)) (node (node (lf 112711552868493) (lf 15436333086) (lf 112711552868493) (lf 112711552868493)) (lf 12685025453) (lf 1794253) (lf 68727060930661)) (node (node (lf 17044108140563) (lf 15772057652) (lf 17044108140563) (lf 17044108140563)) (lf 103916265447573) (lf 14698602707) (lf 17114833147)) (node (node (lf 999903581619609754) (lf 14227955796) (lf 999903581619609754) (lf 999903581619609754)) (lf 139100906021021) (lf 16846119067) (lf 3211559))) (node (node (node (lf 13221666949) (lf 10200834072) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 125908377247941) (lf 8634112179769926238370)) (node (node (lf 113811198697607) (lf 1597603) (lf 113811198697607) (lf 113811198697607)) (lf 16040452263) (lf 15906611405) (lf 1957999)) (node (node (lf 972865490711117960) (lf 16912924796) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465887019174) (lf 134704470204565) (lf 9445872513900345131228)) (node (node (lf 53328528777241) (lf 15772418144) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808193998979228) (lf 123709890928845) (lf 3522881))) (node (node (node (lf 22541666164741) (lf 131951596797976) (lf 22541666164741) (lf 22541666164741)) (lf 97318121824393) (lf 127007083520135) (lf 9003074085041038983332)) (node (node (lf 12013756563) (lf 16107462768) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 62128917192783) (lf 1657386792527724592)) (node (node (lf 120409073868947) (lf 13423370312) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 1777753) (lf 1153061708313116862)) (node (node (lf 123705863954577) (lf 2081003) (lf 123705863954577) (lf 123705863954577)) (lf 105015642808479) (lf 1826911) (lf 3318163))) (node (node (node (lf 110512261111941) (lf 15436316700) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123400) (lf 110514274869385) (lf 132506789404841)) (node (node (lf 86321931657349) (lf 11275165736) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 132506252353741) (lf 2007251)) (node (node (lf 6936696433977169445004) (lf 2080835) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16845856923) (lf 119311441666201) (lf 1157563658807279808)) (node (lf 303139) (lf 106115691389089) (lf 122609976598687) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 8412490009117514285188) (lf 1630403) (lf 141302345474265)) (node (node (lf 774704907479523460) (lf 138549069316126) (lf 774704907479523460) (lf 774704907479523460)) (lf 11611185293) (lf 1925327) (lf 132507057823917)) (node (node (lf 31337759285257) (lf 12886392896) (lf 31337759285257) (lf 31337759285257)) (lf 6936804533563976614036) (lf 1744981) (lf 17114816699)) (node (node (lf 1318945) (lf 17047388244) (lf 1318945) (lf 1318945)) (lf 106115557073053) (lf 68725718605909) (lf 3522857))) (node (node (node (lf 2617319431) (lf 12215058456) (lf 2617319431) (lf 2617319431)) (lf 8486322024707295297670) (lf 8412670172896167502018) (lf 195719848296484)) (node (node (lf 82209907429036952849055752) (lf 14228414548) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8781505959783715618958) (lf 14027448519) (lf 140203907735759)) (node (node (lf 7969822190145161560200) (lf 109964048269376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362543157) (lf 9002984002601856041108) (lf 9335178535360133824700)) (node (node (lf 35736342700049) (lf 15436906596) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 123709890863261) (lf 3408201))) (node (node (node (lf 40134926082057) (lf 10469269532) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 127008023044231) (lf 128108608413863)) (node (node (lf 46730922074131) (lf 2080931) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 53331750363153) (lf 141303419363537)) (node (node (lf 981886983818403986) (lf 1753283) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973658265) (lf 5973385289) (lf 141304359002305)) (node (lf 123705863938201) (lf 7084410014100092207262) (lf 140202833862875) (lf 3490145))) (node (node (node (lf 110512261243017) (lf 10940039198) (lf 110512261243017) (lf 110512261243017)) (lf 1417379) (lf 119311039013061) (lf 128108474212521)) (node (node (lf 117108257235077) (lf 17047027752) (lf 117108257235077) (lf 117108257235077)) (lf 12550824083) (lf 123709085524113) (lf 2056371)) (node (node (lf 8117414155484147122316) (lf 123158724870216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311931) (lf 123709622395033) (lf 3416479)) (node (lf 1466531) (lf 106115557171377) (lf 9371954918371161129118) (lf 3219847)))) (node (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (lf 1324083581831888902) (lf 55531042054213) (lf 141302345441441)) (node (node (lf 25840603766799) (lf 12080021539) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488437388) (lf 1679437) (lf 139104127590605)) (node (node (lf 84628054252200188107194376) (lf 14228570196) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9002857884217955877012) (lf 1531272257522401300) (lf 208915598770268)) (node (node (lf 53328528793629) (lf 1753195) (lf 53328528793629) (lf 53328528793629)) (lf 139100905971885) (lf 68725987057693) (lf 3391797))) (node (node (node (lf 11208302727) (lf 109961363914776) (lf 11208302727) (lf 11208302727)) (lf 10920724719606218145828) (lf 8412670172895966150788) (lf 130307497681061)) (node (node (lf 7674638247921714299016) (lf 15033720928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 14966972615) (lf 140203773452463)) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (lf 35737953443865) (lf 119311441748167) (lf 141304358756543)) (node (node (lf 88521357631641) (lf 1884267) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372703) (lf 139103053717661) (lf 3195211))) (node (node (node (lf 92919001325703) (lf 12215091228) (lf 92919001325703) (lf 92919001325703)) (lf 128104447385737) (lf 8486466157489704943750) (lf 1071984270166999206)) (node (node (lf 46732801155093) (lf 11274838056) (lf 46732801155093) (lf 46732801155093)) (lf 106114751733905) (lf 132505178595529) (lf 9445818464107210014928)) (node (node (lf 51129237020685) (lf 15302418532) (lf 51129237020685) (lf 51129237020685)) (lf 864792845361676440) (lf 53332287234073) (lf 141304224686305)) (node (lf 106113677861009) (lf 11806208975238779568176) (lf 123710025162911) (lf 3424613))) (node (node (node (lf 7379454317793297612932) (lf 105563719991326) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1532079) (lf 7969930299079227113608) (lf 1049465172316979368)) (node (node (lf 117110136348821) (lf 13087703092) (lf 117110136348821) (lf 117110136348821)) (lf 33538930286613) (lf 8265082710607389065360) (lf 1126034062429536434)) (node (node (lf 86441664369572614550798350) (lf 15772221512) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723839311917) (lf 14967087323) (lf 3457297)) (node (lf 99517413531813) (lf 141300197728417) (lf 12986944728738600517712) (lf 3473789)))) (node (node (node (node (lf 10000375941) (lf 138548129792016) (lf 10000375941) (lf 10000375941)) (lf 100616656707719) (lf 112713432342661) (lf 9445746397716005126304)) (node (node (lf 113810124972175) (lf 12885426211) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 14027432077) (lf 9298240007368016167084)) (node (node (lf 101715631349897) (lf 1884342) (lf 101715631349897) (lf 101715631349897)) (lf 855785096552530086) (lf 121510599237829) (lf 1711436585126035516)) (node (node (lf 53328528793617) (lf 2080982) (lf 53328528793617) (lf 53328528793617)) (lf 9298023808194401697964) (lf 123709890977949) (lf 3522869))) (node (node (node (lf 13356032135) (lf 125354526933016) (lf 13356032135) (lf 13356032135)) (lf 97318121824421) (lf 127007486189767) (lf 9003074085041039229092)) (node (node (lf 1204243) (lf 1884323) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 14966972559) (lf 9372026984762365821102)) (node (node (lf 120407060603027) (lf 131954281152576) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 122060287959250) (lf 140203773386943)) (node (node (lf 88521357598865) (lf 2080998) (lf 88521357598865) (lf 88521357598865)) (lf 140200686117023) (lf 9298167940976811344028) (lf 3424597))) (node (node (node (lf 92918464454789) (lf 109961632350236) (lf 92918464454789) (lf 92918464454789)) (lf 6789194545579406164104) (lf 12101460473106039095304) (lf 132506789404901)) (node (node (lf 117108257235091) (lf 14362673192) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497320616) (lf 132505178595473) (lf 9445818464106941382832)) (node (node (lf 103914654638235) (lf 1925315) (lf 103914654638235) (lf 103914654638235)) (lf 16845873339) (lf 119311441764553) (lf 1157564759124345056)) (node (lf 7084274890716363292816) (lf 106115691421881) (lf 140202699612375) (lf 3408241))) (node (node (node (lf 95117487743109) (lf 116558836432926) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 8560262142083443753096) (lf 1958123)) (node (node (lf 7822230220957885309074) (lf 123157382692916) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387139475112755220) (lf 8855446076609772716176) (lf 16443547861)) (node (node (lf 122606218076303) (lf 14363033684) (lf 122606218076303) (lf 122606218076303)) (lf 106115557187741) (lf 14967070931) (lf 3473689)) (node (lf 125906229469349) (lf 9445602264933595545760) (lf 12986944727638820388896) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25aa4e7c33911a5 0x26424e8c5550a96 0x524e9c97f0a96 0xc9a4eac05100ba) (w 0x1ba418c49d78dea 0x80c1ca830f861e 0xb9419049d981e6 0xa34147816693b7)) (q (w 0x1dc43fa871693bb 0x1a1c20b86310fae 0xecc1de827c8c63 0x16403280148ee3) (w 0x1f563f987d493bf 0x1cb24f0c4a50121 0xc4a396c7310dc6 0x179429e4731869a))) (q (q (w 0x27963f987f093c7 0xa9c19349e78f92 0xe6c13e83c90e86 0x191a4f4c72d070e) (w 0x2a2320c6410dca 0x1bcc32b4647855a 0x27b6376874093d7 0x14b434580270865)) (q (w 0x1bec38487270a52 0x3040a449ef8a06 0xd740a8415d82ba 0x14aa4f8c16902e2) (w 0x14b2295c5330dce 0x1bec39385338dda 0x1bec383872693e7 0x374076801493eb)))) (q (q (q (w 0x4dc070816693ef 0x174c21e854293f3 0x3e4211852e93f7 0x27fe4f287de93fb) (w 0x53a500c0d105f9 0x2402501c2ed05d6 0x2816484890b0d16 0xec61d883bb04f9)) (q (w 0x1caa503c1c10259 0x14b2504c7070e9e 0x1fcc3d04a0b81e2 0x283e383872a941b) (w 0x28461c686fd1411 0x1caa509c7550c39 0x28563a68707072e 0x14fa3ccc7ed0f31))) (q (q (w 0x24342808a178bd2 0x286647e887311f6 0x1d0a50dc4450081 0xf2c1924a1d8d52) (w 0x28861e58320943f 0x1f24511c7f30f79 0x289e345863c944b 0x243a514c66f0c79)) (q (w 0x234a515c8d50692 0x28ac516c34706a2 0x20ac1a288309457 0x1962517ca2b105e) (w 0x28ce2218a318442 0x20aa51ac4430cb1 0x210441d88371466 0x1f443e74a37905e))))) (q (q (q (q (w 0x28e650687968f9f 0x20dc4158669146d 0x110c2a04a379082 0x1efe3f687be9477) (w 0x1ef43b787c90bfd 0x28fe20d8528947b 0x29064be856f1359 0x150a521c7070e51)) (q (w 0x1c0c5054a45888a 0x291e2ea8a449417 0x2182524c74d141d 0x9f2525c85501e2) (w 0x106c2954a4d8596 0x29462768622949f 0x294e46e80f111a1 0x295647880f1122d))) (q (q (w 0x4aa52bc68b0e59 0x1dcc3c14a5981e2 0x1e0e37d88fa8ee7 0x296e48680f1131d) (w 0x1eea3c1c6fd0f05 0x9ac24087950f8e 0x2976358827c8f77 0x87c1914a5f8cfe)) (q (w 0x298e174831294c3 0x52532c2d907f9 0x7dc1874a67888a 0x29ae1c6872a94d3) (w 0xefc2014a6d8dfa 0x14042964a6f8382 0x7dc3b883fc94e3 0xbb41904a73871a)))) (q (q (q (w 0x29de10f804094eb 0x29e61cc86fd0e55 0x23ea53dc70b04f9 0x292e52580e901d6) (w 0x29f62db86fb0a59 0x29fe468834911e1 0x29fc1a7834311a5 0x11ec24c847c94ff)) (q (w 0x2a0e142827c9503 0x1cb2542c7f30f2d 0x2a262dc8a878d22 0x2a2e3e187d10f39) (w 0x1f943e04a8d85fe 0x38c2954a8f8fb2 0x52548c41b0b6a 0xe641894a9385da))) (q (q (w 0x2a5e10c8324952b 0xf7254cc3c304f9 0x28f428c4a9b9472 0x1f0e3e887c2953b) (w 0x2a7e47f81db11e5 0x24ca533c40f14cd 0x9a2550c99103b6 0x73449a4aa385b2)) (q (w 0x182c3954aa5839e 0x7ac0f68264954f 0x2aae2e68a449553 0x150a556c1cf024d) (w 0x1bd41914aaf8bae 0x2ace38485889563 0x186255ac0c10305 0x1e541354ab78b5a)))))) (q (q (q (q (q (w 0x1bec2d48a488f2b 0x2aee2d88a789573 0x8842238a930645 0x2af637487269527) (w 0x4fc2c449e993d2 0x7dc1344abf8a16 0xb642014ac18596 0x734074812e9587)) (q (w 0x21bc43d8014958b 0x7bc191889c90f7 0x1bf454a4ac783da 0xb641334a9585ca) (w 0xe4c2024ac98ce2 0x1e643fa4acb839a 0x2b3638d82fd0f33 0x2b3e068859706f6))) (q (q (w 0xc0a3ccc7990e35 0x2b460fa82b91536 0x293a569c57b0ded 0x1ac0934ad58b6a) (w 0x2b66035812c95af 0xf64506ca0d0fe1 0x2b76073812e95b7 0x2b7e3c587ed0f45)) (q (w 0x1bda570c4210c85 0x1e6417d4ae38e22 0x2b9e1bd859715cb 0x1ec2574c1a11049) (w 0x117c3e5c7cb0fda 0x1d02576c5fd15d7 0x1343fe4aef8e0e 0x190c14886a295e3)))) (q (q (q (w 0xa441344af38c7a 0x1bda57ac6a30516 0xe5c13e4af78e26 0x1e2e3f6878a95f3) (w 0xc4c57cc38515f1 0x1dbc3f8871a95f7 0x2bf64f3871a8fe3 0x1fcc3d74aff8bfe)) (q (w 0x16942c44b018f7a 0x1a5c31e4b038276 0xe1c1cd827c960b 0x2c1e0fa862e870f) (w 0x144a584c2e90195 0x9f23dec76f0f7a 0xc5418983c1051a 0x1bda585c2e513b6))) (q (q (w 0x3845314b0d85d6 0x2c3e0fa823694c7 0x1bda588c2eb04f9 0x36428a4b138e12) (w 0x279c2ff4b158b26 0x2c5e1d783fe93cf 0x2c6649b8417125d 0x249258dca250bf1)) (q (w 0x1c6a58ec91d0d0e 0x28e41ec4adb95b6 0x17fa590c2fd163f 0x1a5424a4b23899a) (w 0x103c36f86d9095e 0x2bf657e85f8964b 0x2c9e36f828b0dad 0x9f2594c6d70d4a))))) (q (q (q (q (w 0x283438c4b2b8e1e 0x2cbe1ba83dd165b 0x1e023dac7d10f69 0x1f4608b87818eea) (w 0x2152598c4170a25 0x130c2ff4b3381a6 0x1efe3df87f4966b 0x1da63b587690001)) (q (w 0x1dae151829b07f9 0x2cde151829b0801 0x1b6436f849d0d49 0x2cee09c81869673) (w 0x2cf64b8868712f1 0x117259fc50715c5 0xdd45664b41809e 0x247420b89149687))) (q (q (w 0x89c5888320968b 0xb941884b4783da 0x2d2e17289069693 0x9f23c7c7750f1d) (w 0x133422f4b4d843a 0x1e7e3ba879e88bf 0x17fa5a7c2051691 0x10543214b518f96)) (q (w 0x1c3c17786f696a7 0x2d56266845a85df 0x14523c9c79304d5 0x12025abc7170f7e) (w 0xdf413e47b98f72 0xe541c1827c96b3 0x2d6e506871e8707 0x1f343f1c7e50fc5)))) (q (q (q (w 0x17fc3e5845a96bb 0x116a3e5c4cd082e 0x4ec2c44b5f882e 0x1dea5b0c70d0bc6) (w 0x1eba3f9c7970fe6 0xae45874b638faa 0x2d963ea8788961f 0x1e9c36387750fd1)) (q (w 0x1fa614683128eeb 0x1eca5b3c0d705fd 0x2da63bf87b38fca 0xbc2599c0d71665) (w 0x2da408b42f1818e 0x1334269881296d3 0x13c025880696d7 0x2dbe34c863e96db))) (q (q (w 0x1e325b8c5930a29 0x164c2fc478d8fca 0x2dd61dc874296e7 0x2d9a595c6831655) (w 0x1fb43be4b6783ce 0xbac1b4477d8f46 0x2de6383874296ef 0x14b25bdc59310ad)) (q (w 0x2bea5bec0cd0b16 0x2bee0f6822b05ca 0xe8a5bfc42d0c85 0x1d225c0c29306be) (w 0x7d411c4b838796 0x2e1e04180b8970b 0x1dbe3b7879705f9 0x2e23cbc3a91641))))))) (q (q (q (q (q (q (w 0xb5405c4b2185a2 0x2e2e216852a9713 0x2e3628282ed0ded 0x38c5c7c1370195) (w 0x23525c8c50505da 0xbf25c9c90f0442 0x4f41e84b958f3a 0x16dc2964b97826e)) (q (w 0xdec06c8acc9733 0x2c7e58f82fa9737 0x2bf23ccc7990601 0x1c5a5cec37b032e) (w 0x140429f4b9f8d0e 0xd9c1b286f69743 0x2e8e1ae839e86cf 0xf725d2c2a50151))) (q (q (w 0xdec42c4ba7856e 0x2d661c48b589753 0xe9a5d5c28d0745 0x186a1d0c3a104e2) (w 0x128c31f43a78bae 0x12bc30d4bad8c86 0x2ec6280852e975f 0x2ece1bc81a507b9)) (q (w 0x1b625cdc5991735 0x2b25dac6df093a 0x13c11d4bb7854a 0xffc1628b589773) (w 0x34c42b4bbb8806 0x10141688770977b 0xa141884bbf87fe 0x2f0614587290dde)))) (q (q (q (w 0x11da5e1c5990a29 0x4d43dd4bc589de 0x9c41e841338266 0x20c0b8413584da) (w 0x2f1e35b827c8f77 0xffc150828705c1 0x2c042304bc98806 0x2d241ac83a29603)) (q (w 0x14f25e5c02501e6 0x173429e4bcd8ba6 0x14242a04bcf8a0e 0x1014142830e97a3) (w 0x1b7432686e097a7 0xee42ea874497ab 0x1514303854097af 0x13c024881297b3))) (q (q (w 0xe344e18b5897b7 0xdfc1c7827c97bb 0x2f862ee874497bf 0xc425f1cb190a2d) (w 0x2f9613882e7041e 0x18c25f3c03f0645 0x12e435f4be98b32 0x2fb6312865697d7)) (q (w 0x8b23f0c7ed0fc1 0x2ac41908bef8546 0xdc0964bf18dea 0xc845f38bee97e7) (w 0x40a5f7c5410646 0xdc096812b039e 0xa8c116800b0006 0xc525fac3230642))))) (q (q (q (q (w 0x2fde076812f0036 0x2f7a5fcc2c70805 0x2fee2018405076a 0xb1c13e8bdf162d) (w 0x188a5fecbfb05a6 0x30062d68bff89c2 0x18aa3ebc7ed0fad 0x136c31047ed951e)) (q (w 0x30162eb86209807 0x18825f7cac717dd 0x2b72603c4db0ba6 0x1a1c38c4c0980ca) (w 0x1d0c326831e9817 0x193c1914c0d8772 0x6403a4c0f8a82 0x4b40948323006e))) (q (q (w 0x1f663f287d89823 0x304e09680190251 0x2eaa60ac58b0a55 0x2eae18a831306b2) (w 0x275260bc0e9061d 0x764096812901ba 0x1b1c3f087b093ab 0x1ec602684d108c2)) (q (w 0x9f23f0c29b0805 0x10141d783b505a6 0x89c18f4c1987fe 0x30761d7827c9837) (w 0xc7a60fc13906d1 0x184429f4c218772 0x30962ae8ba09847 0x150c0628be70029)))) (q (q (q (w 0xee44254c278a7e 0xc3a615c82f1853 0x2f5a616c0190036 0x1a1c3d84bd78eaa) (w 0x30c609c816a985f 0x20b44178c2b13b5 0xcf419488310666 0x30ce4ed89289857)) (q (w 0x76c19483ff0eaa 0x1d541948c32986b 0x2d644ed89229867 0xca461984030536) (w 0x2bda619cc3503b6 0x2bde20884130922 0x2fa64da8be910d9 0x27344e5898f12fa))) (q (q (w 0xdc1154c358ade 0x30de189812505ca 0x246261cc68b0e51 0xdc0968c3b8aca) (w 0x8c415181db0456 0x30fe2b2812c987b 0x1bdc4fb850d006e 0x1a0c249868112be)) (q (w 0x3c4142827d1883 0x30dc5a4840501ba 0x2d62621c2e503b6 0x3102621cc43138e) (w 0x4b2620c0f101ba 0x27dc1028037186a 0x7cc6208af704fa 0x30dc5a480e901e2)))))) (q (q (q (q (q (w 0x310c3ad875d07ca 0x30f417283b9075e 0xca41188c330546 0xb941914af783b6) (w 0x9f414780bc986b 0x2a0e14e8a82986f 0x2a0a61ec0390cb1 0x1014189831905ce)) (q (w 0x159461a89188633 0x30d2620caf70652 0x3c42974c438652 0x1c5c4ff86c6988b) (w 0x1efe3df871693ff 0x76c0964c478a26 0x1b9437983109893 0x313626884609897))) (q (q (w 0x313e37286f30629 0x314638185011889 0x100c629c2a10e85 0x12743114c558ee2) (w 0x19ac27686de98af 0x316e2ea854298b3 0x3176312865f0cb1 0x24a262fc1db0251)) (q (w 0xb1c5ac4c6198b6 0xe4630891898c7 0x244c6248c5f13ee 0x317e1948c3b9876) (w 0x31861da87e1063d 0x101418783af1505 0xca46308b5907fe 0x319662f82e503b6)))) (q (q (q (w 0x2bde62f8af71885 0x15042e185f10c39 0x122c20784850922 0xb440968c1113be) (w 0xee41db83af04fa 0x3a406e83ff080a 0x1c541188c6516b2 0x2bdc63087030dce)) (q (w 0xca40ed8c5f05ca 0x31963718b749887 0x275460880dd13bd 0x310c4af8129025a) (w 0xb940ed83290462 0x105c61749d598be 0x3046194812893bf 0xc8c01b896913ed))) (q (q (w 0x3044617c2e5025a 0x76c19489d50eaa 0x277c41049d598be 0x151c52089b51396) (w 0x9f4168898f13bf 0x101460c83b9075e 0x271a608cb5907fe 0x3184608867f18ca)) (q (w 0x1952608c70105ca 0x2edc621c4c10976 0x1d4116828f0172 0x30b401b827d061e) (w 0xedc1d783e507d6 0xc8c4ed81250546 0x319e17283290462 0xec5db848b13ed))))) (q (q (q (q (w 0xedc1f589df0176 0x319c08e832313b6 0x25fc4e382e50652 0x1d743aa86150cf6) (w 0x310437287011822 0x27542b585650ade 0x76c19482310be6 0xdc19149d598be)) (q (w 0x4a44fb812d13bf 0xb9457b86fd12ca 0xca40ed8c5f13aa 0x3046114832295ef) (w 0x2f741ff83b91399 0x2bdc62086fd18c2 0x76c62f89d505ca 0x1d544e64af78652))) (q (q (w 0x27564ea8af70eb6 0x101420183b516b1 0x2f761dc89c695ef 0x76c620c40315ee) (w 0x272c15d882098bf 0x30be617812898cf 0x30ce1948c330649 0x317c3aa81db185d)) (q (w 0x30be19489d50562 0xa3c05c8c430159 0xc3c6168075041e 0xed41f28037045a) (w 0x276c191867b076e 0x310e17286e50e02 0x310c18983e513b5 0x272a621c2e5024a)))) (q (q (q (w 0x1c045208a5b17d2 0x319a520c0e905e6 0xf9418889c7186e 0x290461983af076a) (w 0x8c42f98c43023a 0x1d742b782e50466 0xac462086150eaa 0x30bc19481db13aa)) (q (w 0x2ec01d83229483 0x207c621811d13ee 0x29044b289c90576 0x31043ad875d0c2a) (w 0x8c41728c2f0ade 0x275415881db0652 0x290604e818a93ab 0x275619489d51875))) (q (q (w 0x2a625f4c35907a1 0x166438d4a998792 0x1c041048314985f 0x30de153831e9867) (w 0x30ee38383c90e86 0xb944ed82a30645 0x2fa64ed8be91883 0x24e23f4c7e90629)) (q (w 0x24b43f489f70452 0x276c54c82e50646 0x175429f49f7927a 0x27dc37389331887) (w 0xce448783291286 0xadc40e49f793aa 0xd7c37b4c5f8572 0x31ae19c890e98d3)))))))) (q (q (q (q (q (q (q (w 0xc923d3c7a90f4d 0x15944994c6d8536 0x276a4eac9d513ee 0x2c2c5f449f79532) (w 0x2c2e17283131882 0x276a4eac33913a9 0x27546154be98772 0xb9461d8af893ab)) (q (w 0x31be59587429857 0xc542978421041d 0xdc01d80b298e3 0x2c00180fc98e7) (w 0x275619c89d498eb 0x275463bc329158d 0x31e62d4852c93ab 0x31ee346841d0c79))) (q (q (w 0x9f263ec0370029 0x5263fc3910702 0x1bd417685410072 0x4b46098c7c9903) (w 0x21c2748b2098fb 0x12545db844300ea 0x174c13e8bd1045a 0xed463e80370b9a)) (q (w 0xc8c61383b7075e 0x4b46098c810642 0x241c47e85650252 0xce44798a9f11ee) (w 0xca411885f30666 0x3645e14a9f93aa 0x9b413b83a49643 0x31fc1508b78984f)))) (q (q (q (w 0x3206377874298fb 0x100a641c6250ca9 0x24fa636c3b518da 0x1e12642c80d0576) (w 0xccc47847858f52 0x2a7e4ea8a9f190f 0x3226199833d1059 0x226254fc9d5153e)) (q (w 0x27564ea8a9f0666 0x2a7e493837910ad 0x1d1c3a286b11655 0x26f41bc88669917) (w 0x323e1728a20991b 0x2bde57b8c631831 0x318e1c482d30809 0x1c9c648c6eb0c89))) (q (q (w 0x9f41e287449927 0x19f43944c959656 0xffc18983190dde 0xa3c1074319871a) (w 0x13043234c978042 0x278601189e08c8f 0x2e925dbc03b176d 0x7ac64b4ba58076)) (q (w 0x1c4e3418712992f 0x115a360c67f0d81 0x19fc35e4457881e 0x114620784508d7b) (w 0x189a22ac40f08a9 0x103c22946278826 0x10be206842e88a7 0x10da286c4110a19))))) (q (q (q (q (w 0x10342184437881a 0x10ce20684328863 0x27ea21ac40d0869 0x7b411549fb8ac6) (w 0x8be0f6822e8457 0x1afa116c1ed0459 0x19f435046bf8cfe 0x1a8e33e86a28d43)) (q (w 0x1a9234fc67d0d3d 0x7ac10746a58cfa 0x82e0f5820a841f 0x84a108c1eb0421) (w 0x7ac106421383d6 0xbc61b282f0841b 0x2fa25c0c7231701 0xd0c6474be9867e))) (q (q (w 0x31462b08c50991f 0x2faa541c1eb1505 0x7a410b4beb8cfe 0x10ee205843a842f) (w 0x291a50ac6fd1429 0xd345624a478ac6 0x2b061a58ac0958b 0x2dba570c6ff15c1)) (q (w 0x1bfc5bf4b6f8df2 0x31163818c4496ff 0x324a587c32b161d 0xe5c5e04c938df2) (w 0x2c961398b249783 0x2f9257ac67d15e9 0x12444f74be584f6 0x2a4e2078a9293df)))) (q (q (q (w 0x1f2a568c32b15a1 0x165c5ce47cb8a92 0x2bee37e8afa973b 0x31f23d8c2bb0f61) (w 0x7ac5394c7d87ea 0x27a638389e894e7 0x9aa000c76d0001 0x1edc240426b8f22)) (q (w 0x1db63f287768903 0x9aa3bbc7a90ef1 0x1fbc240426b8fde 0x1de63f587ac8903) (w 0x52000c7c70001 0x122c00a479192be 0x104620880148917 0x52206c40d0029))) (q (q (w 0x101c00a47a99146 0x103e2078014880f 0x52209c4130029 0x124400a4485890a) (w 0x1eb646c80148923 0x523dbc9570029 0x252c00a47c7928e 0x1fae49680148fcb)) (q (w 0x523f7c9650029 0x258400a48a392d2 0x24b64a7801491b3 0x52489c9130029) (w 0x20d400a494792b6 0x252e4a98014906b 0x5247bc8f70029 0x217400a48119022)))))) (q (q (q (q (q (w 0x4e0098494802b 0x125242ec8a70929 0x3c24a40098012 0x1256461885c801f) (w 0x189a3c8c8c30f21 0x7bc178462783e2 0x1ea60f287a885e3 0x104a203c8a5080d)) (q (w 0x22543d6441383e2 0x1ede45d87b68f5b 0x1f923e3c8ab0f8d 0x22843f547e5915e) (w 0x1fbe46587ee8fd7 0x236242ec8cf1145 0x22cc49648a3918e 0x236644e8912914f))) (q (q (w 0x20d2489c8bf128d 0x22dc4a548359052 0x23de44c88f6925b 0x52402c8051021) (w 0x1bf45e0401590a2 0x21465a383249023 0x31f24a3c48713dd 0xd2c539494b87c2)) (q (w 0x254e0fa82fe929f 0x10424abc1f505f5 0x14b429585050846 0x83a4adc6fb0b52) (w 0xc543f4895f8036 0x2596542895692c3 0xf744b4c76f0f41 0xbea4f7c0d906e6)))) (q (q (q (w 0x1c643fd8a738f3e 0x3a5a3c1f50d0e 0x1caa5e0c5cf0bb2 0x32663508c7d8526) (w 0x14b429584a30dda 0x27ce2d489f30df6 0xc4a64dc29d05c5 0x1bbc38787e90746)) (q (w 0x7fc1748314993b 0x328654c8320993f 0x1eb2651c6e90641 0x23c2652c0df01de) (w 0x1aa436c4ca7865e 0xaac1e74ca98cce 0x32ae3838aef0e8a 0x32b64da841712f9))) (q (q (w 0x3272657c1fd0629 0xde442a4c9d8dc6 0x87c2084cb186ea 0x32643934cb39562) (w 0x176426d86189933 0x14a42518c98996b 0x1bec4fa8707196f 0xf0c5414cb98b52)) (q (w 0x27ac1338265063e 0x32ee11086a90cce 0x32f6354866713d5 0x195a65fc9e51815) (w 0x18943548cc18442 0x1f643164cc38cda 0xef42014cc58f36 0x252e63f894b198f))))) (q (q (q (q (w 0x307254dca9b05f5 0x10141ff82c505a2 0x33261da8402983b 0x332e60e8c7f058a) (w 0xc8a4a5c94b07fd 0x155c5914c7398e6 0xa7415480b29647 0x333e0128310999b)) (q (w 0x9f45f2cbe505ce 0x10141ff8811053a 0x325c0b84cd18632 0x34c28c4cd3861e) (w 0x2da65b4846099ab 0x1a82230cb5108c1 0x335e2538b518522 0x29ea66cc5c70a89))) (q (q (w 0x29ee396872b0516 0x334266dc7070e89 0x83a668c38d0dfa 0xc4418980250522) (w 0x3376396872b0dde 0x337e0f98215046d 0x2f961738be50625 0x338616882c504f9)) (q (w 0x17e2671c6ed0a81 0xb9c60f45c98b92 0x339615c83dc983f 0x8de0f481e7046d) (w 0x1c242f085071605 0xba428480ca9607 0x33a6070813719cf 0xcfc675c3b70641)))) (q (q (q (w 0xefc43a4ced85ca 0xee44484cef9252 0x442677ccef076e 0x2d22067c0cf020e) (w 0x129c3504107867e 0x33c6385872a8223 0x1d3c2f483bf19b5 0x33d6220847699e7)) (q (w 0x14b267bc5590e09 0x129c3954cf981ee 0x33f621e89e299f7 0x1faa67fc5b3147d) (w 0x3406004800f0026 0x271c004800f10b9 0x1f403080bc9a07 0x341e3a78cda9a0b))) (q (q (w 0x17fa684c33f0641 0x42408a44cb8996 0x18b445c4045808a 0x110c433410983ce) (w 0x1a1c315411590be 0xfec1dc875e9a17 0xee43a44d0d880a 0x129401184329a1f)) (q (w 0x3dc0b885310047 0x179c2a14d118e06 0x27f638189fc9a27 0x336a68ac74f1485) (w 0x1d6468a86930ee2 0xc5c17283549a2f 0x110c29e4355861e 0xb9419f83129a33))))))) (q (q (q (q (q (q (w 0x34762af853e9a37 0x1d2c5774d1f8a02 0x348e1e58cda9a43 0x2492692c6a915dd) (w 0x24a4491889d1a2e 0x349e3a58cda9a2f 0xee41fe83891915 0x8e2694c753067e)) (q (w 0x1c7a695c1e903ce 0xdbc38d42818502 0x21dc2f489429a5b 0x11c06a81169a5f) (w 0x1bf41c68d1a808f 0x34c635486de81ab 0xcfc37e838d1691 0x3c00988d89a67))) (q (q (w 0x15dc25385e50012 0xe345048a431a2e 0x243c49489230dfa 0xee41fe4d17924e) (w 0x243c3ac89249a6b 0x1bbc3954d37924e 0x24fa69dc3171a73 0x272a69ec74b0e9e)) (q (w 0x34f669e89430eb2 0x27244a087531399 0x1bf469d4d3d9a7a 0x34fe35487469a77) (w 0x19526a0c7031319 0x1aa43328d438886 0x351e1e5888e9a8b 0x21d26a4c5010a61)))) (q (q (q (w 0x34226a5c9290bd2 0xa42064d0985ca 0xdbc1d583d89a9b 0x353e113832686df) (w 0x24009800f0f6d 0xa0614182809aa3 0x1d143a486a90ecd 0x14042af8a3a8507)) (q (w 0x350637e8d409aa7 0x14c26aac0f90fdd 0x35326abc50101ee 0xfc2a24d4d83d6) (w 0x24f46804d59864e 0x356e16a86dc9a03 0x357629784a10b81 0x290a6afc6af15dd))) (q (q (w 0x358637e83970d26 0x137e04f84df0171 0x103a507c74b141d 0x1aa432b4d638026) (w 0x1ab411386569acb 0x35a63a58d609acf 0xee469482d31915 0x3c4534d298ea6)) (q (w 0x35ae4cc80130012 0x19526b6c0ad016d 0x110c35485450de2 0x2b7c11d4d6f8cca) (w 0x1bac3a4423b87b6 0x3943f48c7095bf 0x31c64fe870305d2 0x1d126b8c4450a81))))) (q (q (q (q (w 0x1c1c3a58d611532 0x35d628085449ae7 0x45a575caeb0bfd 0x1dc46454d778efa) (w 0x1dc46374d798ea6 0x31be3a982d3058e 0x2ed26bdc9ed0a79 0x1aa463786650d52)) (q (w 0x140468c4d7d8ea6 0x110c23e4d7f8abe 0x12842194d818cca 0x3946c1c52d0a5e) (w 0x1c2c3944d85800a 0x2bbc1558c949b0f 0x1da26c4cd6119b6 0x11602280cf008e))) (q (q (w 0x10ca023c00f1a99 0x14bc25080cf8012 0xf3464547698a5a 0x165c1bc8ada9b17) (w 0x2cb659683d895b7 0x79c6958b650c5d 0x271c0098d0296cb 0x263c2f4887e9a07)) (q (w 0x25f42f4887c9a57 0x259c2f488789b1b 0x364625c87489b1f 0x17e26c9c4af09e9) (w 0xb1c13e4d958b22 0x7ac1884d9785a6 0x35843b84d9983de 0x366e37783149ac3)))) (q (q (q (w 0x36762a286f10cb1 0x15026cfc591124d 0x16443de4da1889e 0x10f42228d628f7b) (w 0x4c00788a29ac7 0x3942074da39382 0x369e28089fc9b4b 0xddc3448b5b07b9)) (q (w 0x2d6e22185428d13 0x36a6540843708f5 0x36ae23e8a8109f5 0x11d2313c6810c4d) (w 0x11d26d6c47d003a 0x3942974daf886e 0x2fc65638bf09b63 0x17e4512ca250a29))) (q (q (w 0x333e66783129b67 0x103a6dac2910e5d 0x140422284651b62 0xaac35e44659b4e) (w 0x36e666d8aef1b6f 0x18420f84e508ed 0x36f62bd87129b77 0x11da6dfc5090821)) (q (w 0x1abc5944dc1886e 0x370e04281709653 0x27d26e2c6b10e85 0xc4a6e3c6910b66) (w 0x2be26e4c0f70706 0x1bd418b4dcb9882 0x16443184dcd992e 0x373e25184328c63)))))) (q (q (q (q (q (w 0xc7a6e8c5cb0bf9 0x177c29e4dd38432 0x375e1ba87189bab 0x376632584b908a9) (w 0x16fe2e284870b7d 0x18822e2c54b16e5 0xaa40544b7389aa 0x17446edc187030a)) (q (w 0x59404a4ddd891a 0x2ec144801f0952 0x12dc22b4165816a 0x377e1dc88ee8513) (w 0x1643d64de191a6 0x4a409680dd1bc7 0xb9437e8bf71bcb 0xca419789cf11a2))) (q (q (w 0x37866f088d497ef 0x4a409680db1bc5 0x110c5e84c099812 0x37861978de09bc7) (w 0x379e03280ed025d 0xe245e94de59bca 0x23425e9c7550ee2 0xca46f08de59bca)) (q (w 0x1bf418c4de18ade 0x15bc1948de48633 0x22544748ca09bcb 0xa1c13e835b11de) (w 0x23a41ff8403184e 0x30266048715112a 0x2354604875511dd 0x3794179832f11a6)))) (q (q (q (w 0x30266f0856f0652 0xffc63f8c6d11a5 0x23b45fb88d50eb6 0x22544748de11812) (w 0x2fba5fbc56f0652 0x1b9c2b788df1476 0x291c46f4c0985ca 0x1fa406e80ed0f5a)) (q (w 0xb9444a88e91942 0x302647788d11812 0x3022553c603154d 0x76c46a89cf065e) (w 0x290a5fbc32917ee 0xb943a68ca10522 0x1eb2604c6fd1692 0x30ac6044de1806e))) (q (q (w 0x225447488ef0e9a 0x1a2c3934c098652 0x40c00580749bcb 0xa2c1704de9825a) (w 0x252e1dc894a9bd7 0x4b42a080391949 0x1cb26f6c5010252 0x33226f5c4051bd6)) (q (w 0x30641c08c7f1b2e 0x37c62b288de9bdf 0x76c3ad894b11dd 0x3024468832f11aa) (w 0x234c194889511d2 0x37ce6078bee9813 0x1f0c6fac7f90e35 0x105c6fcc5131bef))))) (q (q (q (q (w 0x32826fec54f1bf7 0x2f0c0668dff8fd2 0x37f447187011bee 0x166444a88e911de) (w 0x276a700c2e50a9e 0x1c041728e039756 0x273c70088d09c0b 0x2fdc46d8329065e)) (q (w 0x214c0ed88d506f2 0x381e60488ed039e 0x294c17287031c05 0xca419789cf11a2) (w 0x30240e781db11aa 0x294a701ce0711ba 0xa41074e079c02 0x1c0c4b0812e9c13))) (q (q (w 0x382e46888dd14a6 0x383642980e90251 0x3832707c8db1c02 0xb947058e0f06f2) (w 0xe0a705cdf111a2 0x23a407483131882 0x234438082e5112a 0xde47038e049c1b)) (q (w 0x23447058e0d10a6 0x236c194832f139e 0x380c60488ed17ee 0x1f5c3154c0987aa) (w 0x380c194812c8faf 0x381e3548c6e9c0b 0xffc1ad832111a5 0x1d747018d970766)))) (q (q (q (w 0x225460488d50652 0xee44694e0b91d2 0x37c47024e0d8806 0x174c01c84549be3) (w 0x3782702c53f0a82 0x304c190832505da 0x383e34286409bc3 0x1b8261ec0371879)) (q (w 0xca47064e118d1a 0x12bc2598d7a9c1b 0x382c05884f91af7 0x188430e849b1c1a) (w 0x1d5446f85650baa 0x23547018bf711de 0x237a058cdf11812 0x23525fbc3291bda))) (q (q (w 0xdc0954c09865e 0x14fc46f4ded8646 0x140446f4df18b8e 0x165c1bd8afc9c07) (w 0x38363a788ee9c17 0x31fc1fe86cd1a29 0x1eb2709cb790d62 0x3294176852f0846)) (q (w 0x237c46d8d710642 0x38567058ca58aaa 0x15045bc86530649 0x23b446f88e511de) (w 0x328c0c78ca51c16 0x380c0e688531be2 0x235446983291bbe 0x2c44708bf7065e))))))))) (q (q (q (q (q (q (q (q (w 0x238c37f8e14994b 0x1f244f2871f0d0e 0x165c0c784d30bf6 0x1d4c4774e1586f6) (w 0x38344768e1511d6 0x380c65283ed1be2 0x7340eb8853100e 0x2fdc19788d511a6)) (q (w 0x2fde05888e10652 0x32960e68b2110a5 0x17e43e48a231641 0x37840964b218b22) (w 0x288c652cca51bc3 0x16442a585f90f92 0x29146b78bf09c2b 0x171c47788df1be2))) (q (q (w 0x133c26988db11d6 0x329451187c90bfe 0x152c19485911c2a 0x2fdc46e80b111c2) (w 0x252e3a7894a994b 0x38562e38d0711dd 0xfc15386530459 0x38663a78b789c2f)) (q (w 0x386e3e48a231629 0x152c0e688530b8a 0x37ba70ac8e11c2a 0x38546f04def8eb2) (w 0x2c41948ca511da 0x37825fbcbf711ba 0xca45fb880703ae 0x329602e812e97ef)))) (q (q (q (w 0xca45fb818f1bc1 0x2ac42a04bf79bbe 0x2fde5fb8c089bc3 0x30261c78c5517bd) (w 0x234a62ac0590821 0x7340944bf797ee 0x10642894e1581d2 0xc404b87950002)) (q (w 0x27940bb81751a5a 0x1f2409887851446 0x2fc065827f0fa6 0x37c43d6820f0bf2) (w 0x21c44038c2d061e 0x72c1d480370706 0x3104095818f036e 0x152c09483210646))) (q (q (w 0x1bf44768591139e 0x224c47486e70dd2 0x238444a88e711ae 0x385446a80e90162) (w 0x238c1948bf711a2 0x258417289ce8003 0x385446a80e90256 0x41948bf711a2)) (q (w 0x27dc477400191ba 0x23a44e782e50fd2 0x385446a80e9112a 0x234400087010652) (w 0x142446f400197ee 0x12dc22a40319be2 0x1b145ae85fe812f 0x23b41bc8afc817f))))) (q (q (q (q (w 0x23a406e803115f6 0x1740954031835a 0x4c660980ed03c6 0x1eb41918c410061) (w 0xc62c982e50a96 0x5d6191822911c9 0xf54098803105ca 0x23ba018c8e110a6)) (q (w 0xca44e78031191e 0x2c446e8bf711a2 0x1dc41ff40018002 0x279438b403198c6) (w 0x2fa446941318f92 0x2fdc468800111aa 0x30ec477400191de 0x2be446a89cf05ca))) (q (q (w 0xca444a88e9071a 0x38220bbcbf711a2 0x1ca462282910c76 0xc4c18786ef0dea) (w 0x1c0c078832902ee 0x5de5fb88d10002 0xca418982e511a5 0x2344000870301e2)) (q (w 0x37b44e7427f97ee 0x141418a84199a9a 0x2354505852b0dea 0x5dc13f838d0e4a) (w 0x438180f10652 0x214a0bbcbf711a2 0x6840cb88d51c2a 0x1e162aa8afc8e4b)))) (q (q (q (w 0x21c43928df106d6 0x5dc4768501142e 0x23845fb88d10002 0x23bc46f83290162) (w 0xc5420c88d48e4b 0x214c37a85051c2a 0x162c2cb8a0b0a56 0x23b407880b111c2)) (q (w 0x4381832902ee 0x9fa0bbcbf711a2 0x4aa0bbc1770e4a 0x27f463887ad00b2) (w 0x419480f1112a 0x5dc46d8bf711a2 0x237a0bbc0011c06 0x1c7a13fc1770ace))) (q (q (w 0x1fa4107441993ce 0x62a3cac3150e4b 0x38341ff48078152 0xca46ef8393039a) (w 0x239e2b088de90e3 0x151470b8e1911dd 0x386c2fb49e78b8e 0xc8446886f513ce)) (q (w 0x151c2b88d09064a 0x23742c98ddf099a 0x214c47088db11ce 0x9fc0bb832910e2) (w 0x385c2a245718162 0x23bc37786f50e92 0xc942e388df0642 0x158428a88dc90e3)))))) (q (q (q (q (q (w 0x1c6c46f88d105ee 0x1f2451189e51a12 0x151c19488710bee 0x2c447084cd02ee) (w 0x9fc46d857111da 0x164447388dc90e3 0x2c4470817710e2 0x15c66ef857111da)) (q (w 0x2bf2438c7030625 0xff40c788e786d6 0x23b46cb85910806 0xc846518e1305d6) (w 0x225447483b90ea6 0x237c2b088dd11de 0x5dc2b888eb0a8e 0x279e19480b111c2))) (q (q (w 0x1d4c3a286ef0641 0x279c2e388ef0772 0x15c6194857111d6 0x279e34782050c7d) (w 0xc4a2b8c57111a5 0x273c46882e50dfa 0x1eb257dc329065e 0x37407682e502ea)) (q (w 0xcbc4e78afb11a2 0x5d62b888d50652 0x1f5428b82f90c5d 0x372c46842f99446) (w 0x23a40ba832f139e 0x15c446a8329112a 0x2bee312863e82eb 0xdac1c18e0110a5)))) (q (q (q (w 0x38025fbc89511d2 0xc4c074885306f2 0x1f643174c3b85ca 0xc3c59881f30f82) (w 0x37f41bc885301d2 0x30ec38088e3082e 0x2eaa429c59117ee 0x237452987031b92)) (q (w 0x23a462089db10a6 0xb9447688d5112a 0xca419789cf11a2 0x9fc46d81770a8e) (w 0x23842b888d502ea 0x15346ca40b18162 0x5de1558c3682eb 0x384a13fc5010a81))) (q (q (w 0x105c66a45719ac2 0x1adc6408c2090a7 0x1a1c0984895844e 0x23b614583fc91c7) (w 0x23524e7c5010a51 0x2cd423c4a538676 0x2c4529882a966b 0x11840878a9c94a7)) (q (w 0x234c5f488ee821f 0x20ac529833511a2 0x108429440b18162 0x157453848d38ad2) (w 0x2fde1d78a8294a7 0x2d2261bc29b0459 0x16a43964bf797ee 0x335627686e09877))))) (q (q (q (q (w 0x2d3a665c1dd1995 0x15444294b4f872a 0x34b60798c3290a7 0xa061bb828107b9) (w 0x158c1bbc4ed0c41 0x372e1ba8b469b2b 0x377e29480270a59 0x2b726f8c62508a9)) (q (w 0xba46a64dfd80c6 0x14c4700c30f0626 0x1d1a701c0f70716 0x15ac5054e098d62) (w 0x13b42b186189c1b 0x3d4211852a9c2b 0x38762a387049c37 0x13cc30f4e1f8a5a))) (q (q (w 0x10fc32a4e218eae 0x1d02712c6b51c47 0x158450b4e278d52 0x174c5d74e298a02) (w 0x38ae04589f0975f 0x1abc716c5d90e8d 0x4c00484069c5f 0x38ce06c82fc9c63)) (q (w 0x118271ac701193d 0x10245834e37899e 0x38ee148820a9c73 0x4a271ec3930e59) (w 0x1bc0954e3f8382 0x390e35a865c9c83 0x39160ff834b061d 0x14ba31dc63b0a61)))) (q (q (q (w 0x16dc3974e478842 0x36b46d74e498df6 0x392e1c887289b5f 0x393634c86f90e0e) (w 0x31e2727c7071575 0x5c0934e518df6 0x1f7200bc0e702e2 0x12dc2a04e538f3e)) (q (w 0x6fc56b4e558a7e 0x6fc03481249caf 0x14b4250852e9cb3 0x35766ae852c9cb7) (w 0xf6a72ec44913c5 0x169c2954e5f856e 0x398e0e386209cc3 0x150a732c4a30d41))) (q (q (w 0x10c43214e678896 0x1d046db87449cd3 0x15c1a882669b6f 0x391e37f8e469cd7) (w 0x157c67fc6fb19fd 0x3ac5cc4e6d8a02 0x14042b08b998df6 0x39c626b847e9cdf)) (q (w 0x14b2739c5550e09 0x11ea73ac5850afa 0x1be46f24e77888e 0x39e6376872a9bcb) (w 0x1cb273dc6ed0a7d 0x76c30e4c5798ae 0x6941ec4e7d8eb6 0x3a062eb8a449cff))))))) (q (q (q (q (q (q (w 0x4b4093834d0205 0x3a16270861a9d07 0x1384743c41d08ed 0x3a2e16c86e09d13) (w 0x14aa746c55b0e09 0x3a460788e8f8842 0x3a673c0dd19cd 0x1862555c9fb1556)) (q (w 0x14142964e938baa 0x3a5e2808a3a9d2b 0x361a718c00f1c61 0x25747184e998d16) (w 0x3a6e14e86dc9c63 0x11da733c5d31ccd 0x3a245554e9d89c2 0x1a8a744c059088a))) (q (q (w 0x14147234e9f852a 0x3a8e31286429d43 0x2aca752c5db0c35 0x3a745554ab38b9a) (w 0x3742038059088a 0x29aa555c95d01da 0x1be461c4a6b8eb6 0x17342e98e309873)) (q (w 0x12c425987469d3b 0x3aa637687269d4f 0x1bec24c849d0a52 0x3ab603284769d57) (w 0x398a757c4430cb5 0xa4c3514e638bba 0x3ace283853e9d63 0x1b1275ac0df080d)))) (q (q (q (w 0xdd417d4eb78572 0x3ad60778eb49d73 0x362275dc4d70dbd 0x108423a4d898e96) (w 0x3af621e84d70cd6 0x11da75fc2310ced 0x3b062a180590962 0x101a761c445080d)) (q (w 0x3a42762c05700c6 0x15845384e918ada 0x10844e74a7181e2 0x3b1e1d48326939f) (w 0x3b2623d844312b1 0x101c2848a3b12b1 0x3aca765cec900b2 0x3b22766ce311d3a))) (q (q (w 0x2562764cecb00ca 0x259a765c5430892 0x259a765cecb0bca 0x38c4283853f0bbe) (w 0x65c6c74ecb9d96 0x25444b185551c16 0x216c2e385a70b66 0x3ac29f88f50a52)) (q (w 0x140462886ff0a5e 0x363e3838bd690b7 0x63c0ec8c5f165d 0x23d446b89630652) (w 0x1a5c346812b024e 0x824100892b0d0a 0x2f5c321863d004a 0x1bb43738509080e))))) (q (q (q (q (w 0x3b2c62d8c43089e 0x24444ac862512ce 0x3b462a787049d9f 0xcbc1108c3511e9) (w 0xca448883390002 0x203c267845a8003 0x24ac3e081d70f66 0x4ac06680010a2e)) (q (w 0x10242058329025a 0x3b44000c9490a9e 0x25244ac8ecf12a2 0x3b244a28ecb10b6) (w 0xccc76288d68813 0x342419088f505da 0x259a205c911068e 0x1c14205880f8772))) (q (q (w 0x2442205c5551222 0x6c203480f901e 0x1bcc17680370c86 0x203c19083250dd2) (w 0x203e488892b068e 0x327a765c3290e09 0x23d4762870101ba 0x1c1419c832f11ae)) (q (w 0x203e2aa880f1d96 0x142419182211c09 0x327e4888ec505da 0x140442d8e9d0a7d) (w 0x3a7476889489d3b 0x327c46b89d51d3b 0x2514204880f12a2 0xca474e4c9f9d92)))) (q (q (q (w 0x10244078951193e 0x18f2204cec9128a 0x1b9c37886431c76 0x38ee276847e993f) (w 0x992204c4091299 0x37c7504e9d8442 0x3b1602c812c9d43 0x24aa764c1cf0251)) (q (w 0x1c1419c80010816 0x316c3278ab08003 0x235c00089511886 0x153c4b389590cc6) (w 0x38c2000c9110a1e 0x150429f8577096e 0x102e280885b0a52 0x102420580011291))) (q (q (w 0x216e33089588003 0x25342048001128a 0x303c42d80968003 0x2f9c48885410a7e) (w 0x1b9c374894d0a82 0x620489110002 0x254442dc54b0e09 0x1bfc4a489671886)) (q (w 0x3b444a24c0f8dce 0xca44ac86611d9f 0x37c0778ec29da7 0x102c2978541128a) (w 0x303c76989490a02 0x253400083290812 0x229454c88508003 0x1c12204c91112ba)))))) (q (q (q (q (q (w 0x235c47a840b8666 0x3b0e0fd8205181f 0x3b4e382833311ad 0x1a6c3808af5181d) (w 0x19043218b6f0d1e 0x3b2c31284091d86 0x25644b38547101e 0x15944a88567128a)) (q (w 0x24aa204c001129a 0xccc19c88f517d2 0x102433188d70e0a 0x151c488896712b2) (w 0x1be451340018002 0x203e3ab8a568813 0x1c1c345874b0e4d 0x3a5c4ac4a278df2))) (q (q (w 0x152c2aa8949128a 0x295e19487050a8e 0x4ac374806f17dd 0x35c451d8eb50a5e) (w 0x15544a489450a02 0x295c48885470a96 0xee41924af5929a 0x24ac74bc221181f)) (q (w 0x1c14197896712b2 0xee44954ec39222 0x2444382833912ce 0x235c11089589dab) (w 0x23d276bc9111daa 0x235c19182e51d86 0x3b564888ed51dae 0x276c47a8ec31da5)))) (q (q (q (w 0x244457a8ec39daa 0x252257ac94d14ae 0x316c28084431d9e 0x25344b389591886) (w 0x3b3e57a8951065e 0xee462186f50641 0x2544488894d12ce 0x3b3e767892b15ea)) (q (w 0x2bd44a885651299 0x29cc3ee4ecf9d9e 0x235c1ba8e3903ea 0xca41a383491256) (w 0x44aa89111d9e 0x16b434e87269257 0x141c66d8e311532 0x17543a684490dce))) (q (q (w 0x15943838c4318b6 0x22944a6896712b2 0x2bd44a8891112ba 0x16a437d8528914b) (w 0x16a43a689f492ab 0x24ac452896292bb 0x24ae1108322914b 0x23d41a182e512b2)) (q (w 0x235e46b8911114a 0x256607887030629 0x25344a28aab1c81 0xd0c57a89510a9e) (w 0x151c48888a511ea 0x7f46f6840692c7 0x3c4622850512b2 0xb942a389631292))))) (q (q (q (q (w 0x244445288f50686 0x29ce4ea870492c7 0x235e57a895111ae 0x8b44b086e71475) (w 0x37b41918c410256 0x153c4a689451556 0xb9457a89510002 0x244445288f50686)) (q (w 0x646b89630a8e 0x44a48c511299 0x4aa000c8a511ea 0x259a452c01d004e) (w 0x101c28488d79886 0xdc01c8de0880f 0x252428088d692c7 0x151c46bc54f129a))) (q (q (w 0x3b3420f84069557 0x151c4a6800113f6 0x259a203caab128a 0x101e203894d148e) (w 0x151c20388d71289 0x3ad452b812a880f 0x14042a08d7108ce 0x15544a68949128a)) (q (w 0x420389510a96 0x121c2f740018a8e 0x235e19c8704880f 0x290a4a2c0011d95) (w 0x1c0418a48ed91da 0x37418a494985ca 0x4b24a6c70103fe 0x4761495180de)))) (q (q (q (w 0x17543a040019222 0x295e2ec8d5e92cf 0x82a000c9450001 0xf2c1934945851e) (w 0x2bd619d8e1c9557 0x25226afc3410625 0x1c126f6c34103fe 0xcd43824e31867a)) (q (w 0x19a403382649c73 0x3b0e19d87049d6b 0x1d4424184db1651 0xf161e28c1e9653) (w 0x150c29f844f1b7d 0xa8615086be983f 0x36fe0ff82e70621 0x99a526c2bf1499))) (q (q (w 0x2c6a766c21d0586 0x2c6e2c98b15032e 0x35c42c8a7911e5 0xa41054ecf81a6) (w 0x3b561cc88589da7 0x200276bc6251461 0x2ba276cc1b50342 0xcbc3824ae98366)) (q (w 0x3c00988349db7 0x2c2276ec8450012 0x2aca76fc50501ca 0x53a559c59d0a0e) (w 0x1d345f0414f86c2 0x13840074ee18dda 0x2a645bc4ee389aa 0xa4c1ac827c9dcb)))))))) (q (q (q (q (q (q (q (w 0x368a773c72b0e4e 0xc926d1c9c10012 0x3bae5d28ee9868e 0x37524e7c6ff139d) (w 0x53c0c24dd58a0e 0x133c0cf85fc9ddb 0x3bc607687e89ddf 0x1912779c5650a85)) (q (w 0x3bde2158ef58d36 0x28fa76bc6631dad 0x130435e4a3f8b4e 0x1bbc6304ef9855a) (w 0xffc5ef8c0918c3 0x30261a383b90eaa 0xe7e1368277073d 0x374a77dc1e71d71))) (q (q (w 0x1643d44efd876a 0x1c0c07c8cae9dff 0x91454c831e995f 0x23040f283150fd2) (w 0x22f2780c34105ca 0x3c0e17283230452 0x3c0c3d480e51bfd 0x233417288c103ca)) (q (w 0x11945e84dff8e06 0x1ea2232c7030abe 0x22a42af84651ae2 0x209c4588e8d0a02) (w 0x7946ff83290686 0x157c6d34465915a 0x22b423288b11b4f 0x2c3428088b09bff)))) (q (q (q (w 0x1924113827d1656 0x30cc54c8677063e 0xb9446081e50fd2 0x1c0c23280f91e02) (w 0x11966ff88cd115a 0xca41a18e8d104d 0x11966ff88a908ca 0x209c324c5530e09)) (q (w 0x37fe23283290686 0x22c445a844318b5 0x1c142a3854b117a 0x3c0623288cd0672) (w 0x22f2781c5d51de5 0x3c0678088930cd2 0xc8c076821f0f51 0x3c161728ded129a))) (q (q (w 0x22f2783c92b0ce5 0xb947828f070cce 0x18ba6ffcf011bfe 0x3b0c4134f05882e) (w 0x3c04454854f1bfe 0x235c4494dff88ca 0x3c04454854f1bfe 0x2fa444f446588ca)) (q (w 0x22f2232c8cd08ca 0xaec11b4dff8442 0x37407687a89e03 0x3c262a98ec29e0f) (w 0xc8a785cbe91199 0x3c361a082e51bfe 0xf62787c04304d1 0x89c5f64f11832a))))) (q (q (q (q (w 0x3c4e74688a897db 0xca4232865b0886 0x89c6208343104e 0xaac1934f159162) (w 0xb941138f151e2f 0x3c2c44f4f15917a 0x3c2e78688930672 0x358a78cc62f1171)) (q (w 0x3c2c3824f1b8b9a 0x3c7622188bc9e17 0xd0c52c4f1f88fa 0x15642a58827115a) (w 0x119478f84ef116a 0x3c745e84a598a8e 0x296402a80610f52 0x35c40384a598a8e))) (q (q (w 0x154c4568da70a02 0x3c762a38f0d104e 0xc8c3d48de30459 0x3c741a1806500b2) (w 0x151c78a8f0d05ca 0x3b45f38da89e2b 0xd0c0958f0701e2 0x11ea78ec46505ca)) (q (w 0x13846d38d1f1e36 0x2d9445a88ad082a 0xcf42ac85530092 0x3c5478f8f1d104e) (w 0x79445c8a591006 0x3c3444984651182 0x180423f4a598a8e 0x140468f842111a6)))) (q (q (q (w 0x15642a988b5115a 0x2964380854708ca 0x22b42a588b488cb 0x4ac78380f11d12) (w 0x230423288270686 0x22b2232ca590a8e 0x2f442a984671b62 0x1ac3d488270a12)) (q (w 0x119478a805500c2 0x11962a38a590e02 0x282c29f86030251 0x22b41a1850101e2) (w 0x156c2a788b5104e 0x151c23288a90aaa 0x45a232cf0b1162 0x243d446018092))) (q (q (w 0x4b2505cbc10026 0xae411b4a5992c6 0x2d9637a8314846f 0x2f0600780130f51) (w 0x8145b74e898012 0x3c2e1948e8c9e0f 0x3c36280855f1c8d 0x151278ac6a916f1)) (q (w 0x350a328c6f70ca2 0x119444d4f1b8c4a 0x3c76251843088cb 0x1d2478fc6ed0a89) (w 0x18c02b87a89e43 0x3c9625e800e9e47 0x422638c50518e1 0x36fa793c8b90d0e)))))) (q (q (q (q (q (w 0x3ca61a5870106fa 0x17da795c1a3022d 0x1dc45fc4f2d8b2e 0xc60188c6316b2) (w 0x3ac180837b109d 0x119444b81e7019a 0x2fe61dc8ac28603 0x3cbe32b84b908a5)) (q (w 0x3cc637f84210a61 0x3bea78cc4151e31 0x3bee2328897065e 0x9a275dc6af1d75) (w 0x1ea413e806303f2 0xbac10f8219149a 0x794190832505da 0x18f2799c3b91182))) (q (q (w 0xbac18f4f35893a 0x3642cc87989e6f 0x119444b81e706f6 0x2c5e58b8a4c8f33) (w 0x1a82528c56f14a1 0x2cc279cc4ab052a 0x16c43954a8f951e 0x3641b5884f1e77)) (q (w 0x225c0f382ff05f6 0x16dc3954f3d88ca 0x3d063588c7e9e7f 0x15ac2d48e7918f1) (w 0x12c43114e798df6 0x3c0ed8e7d1e87 0x25541b984a3113e 0x1bb438487a9109e)))) (q (q (q (w 0x1cac07780eb01be 0x23041b58e791876 0x15ac37d8465112e 0x23045054e798b52) (w 0x1a5c0844a0b8b9e 0x3b9466d84bd1416 0x27d434282931532 0x1bec46081e51492)) (q (w 0x37c3d441098b52 0x15a43114a0b81de 0xee470c4e7d89da 0x3d1e14586a09e8b) (w 0xc92566c5911599 0x216c45a4f49876a 0x3d2e45888cd1886 0x73c2e680171781))) (q (q (w 0x5e45888c10b62 0x1bec45686e71e95 0x3a264608e889783 0x226c44f8f331199) (w 0xca4199832f1126 0x119444b8bc11e97 0x28ce3128a329e9b 0x3d3e2328f4b112d)) (q (w 0x3d46212806508f5 0x150c54085071e49 0x378c3d48c3d1476 0x189422186551ea2) (w 0x30f645e88b11182 0x10c03782391125 0x3a220f4c1e703d2 0x28ec2a185070962))))) (q (q (q (q (w 0x1e3c0f4847d1502 0x3bfa3c7c8b10886 0x18bc20a847b00ca 0x110c6f1878f0fba) (w 0x3d3c61e88b9117a 0x22b23c7c8b103ce 0x226c46681098212 0x39cc45a87050a9e)) (q (w 0x315c00b4eff8fba 0x14fc2d881cf0ba6 0x3cf406c86ed109e 0xbfc4588e79115a) (w 0x225c0f382fb06d6 0x39cc45a401788ca 0x3bfc3cf80171cf3 0x1e3c4548f4b1e4b))) (q (q (w 0x1e3e7a68465112e 0x22b2230c55508c1 0x22d4427854b1cde 0x79c17d801706e6) (w 0x5e23288971162 0xccc44f8f331125 0x225c7398edb0652 0x151c44d88cd08ca)) (q (w 0x159c4548565116a 0x3cfa3c7c8b10f1e 0x2d9c1b588ad0df6 0x225c19a81e705f6) (w 0x42445a4b6788ca 0x1f6438285590aa6 0x23343838b670f36 0x1e3c41383351136)))) (q (q (q (w 0x39fa084c465112e 0x226c5eb889f06e6 0x1e842ea8cdb0752 0x213c06882ff150a) (w 0x1e3c41383350212 0x22c40f38465112e 0x39ca5b3c8cd0e0e 0x119444b8e7f866a)) (q (w 0x1e3c4138b67116a 0x119471c88969e7b 0x22f46a988ac9e7f 0x156479e88a9162a) (w 0x1e743e18b67116a 0x42442780d105fe 0x79c3c78827066a 0x42623288971162))) (q (q (w 0x16a429489cf1e31 0x22b445485010df6 0x15642a9855b116a 0x1e6c3ec8f3f0a8e) (w 0x22c40f3833505fe 0x22d23c7c465112e 0x152c4018415178a 0x22e44568f010c5e)) (q (w 0x110c6a981e91126 0x3bfc45486690cc2 0x42445881e70a8e 0x1e7c3c687d90e0a) (w 0x225c0f382ff0f36 0x79e3c7882708ca 0x1ca41488f2304bd 0xbb463f827d149a))))))) (q (q (q (q (q (q (w 0xed41d786ef0dd2 0x227c11083250646 0xccc19788931136 0x1e3c41381e70652) (w 0x119444b88c103ca 0xc941dc88cc83cf 0x224c44d889f0442 0x225c1948333065e)) (q (w 0x159473c41e988ca 0x22a419186e91e4a 0x22c433482210692 0x39ca3c7c10903d2) (w 0x159c51d480383d2 0x200c2b288b49173 0x22e445488039e4a 0x22c455883230dd2))) (q (q (w 0x1be44014b1583d2 0x7a445888a90cf6 0x1943d448038212 0x200c2b38de30256) (w 0x3344588b150452 0x200e462878f03ce 0x1c142a38bc1002d 0x227c11b8789150a)) (q (w 0x1e3c4498803068e 0x5e44d88c503d2 0x1bec29685471e7d 0x213c45685b70a02) (w 0x5c41380d101ae 0x225c45881e7019a 0x315a00bc8c508ca 0x5c45e41e78b5a)))) (q (q (q (w 0x233469288bc802f 0x13cc31041e9802e 0x157463c478f83b2 0x39ca401c5010df6) (w 0x22d444988a90666 0x22f42ea86670cca 0x119444b88b1119a 0x5e0f480170212)) (q (w 0x2322084c3931511 0x354c4544017802e 0x2c56458855503d3 0x2d9e2328edb112d) (w 0x22b458acb151179 0x310a5e0cb670a96 0x23342ea86a913da 0x22d44588547117a))) (q (q (w 0x8a5e0cb671782 0x5c429580238dfe 0xbac6cb4bc58a5a 0xd1c1dc84030642) (w 0x227c46081e51136 0x357262bc8cd1782 0x177c01f87a901de 0x14fc2a086e905da)) (q (w 0xd1c1dc83250642 0x226c45885610a02 0x7344278799115a 0x5c38a8c5703b6) (w 0x315e4668bc1113e 0x23343a186a91179 0x34961dc889a98f3 0x22c445e8d451e25))))) (q (q (q (q (w 0x1bac2328897066a 0x315c4138d2518f2 0x2f065e0889f119a 0x315e2d3859b1d11) (w 0x1bc6b88a0b0255 0x140419988930652 0xcd441388b10ac2 0x3cb2505c465112e)) (q (w 0x3ac3ce884f0f9e 0x2bb2180c0170602 0x4a4095818f0086 0x22a42aa84cd0602) (w 0x14fc21c85c71416 0x231428085610a82 0xcd441383291782 0xc064588465112e))) (q (q (w 0x31b45fd8bdf162d 0x22b43cc884f039a 0x226c44f88270602 0xccc19783351126) (w 0x225c46081e50652 0xc06382801708ca 0x2c54180479d8a96 0x2332180c79d115a)) (q (w 0x22d43cec8b11886 0x282e45885010602 0x282a58ac43d0a79 0x1bc6244a0b8a8e) (w 0xccc1978893113e 0x2c5e23288970652 0x1bc6f180c317e9 0x4b460981290f52)))) (q (q (q (w 0x11940f283471d8a 0x151c44d81db1162 0x154c413854f1152 0xc0445a8a0b115a) (w 0x224c3378c3c8f53 0x1e343ec82371e4e 0x1ea444f8efb0f36 0x154c4548827162e)) (q (w 0x151c50588ad0a9e 0x22d400b8bc1118a 0x1ea65b380178602 0x226c46686ed17ad) (w 0x22c43d4889f0f3a 0x209a3cec301116a 0x5c3ce85651c72 0x225c4588301116a))) (q (q (w 0x3bec464401788ca 0x1d3c4664301913e 0x3874197889f002e 0xfea3cec465112e) (w 0xc9410c824917be 0x23040f28f330772 0x226c19988930652 0x23243cc884f039a)) (q (w 0x22c42b088ad0f3a 0xcd4413832f113e 0x233423288971c3a 0x16ac37f852c83cb) (w 0xd246ff8ab08f33 0x1ea619a86488f3b 0x1404456879d104e 0x1e764588465112e)))))) (q (q (q (q (q (w 0x1ea623287a9112d 0x273c3cd87d91e4d 0x231444f8c571df6 0x1d443aa8cfd1192) (w 0x156c45a88a90e9a 0x1ea44568f3f0ab2 0x23340f280171162 0x37fc19247a98f3a)) (q (w 0x209c1a4853f0e6e 0x5c458879d0f52 0x79644d88cd03ca 0x5c3a687550601) (w 0x1e6c3c682368603 0x1d5418088c5113e 0xccc00b88cd0ea2 0x119444b81e51126))) (q (q (w 0x15540f488ac802f 0x5c45a88b10a96 0x224c1998705117a 0x5e232889703ca) (w 0x3a7a000c0011065 0x158c74041e58956 0x8de3a78e4c83d3 0x273a180c74b1e29)) (q (w 0x15b475044658abe 0x1e763818a708f37 0x4223d4c5671bc5 0x1d4465a41098eb2) (w 0x20ce3818d56904f 0x234a427c701169d 0x126c75548938dfe 0x226e37c8e98912f)))) (q (q (q (w 0x3b3244fc6fd14d5 0x157c75e48a98cce 0x22c63808dbe915b 0x28ca45ac34f1299) (w 0x16844a348bd8cc6 0x23162b4895a9183 0x3612464c7071939 0x4463848cd8e06)) (q (w 0x251e2478b2891a7 0x2bda4a6c74f129d 0x1d3465c494f867e 0x273e69b8d1692b7) (w 0x3722505c1ad15b5 0x1bf466e4a338e06 0xc63a9803094d7 0x332a538c7531ac1))) (q (q (w 0x1c0c7014adb8eb6 0x2c5e0e68c0895ef 0x15c215ac2b50d11 0x1d3c70945718ea6) (w 0x1e4001807a8d13 0x13fc24184fc80f3 0x3fc002810480f7 0x41619c80b081ff)) (q (w 0x233227ec2e91169 0x12246be44ff8a0a 0x22561e48894916b 0x36a22b8c6fd0ae1) (w 0x34ca466c47b004e 0x1bb431d4b2983ee 0x16dc395872d1a76 0x11a31dc0f70732))))) (q (q (q (q (w 0x1b7c35980478026 0x10cc12a824d08de 0xa4251820f0d42 0x14b4298831304fa) (w 0x1c2c38481eb0522 0x1cb434186ed0dde 0x3dc1cc8a791a76 0x20da126c6fb0b6e)) (q (w 0x5c2237cbdb15e2 0x2d3e3968af19e72 0x1b8c35a85d90e81 0x2c06580851296cf) (w 0x29e25e0c74d15dd 0x1cb25edc7090b4a 0x13bc3114bf58946 0x30f6729862e9813))) (q (q (w 0x18e42194c4985fe 0x106231cce5b0052 0x104262bc4cd0d0e 0x1bd400d896100ae) (w 0x26c46a8496183d6 0x31e638386f698e3 0x327627685690c31 0x32d62ea85650f1d)) (q (w 0x99265cc74f1c79 0x40a665c057043e 0x369266ec00b0006 0x118c2964d1781f2) (w 0x1512231cd170a62 0x3b46524d258a0e 0x34de06e8128994b 0x3c4381872512b1)))) (q (q (q (w 0x15ac0ed812e8e4b 0x3c4031812a9a77 0x1d0c4cf4d51869a 0x2d626b0c2a71aaf) (w 0xfdc12f8d611246 0x18c00383e307e6 0x7f418782e50dde 0x15841a68caf01e2)) (q (w 0xefc4e383b0995f 0x2934153825e9ac3 0x4926bec67f16b2 0x3c40318d51195e) (w 0x17042984caf869a 0x35462428491081a 0x25b26c2c4330a61 0x165c4c9899b18ae))) (q (q (w 0x249c43a8857032e 0xfdc6ab4da58a8e 0x15c0928d7d07c6 0x1bbc0f786f51aa2) (w 0x1c0c27e81ff062a 0x1584657834d01e2 0x13f61c5837d071a 0x123c33e84f70db9)) (q (w 0x86c3398b590912 0xfdc12f82690446 0x4946be81d707e6 0x1bd41748d5100ae) (w 0x3c4381831503de 0xe342b68caf069a 0x1d0a6bec38b06fa 0x258409283e307ee)))))))))) (q (q (q (q (w 0x17042988505138e 0x19fc24484930866 0xd3407887030d06 0x36fe1c5838d0ada) (w 0x10432584b908a1 0x86c7358d57055a 0x1026abc6ed0822 0x1ace15686b308a2)) (q (w 0x17b424385771b09 0x17b43a3899e8bdb 0x19cc35982af014e 0x3692053c21b0e06) (w 0xc9473580a71152 0x1c0c6ab8d510436 0xe341b585610ada 0x36fc5268b590716))) (q (q (w 0x35f40f5837d195e 0xfdc1f181c109fa 0x29e078834d024a 0x534243857d1b09) (w 0x29c1fbc5051dbe 0x3c438181250382 0xdf42b68caf069a 0xfda053c4fd0716)) (q (w 0x25846a843f78e06 0x17b60f580f10e06 0xfdc1d883251231 0x29c12180570bda) (w 0x13f46be81eb1b7e 0xe241c6837d0716 0x15b4657834d01e2 0x1adc3a440a78ac2)))) (q (q (w 0x29c68d89188763 0x29e2b080f10e06 0x29e05385611321 0x17b21fbc21b04bd) (w 0x32bc1a682671cd6 0x13f60ff838b071a 0xfce1f9824f025d 0x99c27e806f09fd)) (q (w 0xd3405383f303fe 0xfdc13e43f381e2 0x35442498057149a 0x7bc37a82e91aba) (w 0xe241c6837d0716 0x3c4381830f062a 0xfde0538caf069a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,548888),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(11,35),(17,1103499020117516429),(24,631422266450121243997699850400),(34,540414923435365266912758265446764116172825),(35,8634058124478226407589),(60,900812294652559497),(61,1080987069898621072),(75,1035950523265114246),(83,67707852744720059379032217),(88,11274756136),(95,279807697917618074278758318112),(103,70730573144651400432124101),(106,1139516820879220884),(127,954862087519273109),(130,11274821689),(131,9002880406064719110308),(132,1139543210634780829),(135,16118755648478780452339254958772977689),(136,1080994217999442092),(138,968383331761192988),(152,194072191795292),(153,17613853160286055090968586459025743899),(154,1144019871287582878),(167,981889732597473426),(174,837758051981418645),(178,66800826099900788803485832),(186,106390084249006641368006681),(187,1076461478293684399),(242,138554573168781),(243,77380587521266241387331744),(244,1013428127148531847),(261,810742502202318980),(262,1026919682631073957),(263,1026915284316102788),(264,1026919682362613892),(265,1026919682631049348),(267,161631296610310),(277,819750800968704134),(278,1035923583082487942),(279,1035927981531652230),(283,1148557008569901229),(285,160950945523554994069216428040),(294,9445872501803636400285),(309,14499618255385133416482),(319,118761685950662),(320,940931148534558564588303261728),(321,631425591586592153365460287678),(324,1035950524204638342),(336,1144046262788145329),(346,37783101241484723672686624),(375,9408938480159858057363),(376,100067639189659),(380,126034243333491481809199157),(384,1148557009375518910),(391,846777897163456660),(396,633901771793477300343650123924),(426,604172774547398091968487817364),(435,1099002567986733211),(439,96718677547955176494858271),(443,77380144799411771631280288),(449,8633927506343123763357),(451,9335106447525364908189),(463,1135012671898681519),(464,1135012671898681500),(467,68010194893611054251901087),(472,9408965504507206680751),(482,77078245219249011094184093),(505,38552155664934572668438276211763093657),(507,67707705080688879280095385),(515,9371954918370355814558),(516,9335137996365948010692),(517,5906014249),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(524,309517654397557393561750044704),(535,1026937276964864197),(536,954875284611965060),(537,1026932878649892996),(538,1026937276696404100),(539,1026937276964839556),(541,179225630400518),(552,1035945575865450695),(553,963883583378350214),(554,1035941177416278150),(555,1035945575865442438),(559,99136086609457797950652424),(560,29319845686892426971840520),(561,4949452701291341583086985149694086),(562,1031445275377049801),(567,900803498021822473),(576,14499618272979467206722),(578,923326993851793540),(581,932334193106534532),(584,986377388634980484),(586,119860593524899),(613,106389641527147773028835360),(623,72845418376549429549342860),(639,8412688192242479177875),(646,981902380739747986),(661,990910679573102740),(665,9261364524272049627284),(696,631425893486019157449883689122),(735,1135030266232471708),(738,12986944728738130296861),(740,106389051208818866430148639),(768,693273020434064477219409002513),(787,15436906723),(792,37783101282034714451451940),(796,4949484888639168088682494141178004),(797,77380587606841781669765277),(800,1062977070777794724),(803,131401304367238),(804,5704712217),(808,619043772936270750636528255154),(836,5172640920344421741609984124715170),(847,1135039063399366828),(848,1080994217999302828),(849,1135039063399170220),(850,1135037413527748780),(862,1080995317645164718),(863,1144046262788145326),(864,1144045712428351662),(905,1144052860663316666),(914,564565040003244952883033219204),(918,1153060608667254972),(920,73751596286481079238598804),(948,40546200519853740955700543665076764820),(949,9445602263833815408807),(950,3481873),(951,1878034033720860692),(952,9408893426020367302818),(953,3514653),(954,1445717610041311280),(955,3547409),(956,3252551),(958,2629913),(960,3547417),(961,139104663273524),(962,37782510954696408769724448),(965,3449129),(966,3481897),(967,77380144799411771630887057),(968,129202415255684),(969,14610298719827390726178),(970,604183654732200676539210301572),(971,57728606233574892858769428),(972,69219305180665321144688788),(973,1031441426146336915),(974,990910129817165977),(975,3547445),(979,3547457),(980,1040449724912705683),(982,756685010740740136),(984,34156139297190099395354641),(985,3481929),(986,3514697),(987,1026900988382969956),(988,14610298737421724516418),(989,66497856833787026402869393),(990,15385147560759407583300),(991,187475122028636),(993,3514709),(995,900800198816596040),(997,279804977834523939713378205728),(999,3514721),(1000,130869466852459754039705608),(1002,3416421),(1003,231454446231620),(1004,3481957),(1008,77378373754333815083688096),(1009,3481969),(1010,954843394345042004),(1012,9002839869819446468756),(1013,864771401797632064),(1014,187473981120580),(1015,1134987379439861884),(1016,229256563753020),(1017,2531609),(1025,1139534415213011092),(1026,657604719426961424),(1027,549707644132965457774102315142),(1031,9335137994716412084412),(1032,9445872477612233072813),(1043,9408924968811891458255),(1049,8117535783463230546077),(1050,684627416702812184),(1063,8449437548707872874653),(1064,8634116662475946909868),(1065,102762421323924269040902169),(1069,6510256184),(1070,139647775719556),(1080,7859159753297432559764),(1085,711649014467035166),(1097,8449622216635707965641),(1098,77380661335251488196714671),(1099,9445872495206566863053),(1101,9445872508951535780027),(1103,9335178524913699397813),(1105,1080944183911415920),(1106,972885833756647557),(1107,117657543164036),(1110,8892362086054467592393),(1112,8449455565305607004329),(1114,77077913371520365246292130),(1116,1040449725517078681),(1118,8523427204579471057065),(1120,77380587593325485431103688),(1122,76472860084835697019748486),(1124,77078282130749907755303060),(1126,574473094970082794893888102536),(1129,65289853477490068022427795),(1131,5906112553),(1132,100065357119620),(1137,1589839395522650204),(1139,57126357099710502968950816),(1142,5192928284428424143503154749046957),(1147,810728206269186100),(1161,126453636186244),(1173,1040432681274720425),(1174,1008886589873487968),(1186,810740302977540228),(1187,77078319244940828349309135),(1188,8449437548707872800916),(1189,631425893227580087885358186656),(1190,631425893227580086235621040293),(1191,633898146528692003997742284960),(1192,7969898764534040232089),(1193,11363649243757330898964),(1194,9335065929974743187652),(1195,11363649245956555579433),(1196,7859141737249454194841),(1197,631425893449098665299034153170),(1198,1148557009039925461),(1199,1026915284316102793),(1201,7969961814929762754695),(1202,15385039454025237831721),(1203,9445881521099197128919),(1204,1445688469493293076),(1255,7932919706341413355584),(1256,116561655111769),(1257,123159665344601),(1258,15099961385),(1259,116011228913830),(1260,828761848849604741),(1261,104465954169013),(1262,6383316631413488566420),(1263,828762948696612999),(1264,108313439240333),(1265,9408812373322977894598),(1266,3416445),(1267,73753367372096930460377261),(1268,5192928284428129180262052457103517),(1269,1071984270166614182),(1270,1153061708313116883),(1271,25692071995771171616587805),(1272,544759509646406076895413289100),(1273,633901773527669425848832401556),(1274,9445881522748330311893),(1275,77077654905422054855901346),(1276,56826191963905616159858828),(1277,123709488226505),(1278,7969952822025367494789),(1279,4612194984565083340848),(1280,11363464596172608610329),(1281,981885336094474395),(1282,8744567407048492089396),(1283,7969862735736350122120),(1284,9408979022452780179644),(1285,4612122903329531953181),(1286,3121473),(1287,9408979022454189686972),(1288,1148557007965921461),(1289,77077323035185857238147232),(1290,9408979012007419617453),(1291,1148536666665402527),(1292,972876481196097566),(1293,7933005266489204342919),(1294,9445881521099398504638),(1295,1148519072331514015),(1296,1148519072331612319),(1297,3416405),(1298,1589821251902939156),(1299,1148557009375502556),(1300,73753182891143743537709225),(1301,101715093749800),(1302,106115288473640),(1303,101709120864280),(1304,8560329705973257527465),(1305,579420320474669516182225436829),(1306,8560329705974398525606),(1307,1017897083501608984),(1308,2629941),(1309,1040450275608510665),(1310,12581116358017210253344),(1311,73752777004220180550230217),(1312,8191210148874247463057),(1313,9445881522748867313852),(1314,999917878962102407),(1315,1148541614467653767),(1316,9408979022453115945148),(1317,689132662241525788),(1318,8633945523490613698722),(1319,8117540287063462060180),(1320,77380144799410671112683673),(1321,9003024538847128756372),(1322,819739254820864052),(1323,9445881522748665897167),(1324,65289927187904618030112903),(1325,1143998427991539764),(1326,77077913407565104177053858),(1327,9408924976506190790818),(1328,828762948696875143),(1329,9002857885867424587923),(1330,77380144655278989490192553),(1331,7933005284632488460420),(1332,6936804533563641110676),(1333,633901773084911518939671339176),(1334,9445872513898734166197),(1335,77380661164109754017243289),(1336,631425893486019157450353451170),(1337,15100215337),(1338,104465954168979),(1339,7305734904839054360711),(1340,9445872513898734067869),(1341,5192923329947815094563755007525026),(1342,9335025395928627650708),(1343,101715093651496),(1344,8560262140434176327816),(1345,1053947328648847525),(1346,3416373),(1347,9445872508950931939516),(1348,9445872508949925167261),(1349,2793781),(1350,1535758262815981588),(1351,13171430182774425428041),(1352,7969952819276588228755),(1353,571989054014914226403918758020),(1354,9334881264245931221140),(1355,855785096552505513),(1356,9408893424920318804130),(1357,19647258430257288647573536),(1358,240188176162224716727684694036),(1359,1135007172125007933),(1360,963858841211764800),(1361,72846340790327503502999688),(1362,725165861937872960),(1363,76473782561664169179316385),(1364,1044936279962443912),(1365,1148518522240155807),(1366,8302007697010741903496),(1367,1013428677844189343),(1368,116010826260646),(1369,1139534415481462938),(1370,7010483411371183726734),(1371,77380587521269540660576461),(1372,1148557008301629628),(1373,9445872513899069612189),(1374,9445872513899808129203),(1375,9224371956933029240979),(1376,8560158544446727987336),(1377,77380144655278989221634208),(1378,7969862734086948462728),(1379,1507491),(1380,72845197092194933510815880),(1381,77380587377133459179020441),(1382,37782510914146418796437524),(1383,4612122898381125427225),(1384,279804976653788186213557207060),(1385,9003029042996780351666),(1386,7969952819276588228756),(1387,7969898751338826858641),(1388,7969898764533436194961),(1389,626468390340754003970409906321),(1390,65288783381671362859958405),(1391,1148548762098712766),(1392,8560320698775009566884),(1393,9003029041896664555698),(1394,4612100382582213353508),(1395,4612122898381125484573),(1396,711652310518341665),(1397,240188176162202194881391362056),(1398,240188780625112002195978715144),(1399,1153061709319880926),(1400,594282856124500891624589729940),(1401,5111771407403575510474127448834244),(1402,14563155993),(1403,544758000333963606812479692934),(1404,9335106447525834768546),(1405,9003074085041173471396),(1406,37782510954696409776357408),(1407,37782510945687010961489952),(1408,27808540860943397590433800),(1409,1139531116677685405),(1410,76473561146694288360972484),(1411,1603336997244936233),(1412,945855437886095507),(1413,5152336224795940379199812685545620),(1414,9224471039422762541239),(1415,89464680070542517336350758),(1416,8633900483645847994530),(1417,9335151503865624019122),(1418,8191327264458147487945),(1419,631420150497895524518841262233),(1420,8412616123095850721344),(1421,29319919509904114892136477),(1422,1080989267109322861),(1423,19647332235249631598247968),(1424,309514329740854972839673200669),(1425,106389641527147772021833753),(1426,633898146676441616215547707565),(1427,9445818464106941382829),(1428,9334921796642577686697),(1429,1148555905367113890),(1430,37782916652445147639250976),(1431,37782916652441848634540064),(1432,12544240884268300673097),(1433,810733700538114069),(1434,58490737831276090447835880844184715296),(1435,9445602263833211363488),(1436,5192920853161189796119410466226348),(1437,8191210155471317229725),(1438,8855464086055177527368),(1439,9003029041897000100018),(1440,99135164164157825475747865),(1441,4612100385330992422932),(1442,1026930678417760325),(1443,37783101282014371540017193),(1444,9002857885867559002276),(1445,129204898652212),(1446,70730683680981960566825122),(1447,5192923328738667914020240177209492),(1448,1080994217999302821),(1449,9003056068993060470853),(1450,99136086609457797950652484),(1451,4612172457770585071636),(1452,8633945525140149616802),(1453,1040453574210543817),(1454,3023201),(1455,99135643847065983477424198),(1456,9408830389920510238877),(1457,2924873),(1458,9002961468658854166676),(1459,9445881518349948297423),(1460,1785050137593037875531521907130376),(1461,900799097895395409),(1462,756683907134595081),(1463,9335097462319832473764),(1464,12544222867670566150164),(1465,77379554490087314904653984),(1466,9445881521099196866743),(1467,9224227824150620070042),(1468,1153061709319880894),(1469,819740900598718549),(1470,9002984002601855197205),(1471,8560320698775009263749),(1472,1130533811484336284),(1473,9408965508355497320607),(1474,89464237146016167200342024),(1475,62870636653085369849487502),(1476,72845455256526777146785932),(1477,8449599696438547349637),(1478,9224471039422963835027),(1479,7748434239113395339411),(1480,959367336615452819),(1481,1040437078246555688),(1482,1927573629621936148),(1483,76773873955536453938405523),(1484,9335025395928627650713),(1485,562996686424023069),(1486,37782510954694208404054045),(1487,1711436585461653596),(1488,122060287959253),(1489,9298023808193998979227),(1490,113260906021007),(1491,96716463916146682937737233),(1492,7084252354570109820981),(1493,5111771392894879038909064716451988),(1494,9003056068993060806820),(1495,68010194893611054185111712),(1496,9002984003701568995476),(1497,96718677547953526690521113),(1498,9445818464106941358256),(1499,113260906135695),(1500,89463204128345290686382105),(1501,5192876272810894574414864539975825),(1502,819740899792855061),(1503,5192928278684144909916849378164881),(1504,1148557009174143198),(1505,12544348968460132524052),(1506,4462664967283387205360403575185556),(1507,77077839598069161934553250),(1508,5192891141994123632034088530215056),(1509,41875631250594849086752067006770618501),(1510,8302007728900404797638),(1511,1013430327178879174),(1512,118761685827731),(1513,42373889006622803336390581270682534036),(1514,77380144848956314797605031),(1515,9408965501208202059959),(1516,1013428127752831137),(1517,1153060607526084765),(1518,129205569839287),(1519,8633945525139679756445),(1520,9445881521098324426911),(1521,841868142865338989790854905876),(1522,73752887558569537844977832),(1523,896317493198864519),(1524,140200686051509),(1525,1144046262788087982),(1526,8781695141208258961583),(1527,569517707998579925213238411432),(1528,8486452634595120971910),(1529,7969822193993922060423),(1530,9445872497405053149372),(1531,4949487357567111440831694130028721),(1532,633902378027315072781677568160),(1533,5192876272810673208979631618916509),(1534,5192893616363044901254203937390749),(1535,77379554481080115515695264),(1536,77380587521266241387438240),(1537,77380144799411771631329440),(1538,77379554463065167451390111),(1539,77380144799408473029337248),(1540,77379554481080115246923921),(1541,1711436585461653564),(1542,5192928283521324121560996096958642),(1543,1148524020201087142),(1544,1040432681274720391),(1545,972878685320454277),(1546,972894630654935133),(1547,6936804533563037032601),(1548,5192893616363044919269153611989152),(1549,8523251547150365376687),(1550,5192876272810820787439669213397137),(1551,8523395679932774629508),(1552,9408708773487305965734),(1553,8302034753797039472801),(1554,123709958054101),(1555,1135011022027219100),(1556,869299743725125656),(1557,5192928284428055190603983178080418),(1558,846777897163235461),(1559,1711436583582269469),(1560,66497856896837421320347796),(1561,8449437547608159715461),(1562,101167352160422),(1563,1035925232349929606),(1564,9445872513900143747260),(1565,9445872506202488479932),(1566,169881325043748),(1567,8302003208254991310984),(1568,101167352160431),(1569,1148541614534877394),(1570,7969952822025031950489),(1571,4612172457770585071684),(1572,3726548578453873262612),(1573,1022420481855627428),(1574,99136086568917154631131144),(1575,1022418282630906004),(1576,968391031027835033),(1577,9445881521095975510191),(1578,63778253305456582278062212),(1579,2535581005434293326934769056317472),(1580,77380144857962415681773744),(1581,1148541614534877382),(1582,1085494519158849702),(1583,1080943079768596521),(1584,77380513590157164810723488),(1585,77380144655275690485457056),(1586,9445881518350417797303),(1587,1144046256411516969),(1588,9003029036947452944562),(1589,105565330546729),(1590,9445602261634725044384),(1591,77077913403061505019486370),(1592,1026940575633997924),(1593,455617249381100922193300258951),(1594,954848893111279751),(1595,1335353),(1596,9408979022453182972082),(1597,73753367372096930460573897),(1598,77380587633871627382128813),(1599,9335106449725394895010),(1600,1153061708312854707),(1601,1071984270167023814),(1602,8855301925678172479529),(1603,100067638190121),(1604,98966247514153),(1605,77380661380303427791585442),(1606,1135033560404074557),(1607,1148518522441425049),(1608,9261364533069014925476),(1609,77380587570812985120686244),(1610,633902377769191254640641196191),(1611,125355601207437),(1612,633901773896676373164203933900),(1613,8855301951524280041616),(1614,77380144799411771899814089),(1615,70126147096801536703266948),(1616,77077654905422054654574754),(1617,134702926594231),(1618,65288783476248604302254213),(1619,100067638255673),(1620,77380661380311127124476073),(1621,633902378470167539338148495518),(1622,1144039663100141637),(1623,7859182269645496459397),(1624,810733703222796349),(1625,63777626210742465494925444),(1626,77380661380305078736593041),(1627,348491185633614272747359012979740235178194),(1628,9408979018054733668509),(1629,631422266450292380783674204296),(1630,9408924972107674493094),(1631,1878069771674361916),(1632,8781695141208057634985),(1633,9408924972111030050985),(1634,169881795076132),(1635,77380661164109754017374368),(1636,77378373727311667630825632),(1637,70124486763719268796407943),(1638,7047444454062500708488),(1639,9002857885867424759941),(1640,42540427894171886084087061399695802528),(1641,4624934140076169162931527503552660),(1642,77380144848956865694474416),(1643,1080994217999442085),(1644,118211594469471),(1645,1153061709319749822),(1646,954862087519248519),(1647,10921224683487293210665),(1648,8633945523490613641361),(1649,138003206561990),(1650,96718234826097957221507104),(1651,968373436022988947),(1652,968373436358566035),(1653,869295895434641567),(1654,106115154485407),(1655,12953575454),(1656,9445872510600199241915),(1657,1148557007630377119),(1658,65289669037080275546341511),(1659,6510018585),(1660,73752592536779443454517405),(1661,77380587633871627382005948),(1662,9408812373322977894601),(1663,9335025395928628043977),(1664,981897982156210240),(1665,139652608147660),(1666,62871559003799854209179781),(1667,1148557008100139198),(1668,106115624263861),(1669,1603350194404761668),(1670,5111761499046045117776241871945888),(1671,9408965508355497402551),(1672,4624934147632914851794182187778205),(1673,972895730905170079),(1674,9408979022453853921468),(1675,7859209291242790887558),(1676,8523395679932775022793),(1677,9002880406064719110292),(1678,999917329072144585),(1679,122060220833993),(1680,1148557009375576286),(1681,9445881522747390484639),(1682,122060489285830),(1683,1148557009375445182),(1684,77077913330981370322133154),(1685,1004420928631373854),(1686,8449437547608159789189),(1687,1004420927289032734),(1688,77380661380308928101482672),(1689,1139516820879220900),(1690,77380661164111953577566384),(1691,7969822201690503454867),(1692,9445872510600199241907),(1693,68009936535594184767340680),(1694,141295566585920),(1695,9445881516150925017278),(1696,134702322122836),(1697,8781695141208057897161),(1698,9408924972110828986569),(1699,9408974489713611079710),(1700,9003002018100078477460),(1701,122609976393758),(1702,108312969494662),(1703,1040435979809603759),(1705,127008023158985),(1706,76170185763930494244798588),(1708,67103316034424001938210951),(1709,77380144857966262831390865),(1710,5111771402567281864138860839272596),(1711,73751411796522344006361236),(1712,869299742987010207),(1713,579421832775745762476176982148),(1714,9408924972660920434854),(1715,8892375605650314944687),(1716,1148557009375109293),(1717,119861130412236),(1718,4219251282054889266484086431613062),(1719,9408924972110560551113),(1720,972895731106521223),(1721,631425893486019173392735183010),(1722,122060220833990),(1723,97019543903250137147932680),(1724,77077913385040509440196770),(1725,77380661294731738014687439),(1727,1040453574143418569),(1728,72846304000439192561197192),(1729,604183655912936430039030988932),(1731,9445872510601272983739),(1732,631425893486019173392600809631),(1733,633902378027445672222330732703),(1734,1004420927825969182),(1735,9408979012007084171447),(1736,9408965499558397796542),(1737,8855446076609772716231),(1738,77380144799411771564171424),(1739,8892384591956164354210),(1740,1098981675520925859),(1741,9261364504478491115668),(1742,8560329703775375245478),(1743,1135007168165814357),(1744,1040450275608510599),(1745,1080983771162443888),(1747,968391031363379333),(1748,574473094970082794893887996036),(1749,4868352776762445137906007257776264),(1750,8560262142083443769477),(1751,574473094970082798742581878982),(1752,73752444949314404689027219),(1753,29319919527920164816551956),(1754,76473782561661418051313829),(1755,77380661420845722727334094),(1756,77380661434356521609445582),(1757,7969916788280344584325),(1758,1144052860663341242),(1760,4624924243810295344893577338617988),(1761,66498484090639526938181777),(1762,9445881521099398168751),(1763,9445881522748665798861),(1765,37783101282017120319086633),(1766,604183655728356383366185123981),(1767,1067478469435760772),(1768,106389051190798420002734111),(1769,7010591510958326538409),(1770,1148538315999994054),(1771,1711436585125814325),(1772,1076488417469587590),(1773,67102983767833649421090950),(1774,68010157747890537750462598),(1775,9003002018649834406021),(1776,7969961822626411634854),(1778,9445872513900143747292),(1779,65289410679069454651039877),(1780,2408769074122888558802038175887770623923060868),(1781,348491185430730741382270250912280632098960),(1782,1031424932129874068),(1783,626470506292979722898237571232),(1784,8449631216137508806790),(1785,576945348234292206862633156776),(1786,235303877705788),(1787,187475121897532),(1788,4612100397977322422332),(1789,37782658519639600973553724),(1790,65288783422205409042309253),(1792,73751743860435318383739014),(1794,69521536635570077950345353),(1795,77077913385045457242562722),(1796,9445881516150320775343),(1797,37782510954694208404062237),(1798,8302025742199402438809),(1799,1044961020786016365),(1800,77380144830940816776732848),(1802,77380144799411771899830473),(1803,131404995559591),(1804,1148557009173881022),(1805,8117540287063193264261),(1806,1777720),(1807,9003002017000365129784),(1808,76473450434700800018350225),(1809,8781695141208057831625),(1810,9408884439714182586569),(1811,9445881521099398504670),(1812,1148536116774953113),(1813,4462669916623847844076646281920645),(1814,9445881514501254799550),(1815,9445881516150522241214),(1816,5905915929),(1817,11363577188362517651485),(1818,8449437547607555735699),(1819,240188176162170666932670439432),(1820,5906014233),(1821,72846340934460285912645768),(1822,9445872506202152771741),(1823,7969862735736350122132),(1824,7969898764534040174740),(1825,9408879933364501004454),(1826,8449478083853298245780),(1827,8449581680390569533588),(1828,9335178530960543547549),(1829,77380587633871627314798765),(1831,9445881522747591794845),(1832,9335065929974743187604),(1834,118761685926095),(1835,7969898750789071044753),(1836,6789163014883583885457),(1837,9002984002601856114836),(1838,9408879927867479834831),(1839,96716463925153882192478225),(1840,8302007727800557535380),(1841,77380661308242536426627217),(1842,1080994217999245484),(1843,1013428677844263047),(1844,4949482416688578056024804088381572),(1846,1139528917520589001),(1847,1139528917520195737),(1848,72846340893922941463986312),(1849,6510157880),(1850,9002997515050206584980),(1851,70126220906298579530875015),(1853,138003609223383),(1854,77380144799410671918325920),(1855,53331213328409),(1857,4381525419301992269964272550871172),(1858,68010268698602297154412704),(1859,69218973103238798703640712),(1861,77380144848956864553558185),(1862,4899405849),(1863,8449599696438547783828),(1864,8449599694788474871961),(1865,77380661308244735987212496),(1866,9003002018649833898131),(1867,9408879915221015519401),(1869,77380144857966262831538351),(1870,70126220762173494038659208),(1873,9003056070092773687460),(1874,68010194893607205894095007),(1875,1153061706366836926),(1876,9445872510601273245907),(1878,65289669010057028514816133),(1879,8781695141207319584934),(1880,1135039063399170237),(1881,122060489294039),(1882,69822882502617717389164677),(1883,13577312605486631624745),(1884,11363757335096391540772),(1885,77380661380308926490812592),(1887,1049465172316979241),(1888,534855084371945943980223701127),(1889,5906112537),(1890,7969898764533436194951),(1891,100617260679231),(1892,8302007711854417354900),(1893,1515608),(1895,5192923331760687188994212902412309),(1896,5704851512),(1897,887308094182588581),(1898,9334917296341484306460),(1899,1040457421293019305),(1900,711647912471830561),(1901,5906112565),(1902,981897982155882520),(1903,117110136324243),(1904,9408979012006815711391),(1905,8634089656273023344775),(1906,633902378470239620021729198242),(1907,5192923331761572821935160869372066),(1908,869299193969426585),(1909,62266801009150399167463567),(1910,549711270947254738864305225870),(1911,106389051217824415410806801),(1912,73751264213560905472090245),(1913,1013431976379072665),(1914,73752924623204367514050724),(1915,73752924623204365970473093),(1916,131957436235919),(1918,7121271975400583848105),(1921,1148541614467629209),(1922,1603336998385950756),(1923,9335097462319832539309),(1924,5704785945),(1925,12415737881),(1926,1031442526463664276),(1927,8560118009301034106889),(1928,96716463925156082222358557),(1931,1076460928202301606),(1933,8781695141208259223753),(1934,1067469673342738564),(1935,138003609215174),(1936,9408911456363406213310),(1940,1031430430090764457),(1941,693273020434010430175254290440),(1943,574474002033391393989526339718),(1944,8449599694789079015572),(1946,73753035317191154398240964),(1947,855786745887121574),(1949,77380587633871626576560285),(1952,631425893486041697988612956322),(1953,77379554494593114159308960),(1954,1148557009173881015),(1955,1080994217999302833),(1956,869295895434616998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3407882430255 0x4aa27ec3f7014e 0xba4297840d00ae 0x3c438183130dea) (w 0x7ac0538caf069a 0x165c3c245ed87ee 0x1ace431899d12da 0x17b41f982570255)) (q (w 0x3c405383f709fa 0x6ac42640a7869a 0x67c3ff42579002 0x2f1a12bc257032e) (w 0xfde32e83f38cfe 0x25e227ec55512d9 0x24aa2f6c4d3099e 0x18723c2c6e90692))) (q (q (w 0x16c439748a99e86 0x2f1e2ea854492c3 0x32be27385af0c3d 0x35461db83450649) (w 0x30826abc55d12a9 0x357a6bec3450442 0x38d427f4d5f85ca 0xe42a14d8581ca)) (q (w 0x2f3e2218bce9b4b 0x36fe00180551b81 0x370627484dd0011 0x1c9a6e4c74d1a45) (w 0x14c26f1cc990d32 0x4ca6ffc6e50de2 0x5c3c94133802e 0x9ae00b826a8f27)))) (q (q (q (w 0x99a00bc0170089 0x17ba022c057043e 0x198478d4e038aee 0x88433186569c27) (w 0x7d446f4e4d8c4a 0x5440b74e539326 0x39ae00280250042 0x39e614882850db5)) (q (w 0x24b2740c4cd0d89 0x269c0098009001e 0x1a4427186d69d13 0x16e42d28edc9d33) (w 0x15dc25e8edc9d3f 0x129c3a78e1919b6 0xe3437e8d151422 0x3a841dc882e9d43))) (q (q (w 0x3aae284853e9d43 0x5be0b7817b02e1 0x38620bdc4a117e9 0x6c1304bf59e82) (w 0x1bbc55e4ebd84ce 0x322664480b0957b 0x3b3614a829302e1 0x31025a6c1ed1699)) (q (w 0x36940934efb8686 0x1bd41a383209dff 0x307c22a85429e03 0x338403f80b29e27) (w 0xa2c2004f1580ba 0x9dc1ce4f198526 0x113c32c4f1b84da 0x159c56b4f238446))))) (q (q (q (q (w 0x328410c8b109e4b 0x2a147194b11864a 0x3b41a18c329e4f 0x3cce54c87489e5b) (w 0x3ce6253849d0c35 0x25fa719c3731c65 0x14aa79ec96d0a9e 0x3cfe21180ef0ada)) (q (w 0x108c295801908ed 0x3d0e5ee89229e83 0x25dc6b586611a85 0x123c244867f0a9e) (w 0x195a7a5c6810926 0x198c31f4f4d8cbe 0x195c01f86549e9f 0x3d4e22789989ea3))) (q (q (w 0xc4c37b80c50f21 0x3d563408683199e 0x34ea7abc6e70a89 0x140437b4d3b81de) (w 0x1c0c17286810d06 0x35ac6a989889eb3 0x12242ad855312ee 0x26e47adc493091e)) (q (w 0x2d2e5a5831e9ebb 0xb827afc1c90315 0x2d2a7b0c6690cca 0x248c1108329066a) (w 0x1c125a5c33d11d2 0x124c76e8b4b1eba 0x3d0c4dc8489091e 0x88419988e8891f)))) (q (q (q (w 0x342448383250e0a 0xd1c4918f431372 0x18f2249c48f1246 0x4925a5c63f1da6) (w 0x3b43c84ed381ce 0x27540584f4381ba 0x76c2aa89a69ebb 0x4a42474f63891e)) (q (w 0x25dc2498f630a8e 0x3d964dc89990886 0x4b400c80df081d 0x123c4618f631eca) (w 0x26e44cc844312ee 0x248a461c4930a8e 0x230e24788c3068e 0x124c461854f1311))) (q (q (w 0x26e44cc844312ee 0x2662461c9b91ea6 0x124c461854704fe 0x3d8e1a381289ea7) (w 0x36fc21b822b004e 0x76c277806b08ee 0x3d2c4bb89a71ec2 0x1954124854f0a96)) (q (w 0x262424985470cba 0x123c4dc88c31ea6 0x122413c867f04e6 0x19a416f42498d02) (w 0x25dc6a184898cca 0x19fc139854f1332 0x123e124868104f2 0x92413c82730911)))))) (q (q (q (q (q (w 0x1b4c65a89c68913 0x9e413982dd05be 0x76409642dd8492 0x96c333825905c6) (w 0x15544cc89a705ba 0x9e4139848912ee 0x3d6c42285470492 0xb7606f812a84e7)) (q (w 0x15544d38c43138d 0x151c280844312ee 0x19fc13986551332 0x9ce24789890d02) (w 0x92449e81050e0a 0x9c060840e85c7 0x123e76d89068913 0x124e17283430e49))) (q (q (w 0x1c96340867f1981 0x377a461c5011aad 0x33062d486fb0a02 0x123a6a1cab10a7d) (w 0x92449e892b05ca 0x248c392825904e6 0x17543a4424985c6 0xc7a12cc67f0d06)) (q (w 0x9244dc427385ca 0x19fc34189668493 0x1c9651c83d685c7 0x11f24b3c6e9063d) (w 0x1bfc31f4d5780d6 0x355e2b38d569b7f 0x1c5a7a9c1b307b5 0xf2c5f0458f8b1e)))) (q (q (q (w 0x3d6e70e85428e2f 0x9fa7b0c5d51741 0x15027b2c22d007e 0x157c7b24f67807e) (w 0x3dae01f84549ed3 0x116a5dcc3371771 0x4a222dc62b16c6 0x35dc1ee4b6381d6)) (q (w 0x70c6098c1e9aef 0x3dbe01e84549edb 0x1a0c3a183b91245 0x2dd27b8c67f0ea6) (w 0x271a5bac67f0d06 0x3dc64e0893d1ee2 0x21142ad8f739d86 0x26e46a289989eeb))) (q (q (w 0xf5434085f30ec6 0x1a064e089770e2a 0x1a044d38751138d 0x1a067b889c11eea) (w 0x156c4d384ed12ed 0x1b743828f758ab2 0x92433e867f0d02 0x21147b8833b1382)) (q (w 0x269c2ac8f728d03 0x270434089c30eae 0x3dd47b94681908a 0x19f433f86810dba) (w 0x92642289c10492 0xe9a33ec5591d85 0x13bc30d43a78ac6 0x3dc615c83d68d03))))) (q (q (q (q (w 0x3dce2ea8d7f1371 0x156c4c489771332 0x1c144e388450aa6 0x2114474833d134e) (w 0x2114474833d19ee 0x3dde1a089da9eeb 0x11527bcc74d05c5 0x3b0c49e4f7b9256)) (q (w 0x211434189c717ae 0x271a7bec999134e 0x156c4c489771ee6 0x269c4228f7d0aa6) (w 0x33dc7b9c9231332 0x1d3c5ba4f7d908a 0xcec49e8923138e 0x2dd642289c31efa))) (q (q (w 0xdac4d887011ea9 0x16440ba8afd11c6 0x298444589890336 0xb944cc8ced1eb2) (w 0xcd449e8923120e 0x2dd47be83290676 0x9244228f730ab2 0xd1420142499eea)) (q (w 0x187427785729117 0xedc4454b758c3e 0x19fc3418d0e9117 0xcec49e8923138e) (w 0x9242e388451efa 0x19fe5d2818a8493 0x4b46098da50f21 0x7429546838492)))) (q (q (q (w 0x1d6c2d88e3c8f23 0x2e2e07a8b8a908b 0x11b623684670c81 0x3d0c37381cf1755) (w 0x3aac5f3853f0d06 0x159462d834305ca 0x9642ea8f790492 0x248c12cc2e30eaa)) (q (w 0x1c147a589b88d07 0x26e24d8cdcb1362 0x1bd41a48d0f9256 0x26c447485d50a7e) (w 0x3d844c48683120e 0x1d444e082490aca 0x270c1718755127a 0x241a341c9231ef2))) (q (q (w 0x1a0c197892304b2 0x26641718755127a 0x1c1212cc9a7138e 0x343c08242e3820a) (w 0xd0c4c4854b0e0a 0x92412c8f5905ca 0x4aa247c48f1332 0x354c4dc468381de)) (q (w 0x15542a589771312 0x24f44cc8259091e 0x24f62f48282891f 0x8b2247c48f1245) (w 0x15047b389770886 0xc9438285470aaa 0x92413c8f01068e 0x966247899904b2))))))) (q (q (q (q (q (q (w 0x248a13cc5671c81 0x123a4bbc48f1a12 0x25de491897717ba 0x123c4918bdd04b1) (w 0x25dc48388e90666 0x271c74b89b884b3 0x123c491824906a2 0x152c76d424984b2)) (q (w 0x123e2b3895084b3 0x1512474c1cd16c5 0xbb45c749078dea 0x25de01c85449247) (w 0x37224c4cf7b0a89 0x1d3466d49998bba 0xec152822c934f 0x6f455583cb0316))) (q (q (w 0x1d5c1cc8f3a9363 0x21b4555884c9373 0x17744d849c190ae 0xf2c3a887469363) (w 0x271e1c68ed49387 0x21b442b8be910b1 0x21dc4cc894296c7 0x3f25c7c935121e)) (q (w 0x2f7606a8d33004a 0x29aa687c0490479 0x2aaa6e4c38d0eb6 0x249c44789cd05ca) (w 0x249c50889289c7b 0x29ec59b83269d2f 0x92437c875b0802 0x21243a68e4e966f)))) (q (q (q (w 0x20b441e884b1046 0x21f44cc897c9c9f 0x323c4414ed5922a 0xc8c0f689f69e77) (w 0x3d0e124834305ca 0x3d2e33284ed08e9 0x1fa411480dd1259 0xb947a183231de2)) (q (w 0x3d564d189ad0686 0x21f27acc66508e9 0x334a7b0c915191e 0x1643f74f73872a) (w 0x3a41c58cd29eeb 0xd0c54a4cd3869a 0x3cec48d4a9581d2 0x3de61a183229e77))) (q (q (w 0x303a72bc56f1cad 0x3a844254f7b868e 0x334a750c82d1092 0xee41904cd3839a) (w 0x249a7bfc3471efb 0x19627c0c9cd17d2 0x7b413e4f838452 0xc8419183af076a)) (q (w 0xd0c4934f858492 0xb947bc4f879092 0x2cdc37c8d389f13 0x197c3548c82966f) (w 0x215c1c9890e9a73 0xee44508a989f17 0x19ac3204f8d8492 0xeb43c94f8f8d16))))) (q (q (q (q (w 0x2d8c42a43ab8756 0x243406a892896c7 0x3e4e1a6830e9f23 0x29727cac03b0459) (w 0xa346458aef06b2 0x1c1c61c8f8f03d6 0x13043a44a5d8492 0x15bc1bb4f8f8316)) (q (w 0x2e5e5cb80ca86ef 0x341a4a2c0211289 0x247449b8d078772 0x1d3c3a689349f2f) (w 0x18943548f4c9f33 0x3e6e1dc87449e9b 0x23c27cec3471841 0x1d5c4844e979d2e))) (q (q (w 0x3cec41e4f9f91fe 0x23cc3838f9a9e77 0x23cc3a7890d11e2 0x1adc5e04fa1921a) (w 0x3e9632f863c9f47 0x3e927d3c6990415 0x242437c8fa58c4a 0x28164808903140a)) (q (w 0x9f23b8c2490ee1 0x9244f4427d8492 0x2536124894c93d3 0x2ce2428c24910a1) (w 0x9241c34b398492 0xe0e1248382870f 0x2d62579c24915e5 0x9245ef4b598492)))) (q (q (q (w 0x2fee1248bfa97bf 0x2a0a4a7c249129d 0x92454c4a838492 0x30661248c189533) (w 0x2be263fc24918fd 0x92464a4af98492 0x2c2e1248b0a992b 0x27da615c2491855)) (q (w 0x9245dd49f78492 0x32861248ca09777 0x2265dc2491975 0x92466840098492) (w 0x30761248c1c99a3 0x29ea5dfc249177d 0x9246704a7b8492 0x3e124800e99c3))) (q (q (w 0x35ca009c2490025 0x9246c44d738492 0x31be1248c6e9b13 0x35e23b4c2490ed1) (w 0x9240674d798492 0x28ce1248a32819f 0x15c25e9c24917a5 0x92434445718492)) (q (w 0x365e1248d968d13 0x29c2018c2490061 0x9247034a718492 0x37be1248dee9c0f) (w 0x2ff24a5c2491295 0x9246b14bfd8492 0x2b6e1248ada9ac7 0x2c5a5fbc24917ed)))))) (q (q (q (q (q (w 0x9247734b178492 0x3b961248ee49dcf 0x3b8a526c2491499 0x9246e04ee38492) (w 0x11e12480469b83 0x3c52799c2491e65 0x9245a64f158492 0x2fd61248bf4969b)) (q (w 0x22fa124c2491621 0x22ec46788c71e9a 0xd3441748bb83da 0x2c465ac830f067e) (w 0x3ea60e681db10c9 0x26b24a7c75d129d 0x23da79dc8ff1e76 0x1aa432a4fab8012))) (q (q (w 0x3e767ce88d89f5b 0x3ebe4148d29105d 0x334238fc5990e3d 0x3ec61c686fd1b32) (w 0x3ece004801311b1 0x3ada7dac0130fdd 0x3c4894eb78d4e 0x21a27dbc0090026)) (q (w 0x35f20ddc93f0376 0xe243b84fb985ca 0x3ef620184051f77 0xb2c5ac877107fd) (w 0x3eaa7decfbd057e 0x1dc27d5c013001e 0x3efe1ff84050596 0x19b40fd868f0c7d)))) (q (q (q (w 0x3ea606c8fa89f83 0x19b40fd868f0c81 0x340f68f9c9f87 0x3e7600881ef000e) (w 0xc4c4a682e71499 0x1bf41c68d99061e 0x3f161c08a4c929b 0x1eb2538ca7114c9)) (q (w 0x100a7e3c0090026 0x29c27e4c771149a 0x1bf41c68d990e9e 0xffc1d78a4c94e3) (w 0x29346644fcb880a 0x33267e5838118fe 0x2d3a7e6c2e71955 0x1cb437c8bc10d96))) (q (q (w 0x3f3e30f87070e56 0x62a7c6cf8d0e89 0xaa052c0a51dda 0x198c7514fd180fa) (w 0x240078fb49d47 0x3f4e0d787fe9f6b 0x3f560f781eb0629 0x20b252ec74b14b9)) (q (w 0x3f5e599882301b2 0x1cbc04180850d41 0xf341d84fd982e2 0x3f6e1c3872c8763) (w 0x1c147eec33b105d 0x213e4278f729fbf 0xf2454c838314d1 0x3dce10f8f7894d3))))) (q (q (q (q (w 0x3efc1bf838f1f91 0xe1c7e7437f8eaa 0x39c4964f798e9a 0xb3c13e4fc981b6) (w 0x3e744a54fcf8586 0x76c0e788589297 0xf1c1e0827c9fc3 0x222e7e2888a8783)) (q (w 0x922750cea11061 0x3f161dc83fd0596 0x3f6a124ca990491 0x527edc6cb0d62) (w 0x3f8e0048013001e 0x1caa5decbbd105d 0x20d27f2c6fd15f2 0x3f9e41180e101e6))) (q (q (w 0x24aa7b9c2e51ee5 0x3e8c7bc4fe985da 0xee416584029ef3 0x16c47bc4feb8eaa) (w 0x3f1e0078fc69ef3 0x9f27d9c00f1f65 0x164c4364fed875e 0x3fc6172892a9fdf)) (q (w 0x30c61c38c3104f9 0x28c27f9cfe910b9 0x3fd6334892b0de6 0x3fde0f58d331195) (w 0x9f2445c88b1f95 0x7244454ff986d2 0x2934134488b8eb6 0x3fee0ff8f290cde)))) (q (q (q (w 0x97a7f6c3b51fd9 0x3b1210dc21b00ae 0x136c30f4ffd8ade 0x1d745fe4fff8eae) (w 0xf0459d827ca003 0x2a4e5498ff49677 0x2f7a6f5cc7f1bd5 0x3fd67e58bfb057e)) (q (w 0x1962801c1c30251 0xf247734f2f9e5e 0x1b165ae86c4a00b 0x2d76270841f08ed) (w 0xb943f48f851615 0xb9477e8b58a00f 0x402e22b8478a013 0x195a806c1fb16dd))) (q (q (w 0x2cac1e2500f8d5a 0x13cc31143c584fa 0x404e2ed8ffea023 0x28f659884cd1479) (w 0x305a80ac7571bc9 0x2dbc13e4c178732 0x40662508430a02f 0x2be44588c4b202d)) (q (w 0x19bc13282690536 0xfea458c1ff00de 0x15c42e501783a2 0x18c02b87eea037) (w 0x3a41c1830ea03b 0x164c0d68a3ca03f 0x18fc0138f1c947b 0x16bc0094f1d8c86)))))))) (q (q (q (q (q (q (q (w 0x1fb428950218b3e 0xe4c47947ed8d0e 0xaac1c3502390aa 0x32566c58c94a04b) (w 0x2a3a6c5c1d51fe9 0x1ad45e04ff58b16 0x1a3420e8640a04f 0x40ae2bb85bca053)) (q (w 0x312e7228c4b1e39 0xe344a681191f7d 0x16742d68faa929b 0xbf4288871aa05b) (w 0x40be35a84528a23 0x1fb2818cbe7081d 0xd1460747ed882e 0x6c426985fea067))) (q (q (w 0x12c15e8d76a06b 0xf1c1934d77835e 0x35f42ec86bca06f 0xf8459587449afb) (w 0x139c31150398596 0x40f627186e0a077 0x35f26c5c3451b15 0x2cac3a1903905d6)) (q (w 0xdfe0ea837e9afb 0x10127dfcbdf1f7d 0x3efa81cc1cd17be 0xafc2014fbf839a) (w 0x9827dfcfbf077a 0x3efa81fc1eb03da 0xfcc4f54fbf839a 0x9f21f9c31f05d6)))) (q (q (q (w 0x2922160c2cd0582 0x3932524c5b1070e 0x3fb41fe50418d6a 0x410e1a282d90d26) (w 0x3eca7e2c3451f89 0x21b2822c59d0b5a 0xa7453d504781b2 0x7d4546851494f7)) (q (w 0x31360268c4c951b 0x1d1411bc2370ee1 0x1d0c25e8cdaa093 0x1844535504b8e0e) (w 0xc92826c38d19a2 0xa2c3b8504f854e 0x7345658a4307fe 0x1a4c54c4acb8726))) (q (q (w 0x3e9c32150518602 0x190a7d3c6f90c7a 0x1002829c4250412 0xccc058505598fe) (w 0x2aa45268266a0af 0x416635b8e189553 0x280a82dc6b70cad 0x60e0c581830ba2)) (q (w 0x31fc1c8877120b1 0x222e1a2888a9407 0x1f1a82ccb291fd9 0x41760098009001e) (w 0x3082181c7f30605 0x365a82fc89d068a 0x7fc625489b9136 0x16b46804c4b8696))))) (q (q (q (q (w 0x2d3482d50618b3a 0x1074582505b84fa 0x37411487ea960b 0xb941a183130646) (w 0x1aa43558d02a0c7 0x419e349827ca0cb 0x3b92711c6ab1c45 0x41a61c3839b0d62)) (q (w 0x1cba835c1a510c9 0x9f2836c7090b4a 0x41be375870b1ace 0x59a838c65f15f5) (w 0x1adc1c35073852a 0x2de283ac39b1dca 0x16e439350778d7a 0x127464c50798d2e))) (q (q (w 0x41de8259076a0f7 0x1c9a83ec3590739 0x1a74396507ba0f6 0x40da83fc38704fa) (w 0x1adc5f65081844e 0x3242c2850ca107 0xbac58683690193 0x2f3e2b18bcea10b)) (q (w 0x2e82692c5df1a49 0xb947964ba18ac2 0x33062ae8cc09e5b 0x40a27f8c3411fe1) (w 0xd2466550298cd6 0x295e3a68a569997 0x18ea65ac7511969 0x158416e463b8e02)))) (q (q (q (w 0x1161a4804485bb 0x29c24dcc6fd1371 0x1c048294a718696 0x388e3328e22a0a7) (w 0x362283cc6f920f1 0xf845fb4d898bd2 0x281638a8a0487c3 0x3fea5fbc34b2011)) (q (w 0xe0c1e24ffb8696 0x3f2e1a28fca878b 0x40027dec34b1f79 0x1d4c5fc500183aa) (w 0x3fae1a28fea97f3 0x3efa458c34f1161 0xd146644fbf86a2 0x40263a590689993))) (q (q (w 0x3c52231c70308c5 0x175c7b64f15800e 0x3f361728fcc9edb 0x29a2052c00b0149) (w 0x1d2c7ed4a698682 0x2b2e3a78aca9fb7 0x312a821c7592085 0x3f545854c4b8e02)) (q (w 0x41363ad904c9617 0x3f124a6c3511299 0xe645314fc58e9e 0x18ec1264a638dfa) (w 0xf8619f83e0849b 0x2fe231dc32b1b95 0xd1c4a54bf9868a 0x372e0eb8f149297)))))) (q (q (q (q (q (w 0x3db278ac37b1e4d 0x12340524f278aca 0x25363a7894c814b 0x29aa7b6c4170a2d) (w 0x419a535c3990b62 0x419e395872d0e16 0x411652b9045144d 0x41a60d7804b022d)) (q (w 0x3d1e3948f470809 0xc9a843c4a10e4d 0x290459d50898dde 0x13540044a418782) (w 0x33ec521508b89c2 0x423609d818699f7 0x4b26f7c3471bdd 0x1bac5b7864508e6))) (q (q (w 0x3fb454186990e52 0xd1c20283ff075e 0x6cc41144738df2 0xe145f24b6f835a) (w 0x174093508f8dfa 0x424e0de861ea123 0x215a84ac4dd0c3d 0x36447c509781b2)) (q (w 0xd347d8509990be 0x1a74004509b83b6 0x35a454c8300a13b 0x3a9626a8ea4a13f) (w 0x2d2a850c6f30641 0x428e3129071051a 0x3f3e7e78b2520b5 0x20b2852c3490491)))) (q (q (q (w 0x33c413e50a78676 0x21ea678c6fd15f2 0x359446750a98026 0x104a855c1ed03e2) (w 0x42b600780130012 0x42be37586e50e55 0x254a853c32f214d 0xbc10b50b1950a)) (q (w 0xdc414c826b0f0e 0x428c407402f86da 0x17f210bc65f0d16 0x141453e426b8d8a) (w 0xee4825429981c6 0xdc65018a0886db 0x2dfc362c0250a55 0x31f44fa4787885a))) (q (q (w 0xc8a407c6fb0e0e 0x9f253ec1ef03da 0x1d2c4d64c7d844e 0x15a460450a38eae) (w 0x1f407a81709813 0x42d604f818aa167 0x198457050b78bb6 0x29ec20250b98c4a)) (q (w 0xa7413e4a7b87fe 0x18941008b7ea177 0x104c2078a30a17b 0x42fe24c84329463) (w 0x11fa860c2eb064d 0x15a474750c389de 0x43160e98e209d1f 0x431e55e86d113d5))))) (q (q (q (q (w 0x125400780130819 0x14c2864c42d084e 0x2406780130822 0x29ea067c495001e) (w 0x32243824a7b83aa 0xe4c3ad8a7aa197 0x433655f801294f7 0x4322804d0091511)) (q (w 0x16cc7d550cf8d6a 0x2640c150d18b42 0x434e00e81268307 0x24b27f4c3491fd1) (w 0x326a86ac0df01de 0x26405a4c9b826a 0x10442068954a1af 0x3c0048013092a))) (q (q (w 0x188c45488c109ce 0x1d5c2b585a914a2 0x21467f68850a1b3 0x41c286dc43312a9) (w 0x415c38250718df2 0x1c963928956a1bb 0x1bec2d085030a51 0xd440378ac8a1bf)) (q (w 0x438637a831e9593 0x438e16c834b07f9 0x43961a581f70621 0x2fd61c8877117e9) (w 0x1b72873c2eb18f1 0x43a62588693050e 0x3c20880fb0a61 0x432424a80130012)))) (q (q (q (w 0x3b9a875c6fb0d2e 0x45a1e6c707079a 0x3ea181c0d10606 0x76c86c50ed8026) (w 0x33c00490eca1df 0x188c45488c109ce 0x1bec1c983f11cfa 0x2bba067d0ef0b52)) (q (w 0x43a63578ee521d2 0x83a876c5cf1c4d 0xb94699833f199e 0x3c4398420f871a) (w 0x419e63f90668e63 0x43be2d085b31d11 0x7bc1c6834b0621 0xcec47950f183d6))) (q (q (w 0x377c86d50f3866a 0x417a86dc5a90df6 0x186282fc1ef03da 0x1a8461d50f589aa) (w 0x3264377838d21ca 0x186287bc6fb0b52 0x372287cc56909c2 0x1bb486d50fb867e)) (q (w 0x33c61d872b0d22 0x188a067c5a90df6 0x1cac83d83f187e2 0x225c1f8817aa1fb) (w 0x43f437690db0a52 0x33e2d486fb019e 0x25521f8c6c10db9 0x1bec86490eb1d52))))))) (q (q (q (q (q (q (w 0x125420848978b52 0x1bb483c800f1d53 0x225c4aa82991716 0x34d214cc5a92192) (w 0x76c6f74897868a 0x34d62ec902692ab 0x409e16c8bf5112d 0x37ba83ccb271531)) (q (w 0x38c441e50db83ae 0x21b46918856a1d7 0xb26164827c9a47 0x1a8287ec0b10e09) (w 0x271c8114f199e32 0x408e6358704938f 0x43fe2b6806b08fd 0x44060eb83470805))) (q (q (w 0x440e210856d0a51 0x2262882c229063d 0x15b47234d999b32 0x401e1a19006a20f) (w 0x37366888dcd02e1 0x44262db8af11c91 0x22aa885c66108fd 0x2172564c1ed1592)) (q (w 0x3d8447c510d81be 0x1ffc72c884c9ec3 0x3a2e3ac8e8aa21f 0x11e2720c56d1c81) (w 0x2172888c66f0842 0x1d6487151138132 0x34ca82cc38d20b2 0x43cc38250e383fe)))) (q (q (q (w 0x445e0048410a22b 0x3cda88cc0c101f5 0x1c12554caa9075e 0x3bc64f4f379eba) (w 0x4476010820aa237 0xf363a683cd1dc1 0x11d25b0c50316c1 0x212a770c47f0072)) (q (w 0xf8c6e94a5b94b6 0x3c426e9c6f518fe 0x37c80d4f1186e6 0x304c88fc12d2037) (w 0x135c2718008a243 0x1a060e98680a247 0x343a892cec31271 0x2d4418b4d0f8576))) (q (q (w 0x449e114832696a3 0x9ce110834104e5 0x1912894cec31079 0x1ffa895c209085a) (w 0x255a3ffc1ad036a 0x6b41b983dd1472 0x44b625c86bc9473 0x42242a282a70ca6)) (q (w 0x44be3a287470dda 0x1ef2107c6fd041d 0x158c29e5131882e 0x2c9413e51338baa) (w 0x1c343878d670caa 0x1aa470387430dd6 0x44ca89ac3b90ea6 0x98289bcbd70dda))))) (q (q (q (q (w 0x303c49d51398682 0xca482b832f0442 0x3fc4082893a981f 0x1c14607890517d2) (w 0x24864db89c51242 0x24ee22186690cb1 0x303e6ce873f0cb5 0x31226cec33719ed)) (q (w 0x35fa624c1f5082e 0x26944ba913b8baa 0x154c2ac855b130e 0x25d42aa89a4a27b) (w 0x210c2a388b91886 0x110c781513fa27a 0x152c2a789a512ea 0x210c89f8501130e))) (q (q (w 0x265c4db8921227a 0x3dac1924921938a 0x261e032868292eb 0x14f24d2c0f91865) (w 0x415a4dbc5010aba 0x156c76149c58442 0x320e3558c82a27b 0x17ea89fcdad0819)) (q (w 0x446c29445cb8b96 0xae451c45fb8a56 0x1f8615187e09473 0x13e26dcc74d1b71) (w 0x2306243848d1182 0x2304276889320f5 0x1bec281859d0e12 0x446e5f0899e9183)))) (q (q (q (w 0x167430e81791d66 0xf344cf51418e12 0x450455985891166 0x446a1e6c59d0e12) (w 0x1b9c2c481790a7e 0x167430e8709079a 0xf36324883a82f3 0x77c53c90a71d66)) (q (w 0x13bc0bc861d0e12 0x45061ea859d0c32 0x11ea8a1c27b0291 0x18d46278457023e) (w 0xe7431286330c6e 0x1c9c83d8de30dee 0x1c24243848d0e56 0x237c3c28994823f))) (q (q (w 0x3641b98ad11232 0x1be437e899311fa 0xba4005811e8c67 0xd741ce815d0292) (w 0x1c24243872b1bc6 0x63c2ce86330b0a 0x266c0e7886307aa 0x336c4cf411f89da)) (q (w 0x1dd41ee463386b2 0x18cc1ce88b11eba 0x41ec6f1836b0d0a 0x1624373872b0e4e) (w 0x22cc4cd82bd023e 0xf548a081cf1d66 0x18740c78709090e 0x186427681790986)))))) (q (q (q (q (q (w 0x3acc550411f8b3a 0x18ce2ce861d0be6 0x1c245368e3911f9 0x1674499883b0aa6) (w 0x1dd619a882e8c6f 0x47c3198eb30c6d 0x1864277881a823f 0x13bc08f8815179e)) (q (w 0x265208fc59d0c32 0x13e4759899f1c4e 0x1c24243848d03b2 0x47c2ce861d0c32) (w 0x267c7ed8aee8c67 0x18740ef8eb31166 0x1864279863302f2 0x153c41b46378b3a))) (q (q (w 0x3acc41d48b18aa6 0x105c5b44c4f8c66 0x23f419a896d0096 0x313c75988151326) (w 0x18dc53681d51fae 0x63c384901509e6 0x167430c84c30c3a 0x18de08f86331162)) (q (w 0x2da64998ec31075 0x13e40ee8eb31162 0x123408f86330c6e 0x167430e8619090e) (w 0x18ce460897e823f 0x167430c861d03b2 0x57231bceb3023e 0x394447e8589070a)))) (q (q (q (w 0x5762ce87090a06 0x57441c8f3d1d85 0x24cc38487830e56 0x5e431b863303ba) (w 0x3acc2ce861d0c32 0x44642c4415d823e 0x1bec2818e511bbe 0x74c0ae82f312fe)) (q (w 0x186438486370c66 0x3acc08f859d0c3a 0x2304759897e82bb 0x167430c815d09de) (w 0xcd470e811f823e 0x1c242ce8a7911f6 0x2b4059415d9072 0x267c7bc899482f3))) (q (q (w 0x1cac2c4815f02c2 0x1bec281855d1166 0x47c2ce870902ba 0x373c31a86f682bb) (w 0x1406380c10a62 0x1cac1ae87270292 0xeec88d46338df6 0xa4c13e839d0c66)) (q (w 0x1cac393858906ba 0x25fc37d85690a06 0x47c2ce87091166 0x227c5b4415d82ba) (w 0x151c2ce870902ba 0x42047b5415d823e 0x263c5eb8916873b 0x157441c8ec31262))))) (q (q (q (q (w 0x47c2a3870902ba 0x15ac2b2897e82bb 0x3b9a0aec11f02ba 0x15944cf46338dce) (w 0x1e0e4cc811f0c6f 0x3c6244fc999133d 0x1a4c5c781c9076e 0x2e3a460c1730be6)) (q (w 0x17cc460872d0722 0x2a2c7b648c182e6 0x3b5469189b51c66 0x429c4cc8173121a) (w 0x151c2ce84871182 0x5747eb811f0ac6 0x378a460c7831606 0x9f44608de50df2))) (q (q (w 0x167438484871fca 0x233c44f8ab3028a 0xe7419348c19332 0x1b9c1e385630a8a) (w 0x3d7c1ab439d8dd2 0xc9c1908219054a 0xe7488d4a79878e 0xf1c08f8709091a)) (q (w 0x158c88d439d9182 0x189c31a802b00f2 0x71c37b84910126 0x6340c585850286) (w 0xc1c1828225054a 0x31047bb83272102 0x9d41368abb05ca 0xe743958727078e)))) (q (q (q (w 0x167408f87831182 0x403a0a1c4870e12 0x151427c84550da2 0x274051911b0ac6) (w 0x31b430f818b0636 0x162409d8f1b0392 0x50c53c86f30dea 0x1cac39383c7091a)) (q (w 0x47c3c188c1073a 0x28e24387090b3a 0x50e0f781f10ded 0x20020c6c33b121d) (w 0x31fa13ac1af0332 0x2622183c3e3152e 0xc1c39586e914c2 0x448a1431b868a))) (q (q (w 0xf1e01f8326873b 0x8340158d590921 0x24c39586f9085e 0x9c41b0835d06ca) (w 0x141c38484870292 0x353c13e402b873a 0x13445af40939fda 0x272c4da88210f66)) (q (w 0x25f45b681170efe 0x20ac20b87b086cb 0x20dc3fe8847107e 0x1a4c0ae8fd706ca) (w 0x10e408f85470d0a 0xe44396872b0df2 0x31c2a284550126 0x1e4015800b028e))))))))) (q (q (q (q (q (q (q (q (w 0x75407f839d0636 0x12340c781c903ba 0x2f5c559859d14da 0x15742b285070e12) (w 0x1d6c2e6811f0ac6 0x1a4c1c8872c86cb 0x151422a8093085f 0xac0058147018e)) (q (w 0x121c24684f900f2 0x1c2453680ff0a0e 0x19ec32b84548057 0x100437c800b063a) (w 0x378c35f8149215e 0x9b4138839105a2 0x31c049845480f3 0x31e246800b028e))) (q (q (w 0xd743968b371e31 0x1e47f680c70292 0x1c245eb8487091a 0x33240158e2115b6) (w 0x15942ae85630c3e 0x16743ad8ab3023e 0x173428385450b9a 0x27467090548057)) (q (w 0x191c863832680f3 0x115403c84f9174a 0xedc0c58545007a 0x141c243848d028a) (w 0x1a4c7f68400818f 0xc0bc41459b2e 0x33840808019076a 0x2bc478c86a10106)))) (q (q (q (w 0x1cac37c814509f2 0x2afc1c988450282 0x121c24680c70056 0x1594559870914da) (w 0x187c08f85630aba 0xae2e6859d0eb6 0x2d3c0b890c50121 0x28c37c839d0726)) (q (w 0x4400381430202 0x29b4243802b04de 0x141c55987090b3a 0x173408f855d0aca) (w 0x3d741b2802b8eb6 0x7240ea839d0636 0x173408f85630056 0x12343ad8ab30a0e))) (q (q (w 0x1caa015c59d0e12 0x20ea048c6e71ba6 0x173c7cd40a3866a 0x31c015899e818f) (w 0x3342015c75b0e12 0xffa0a0ccc9067e 0xcfc1c682051fda 0x2ca47c241459a66)) (q (w 0xc7a0a3c2e5067e 0xff444d82e10ed6 0xe343ad82051fda 0xcfc56d8d3305ca) (w 0x2f7218dc7151fee 0x180c4bf83659d56 0x29ac6e4904d0b52 0x3fdc19f831b0282))))) (q (q (q (q (w 0x373a0a0c75b0e2a 0x263c4618c3b1aa6 0x9b41c883b9045a 0x1d6c7c283210646) (w 0xe76176800b000a 0x266c10a8f4920cd 0x42c43c48d0f0472 0x29ec431823981a2)) (q (w 0x264c72985a90092 0x25fc41d88df102a 0x3d743ad839d11fa 0x263a1cecadb0282) (w 0x1b8c37d897f17ae 0x263a1cec39d0b0b 0x394231ac97f1b1e 0x14042ae8cc101f6))) (q (q (w 0x394c02482388c8f 0x237c40a899310c6 0x29ec32388fd1076 0xe742c286350b52) (w 0x5047ae875b15b6 0x5ec45484948473 0x191c2d4839303aa 0x22cc457855d1186)) (q (w 0x10321cec75b0022 0x39b46b88d6317a2 0x15744618cc1019e 0x33e015875b0a02) (w 0x16164cf83711329 0x33e2d486fb019e 0x18d2350c5d31ffd 0x5041ce8239019e)))) (q (q (q (w 0xe4488e40cf8056 0x1a5c256872d1926 0x8e63ad84e1083a 0x14fa368c5d321e9) (w 0x157414c87838ba6 0x1be42c247b18a02 0x1d6c2d4802b0f62 0x5041ce80cf0c6a)) (q (w 0x1bec2c240cf8056 0xe743d881418b52 0x33c015875b21c6 0x50645981408f63) (w 0xe3482c817b21ed 0x23063ad87151fee 0x174c1f1817b0025 0x191c1768eab0642))) (q (q (w 0x23041ce8d8b1992 0x1ec40a0855d1186 0x33c1a2802b0eb6 0xebc0a640cf8c6a) (w 0xbb428483210196 0x103c84e872c8283 0x27ec29f85410c06 0x32b428b439d8ac6)) (q (w 0x18d608b877b1446 0x18d631a83351205 0x19cc31a82911e1d 0x184439686992086) (w 0x3dac2e9853f0a8e 0x363c015839d17b2 0x2ccc664818f068a 0x18d21cec75b1b16)))))) (q (q (q (q (q (w 0x19cc13480430aa6 0x1a64821800913f6 0x24439481f90b5a 0xe7437686e71966) (w 0x3e1419183e307d2 0x363c530892b0642 0x5045998cc9031e 0xd143ad8d8b1116)) (q (w 0xd1418340918056 0x2a9c611872a8283 0x1bbc37486f50282 0x3fc3ad8cc90122) (w 0x143c3ad8d8b028e 0x2466c788cf019e 0x2460488d8f1095 0x2444598fc5133d))) (q (q (w 0x2444598cc90282 0x35447e40918eb6 0x267a0a0c0cd01ae 0xc6c10782911486) (w 0x1d6c37e8d33071a 0x1be41b841478122 0x267c4ca89930b16 0x2a1445989530a2a)) (q (w 0x23f446f877b1446 0x18fc1478b4a841f 0xe763128994860f 0x3382183c6f9060e) (w 0x26521f4c3ef1b0e 0x2f418386118cc2 0x1be40ee88b307d2 0x267a183c75b09de)))) (q (q (q (w 0x1a5c1f4cd6b06da 0x2b6c021802b060e 0x2054027896d1166 0x51c10781170092) (w 0x20ec0a085531eba 0x1d6c067809111be 0x18d66628952860f 0x1d6c01585ad07d1)) (q (w 0x161463285f087d3 0x2ec0508079055a 0xe0463f83df07de 0x1a141f4872d16ea) (w 0xc1c4c98e530c6a 0x25b40ee8adb09de 0x10c024804f102a 0xac3ad820f022e))) (q (q (w 0x237c4598f5d0a1e 0x20ec0a085530122 0x1e6067814711fa 0x218c0c8889f1101) (w 0x1e603c883b108a 0x1a5c4c98e530c69 0x1d6c4cf836d1ad6 0x24446f8f5d0056)) (q (w 0x51c47e883b0282 0x1e603c8685019e 0x2862e985631629 0x29147558dad0821) (w 0x158c26a843d0142 0x254c48641418ba6 0x2ccc28c87c50f3e 0xcfc8268364828f))))) (q (q (q (q (w 0x1e404880cf0a1e 0x51e6568146841f 0x212c7ae88ef136a 0x3fdc10742ad9162) (w 0x33c38a85d3055a 0x162c03c8d8f0122 0x2f740a3420f8b62 0x3f1c76e8c710026)) (q (w 0x162c2d685b1041e 0x363c7ae850f0056 0x24406788b100f2 0x2434624897c828f) (w 0x1e46c78f5d041f 0x51c87d80cf1fae 0x175c30f42ad8122 0x363c15689b4860f))) (q (q (w 0x1e46c788ef00f2 0x363c4da42ad8122 0x3d74477820f00f2 0x43ec06780791b1e) (w 0x3eaa107c091028e 0x12ac3508edd01ae 0x83c0668171169e 0xab41c9884503aa)) (q (w 0xac3ad814721f6 0x51e03c8091019e 0xac24a8fed166d 0x211434c869703aa) (w 0x1512107c75b0726 0x83c2e9861f095e 0xe4c0ea872b0dda 0x83e37c80790eb6)))) (q (q (q (w 0x31f2156cf1f0e55 0xd96312865d03da 0xab41c08391137e 0x1d6c30f84b3095e) (w 0x174c0a386f91b1e 0x56405742ad80f2 0x288c3b682fd0a2a 0x45c3bd877f150a)) (q (w 0x319c410846f09a2 0x23bc436897d1396 0x7744df82171096 0x363c7ae82ad031e) (w 0x83c7eb88b100f2 0x2440a386f90636 0xe440494159819e 0x1a5c3968abd0702))) (q (q (w 0x1d6c4df88cf1a06 0x56403c8d8f0056 0x83c07f8f91028e 0xc6c03c8d8f0a1e) (w 0x24e0678091028e 0x68c44890b71041 0x13c3c081170322 0x21b44be8d030f8a)) (q (w 0x1f4207fc8b10a2a 0x22443e2804f0322 0x56628a886d12fa 0xac47780ff076e) (w 0x22c403c8d8f1eba 0x16c47eb85ad0b16 0x2440a3831b0126 0x7240ac40ff819e))))))) (q (q (q (q (q (q (w 0x3f5c42580ff11de 0xc6c049858b0b62 0x2447ae88b1028e 0x24e06780791b1e) (w 0x340a07fc5ad0471 0xc6c07f814793f6 0x1e46c780910056 0x35459940ff8126)) (q (w 0x42c44da4159819a 0x12408b877b121a 0x16b487d88ef1042 0x75407f8159028e) (w 0x3d74015818f03ba 0x1e40498d8f0122 0x2dca048c0cf0aa6 0x340c067c5630ba6))) (q (q (w 0xac3ad80911802 0x1e404985631b1e 0x10346b18f4a8123 0x4c0048da31f6e) (w 0x212a049c563001e 0x1e603c8d8f0122 0x11cc048cc6d18fd 0x15bc0ed83470eb6)) (q (w 0x1e41a38ac700f2 0x304c009810281ff 0xd1c0ed80cf1ec6 0x252c4cf40cf8ade) (w 0x30042d880cf022f 0x3ec42d4802b0ade 0xd1c0ed875b01fe 0xd1c0ed895100f2)))) (q (q (q (w 0x35aa067c0790ade 0x2420784110a82 0x33c45484950026 0x1d6c2b78ffd1802) (w 0x1e41a381db0056 0x13e404881e68057 0x76c3ad88a90c46 0xd1c56d89550056)) (q (w 0x259c2c2409180f2 0x15946f583b50fc2 0x25546648adb0122 0x1e40ed83470eb6) (w 0x24603c8347158e 0x33e03c81db022d 0x2b1c66481452135 0x1e40ed875b068e))) (q (q (w 0x3d8c6098de881ff 0x2b6c07f80cf0aca 0x16a42d88ac71992 0x76c1a3802b0122) (w 0x14f2015c75b00f2 0x17544df40798de2 0x33e01589288123 0x3fe20784110a79)) (q (w 0x17ba08bc5cd023d 0x5162a185410afe 0x1d1425986cf09e9 0x168c5b041478e92) (w 0x1ad4224865482b3 0x39c2ea81e28323 0x350c0be840f07a2 0x123c13c8de11ae2))))) (q (q (q (q (w 0xa741768ab10ace 0xbac52682c1064a 0x68e1a48ac70646 0x268c4e88edb1205) (w 0x39c207844f1272 0xf442ea81e301d6 0x37840958d4302fa 0x96c17682e5025a)) (q (w 0xc9414e8a4d0582 0xd2419182eb158e 0x12fc05541e78346 0x14e40f340ab8302) (w 0x2a0c02b8ccb0082 0xbac56382c10156 0xd24192829d0646 0x79c0318e9c8303))) (q (q (w 0x14e425b8455081e 0xc9454182ed158e 0x68c1a4832305d6 0x1cfc35f41818302) (w 0x79e2ea89a68347 0x1cb439787070ec9 0x202403588f8841f 0x34e401f8f4c842f)) (q (w 0x96e2d385288473 0xd1c800429da192 0x1ba437a8e5a855b 0xc6e0d58e0a8583) (w 0xe0638180f714a5 0xf7e28482ed0195 0x1c621f4c7630dc1 0xc4a237c7d70fea)))) (q (q (q (w 0xbcc1b583791496 0x2cac1ad8c0c88e7 0x100c1ff828704fa 0x365a1adc3b9112a) (w 0x6bc5d344bf85d6 0x332c0318a308b0b 0x3fa41a4822104ca 0x2fdc8728fec8c8f)) (q (w 0x1962350cd0905ca 0x110c367c1ed03e2 0x177c7d5475b9166 0x3d9c89f477f8bca) (w 0x110c3d4856708ea 0x1f4616c903e8f63 0x1f860f881ed0cb9 0x41c2422c37507ad))) (q (q (w 0x1bec0a1488b8d16 0x159431048958a02 0x153c63b8704913f 0x175461248c1915e) (w 0x1c142aa88b712a3 0x1f1c63b88c110ba 0x2306008800d000e 0x7c40f6800d1e5d)) (q (w 0x230646088b292a7 0x2f0244ac7071129 0x1cfc2a149558baa 0x7b40f788d9064e) (w 0x340038011114e 0x229c2b38443119e 0x22fc00680070022 0x110c3f049899182)))))) (q (q (q (q (q (w 0x22fc46089891166 0x7c40f58dbe8fc3 0x2e8404b85409183 0x2dc204bc5610a02) (w 0x1f8441449898a96 0x28c634b8644934f 0x294e383874b1871 0x3c82530c5af1d09)) (q (w 0x13060c584bb0982 0x150c6ed84bb0309 0x7ac3358ae094d7 0x11542a24a7983e2) (w 0x1d1c37686af14f7 0x12bc22a4a8b8e8a 0x2af62d38bfe954f 0x22641c686fd1b31))) (q (q (w 0x1d542ea889e95b7 0x7c40f58bac913f 0x2bc676189a683e3 0x2d1a58ac347158d) (w 0x35c6244b2986f6 0x2cde2ac89a69667 0x228244ac895119d 0xca419d833515b6)) (q (w 0x22641a68ada9697 0x2d3e82b8b4695b7 0x1c4d38e310f59 0x2d8659b800d0022) (w 0x233a578cb3715e1 0x22845b08b37a0be 0x1d6c45f4af195e2 0x2d862d5852a8eb7)))) (q (q (q (w 0xe8a5b4c1c91809 0x9bc6cc831501ee 0x226413d81eb03de 0x2dc62ad87c696db) (w 0x19244574b738e0a 0x229c44a89a71696 0x340088007112b 0x2e3e2ad8e309697)) (q (w 0x2eb62cc8df71785 0x2cde3828b371eb9 0x233c46c833f1841 0x3400381ef0022) (w 0x166c30e4bc183da 0x2d2c5e083a29787 0x2562137c26f04f6 0x2f760f581ef069a))) (q (q (w 0x34c18b87030fc9 0x1c0f78011019a 0x11ba5ffc1eb001a 0x1edc20a8c058d0e) (w 0x4400384650a52 0x2bc445b855d001a 0x28424a4c0d8a02 0x157451f8c0d0b36)) (q (w 0x2dcc2808af1116e 0x2d2c46583790e06 0x2f044d387eb0676 0x440068015114e) (w 0x154c5d64b73800e 0xde45ff8b73115e 0x9bc5e087eb134e 0x1c00a8b4b1196))))) (q (q (q (q (w 0x22ba137c00d0022 0x105c2374b4b9e12 0x2cdc4504b738d0e 0x154c57888b71696) (w 0x6bc3004b37915e 0xe062d583808c03 0x269c57888b7166e 0x2362137c8b304de)) (q (w 0x2bc445b8443226e 0x340088007114e 0x153c82f8f36966f 0x440038b370f8e) (w 0x244c57888b7001a 0x2cde0088007001a 0x2cdc4d390f30c91 0x229c4a8826f115e))) (q (q (w 0x22dc0068011000e 0xe9a137c8cf15e2 0x159455743a789de 0x2abe2ea885c915f) (w 0x244a578ce1d0a81 0xcbc46c88f71fe2 0x103c5784b37820a 0x2bc659b826f0822)) (q (w 0x2cde17286fd18f1 0x33da5a5c67d1069 0x2745ef4bc1867a 0x3036381852897ff) (w 0x342419289c511ed 0x217448988d90772 0x122c5788d010652 0x27161378491090a)))) (q (q (q (w 0x216a087c557021d 0x21742ea8e89138a 0x9bc24884850916 0x27164e287048aaf) (w 0x155c3f285610a81 0x155e1378411081e 0x155c41a85591389 0x124442e85d51d12)) (q (w 0x155e13784850916 0x155c29e85471389 0x155e1378411081e 0x1bda4e2c0cd1829) (w 0x88433d4c1585ca 0x2d8233dc65d0caa 0x155c6b54b618ad6 0x9bc248848b090a))) (q (q (w 0x176c0e180a49847 0x313e2e6853e9877 0x1952509c1db1425 0x1bac386870f1f9e) (w 0x1d4471386a90cce 0x1bdc2c3801298cb 0x3ac2633c6250892 0xcfc1aa86430cbe)) (q (w 0x30cc21682092256 0x31c63128ded05ca 0x2e061828b810c89 0x31de76f850506cd) (w 0xd6413683bd0745 0x31f63a6811e8747 0x324e23a8f3515e5 0x1274105801b08f1)))))))) (q (q (q (q (q (q (q (w 0x32ce579863d0522 0x2652662c0ef0a5d 0x414664c8fd1fe2 0x153c3828edb1232) (w 0x37407688a69997 0x21c6078887099a3 0x4141978cc91231 0x15602a90d69993)) (q (w 0x1c7638e8a0d19c9 0xf72506c1b5174d 0x340a5d3c2b7033a 0x2732687c4dd09d2) (w 0x11246414d238b22 0x18e631c852e9907 0x2ca362c0290d89 0x18f26acc0bd096a))) (q (q (w 0xb145ef4d878d1a 0x2cc06f91129b17 0x3aca0dfc1bf024e 0xdd458f4d8f8bc2) (w 0x211615c88449b33 0x368e096901b0251 0x36fe7c282eb04f9 0x26fa6e4c5a715e5)) (q (w 0x354c4df4dcf9476 0x376e6d089be9ba7 0x1734864825b1a05 0x2e8437f85010ba6) (w 0x155442589ad04b7 0x378e38285470ab6 0x263c6f18dd312f9 0x1e6c6b8885c9ba7)))) (q (q (q (w 0x378e4c7855f0a02 0xcf448681ff11dd 0x378c4258de5866a 0x263c78680251ba6) (w 0x212c6f28dd29bc7 0x14042b08dda9bcb 0x946f280df10ba 0x158412d4de9931e)) (q (w 0x3d8c494425b931e 0x10c230897c9bd7 0x11864be8821099e 0x118409583471251) (w 0x10546f5818f03ae 0x1584297852d0b16 0x374a230c6ff0a02 0x37a42b0812b0652))) (q (q (w 0x4146e94deb931e 0x378c6f484611286 0x118612d89ad131e 0x4a4410818f1c6d) (w 0x1054230825300d2 0x1584297852d0b16 0x25f42aa86ff0a02 0x26b44c78de31bd2)) (q (w 0x96e6f5804304b6 0x15042bb84b72191 0x3792230c501183e 0x12f42a1425b84b6) (w 0x168c0044dd38972 0x33dc4254de38b6a 0x2f362248bcc9bcb 0x1b142d3859b0011))))) (q (q (q (q (w 0x212c24989289bd3 0x96c47782111782 0x31444254493931e 0x2f547b24deb9782) (w 0x1d8c31d83271396 0x5f40e0894306a6 0x12dc68185ef0936 0x150429f89cd0aee)) (q (w 0x1b1429786e90df6 0x14042b081270256 0x94014801b11de 0xa141488de5121a) (w 0x2434106905704da 0x17cc24980291bd6 0x263c12d88ef136a 0x14043c18de882fb))) (q (q (w 0x399c42e420d8aba 0x169c2cd80e51a06 0x8443818c0d0a5e 0x8362ae8501041a) (w 0x14040728ddb10b9 0x83401482110aba 0x263c12d817d135a 0x1d8e4fd80468927)) (q (w 0x14b472d8d830b36 0xa410887030926 0x5f44d6855d041a 0x5f612d898f0a02) (w 0xc9a106c501189d 0x7541e889290442 0x1154065814d02e2 0x11c20d8ddb10ba)))) (q (q (q (w 0x9b4138828d051e 0x14fc10984b70bae 0x1ba438185250a82 0x11e10685010052) (w 0x11c72d87631b05 0x11e0148501041a 0x6fa106c5011b9d 0x69c410884b00d2)) (q (w 0x5bc4368e0b0636 0x171c2f78285051a 0x14fc4868213139a 0x14942418487094a) (w 0x10cc2aa87030df6 0x26b4106897d1b06 0x11e0148501008e 0x24340b7cedb1285))) (q (q (w 0x26fc1108ff11aa2 0xc9c1a283d0837f 0x2174176820d9256 0x15141368271089e) (w 0x8847f885ef0426 0x121c49489bf037e 0x157c2ae84330906 0xa428080470a8e)) (q (w 0x24a4110820c808f 0x30c109826d04e2 0x1504227885d1a2e 0x148c0148501119e) (w 0x358a0dfc9bf008e 0x25f44d6841b0b9a 0x836467855b0ab2 0x83442e80df1095)))))) (q (q (q (q (q (w 0x233c60f8541089e 0x8364df85230a02 0x263c12d81bf02f9 0x250c350890c837f) (w 0x233c19d83351252 0xcbc0e089428927 0x124c4258a5b1b46 0x11a249c98f0652)) (q (w 0xa44c7825b041a 0x6fc249870502fa 0x11c29185270052 0xa64c7825b02fa) (w 0x26fa023c7031b61 0x88449d41bf8886 0x14bc3728929137e 0x2172106c501004a))) (q (q (w 0x19a423d805b17a2 0xa410689bf0886 0x2732106c98f02fa 0x16cc43689ad15ce) (w 0x217468180e30b4e 0x376c48684490aee 0x24a47f885410a7e 0x7cc2978529004a)) (q (w 0x2e7a249c9bf0a02 0x1e7c3fb82ff138a 0x1a1c31687dd0fb2 0x1c0c37d890d139a) (w 0xbfe0f989cb0926 0x340a249c5a72075 0x437c29485b31caa 0xfa2252c5010df6)))) (q (q (q (w 0x169c253849b050a 0x3fc42bb8d030426 0x14a4012853f1caa 0x129433385010a5e) (w 0x156c3c2884a87d3 0x26d417f83e90e0a 0x368475e8ff287d3 0x8841f482d9068a)) (q (w 0xbfc49489bf0cce 0x26d4280820d12fa 0x263c12d817d0052 0x447c7b1420d9c3a) (w 0x3d8a12dcde903b6 0x35c488642ffa242 0x15dc4be86c50a56 0x70470585ef0aaa))) (q (q (w 0x96c4d682ff031e 0xcbc4a188e910da 0x24342e38e55139a 0x15846288ba1094a) (w 0x96e49483290a02 0x250c48687030d41 0x96c425833b066a 0x5f4014820d1252)) (q (w 0x1962014c98f119e 0x15f40a8417d8c4a 0xa6014899e841b 0x186a023c505008d) (w 0x2e8c0b8425b8ad2 0x6a41ee42ff82d2 0xd1c52c43e986f2 0x145e5118516894b))))) (q (q (q (q (w 0x5a291c5cd1d65 0x110c7a540178a9a 0x149e2118cc48a4b 0x22e22a6c5a30a59) (w 0x156442589bf0a02 0x1a862a5898f133e 0x25f2362c0eb0a59 0x2d82350c6a10aaa)) (q (w 0x16ac12d476381d6 0x1e0e1c68eb084b7 0x1e1601280c3081d 0xc032910b08ad) (w 0x29662eb8f12938b 0x34c25b0c19d1cbd 0xacc7a94b9f8ea2 0xa0400b87930756))) (q (q (w 0x1e9c3c089e506de 0x5d443987d30f92 0x241447a85c70bd2 0x40f200bc5910366) (w 0x10f400441758d2a 0x126c7d542819ac6 0x3982159c5770962 0x16bc715436f884e)) (q (w 0x39c09343ab890e 0x1e4e5e487428f03 0x15023d3c1d92021 0x39b468f85e10502) (w 0x105450245e18a02 0x241600180fa91eb 0x281626d84e71f55 0x23e25d1cdad11ed)))) (q (q (q (w 0x8cc4ff4bc9971e 0x1a1c26685910c62 0x27fe227827e8467 0xff2627cea70c41) (w 0x331c81c44bf897e 0x1ab459c4cc5839a 0x3072356cbdf071e 0x239a5fdcbfb1b16)) (q (w 0x44042a5859104ae 0x23fc4858cc507fa 0x1a246cb85c70bd2 0x1ba4175874517ae) (w 0xd1c1dc83210dde 0x23f4486889911e2 0x20b42a990ca8d13 0x1a26118868911cf))) (q (q (w 0x4302663c4e31c21 0x31fc44d4d03875e 0x1fc43d0489b858e 0x215465883e91aa3) (w 0x1bfc14e8faa9ac7 0x14fc2c086f6853b 0x118429745818186 0x1bfc28085810a5a)) (q (w 0x1a347d244618c4a 0xbbe177905a8b03 0x14045e685230539 0x11860028460853b) (w 0x3a8c2ac8e3111a1 0x14bc0778025105a 0x11844ff88f7085a 0x23fc37f85011132))))))) (q (q (q (q (q (q (w 0x368447b4461853a 0x37c718882c8a5f 0x234447c85550a5e 0x19143318661004a) (w 0x396c29484a70c7a 0x14042308fab2192 0xa7447f86250dfe 0x432a14ec5011caa)) (q (w 0x118614e85610a8e 0x360e29c8ed711e1 0x1bdc5c682f10b11 0x190c28f90c90e1a) (w 0x189437f82ef03f6 0x189428081910cc6 0x23dc6c1890d0cc6 0x11843318f23217a))) (q (q (w 0xa763128899053a 0x10ca177c77f0a7d 0x11ac55342f18dfe 0x2c0028c1f0a86) (w 0x4fc1ef88f088c3 0x4742b085bf0b76 0x14447b88fd08c2 0x126c159889900ba)) (q (w 0x14042b0853c827f 0x20b42b3854288c3 0x151c2a141b18362 0x241c495446b91fa) (w 0x3e843828329020a 0xacc235890311e2 0x23d2235c8fd095e 0x1f2451185131662)))) (q (q (q (w 0x436c47981ad0bfe 0x23e427b84f50d86 0x23c4759854508d2 0xacc2c584c31132) (w 0x169442a857911fa 0x23ec2a5849b1f56 0x11ac81688ff21a2 0x1c1419d8fa08a3f)) (q (w 0x23fc2a5851f105a 0x11ac868902d11f6 0x2ffc0c4446b8566 0x23c416b83b707f6) (w 0x62644c83291912 0x114a28fc5670a7d 0x3eaa47acd390472 0x23f2553c4d5179e))) (q (q (w 0x1c125ffc2b31afe 0x15f447f854b0312 0x110c2bc853d0ace 0x13ec2df81d10566) (w 0x2a9c23585bb091a 0x126c5ff88fb11fa 0x240445e88f08313 0x17fc38288e31912)) (q (w 0x21cc0c488f289f7 0x20b427d819b0366 0x152c2bc853d0ace 0x2a9c22188ff0b76) (w 0x130c5ff88fb11fa 0x242c24d82b30b16 0x16ea0c4c90908d6 0x13d46c9848d1aea))))) (q (q (q (q (w 0x624235849b0566 0x3eac25785428313 0x624306853f0a0e 0x62647e849b0566) (w 0x28142bd8e271219 0x13ee0c482b30c26 0x2434306c7531c4d 0x5e2309c82d222a)) (q (w 0xf246928083089e 0x1b544788b831532 0x243471386a9028e 0x14fc2ba813f0396) (w 0x624159889909ee 0x15e42bd848d0b7e 0x11ac24d84fb0b76 0x14f42b38612827f))) (q (q (w 0x15ec2bc813f0886 0x62424d82b30b76 0x195209fc46b09f6 0x1c143758c890cce) (w 0x118441691150c1a 0x1aa409f82b3095e 0x32ea0a3c189121a 0x4148538ca700d2)) (q (w 0x183438288f30652 0x51c7d584f70af6 0xacc09f8d7f121a 0x23f427d81890936) (w 0x23e46bf88fa827f 0x4fc2aa854b11fa 0x240c15984fb11fe 0x51e4f689e2827f)))) (q (q (q (w 0x116a0bcc68f1f49 0xbc429641898d0e 0x37dc28a42b38a56 0x116e45c890285e3) (w 0x118639786c90e55 0x240a235c7591135 0x13de44c890d06e2 0x412227dc2372095)) (q (w 0x1d3c27d45798e9e 0x2c146928faa89f7 0x384c31286610d6a 0x240c47e86f90886) (w 0x1b2602c84768c27 0x256a309c6131219 0x156447d88ff0a02 0x1b562a388fd0aa6))) (q (q (w 0x14042af8e6d05dd 0x17546dc42ef91fa 0x21547eb89889137 0x43cc36a8704917b) (w 0x24341ea86c30c26 0x11dc25190868dab 0x41ea29dc6e70a76 0x19462a413f827e)) (q (w 0x2e0e22189029313 0x20b447e85670a86 0xc846534bff8daa 0x315639b87050652) (w 0x152c2b387070a76 0x24343bf82ef11f6 0x14244c48bff0dea 0x226436a882d11fa)))))) (q (q (q (w 0x14ec62a813e8a77 0x1b0c30986e70dea 0xbbc47d854b0e0e 0x20b422d890d17fe) (w 0x18ca09fc8fd0daa 0x27ec621902d0556 0x23fc4aa81e70e9a 0x1b544168567027e)) (q (w 0x243438388fd1132 0x2624765812c827f 0x23ec2a585091132 0xbbe0c788fd0a02) (w 0x14ee4398cf31219 0x23cc177882d0336 0x3412177c8fd027e 0x3f6409c810119c2))) (q (q (w 0x2142dc84e502da 0x35846708b868203 0x27c0c2818b0272 0x21cc0808fab09b2) (w 0x66c4048855138e 0x14d441681b1034e 0x226417785670a6e 0x4fc47986c30c26)) (w 0x141c28486e70dda 0x4060c788fd0a02 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,548888),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,2843648580410601457617814203588601258008977433),(17,1103499020117516429),(20,17047003220),(21,139103321989303),(23,32038932580277570557501449),(24,77077913200372033191690400),(34,8560113505701406646407),(35,972894630655205523),(42,62871558931741709610090631),(60,1022439175701061830),(61,1080987069898621072),(72,126458938515671),(73,557138912068617926376649146480),(75,8486470664937689784454),(80,1013428127752904905),(81,117657945186357),(82,8191286701821508419719),(83,8265100717857529208985),(85,1004407731942195343),(88,11274756136),(95,279807697917618074278758318112),(99,77380661420837475651690679),(100,117661972979867),(103,139654957113537),(106,1139516820879220884),(127,67103352950414751847989380),(128,626461438131788918481006002209),(130,11274821689),(131,9002880406064719110308),(132,1139543210634780829),(135,1967621538214066015756288323223577),(136,1080994217999442092),(138,968383331761192988),(139,9445872500154771898583),(143,9445872500154973249752),(152,194072191795292),(153,2150128559605231334346751075393563),(154,1144019871287582878),(159,9334957823785764921396),(160,8560302678328783478946),(161,137455329755299),(162,76775054659769705311027358),(163,633902377916765230322947842246),(167,981889732597473426),(172,1148538315798208669),(174,9445872500154973249620),(178,66800826099900788803485832),(183,139650862350389),(186,77380144830927622167199917),(187,1076461478293684399),(188,9003096602489420021933),(189,1153060606586691772),(190,1044962122512515238),(192,552186244626712286309482021017),(193,4564012633351515192303627992703111),(196,309519165702387845640869167172),(198,105565330546713),(200,9408884439714182652111),(209,8855513638300898812078),(216,4503227306983391704624064150904849),(221,8855162322339282550812),(223,139652406780103),(242,138554573168781),(243,1148557008301646014),(244,1013428127148531847),(248,1099005867796832419),(261,810742502202318980),(262,995397782834733202),(263,626471413208899039531325980860),(264,1026919682362613892),(265,1026919682631049348),(267,6641516992599805034512),(269,55617081744409742328144007),(277,819750800968704134),(278,1035923583082487942),(279,1035927981531652230),(281,309519165702428380786294464553),(283,9408979014204631015586),(284,1148550411634647175),(285,160950945523554994069216428040),(292,9408668240540165546146),(294,1153060607123431581),(299,711654512695975969),(300,53332018733109),(301,68010268667072701447536797),(309,279807697917627081478013059104),(311,1335409),(313,1040435979809628329),(314,711647910324084761),(316,7933005276386621071508),(318,102266259734690),(319,118761685950662),(320,8043748802220925706402),(321,631425591586592153365460287678),(324,1035950524204638342),(332,42540427881791579919349884147113296024),(334,8523427204580276338740),(336,1144046262788145329),(342,72846082535909921343643801),(345,544758907139085354416674603140),(346,37783101241484723672686624),(352,972894631259168916),(356,8892168410377017901201),(366,7933059319581075726472),(369,11275010113),(376,4612100397977322356756),(380,126034243333491481809199157),(383,5111711971772587458231506138464396),(384,1148557009375518910),(385,1785000614852978234564148384178184),(387,77379554481079565960872095),(391,846777897163456660),(396,633901771793477300343650123924),(397,37782510954694208404037649),(426,604172774547398091968487817364),(429,5192928278383315430080793556566176),(434,71939609694265668510605484),(435,1099002567986733211),(438,9445881522746383933623),(439,8449622214436684669076),(440,77078356151939224357576866),(443,77380144799411770624311449),(447,77077322904561673680732317),(448,1013428127954018461),(449,851279847053607069),(451,1139514621251829917),(462,15369789654),(463,1135012671898681519),(464,1135012671898681500),(465,9408974489714014150812),(467,68010194889099754821902481),(469,557134981030346132099586736261),(472,9408965504507206557855),(480,860288145685758111),(482,77075699505508196780597405),(483,896320791733747847),(486,117657945415736),(495,968374535534575763),(496,9002880407713986551985),(500,96718677547953526690521105),(504,5192925804921273132636621099106478),(505,5172588922931881048809895034667170),(507,631419243840446821342454792354),(515,9371954918370355814558),(516,9335137996365948010692),(517,5906014249),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(524,309517654397557393561750044704),(535,9445872508950931841197),(536,954875284611965060),(537,1026932878649892996),(538,1026937276696404100),(539,1026937276964839556),(541,179225630400518),(552,1035945575865450695),(553,963883583378350214),(554,1035941177416278150),(555,1035945575865442438),(557,7933045818129854439476),(559,99136086609457797950652424),(560,76473782561672966346342588),(561,544758000333999643855835906182),(562,1031445275377049801),(565,9335137994714264248482),(566,8707894637619850805385),(567,563009333827764284),(569,4949363559935925670955971049431101),(576,14499618272979467206722),(578,923326993851793540),(580,7342691439533838475398),(581,932334193106534532),(583,7933005276386621128857),(584,986377388634980484),(585,77380144799408472895103136),(586,119860593524899),(594,65289927228437014676447367),(607,5192893603971444587754762314080418),(608,77077212323189069018562719),(613,106389641527147773028835360),(623,72845418376549429549342860),(635,9335151500565344059444),(637,9408979014205570556066),(638,117661166739545),(639,8412688192242479177875),(646,981902380739747986),(648,940927521757086220897281835061),(651,1878049428829929492),(655,999917328870744217),(657,123709756735703),(658,72846304040972139433107652),(659,73752444949314405024342149),(661,990910679573102740),(663,571993588077150683561529999412),(665,9261364524272049627284),(669,9335020881331869876254),(678,73752555643291296035217556),(683,968354193227153521),(696,77078356138407532338520226),(700,77078356178959722744389794),(704,9003096602489420095684),(706,96716463916146682937679889),(711,1711436585126027349),(735,1135030266232471708),(738,12986944728738130296861),(740,106389051208818866430148639),(741,106389051208812818512216095),(752,76472528052456169189687455),(758,1080973868241920017),(765,40546159957511018193840255936633307289),(768,693273020766173429488393814033),(774,9408965510005369061569),(776,128108474319049),(787,15436906723),(792,37783101282034714451451940),(794,32644723624128595989135380),(795,139653077999769),(796,604185167070210948325499510932),(797,4612194980714980483113),(800,1062977070777794724),(803,70126220757662197494333593),(804,5704712217),(808,619043772936270750636528255154),(829,594283158466672309414565298359),(830,6510092313),(831,67102983902946036691493008),(832,68010268698602296885616785),(833,7969952807728494739589),(836,77380144655273485018759209),(847,1135039063399366828),(848,17046446169),(849,1135039063399170220),(850,1135037413527748780),(854,348491019297543399918651723892460371591325),(857,623986464710581285568318504992),(862,1080995317645164718),(863,1144046262788145326),(864,1144045712428351662),(866,73752592536779443454320793),(868,65289669010057028514816135),(871,127558852591779),(872,77379554481080116186833097),(905,1144052860663316666),(907,9445881521098324369567),(910,2535581007549728922207048773738528),(911,14020088505352013185053),(914,250083535267882065161221439529),(918,1153060608667254972),(920,73752334178765874249744537),(941,15570903203),(945,1013427027301343385),(948,4949472509843348838667799039115412),(949,9445602263833815408807),(950,3481873),(951,1878034033720860692),(952,1148524020670759074),(953,3514653),(954,100065759141941),(955,3547409),(956,3252551),(958,2629913),(959,9408843898519966613556),(960,7969714102104837128325),(961,8855504620655411175605),(962,7342610376390283010182),(963,70126147164368727669645445),(965,3449129),(966,3481897),(967,77380144799411771630887057),(968,8117540287059636330629),(969,42540468498608801422045945225526116496),(970,604183654732200676539210301572),(971,57728606233574892858769428),(972,69219305180665321144688788),(973,1031441426146336915),(974,990910129817165977),(975,3547445),(979,77380144799410672119259281),(980,1040449724912705683),(982,756685010740740136),(984,4706091021332848757699276466045081),(985,3481929),(986,3514697),(987,1026900988382969956),(988,14610298737421724516418),(989,66497856833787026402869393),(990,15385147560759407583300),(991,187475122028636),(993,3514709),(995,900800198816596040),(997,279804977834523939713378205728),(999,3514721),(1000,8892375584756775329955),(1002,3416421),(1003,231454446231620),(1004,3481957),(1008,1335449),(1009,3481969),(1010,954843394345042004),(1012,9002839869819446468756),(1013,864771401797632064),(1014,37783101282031965873807433),(1015,1134987379439861884),(1016,229256563753020),(1017,2531609),(1023,702640713217089569),(1025,1139534415213011092),(1026,657604719426961424),(1027,549707644132965457774102315142),(1031,9445881522747256512685),(1032,9445872477612233072813),(1043,9408924968811891458255),(1049,8117535783463230546077),(1050,684627416702812184),(1058,792319408243763261819905810473),(1063,4462585730052859261148631011664020),(1064,8523265057949247439010),(1065,102762421323924269040902169),(1069,6510256184),(1070,139647775719556),(1080,7859159753297432559769),(1085,711649014467035166),(1093,1139543212379906212),(1097,8449622216635707965641),(1098,1139500325721391236),(1099,77380661164111953510400169),(1101,77078356133924276428005582),(1103,77077323003654061233012889),(1105,1080944183911415920),(1106,972885833756647557),(1107,117657543164036),(1108,9445746396616225054880),(1110,8892362086054467592393),(1111,1013428126947205273),(1112,109961364054101),(1114,77077913371520365246292130),(1116,1040449725517078681),(1117,10939662436),(1118,102765336197755126552371252),(1120,1062977070777933987),(1121,1139534415213011140),(1122,76472860084835697019748486),(1124,77078282130749907755303060),(1126,574473094970082794893888102536),(1129,65289853477490068022427795),(1131,5906112553),(1132,100065357119620),(1137,1589839395522650204),(1139,810740302104666164),(1140,7969952812678377611417),(1142,5192928284428424143503154749046957),(1146,77077913371533560258347208),(1147,810728206269186100),(1154,6641530511650192507015),(1155,122060220711091),(1161,126453636186244),(1168,107),(1169,7748456757111532191891),(1173,1040432681274720425),(1174,1008886589873487968),(1181,8523413693780588830886),(1182,5172638446277362920366002385961119),(1186,98967322140813),(1187,77078319244940828349309135),(1188,8449437548707872800916),(1189,9408978994412750373017),(1190,631425892600390787729026465945),(1191,72846082535909922618753184),(1192,140202833797333),(1193,1044962121505898659),(1194,1148557009174143191),(1195,11363649245956555579433),(1196,7859141737249454194841),(1197,631425893449098665299034153170),(1198,1148557009039925461),(1199,1026915284316102793),(1200,76473782561670216627486877),(1201,7969961814929762754695),(1202,15385039454025237831721),(1203,1103486374659940518),(1204,1445688469493293076),(1210,69520835587228885514125495),(1211,999917328870219911),(1219,7969952817076424089733),(1220,7785431311701242953865),(1228,1148557008301383839),(1234,8449568153646822473861),(1235,1335320),(1240,631418941572030871145016451229),(1243,1013431976379195590),(1244,9335178533710127866013),(1248,801732003606282268),(1249,77077913403056559163367583),(1250,38053532909718814180409659388710822021),(1255,7932919706341413355584),(1256,116561655111769),(1257,123159665344601),(1258,15099961385),(1259,116011228913830),(1260,828761848849604741),(1261,104465954169013),(1262,6383316631413488566420),(1263,828762948696612999),(1264,108313439240333),(1265,9408812373322977894598),(1266,3416445),(1267,73753367372096930460377261),(1268,633902378470230605125892980893),(1269,1071984270166614182),(1270,1153061708313116883),(1271,25692071995771171616587805),(1272,544759509646406076895413289100),(1273,633901773527669425848832401556),(1274,9445881522748330311893),(1275,9408668240540769550498),(1276,56826191963905616159858828),(1277,123709488226505),(1278,7969952822025367494789),(1279,1040450275608535175),(1280,11363464596172608610329),(1281,9408979015304142626978),(1282,8892344073304956895284),(1283,7969862735736350122120),(1284,9408979022452780179644),(1285,4612122903329531953181),(1286,96717644530287598515855377),(1287,9408979022454189686972),(1288,1148557007965921461),(1289,77077323035185857238147225),(1290,9408979012007419617453),(1291,1148536666665402527),(1292,972876481196097566),(1293,7933005266489204342919),(1294,9445881521099398504638),(1295,1148519072331514015),(1296,1148519072331612319),(1297,3416405),(1298,1589821251902939156),(1299,1148557009375502556),(1300,73753182891143743537709225),(1301,101715093749800),(1302,106115288473640),(1303,101709120864280),(1304,76473561133181838802059428),(1305,64382089111547529435299997),(1306,8560329705974398525606),(1307,1017897083501608984),(1308,279804977834402326579178184733),(1309,1040450275608510665),(1310,279804977834505925314868682781),(1311,73752777004220180550230217),(1312,549700692145365843807275557009),(1313,9445881522748867313852),(1314,999917878962102407),(1315,1148541614467653767),(1316,77078356151935922735431837),(1317,689132662241525788),(1318,869296994543542434),(1319,8117540287063462060180),(1320,77380144799410671112683673),(1321,1148557009375502524),(1322,819739254820864052),(1323,1148557009375469775),(1324,4564077015905960893320571024097412),(1325,1143996224605945880),(1326,77078356138427326098120900),(1327,9408924976506190790818),(1328,68010268680581851062206621),(1329,1139511872942481555),(1330,77380144655278989490192553),(1331,7933005284632488460420),(1332,631407152995754114171500994708),(1333,549710667369788647087642116230),(1334,9445872513898734166197),(1335,77380661164109754017243289),(1336,9408979020801700700329),(1337,15100215337),(1338,104465954168979),(1339,7305734904839054360711),(1340,1085493418573504675),(1341,69521425950599287018160262),(1342,12349530275),(1343,101715093651496),(1344,8560262140434176327816),(1345,105015844151461),(1346,3416373),(1347,9445872508950931939516),(1348,9445872508949925167261),(1349,5192928280801130306443337251930246),(1350,250091696476507745731731595284),(1351,13171430182774425428041),(1352,7969952819276588228755),(1353,69822882502625414171869316),(1354,1139511323186667673),(1355,855785096552505513),(1356,1148522920622260386),(1357,19647258430257288647573536),(1358,240188176162224716727684694036),(1359,1135007172125007933),(1360,963858841211764800),(1361,72846340790327503502999688),(1362,725165861937872960),(1363,571996308160240326075376631860),(1364,70124818809623892112752776),(1365,1148518522240155807),(1366,8302007697010741903496),(1367,8302039254093500825732),(1368,116010826260646),(1369,1139534415481462938),(1370,7010483411371183726734),(1371,77380587521269540660576461),(1372,1148557008301629628),(1373,9445872513899069612189),(1374,77379554463064067738771616),(1375,9224371956933029240979),(1376,8560158544446727987336),(1377,77380144655278989221634208),(1378,7969862734086948462728),(1379,1507491),(1380,8892199931175758929992),(1381,631425893596514969358139891865),(1382,37782510914146418796437524),(1383,4612122898381125427225),(1384,279804976653788186213557207060),(1385,9003029042996780351666),(1386,7969952819276588228756),(1387,7969898751338826858641),(1388,7969898764533436194961),(1389,1139516819536814132),(1390,65288783381671362859958405),(1391,1148548762098712766),(1392,8560320698775009566884),(1393,9003029041896664555698),(1394,4612100382582213353508),(1395,4612122898381125484573),(1396,711652310518341665),(1397,240188176162202194881391362056),(1398,240188780625112002195978715144),(1399,1153061709319880926),(1400,7932757550916841644097),(1401,623995533130310267332200071364),(1402,14563155993),(1403,544758000333963606812479692934),(1404,1139514621721690274),(1405,9003074085041173471396),(1406,37782510954696409776357408),(1407,37782510945687010961489952),(1408,27808540860943397590433800),(1409,1139531116677685405),(1410,76473561146694288360972489),(1411,1603336997244936233),(1412,945855437886095507),(1413,76775792421429218662326420),(1414,9224471039422762541239),(1415,89464680070542517336350758),(1416,58337349301477046526050328),(1417,9335151503865624019122),(1418,106115154337945),(1419,77077322904561123455115417),(1420,8412616123095850721344),(1421,29319919509904114892136477),(1422,1080989267109322861),(1423,19647332235249631598247968),(1424,309514329740854972839673200669),(1425,106389641527147772021833753),(1426,633898146676441616215547707565),(1427,9445818464106941382829),(1428,37783101282012172315336733),(1429,1148555905367113890),(1430,37782916652445147639250976),(1431,37782916652441848634540064),(1432,12544240884268300673097),(1433,30528513220555479965835289),(1434,58490737831276090447835880844184715296),(1435,9408979012556504359093),(1436,633901471333153050184327233708),(1437,549700692219197857197966221469),(1438,8855464086055177527368),(1439,9003029041897000100018),(1440,99135164164157825475747865),(1441,4612100385330992422932),(1442,1026930678417760325),(1443,37783101282014371540017193),(1444,9002857885867559002276),(1445,5608467797629438009409),(1446,1040433780048076967),(1447,50779496618795139982598185),(1448,4949502226147132012277161275048084),(1449,9003056068993060470853),(1450,99136086609457797950652484),(1451,4612172457770585071636),(1452,869298644079460514),(1453,1040453574210543817),(1454,68010047270111171421732997),(1455,99135643847065983477424198),(1456,96716463925153882192470033),(1457,85766202359836),(1458,9002961468658854166676),(1459,9445881518349948297423),(1460,77379554463065167451660447),(1461,900799097895395409),(1462,76171329606201894363226164),(1463,702645111263600673),(1464,7379355228705554898969),(1465,4612194980716322824252),(1466,5192853998656006569545431562518673),(1467,9224227824150620070042),(1468,1153061709319880894),(1469,819740900598718549),(1470,9002984002601855197205),(1471,8560320698775009263749),(1472,41709477842739876053441254036644208796),(1473,968384434159386676),(1474,89464237146016167200342024),(1475,62870636653085369849487502),(1476,72845455256526777146785932),(1477,8449599696438547423365),(1478,9224471039422963835027),(1479,4899282969),(1480,959367336615452819),(1481,1040437078246555688),(1482,1927573629621936148),(1483,5152252032179510946872818614304915),(1484,9335025395928627650713),(1485,562996686424023069),(1486,37782510954694208404054045),(1487,77077913376038260135559344),(1488,122060220833945),(1489,4706053881015717925524559109341236),(1490,113260906021007),(1491,96716463916146682937729041),(1492,7084252354570109820981),(1493,5111771392894879038909064716451988),(1494,4612082381927867457556),(1495,68010194893611054185111712),(1496,9002984003701568995476),(1497,96718677547953526690521113),(1498,9445818464106941358256),(1499,113260906135695),(1500,89463204168877687332716569),(1501,633883637795502616463772221585),(1502,819740904289640469),(1503,633902376256405123706014400657),(1504,6509895705),(1505,77379554490088964776173728),(1506,4462664967283387205360403575185556),(1507,1148541614467727558),(1508,900818885010595865),(1509,41875631250594849086752067006770618501),(1510,8523409190731657134287),(1511,1040455223679312073),(1512,118761685827731),(1513,5172571580286572660634116523557012),(1514,77380144848956314797605031),(1515,9408965501208202059959),(1516,1013428127752831137),(1517,1153060607526084765),(1518,959372835650035865),(1519,869298643609600157),(1520,9445881521098324426911),(1521,841868142865338989790854905876),(1522,73752887558569537844977832),(1523,896317493198864519),(1524,140200686051509),(1525,1144046262788087982),(1526,8781695141208258961583),(1527,569517707998579925213238411432),(1528,8486452634595120971910),(1529,7969822193993922060423),(1530,9408979020801700765858),(1531,7121294493398921978018),(1532,9408924951217222000800),(1533,633883637574137173534135525521),(1534,633898145016018457555637633181),(1536,77380587521266241387438240),(1537,77380144799411771631329440),(1538,563012082606833724),(1539,77380144799408473029337248),(1540,77379554481078465979482257),(1541,1711436585461653564),(1542,8117540287063797563573),(1543,77077581330132535831158950),(1544,1040432681274720391),(1545,972878685320454277),(1546,9224471039422762508469),(1547,9334881263145278742681),(1548,633898145016036472505312231584),(1549,8523251547150365376687),(1550,633883637721715641268445642897),(1551,8523395679932774629508),(1552,9408708773487305965734),(1553,80273342496881),(1554,123709958054101),(1555,1135011022027219100),(1556,869299743725125656),(1557,633902378470018916152197423266),(1558,846777897163235461),(1559,1711436583582269469),(1560,5131994375935777747448446611333268),(1561,8449437547608159715461),(1562,101167352160422),(1563,1035925232349929606),(1564,9445872513900143747260),(1565,8301967165713808564359),(1566,169881325043748),(1567,8302003208254991310984),(1568,101167352160431),(1569,1148541614534877394),(1570,7969952822025031950489),(1571,4612172457770585071684),(1572,30528513220555479965835284),(1573,574473397053909698367259582633),(1574,99136086568917154631327761),(1575,633902377437149884405962490016),(1576,968391031027835033),(1577,9445881521095975510191),(1579,2535581005434293326934769056317472),(1580,77380144857962415681773744),(1581,1148541614534877382),(1582,1085494519158849702),(1583,1080943079768596521),(1584,77380513590157164810723488),(1585,77380144655275690485457056),(1586,77077913371531361771659426),(1587,40546139675099903163493854070885802131),(1588,9003029036947452944562),(1589,105565330546729),(1590,9445602261634725044384),(1591,9408924975956904779938),(1592,343045171995981070469560732823604616659077),(1593,455617249381100922193300258951),(1594,954848893111279751),(1595,9003029038596586119315),(1596,9408979022453182972082),(1597,73753367372096930460573897),(1598,9408979012007554146520),(1599,1139516821281816738),(1600,1153061708312854707),(1601,8892375605650516533455),(1602,8855301925678172479529),(1603,100067638190121),(1604,98967322034233),(1605,77380661380303427791585442),(1606,1135033560404074557),(1607,1148518522441425049),(1608,9261364533069014925476),(1609,41875631369449486008200264007363903684),(1610,77380661380303426583543967),(1611,125355601207437),(1612,633901773896676373164203933900),(1613,76775644847480476873769104),(1614,77380144799411771899814089),(1615,70126147096801536703266948),(1616,9408668240540568223906),(1617,134702926594231),(1618,65288783476248604302254213),(1620,77380661380311127124476073),(1621,633902378470167539338148495518),(1622,1144039663100141637),(1623,77380144799411770892746909),(1624,810733703222796349),(1625,2810226050486519311394213848618445100086001829),(1626,9408924968811555397777),(1627,348491185633614272747359012979740235178194),(1628,9408979018054733668509),(1630,9408924972107674493094),(1631,1878069771674361916),(1632,1139534415213011077),(1633,9408924972111030050985),(1634,633902376256387104909458383001),(1635,77380144830940816575373488),(1636,14361829433),(1637,117653449023553),(1638,7047444454062500708488),(1639,9002857885867424759941),(1640,963869836328476806),(1641,68916889154720540321357977),(1642,77380144848956865694474416),(1643,1080994217999442085),(1644,118211594469471),(1645,1153061709319749822),(1646,954862087519248519),(1647,10921224683487293210665),(1648,869296994543485073),(1649,138003206561990),(1650,96718234826097957221507104),(1651,968373436022988947),(1652,968373436358566035),(1653,869295895434641567),(1654,106115154485407),(1655,12953575454),(1656,77380587498728999716487330),(1657,1148557007630377119),(1658,65289669037080275546341511),(1659,6510018585),(1660,73752592536779443454517405),(1661,77380661434362020106969276),(1662,9408812373322977894601),(1663,9335025395928628043977),(1664,981897982156210240),(1665,106115422937254),(1667,1148557008100139191),(1668,106115624263861),(1669,1603350194404761668),(1670,5111761499046045117776241871945888),(1671,1144038015041675409),(1672,4624934147632914851794182187778205),(1673,972895730905170079),(1674,9408979022453853921468),(1675,7859209291242790887558),(1676,8523395679932775022793),(1677,9002880406064719110292),(1678,999917329072144585),(1679,122060220833993),(1680,1148557009375576286),(1681,1144052850327527509),(1682,140202431144134),(1683,1148557009375445182),(1684,77077913330981370322133154),(1685,1004420928631373854),(1686,8449437547608159789189),(1687,1004420927289032734),(1688,77380661380308928101482672),(1689,1139516820879220900),(1690,1148557008704381135),(1691,7969822201690503454867),(1692,1148550411634647238),(1693,68009936535594184767242373),(1694,141295566585920),(1695,9445881516150925017278),(1696,134702322122836),(1697,8191327264456402460838),(1698,9408924972110828986569),(1699,9408974489713611079710),(1700,9003002018100078477460),(1701,122609976393758),(1702,108312969494662),(1703,1040435979809603759),(1704,176480005619772),(1705,127008023158985),(1706,76170185763930494244798588),(1707,70125630574459423940616337),(1708,7637744768020833730696),(1709,77380144857966262831390865),(1710,5111771402567281864138860839272596),(1711,9002857885317668872340),(1712,869299742987010207),(1713,3651220003731884071587763620020241),(1714,9408924972660920434854),(1715,8892375605650314944687),(1716,1148557009375109293),(1717,119861130412236),(1718,4219251282054889266484086431613062),(1719,9408924972110560551113),(1720,972895731106521223),(1721,77078356138423475190014114),(1723,2292130184724847539777751966973969),(1724,9408924967160811716770),(1725,77380661294731738014687439),(1726,191585237966976778585435395355861429008647042396135586),(1727,1040453574143418569),(1728,72846304000439192561197192),(1730,65289853472986468395065491),(1731,73753367372096930460573892),(1732,77078356138419626764943519),(1734,1004420927825969182),(1735,120411020517535),(1736,9408965499558397796542),(1738,77380144799411771564171424),(1739,1085473625552068770),(1740,37781330218940710730891296),(1741,9261364504478491115668),(1742,53330676359193),(1743,1135007168165814357),(1744,1040450275608510599),(1746,999917878961578119),(1747,968391031363379333),(1748,574473094970082794893887996036),(1749,4868352776762445137906007257776264),(1750,8560262142083443769477),(1751,574473094970082798742581878982),(1753,29319919527920164816551956),(1754,76473782561661418051313829),(1755,77380661420845722727334094),(1757,7969916788280344584325),(1758,1144052860663341242),(1759,7121271975400315388066),(1760,1013429776952729733),(1761,66498484090639526938181777),(1762,9445881521099398168751),(1763,9445881522748665798861),(1764,41875631369449486008200268956508528836),(1765,58337533764408135539343493),(1766,332153477575373346155962212367201870258324),(1768,106389051190798420002734111),(1769,131406136795343),(1770,1148538315999994054),(1771,1711436585125814325),(1772,1076488417469587590),(1773,1144033067038032007),(1774,68010157747890537750462598),(1775,9003002018649834406021),(1776,7969961822626411634854),(1777,995412629462950021),(1779,65289410679069454651039877),(1782,1031424932129874068),(1783,76473450290564167573438617),(1784,8449631216137508806790),(1785,576945348234292206862633156776),(1786,235303877705788),(1788,4612100397977322422332),(1789,37782658519639600973553724),(1790,65288783422205409042309253),(1791,1022438075987951764),(1792,73751743860435318383739014),(1793,9371954918371362455710),(1794,69521536635570077950345353),(1795,9408924972108614082722),(1796,9445881516150320775343),(1797,37782510954694208404062237),(1798,8302025742199402438809),(1799,1044961020786016365),(1801,1071983720276877513),(1802,77380144799411771899830473),(1803,131404995559591),(1804,1148557009173881022),(1805,8117540287063193264261),(1806,1777720),(1807,9003002017000365129784),(1809,1085494518957596873),(1810,9408884439714182586569),(1811,9445881521099398504670),(1812,1148536116774953113),(1814,9445881514501254799550),(1815,9445881516150522241214),(1816,5905915929),(1817,11363577191111296720925),(1818,8449437547607555735699),(1820,5906014233),(1821,72846340934460285912645768),(1822,1135006623040765982),(1823,7969862735736350122132),(1824,7859218300091782865044),(1825,9408879933364501004454),(1826,8449478083853298245780),(1827,8449581680390569533588),(1828,9335178530960543547549),(1829,77380587633871627314798765),(1830,1071983720276615337),(1831,5608368697541545656344),(1832,9335065929974743187604),(1833,1026938374059368485),(1834,118761685926095),(1835,8301940144115842973841),(1836,6789163014883583885457),(1837,9002984002601856114836),(1838,9408879927867479834831),(1841,77380661308242536426627217),(1842,1080994217999245484),(1843,1013428677844263047),(1844,4949482416688578056024804088381572),(1845,544759510679549850211432243333),(1846,1139528917520589001),(1847,1139528917520195737),(1848,72846340893922941463986312),(1849,6510157880),(1850,9002997515050206584980),(1851,70126220906298579530875015),(1852,8892402627796626940069),(1853,138003609223383),(1854,77380144799410671918325920),(1855,53331213328409),(1856,13577312605487772540976),(1857,4381525419301992269964272550871172),(1859,69218973103238798703640712),(1860,1008926177124515936),(1861,76473450484245892672528553),(1862,4899405849),(1863,8449622216635707891860),(1864,8449599694788474871961),(1865,77380661308244735987212496),(1866,9003002018649833898131),(1867,990898033108418612),(1868,77380587593335931865243849),(1869,77380144857966262831538351),(1871,9335047910074916995096),(1872,684615317376630808),(1874,68010194893606655735627935),(1876,65894242622850078675615876),(1877,122060287959187),(1878,65289669010057028514816133),(1879,8781695141207319584934),(1880,1135039063399170237),(1881,122060489294039),(1882,69822882502617717389164677),(1883,13577880060688947748905),(1884,11363757335096391540772),(1885,77380661380308926490812592),(1887,1049465172316979241),(1888,534855084371945943980223701127),(1889,5906112537),(1890,7969898764533436194951),(1891,100617260679231),(1892,8302007711854417354900),(1893,1515608),(1894,8744747577974843482260),(1895,5192923331760687188994212902412309),(1896,5704851512),(1897,6789122481387425824901),(1900,711647912471830561),(1901,5906112565),(1902,981897982155882520),(1903,117110136324243),(1904,8560262142083443753095),(1905,1013429776953188487),(1906,77380661434355418943291554),(1907,633901773896676362166604251298),(1908,869299193969426585),(1909,62266801009150399167463567),(1910,549711270947254738864305225870),(1911,106389051217824415410806801),(1912,73751264213560905472090245),(1913,1013431976379072665),(1914,73752924623204367514050724),(1915,73752924623204365970473093),(1916,131957436235919),(1917,100617462079641),(1918,7121271975400583848105),(1919,67103352950413652806238343),(1920,950365636999438489),(1921,1148541614467629209),(1922,1603336998385950756),(1923,9335097462319832539309),(1924,5704785945),(1925,12415737881),(1926,1031442526463664276),(1928,96716463925153882997776413),(1930,15385147554160190070813),(1931,1076460928202301606),(1934,604184865318429938479321612437),(1937,8560329705974398263431),(1938,7933005263191407755409),(1939,69823768085953089964859545),(1940,1031430430090764457),(1941,693273020434010430175254290440),(1942,1031424932129742981),(1944,8449599694789079015572),(1945,77078245444448234050519202),(1947,15100870744),(1948,8744770122914773704864),(1949,1008859096579031064),(1950,117661972889689),(1951,990909029500002437),(1952,66498890031625530464845957),(1953,1148518522441531545),(1954,1148557009173881015),(1955,348491185633614272747026863485177120096416),(1957,72846304040972138493558980),(1958,1148550411634647206),(1959,73753182900152593737392292),(1960,1071984270166999175),(1962,9003020014904254079072),(1963,134705074331846),(1964,72846304000435343800713412),(1965,122060220710968),(1966,15100870713),(1968,9408740281634817212446),(1969,7969862735186661417108),(1971,972895731106242695),(1972,69521167687170105879625895),(1974,12544240882069075992596),(1975,1035941177416278159),(1976,96718234826099057001693225),(1977,824258248953766023),(1978,76169742915970285777748092),(1979,104465887043753),(1981,1148524020133839001),(1982,1148524020201087154),(1983,1148524020133937305),(1984,138551418593404),(1985,8560329705973257527431),(1986,869295895434641580),(1987,1135008823070654488),(1988,100617462005913),(1989,1139514621787897884),(1990,77380661420835823968157760),(1991,77078245372382394145046687),(1993,7121289988698641997972),(1994,1035923583082487951),(1995,9408979013656820613184),(1996,1157565308946088000),(1998,140200685887641),(1999,9482765963555997745204),(2000,1139532763595538484),(2001,9408979015306290380975),(2002,9003096605238333579460),(2003,626467786025566774630070681732),(2004,58336611337101117405700117),(2005,981897982156111924),(2006,9408924972660920434886),(2007,77077913330981370187677720),(2009,119860593524918),(2010,1135026966690889852),(2011,126458468614348),(2012,9408879915220948394153),(2013,9408708777335999340706),(2014,77380661164108104280064160),(2015,77380661164101506740494489),(2016,9003096601389706879145),(2017,1085493417432424617),(2020,8264848494286016135264),(2021,77378373745326065670439072),(2022,633902378470167539337812926622),(2024,59243416400319521383055493),(2025,5756032705080064180249),(2026,1098979476296196244),(2027,810733705034899477),(2030,100065759207481),(2031,100065759395905),(2032,1013398437112578076),(2033,981897982155915292),(2034,77380587633858429484122274),(2035,6678405983748827086872),(2037,77077322904561124193411232),(2038,869299743725289634),(2039,1144000073769394261),(2040,127005875413161),(2042,13171970619677512212553),(2044,619027450555899340452879679642),(2045,69218419633349396719222920),(2046,8301940157860208124039),(2048,72846082535910472508784797),(2049,8302007711854551572628),(2050,5192928284428645734132113135296674),(2051,76775792380895171339034772),(2052,633902378470253114877692625053),(2053,4706088545150464936051577227116678),(2054,9335097462319832473769),(2055,8892375605650314879142),(2057,76473450434699699634307231),(2058,9335178533710396661980),(2059,58337681405931764137042065),(2060,995412079304810628),(2062,9297920205609078169724),(2063,55617266207344130883035289),(2064,1013431426018943123),(2065,105565330800681),(2066,9335128966624020021405),(2067,633902378470253108280622915746),(2068,1085493418036633764),(2069,8265145769249046364316),(2070,9335065932723052249140),(2071,77077839584549018143350918),(2072,60150848751903525773131908),(2073,1148524020133863590),(2074,106389641527147773028409361),(2075,824256600089084063),(2080,9408879935013768323241),(2082,9408979020804116979894),(2083,1144000072963760149),(2087,1076464776895717551),(2088,77078356138431724748464290),(2089,8560320698774204096645),(2091,11274756149),(2094,981897982156275784),(2096,9335065932723052347456),(2097,4949479929624533570662295766335552),(2098,1085498917339742412),(2100,693273021061361875310730182673),(2101,8264843959344669401113),(2102,9335151509363181977757),(2103,626473528865958842727098843298),(2105,71635791567149200395419796),(2106,633902378470208070085325897885),(2107,77380661434356521609183406),(2108,5192928280801425499380663983726754),(2109,633901773896676373164203933905),(2110,7084410015749225414812),(2111,633901772789696058665725083805),(2112,1040432131183337631),(2113,9408884439714383716527),(2114,5071206583964293841118646878298295),(2116,138001461469350),(2117,1013429776953188485),(2118,8191340761509778415773),(2119,9335079424828760301736),(2120,7969714099905478402181),(2121,77379554490089513994674333),(2122,77379554490089513927573649),(2123,819740899793084437),(2124,7379508363184359145493),(2127,77078356138428422992339106),(2128,124807321944247),(2129,141304224686176),(2130,9408663730893022838937),(2131,98966247579705),(2132,65894058146376852752597022),(2133,132506722295971),(2134,124809201172684),(2136,15385039451826013151252),(2137,66498779238544706290983045),(2138,8191286718314249969809),(2139,8301967182756507279505),(2140,1040457422299799716),(2141,860289795288826018),(2143,1026935627428962436),(2145,70125999545369695016329352),(2146,76473450434700800018325649),(2148,1031444175731146949),(2149,98967322034264),(2150,75566055071188231870718099),(2151,77077839584557265688633541),(2152,9335047913926496256052),(2153,7969880736940317376645),(2154,8265100695865148883040),(2156,9335137992516583030937),(2158,11275010101),(2159,1139531116745236676),(2160,950363987329343654),(2163,77078356151936474907369655),(2164,633902378470253115977607078050),(2165,1008889885857873961),(2166,77380661420846272550281435),(2167,9335061429123894853728),(2168,9335151485721131688099),(2172,77379554490089514330595529),(2174,11275010088),(2175,70125556787483128968192145),(2177,73752924596187168736092313),(2178,8523251547150365376647),(2179,8449568167941815607444),(2180,5132068672287477158941551637012628),(2183,455613017328971942351750791184),(2184,69218862422772157221511304),(2187,65894242622850079749456006),(2193,1085487370991116421),(2194,126456722817049),(2195,1040435979809603719),(2196,1008889885857873985),(2197,73753182891143744342892677),(2198,1080995317645107374),(2199,77380661375799829842084023),(2200,126035128835760413435666505),(2201,9408852905719624179910),(2202,77077913376038257987870882),(2203,77077323003650213278130359),(2204,70124449861227770748911780),(2205,9408879932815282184393),(2206,4899479577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc4868f7f11e1 0x3e8209cc6f5027e 0x3f5c2c98db30b8e 0x140447d854b10aa) (w 0x16e43bf42ef91fa 0x23f427b890d1f42 0x4e417784d991e6 0x406373813f0202)) (q (w 0x23fc09cc02b11e1 0x40609f88f30202 0x4e609f813911e5 0x23f47d58cfd1219) (w 0x375448642ef8202 0x23f45c182ef11fa 0x14d65c188fc85df 0xac415d889711a1))) (q (q (w 0x1a9c40484d304d6 0x308c70c819b1b76 0x35c45e883b910e6 0x20b42e38cf31406) (w 0x14f4486890311e2 0x23ec2a5853508b6 0x23f444c82ef1cda 0x23fc080813f11e6)) (q (w 0x1d3c48641018272 0x40609f88f30202 0x23cc70c83b911e1 0x64611426b827e) (w 0x1934114813d08f2 0x340c1b481d102e2 0x41fc40486e90956 0x130c26984f71972)))) (q (q (q (w 0x17142fe858b10aa 0x151c09c88ff0bf2 0x23f4080855f11f6 0x23c41dc86b70e0e) (w 0x22644818a0302f6 0x74609f88f30e9e 0x1c1426c83291945 0x7443e48a23117a)) (q (w 0x3e841dc85c70efe 0x23cc486826b11e2 0x157c47d8547027e 0x4042b3882d0336) (w 0x40609c88ff11fa 0x14ea09cc483080d 0x23f409f88f30202 0x40647e89030886))) (q (q (w 0x4fe20f808b0959 0x13b42b1902d0c31 0x242447e88ff1f3e 0x19c474541d18202) (w 0x17540e8426b91a2 0x23f447f890d14ae 0x240a0e8c1011212 0x24243a587071c4e)) (q (w 0x9aa177c90d0202 0x2424486874b0d12 0x1aa4481426b8202 0x404484874b1d32) (w 0x101c33882e2880f 0x23ec2a5826b11e6 0x1dfc27186911cda 0x242447e890d05de))))) (q (q (q (q (w 0x3482080c1d10202 0x320a0e8c6af0bca 0x6e4520426b8cbe 0x243481988f08373) (w 0x1b843a986c085df 0xbb419144078db6 0x16c220911089b3 0x1414071853089ef)) (q (w 0xa0229ac6ff0842 0x150468f80cb0b06 0x1ba4295841b1132 0x32e280855f0a5a) (w 0x157c29dc5011ae1 0x3bc3c845c591f2 0x1404621890c8c27 0xadc6b146338ac2))) (q (q (w 0xca41a385b511e6 0x2f442bb8bef0502 0x162c4788ba105da 0x242c46880df0196) (w 0x1bc03288b911ee 0x23e42e282170202 0x32e2b085011132 0x23cc0d08cb115f9)) (q (w 0x3eac4858f7f0b6a 0x171c2bb90d10bde 0x2e841768bd10892 0x15842c588f1012e) (w 0x155422c85f302e6 0x41447942178196 0x2024094806903ae 0x1f343828eef0652)))) (q (q (q (w 0x10e42e3845d0f66 0x14ac20a85410a7e 0x140447b80df042e 0x32c2aa80430ac2) (w 0x140401c8540842f 0x2bb236ac5610b8b 0x150429f84390b8e 0x17440484cf033e)) (q (w 0x32c2aa86d5042e 0x32e02185610a02 0x2864065863311fd 0x14ba065c5610a1e) (w 0xb74095890301de 0x158428087050652 0x116c47c40cb8196 0x310c47f80cb0aaa))) (q (q (w 0x2ab2065c5610a02 0x32c486421781d6 0x116e2d38faa8197 0x2412297c75d0925) (w 0x12242c446338016 0x1c346db44898a52 0x1e464a8890c8dab 0x1f3637f842d1a91)) (q (w 0xbbe478822105dd 0x322242ac7531a7d 0x20b42ac870505de 0x32c3c888ff1206) (w 0x1e463a58dc685df 0x1d1477382ab15dd 0x1bec3a588bd8e0e 0x271e52f8f32920b)))))) (q (q (q (q (q (w 0x1d2222dc59b08b5 0xaac35f4a198a72 0x1407383aa9483 0x8144a443ab839e) (w 0x25261a18f4301ba 0x297e31286632019 0x36a2556ca231ed9 0x2bb603784430cd2)) (q (w 0x2e0e3a486ef063d 0x2ffe1ac82872175 0x15262ac55b1071 0x27ac1934c8389ca) (w 0x218a651c6670442 0x3642653c83b01a2 0x3022658c453096e 0x3e0a604c1d30b56))) (q (q (w 0x142c5694cb9888e 0x2b8e2858ae295a7 0xc7454c8a410cad 0x32ee17290850626) (w 0x340e1138f1717d9 0x4c2298c7b1975 0x196419384b906b2 0x2c38082e50c4a)) (q (w 0x141437682710022 0x31ee28580c50a12 0xb941ac831d0625 0x1a8c711801286b3) (w 0x18fc25184311977 0x276c1c283050c86 0x143808625210a 0x142428286ed04e2)))) (q (q (q (w 0x31ec32b43058a16 0x1894062830506b2 0x128c65d43058e02 0xc2478e86430c7e) (w 0xd8c58480e513b6 0x1bdc1b3870b0e22 0xb943128271060a 0x389438943058e02)) (q (w 0x274c3824359891a 0x1afc709899e8a17 0x1bdc1ac80130e1a 0xc5c07280c51e3a) (w 0x18fc25182930d1e 0x9f41028f070c86 0x1c041728625044e 0x29021acc3050022))) (q (q (w 0xc2439d863f0d1e 0xc9c19186f704fa 0x1c0417280c51a06 0x196425c83050022) (w 0x31631283590cae 0x81431f8293062d 0x340c13e43098e02 0x4418280c50612)) (q (w 0x31a2062c2e50c4a 0x123418b827d0a1a 0x18fc2298f1d0d1e 0x1c04001820920a6) (w 0x118480c863c860b 0x1afc57c868b20de 0x196432b844d1a06 0x1c041728cb90452))))) (q (q (q (q (w 0x31445386251e0e 0x9bc44588c686b3 0x114c32c446183d6 0x2be41138bed0d72) (w 0x8248298f1d062e 0xb9431283590006 0xe1413e43598e02 0x10ac18483170d46)) (q (w 0xc14321863f1e3a 0x8a4207820920a6 0x195c32a8bed03da 0x31438082e50c4a) (w 0x32457c8ff8860b 0x31e438386b71532 0xb943128f0706b2 0x10c2064c3050e02))) (q (q (w 0x18fc1048d4d1972 0x143424386a315e6 0xb943128b2b0dee 0x1aa406480c50e02) (w 0x32e420640c9860a 0xc2432180271e3a 0x1c041728625040a 0x3244cf4305818a)) (q (w 0x3261728d03060a 0x18a4064826f1175 0x231c53c89528193 0x1c044f3435984de) (w 0x43246c3800e8a1b 0xc9c1b186f70a06 0x1c04172865308a6 0x18946b3850d04fa)))) (q (q (q (w 0x114e35580c906b2 0x18a61148209114d 0x1c463218b7f0819 0x114c32c82290c52) (w 0xd643128701018a 0x82438844538192 0x195c32a8229081e 0xd6406287010c4a)) (q (w 0x308c45146298192 0x1c4445dc2091117 0x147432149e78e02 0x2a6437b82050612) (w 0x340c1938beb0e76 0x18944f382290cb2 0xd64062870105ca 0x229a064c6290192))) (q (q (w 0x3242298cb920a6 0x32606286250c52 0x2e3c41a43099aa6 0x35343d687c718a2) (w 0x31438881ff0412 0xc2438086250192 0x2e3c89c87ac86b3 0x36f4366879d1052)) (q (w 0x118445586571e9a 0x9ec13788c71182 0xd6400381eb03da 0x32428086f7018a) (w 0xc24380862505ca 0xd662278f828613 0x241c286ab0d45 0x353421583170c7e))))))) (q (q (q (q (q (q (w 0x1c04312840d004e 0x121483288a288a7 0x114c32182090aae 0x89c182827d167e) (w 0xb9432c86550d9e 0xd6418480c50e02 0x1a8a229c6250192 0x1bdc113900f0e46)) (q (w 0x2459f850704fa 0x18fc78e842b062e 0xc1420782090c86 0xc24062870105ca) (w 0x1124221862506b2 0x39a2062c0c908a6 0x31400381eb03e2 0xd6418484530886))) (q (q (w 0x31638086250192 0x1c4a064c26f118d 0xd8c34d86971532 0x3b2c26c41f1890e) (w 0x113c32780c9081e 0x197c4bc898b0a9e 0x211a182c0c50cc2 0x23ac79683099c62)) (q (w 0x153c06286630cbe 0x31432f866112f2 0x114e2838b1286c7 0x1186004842b1461) (w 0x197c4c583630609 0x8242304305818a 0x22c438243638e02 0x1364194834308c3)))) (q (q (q (w 0x189422983630aae 0x193c330870105ca 0xc14224844f018a 0x136469690308a3b) (w 0x1984230462985ca 0x193c31483290d57 0x18a6062865f0192 0xb9418f832908c1)) (q (w 0x1b36062864f0cc2 0x1912355c6ab0189 0x1b3e38082090856 0xa5a388ce1d183d) (w 0x2d64102869b011a 0x3fb41f084d92062 0x1c04172833f076a 0x1b3c1498bca811b))) (q (q (w 0x13648188bab199e 0x1b3404686ab0652 0x1c0417286250c52 0x314327865f0192) (w 0x3ac4322408d8a3a 0x8246198ccf004e 0xb9431284d92062 0x193c32f80c90e02)) (q (w 0xca435543e1818a 0x23628e808d07c2 0x3cb41a184d90aad 0x25ac5c7883887c3) (w 0xc141f0808d11ba 0x193c3318661089e 0x193c61a408d818a 0x3cf43824305818a))))) (q (q (q (q (w 0x314330832907c3 0x25b2046c305011a 0xc1646f883b171e 0xb9410283c1064d) (w 0x198c33083048a3b 0xc16062864f1f12 0x44ac2bd84a70011 0x532314c7010f9a)) (q (w 0x14c432285b50a3a 0x319c2c3842703e2 0x103c76f8c77064e 0x140468b86f70c52) (w 0x234182844f0892 0x1c0417286250c9e 0x236062865f0192 0x16d438985e90299))) (q (q (w 0x140421385310b66 0x16dc10741f18b0e 0x5341cd869901aa 0x17942f383650e26) (w 0x15740f88013097a 0x31dc5e885450b0e 0x234062865f1dbe 0x189417285010dee)) (q (w 0x155c45140d58e02 0x1c842538eb083e3 0x1f34104912b062e 0x1ce452043058e02) (w 0x151432e8327097a 0x3e4182439b8452 0x7c407280d4860b 0x140437b839b060a)))) (q (q (q (w 0x197c38082e50c4a 0xc5a06ac08d018a 0x7c63808205072e 0x9f41b282271e2d) (w 0x31432f80c905ca 0x156c4b64305811a 0x20ec28ec7050737 0xca4314c3430aaf)) (q (w 0xb9463b83050fd2 0x39406a80c50cc2 0xd92355c6250e02 0xdf45ac86cd82ee) (w 0xb9419f8d1b0fd2 0x31432f80c90e02 0x1b3413e46cf811a 0x387431c46cd86be))) (q (q (w 0x1c3c1fb4639862e 0x1c4c24686be8e43 0x1c8c38690ce8e47 0x44ac20682290cba) (w 0xc5c1ca82931702 0x18941368271040a 0x197c064870105ca 0x1c8e355808d018a)) (q (w 0xb9437b8dbd1c3d 0x18e239cc7010c4a 0x1984390873906be 0x234062865f0192) (w 0x1c0431282e50dee 0xd7c45d83168c73 0x18e4326822906ca 0x234062865f0e46)))))) (q (q (q (q (q (w 0x189417286f70d56 0x16cc298435f8e02 0x9f435c90c91ad6 0x1c2438581f106ca) (w 0x31432f80c906be 0xb9437b80d5011a 0xc4a1afc7010c4a 0x1bdc1af87e90d9a)) (q (w 0x32438082e50c4a 0xd7e04680c50cbe 0xd9413e862902ed 0x197c064866105ca) (w 0xd9606a808d018a 0x155a298c19519c9 0x155e06a80c50cc2 0x18a638082051de9))) (q (q (w 0x197435f8a99064d 0x197c06482e50452 0x9dc241808d018a 0x1894213862906ca) (w 0x104479685568c73 0x324367835f0c72 0xd7e35580c50cbe 0x9dc35f8a99224d)) (q (w 0x212a31cc0c905ca 0x197431c83f70a3a 0x3e407884850452 0x197c064866106be) (w 0x1aac06a808d018a 0x189421386290906 0x197454c8a4081ab 0xd7e0648229220a)))) (q (q (q (w 0xca41af89a50909 0x120c213862901aa 0x197c06482e50c4a 0x356355808d018a) (w 0x41a1afc33d108d 0x1c047f68b59040a 0x1ae608288308c73 0x269435fcc111115)) (q (w 0x31432f82e50652 0x66442646cd8d56 0x155e36685568d9f 0xb942ab83431821) (w 0x1a641c283648aaf 0x8248958c71062e 0x155c44580f91e5a 0x1c04172862501aa))) (q (q (w 0x1b3435580c50cbe 0x276c620863881ab 0xcfc062865f0192 0x161c5e3871286cb) (w 0xf7c37b857506ce 0x1afa1b3c50917a2 0x197c1728f2d0686 0x4147684557818a)) (q (w 0x3392355c0c50cc6 0x155c23046bf86d6 0x3143308663020a 0xd9c4a490068d9b) (w 0x1894355896d0d9a 0x324330870105ca 0x31406a808d0cbe 0x1fa46508b0a86cf))))) (q (q (q (q (w 0x3a3441c46ab85ca 0x25ac35583430d9b 0x324330870106ce 0x4141b280d50cbe) (w 0x25aa1b3c0c50cc6 0x155a366c4610d9a 0x1984366472181ba 0x314331810501aa)) (q (w 0x222a1b3c3670e42 0x2352391c0e101e6 0x19844978663171e 0x1ce61b38365018a) (w 0x155c4a487211615 0x1ce441885578686 0xd9e1b2870106ce 0x1c86499810507c1))) (q (q (w 0x155e1b287010aad 0x4c1cb817b0c51 0x1c2c30285d3060a 0x2f4437b85450aea) (w 0x155c39084530a12 0x198c04680d506ca 0x1c041b380c50cc2 0xc9a0bdc62505ca)) (q (w 0x222c114865d1482 0xd94390845306c6 0x197c331808d01aa 0x1c041b380c50cc2) (w 0xc160bd862505ca 0x3d6a302cc5f1909 0xd943908f5d0ba6 0x1984331808d01aa)))) (q (q (q (w 0xc5a314c305018a 0x222c2de82090e46 0x89c1148af91fca 0x15d46718dd30cba) (w 0xc1424186290eca 0x155c39084530192 0x198c04680d506ca 0xd9c06286610cbe)) (q (w 0x5ec31282e50e02 0x197439f8326860b 0xd8c44582290c53 0xd9439084530bca) (w 0x197c331808d01aa 0x1c041b380c50cc2 0xc140bd862505ca 0xd8c07e81f08e73))) (q (q (w 0x34d43a68abb1532 0x1ce42a1857503ce 0x114c0bd83050e0e 0xd941b385570e42) (w 0x198c064808d01aa 0x1c0406286610cbe 0x220a046c62505ca 0x18f2062c817033a)) (q (w 0x12b206ac6ff2192 0x113472140fd928a 0xdd4237417b8452 0xd8e1758a82860b) (w 0x1bc495832504ce 0xd9633486470692 0x261a1b3c2b707d1 0x10840bc444d8ada)))))))) (q (q (q (q (q (q (q (w 0x199423d41798dfe 0x114e207840d1116 0x155e20d84e308fd 0x3caa1b2c22106c9) (w 0xba461140d181a2 0xc3c38082090626 0x24fc63288d48413 0x42aa2bac8a1126a)) (q (w 0x9bc46387218cca 0xee444e877084df 0x9be13788be8e73 0xcec1378e8d1155) (w 0x3bf2137c9a71142 0x148c6e0473b868a 0x1f3685580c88f5b 0x322055c2a90155))) (q (q (w 0x1bf487842a994f2 0xdb63a7836c9147 0x32245dc5a921dd 0x1f4406448c19592) (w 0x68e15581a28fa3 0x31f2155c5d71849 0x7ac3c248c78b9e 0x25161388dca8f0b)) (q (w 0x1cc24a4c6f91609 0x71c85b47318e06 0x26962d390f8930f 0x440a4f3c5b12189) (w 0x15a451f4a318dfe 0x227e0ed889e947f 0x1b42063c70d018d 0x71c1d346d18ac6)))) (q (q (q (w 0x29e63358cc6874f 0x35ea292c5630a49 0x15ac10b4abb8bca 0x18e61da8638842f) (w 0x43a2451c8a31299 0x1d3c813494d8e96 0x161619b85849593 0x1302579c5492261)) (q (w 0xcc459944c18bd6 0x2c4e6ed899e960b 0x2a9a300c3370c01 0x17940a34aa789c2) (w 0x24e24a8092828f 0x2d3a24ac1ed0f61 0x3f5435547b18462 0x1c9619587248d57))) (q (q (w 0x434a2fdc6ff0bf5 0x3dc6e64027804e 0x145e06b85169667 0x2f405a829f0159) (w 0x2d3e2768b9e853f 0x7960f28ecd05fd 0x34e24f0c9e105fd 0x3f48144b818872)) (q (w 0x10742c040fd8d1a 0x1d4438690ec8b03 0x167c2e890929797 0x2fb654c8c8a97d7) (w 0x9be39c826f1531 0x195a619ce07173d 0xa6e3758b2b0536 0x23e2620c0091115))))) (q (q (q (q (w 0x150262fc915011a 0x3cca633c40f0822 0x31a613882770d7a 0x5c253dc00b14f5) (w 0xc7a638c5b10732 0x280263bc33f1fda 0x415c5cd4a0186f6 0x18943308a3498f3)) (q (w 0x31ee0768f92946b 0x187263ec0851905 0x3a52641c5d50e9a 0xe452c4c8581c6) (w 0x15940e18c13025a 0x320c4df4a59915e 0x320e4ca85b103a6 0x33406b8c711205))) (q (q (w 0x159457a88409977 0x247a57ac9951906 0x331e49c8c838056 0x2444ca4af595ea) (w 0x139c44d89be9a07 0x16c42418d030c32 0x2aec4df489b932a 0x226c7db85d30c32)) (q (w 0x226e4ca85b1022e 0x226c681c74d137d 0x26ec1b58d769137 0x127c273872d1976) (w 0x2bd440d85b1093a 0x26142b189730a8e 0x210419d86150aba 0x32ee4ca889b0aca)))) (q (q (q (w 0x3edc2598955137d 0x1dea259c9951976 0x26bc83484170a2e 0x13e4481901501ae) (w 0x12cc246870917b6 0x187c4b9833b1976 0x26142b288411a06 0x151c4ca85630aba)) (q (w 0x16c457a881b1136 0x75489244b3998e 0x151c4ca85651082 0x24425945179136) (w 0x9f2048c9950a2e 0x12ce8508a971f82 0x12ca28bc32f1735 0x2f0a259c32105d6))) (q (q (w 0x126c310481b8ba2 0x12a405e489b8c3a 0x1e060328780952f 0x162257ac5ab1c35) (w 0x224a5e1c13b0b3e 0x9825edc5030b36 0xd2c0ff8f29149a 0x331e2b38b5a9977)) (q (w 0x340e07680dd0fdd 0x309c3b54d059ee6 0x34860328f748ed7 0xb8211dc2b70475) (w 0xffc143879318c2 0x1d12170c3b90806 0x115a3c9c70d0bc6 0x1d4c6984c618cca)))))) (q (q (q (q (q (w 0x34c62218d569a5b 0x189485c84211965 0x166c7064cb38dfe 0x1e744ce4d3f8a06) (w 0x2e844ce4d578b4e 0x34fc6ab8fb50bb2 0x4a26abc9cd1356 0x39cc4bd4d6381e2)) (q (w 0x42c7c38d629acf 0x39044698d209ac7 0x42c7c380f10256 0x1d42bb8da491a7) (w 0x3144280801d1aba 0x75c0e6899d0f3a 0x358c6ab85f30e06 0x4aa6abc0f10256))) (q (q (w 0xd3c6c28d63a03a 0x355c3554d7581e2 0x234c6ba89271f0e 0x234e38180f10216) (w 0x234e46985611339 0xb9407680dd2061 0x4147f889bc9aaf 0x234c4c689411da2)) (q (w 0x26746828278820b 0x152c082897b05c6 0x416469898d1282 0x1b8c6cd4d75924e) (w 0x35ee5fb89269aef 0x358a5b2c6e716c9 0x160c0a64d63869e 0x34dc29f835d02be)))) (q (q (q (w 0x267450b8d631612 0x27341a78b65061e 0xd767c08d7482bf 0xd3c4658d7b1ae9) (w 0xc3c0af85651356 0x249a0afc34f133a 0x7dc1a78d751f0a 0x57c0fe87ef05d2)) (q (w 0x159462189cc942f 0x1fbc2848a171356 0x57e4ce815f03fa 0x4ac2b2835d1355) (w 0x26741a7815f00ae 0x57c682892682bf 0xd3e2b38ec482bf 0x4121aec6f10a81))) (q (q (w 0x42c4938f8717d2 0x26ac50bc9cd020b 0x41608289aa9613 0x2d962b285091885) (w 0x15945238d03024d 0x27345848b651a42 0x3b444bd4d03933a 0x26345848f5d1a06)) (q (w 0x1aaa0afc15f11a6 0x1b9c4938f871aae 0x15944e68c4318b6 0x42c4658a171356) (w 0x76c08248d3933a 0x4164e6815f11a6 0x1bb437a8b511c91 0x1d942b4852d15aa))))) (q (q (q (q (w 0x9342db83990dfa 0xe44476415f81ee 0x12043fc858e849b 0x10ec7b687ab0f86) (w 0x2d0426484c50066 0x1f7c3638bb90226 0xae43bd87890f5e 0x13c20b8aad0d0e)) (q (w 0xcf42a887048067 0x44e0468994809f 0x2862240c2211551 0x12ac35244c59c2e) (w 0x32c47e4295852a 0x15642a5882d11f6 0x134c0cf85fe8957 0x42e466f86568993))) (q (q (w 0x32722c7c6610c4a 0xaf41f446a58ea2 0x23ec17788fc87d3 0x23fc47c82330d8f) (w 0xce447982311eba 0xce436388f28467 0x1dee0eb8ad88d8f 0x291428f844317e1)) (q (w 0x17dc2ff85c70362 0x159c3bd880909a6 0x1b1c2c888fd0262 0x321c19486870466) (w 0x3d7447f84ab1912 0x6c619c88f30462 0x3a043538f451219 0xaec62687b50fce)))) (q (q (q (w 0x8ce08088f90956 0x20240eb894b1219 0x23e447d84170466 0x242c47e810105de) (w 0x322419c88f30362 0x8c47ae88ff190e 0x8ce25587048363 0x6c476844d391fe)) (q (w 0x17546bf8bc88d8f 0x23f426980cb105a 0x1eae48181b111f6 0x1f9e2ea85630a85) (w 0x23e447e87f98886 0x6c43d584d30d8e 0x23e20d8c90d1206 0x10a429546c79d1a))) (q (q (w 0xb2616a82c88853 0x144a3d5c6e70a7d 0x2bcc3e448d396a6 0x12342dd48ed9646) (w 0x6c5704a178906 0x3ad2554c6f1193e 0x72473e4aad83f2 0x20c5c44ad98eba)) (q (w 0x2a9c5e88ba295e7 0x174c7794aa78ac6 0x8a447b4b098892 0x198c0fd86469683) (w 0xa1402288f696a3 0x11644c864703f2 0x19ec323c73f0a89 0x23dc47e844f16a7))))))) (q (q (q (q (q (q (w 0x2d441b2890d03f2 0x162c3e54b899132 0x15943b388ff0e5e 0x20246a18741033a) (w 0xb34143828b0302 0x113c47b806304be 0x23ec5a984390c96 0x287c43986ef0196)) (q (w 0x23e481988f31212 0x1145a8890106ca 0x1bcc1768cbd1712 0xc9455883230dd2) (w 0x243444c82490442 0x429c363404591fa 0x40cc4798045105a 0x2a4a022c221121a))) (q (q (w 0x9240228221155a 0x303a022c90d1132 0x44ec47e41818886 0x15642a988ff11f6) (w 0x11453f882d1d96 0x23e2124c90d0462 0x29fc41682491e16 0x31a022c231008a)) (q (w 0x2cac58642498eaa 0x3a34416464b84fa 0x138c6d646c78196 0x19942af84430efe) (w 0x242436388f91ade 0xa7464489010362 0x20b2363c8d10196 0x23cc45c8339002e)))) (q (q (q (w 0x175489a86f111fe 0x22646b786651a8a 0x23ec02288d1121a 0x324a00bc1011216) (w 0x110c45c85670dce 0x12ac86586610c4a 0x19842128aa711fe 0x5c48481b11202)) (q (w 0x234447c81010886 0x432a00bc003008a 0x1b1c47d80170a9e 0x406022890d11fa) (w 0x12ae2a286530e91 0x81c2558ef70efd 0x3dec42886ef0dd2 0x22641a38f7f1e02))) (q (q (w 0x6c44808625121a 0x40402288d11212 0x1c1c3b3410191fa 0x1f2e76880168eff) (w 0x23f448686c711f6 0x234408088f30672 0x1d4c3444101808a 0x1a2446b88f28d13)) (q (w 0x23ec00b854f0202 0x114468890d0d8e 0x1a9c740401791fa 0x5c44c87108203) (w 0x114468833911fa 0x1754269468991e6 0x243447983390d12 0x134e02288fd11a2))))) (q (q (q (q (w 0x3dfc7bd82ed1681 0x134c4738017121a 0x36744794017808a 0x254441688ff05de) (w 0x23f400b88fb0196 0x5e02288d1121a 0x32e46883390465 0x157430c844908b5)) (q (w 0x17543a88a05136e 0x242406588ff1796 0x234414e89010362 0x23ca0d8c8fb11fa) (w 0x11400b83b90196 0x235c46840cb921a 0x11400b83b911e6 0x1f2c60f4233921a))) (q (q (w 0x234419c88990aca 0x6c447e85d50a1e 0x11400b83b911e6 0x32e06588ff121a) (w 0x32c41685530465 0x5c1dc88f30362 0x424200bc90d008a 0x5c481404581ce)) (q (w 0x32e2f48d1e802f 0x151429f86ef0989 0xee47808f7f1ef6 0x8ce780851e8363) (w 0x1d541bf8bfb05c1 0xbbe3308cb2853b 0x3efa00bc01711e1 0x199c696437f8ea6)))) (q (q (q (w 0xefc260445b85b2 0x126624c852a898b 0x96e2ee81bd04b5 0x3dba269c48d0da9) (w 0x12c405246898976 0x2ec059849f09ea 0x252052c09900a2 0xb1466680bb093e)) (q (w 0x2f946cb409584da 0xb641c686fd08d6 0x44e08989188177 0xc2162c5d91805) (w 0x2ffc36e446b869a 0x1abc26d874709eb 0x16742d68d6b0bb2 0x22cc80a868b1872))) (q (q (w 0x13d439646c78e0e 0x11ac00b44f58d22 0xca45618f5c88d7 0x1c465ac80168dab) (w 0x1f2e27686651865 0x13d2404cf29002d 0x389c6b586090c06 0xc045e586a91a6a)) (q (w 0x35aa27ac7071166 0x572304c59d0b5a 0xe3400b415d8b9e 0x173c2ec8d6a905b) (w 0x166c26d8d6a90e7 0x2266249861d0c42 0xc3a468c0e51aa9 0xeec6b08b59040a)))))) (q (q (q (q (q (w 0x239e5c788488777 0x1432478c44f07ed 0x1d12286c6250cbe 0x164c4c648f38e1a) (w 0x23e635489c291ef 0x1aaa47dc757156d 0x3fa47ec6e70686 0x2f4423b8a4500c2)) (q (w 0x23fe22184ef0ac6 0x5a480cda11115 0xd0c4ac48c99192 0x374445490385ca) (w 0x2ec20247958f2a 0x177c26940bb871a 0x242e2c885149213 0x243607a80e31115))) (q (q (w 0x1ab24e1c0d71599 0x1fcc06843ef87de 0xa8c11740d19402 0x1fce2e88bc28d5b) (w 0x1c342ef8abf14cd 0x110c364888a9403 0x3aca364c5670f52 0x169c5274a058bbe)) (q (w 0x34dc1a7888a949f 0x110423a4a939bce 0xd342b38a928883 0x1c0c7008bb0954f) (w 0x2ade06e8278955b 0x34545088cd7061d 0x2fa44e5438d871a 0x437255fc925002e)))) (q (q (q (w 0x26a44238abf0ab2 0x171c0d889ca9587 0x2b362a58b1a8363 0x2fbc6b882ed1115) (w 0x159c2808d53089a 0x2c34566898a961b 0xd1c434899b0362 0x24944bc8ac3039a)) (q (w 0x26ea0d8cabf1352 0x38e21b2c0c906ca 0xd944238ac38ab2 0x25e44928abf0362) (w 0x2b0c4d441b19352 0x1ea42848bee86cb 0x123c609888b05da 0x266c1a7c567069e))) (q (q (w 0xd944238347091f 0xd960d8892512f2 0x23aa55fcaa71335 0xd7c4e589bb1f72) (w 0x249442385590e0a 0x6c41b28017157e 0x123a0d8c9a912f2 0x17a425543658382)) (q (w 0xffc686875f186e 0xc944e489c306d6 0x33ac37a86ef076e 0x272a247c9a91336) (w 0x123e4cd848f19e6 0x5c24782291375 0xc944238ceb05ca 0xd94475835f076e))))) (q (q (q (q (w 0x3da43af8c6c891f 0x157c6a980cb0bc2 0x266c1db83250192 0x266a065c48f1316) (w 0x5c06889c919e6 0x207402489cb17d2 0xd7c06581bb038a 0x211c2ac83d511d6)) (q (w 0x26ea024c9a906ca 0x22341db83250442 0x24944468049124a 0xd1c67b88468093) (w 0x26a40d880490652 0x5a024c979124a 0xdc23b40cb867e 0xcfc61a40d1807e))) (q (q (w 0x110c89b89ca8363 0x6ee492899b1376 0x7161a286690901 0x1264bc81bb0091) (w 0x36fa0ddc5d517d9 0x3fb468483250ed6 0xd9625f832086bf 0x120633284431b59)) (q (w 0x174c36889b70b85 0x212c2a9898e891f 0x208c2a98860897f 0x21242a9898c8bc3) (w 0x158c24089be8da3 0x10f4247448189da 0x310a247c483091a 0x12043b5cbd70dda)))) (q (q (q (w 0xb4c0ba44818ac6 0x25fc63c886291d7 0x5c433283ee936f 0x7d431a80cd130a) (w 0xfbe19a88dd1306 0x394c46f86351325 0x1d7419a83ef01ae 0x4fc07e868503aa)) (q (w 0xd144db85af0116 0x267420f800709da 0x22e179802b0902 0x19c403381c52015) (w 0x3f620f84830006 0x1c0459001136d 0x12044ce84ed01fa 0x31845ae408b8056))) (q (q (w 0xc2b780651c76 0x25fa07ec41f0906 0x2fa44cf413f8aa6 0x20ec04583ef802e) (w 0x115a045c48101fa 0x2b647a085f1116a 0x22c2b489a50b4e 0x13b43ae8483090e)) (q (w 0x22e2408003000e 0xee40638e2f0011 0x10fc7a540fd8eba 0x22c07e899e8be3) (w 0x3352045c0490902 0xdc19240fd8cd6 0x1d74063899e8903 0x267c1dc8e2e8c6b))))))))) (q (q (q (q (q (q (q (q (w 0x1243ae86351ad6 0x4c20684748c6b 0x5042918281001e 0x506276875b0ac6) (w 0x158c5e885230501 0x148c4fd800e8eb7 0x2abc07f49b78ac6 0x26de4db85630eb6)) (q (w 0x26dc0a08665117d 0x50604580490c6a 0x1b7231ac721117d 0x1284251862307f2) (w 0xc8411280d10d82 0x120c276875d064e 0x158c6b886f5148e 0x365c34a83f081a3))) (q (q (w 0x3441d78fed076a 0x120c276875d148e 0x142462189be81a3 0x158c33280d1090a) (w 0x6ec4df40d18c6a 0x18d43ae80d111d6 0xfe601b832687e3 0x36045e886f5081a)) (q (w 0xfc42218a3b0a4a 0x1d7406888eb1fda 0x34631a856309da 0x5a1f8c569149d) (w 0x22d44ca45259a52 0x50406888b3133e 0x4172045c0490116 0x3463ae80c71c5e)))) (q (q (q (w 0x25f20a0c08b12d9 0x25ca31ad05d018e 0x14042ae8635179a 0x17544be46358eba) (w 0x18d427385a70c32 0x1243ae81410aba 0xcd45cd41418116 0x1dac4be4635802e)) (q (w 0x32bc06846c192da 0x7543ae83b90baa 0x22c4b6804912fa 0xac63c897a81a3) (w 0x34a44be476b92d6 0x1dac00b894f0c0e 0x25f2303c6c11156 0x18d44558bf7112e))) (q (q (w 0x34442f860705b2 0x25ec024875d106e 0x22c0a0896b0056 0x139c5ea8e0481a3) (w 0xb4c149850909b2 0x148c1af8c6720ba 0x301c60c8c13025a 0xd1c1568565094a)) (q (w 0x22ac4b680d103b6 0x124015875d0116 0xff41dc897c8117 0x426417840d1868e) (w 0xdac1c8838912f6 0x164c2a582d301a2 0x1d4c4be40d190be 0x22ac42880d1055b))))) (q (q (q (q (w 0xdec17840d1868e 0x346068897286bf 0x3440e682ad17f9 0x1241a388ab12de) (w 0xab402440d18116 0xd6e1ad9134855b 0x22ac02482ad12fa 0x37cc27e42ad868e)) (q (w 0xc6c37686ef0a8e 0x25ec2e38ca30e86 0x1d4c42a86a9226a 0x22ac4be83b90602) (w 0x204c0e6885f068e 0xf8c60d431b83ae 0xd1c172873116b2 0xe4418d80168723))) (q (q (w 0x25bc4558049055a 0x25cc068896b0116 0xab6561883681a3 0x25ba18dc6ff1a91) (w 0x346068808b055a 0x25f2156c335159d 0x5c172833f1efa 0x41442440d181a2)) (q (w 0xf8e3d4822c8723 0x2182303c20318f5 0x319a31ac5910b2e 0x2fa44d643e387c6) (w 0x306c5f489be8d83 0xcfc0f68b591fda 0x31da3b5c38905ca 0xe243b58c21119e)))) (q (q (q (w 0xf8a3b5c2e5067e 0x2f0442586070ace 0x267c7f88c1111de 0x3fb4172833f137e) (w 0x6c468488cf076a 0x22c068876b0d82 0x20e2068c01717d2 0x41ca0d8c5590a96)) (q (w 0xcfe4ee863f0526 0x192a360cae30025 0x178c846476ba106 0x26de21580089157) (w 0x308a527c5cf11e5 0x51a55fce1b190a 0x188a567c6b50892 0x16443f64ad989d2))) (q (q (w 0x3746088c2295c7 0x27ba586c2e501da 0x1eb430d49ef832a 0x75414e47ad8bae) (w 0x16643df8852853b 0x154401947bf8d0e 0x24c4582892e8067 0xf2460d4551926e)) (q (w 0x2c6e1da8c1a90a7 0xf6c587802f0479 0x7d43d0878919ca 0x1644476402f8572) (w 0x308c1148ab0847b 0xee412648ed9202 0x24cc31d899c849b 0xb9460887949683)))))) (q (q (q (q (q (w 0x15462a8883096a3 0x2d662d7859f0011 0x10425aec38302e1 0x116093804500a2) (w 0x10a220cc5970831 0x38b2214c0091bc6 0x2bc46b54b898d6a 0x16b4004800f0026)) (q (w 0x2ab6556801695e3 0x2eea5d1c54915c5 0x15325dccbbf1f76 0x10944e2454d8a06) (w 0x2eee01b865a938b 0x445a5dfd08b1b59 0x2f0e27084d51dc6 0x218a5e4c0091d51))) (q (q (w 0x31025e6c93306f2 0x40842cf8bd5801e 0x4c5ea4be58b5e 0x74e0e98ad897ab) (w 0x2b6635a85e515dd 0x2f222f6c5ed1039 0x1b06360881d801e 0x2fbe2d285b917a9)) (q (w 0x2fc62d085b317a9 0x324567837186e2 0x2ff66ea8bd497f7 0x375a601c4e117a9) (w 0xdd417d879f0ff6 0x13a42e78bd4981f 0x30660ee86230c3a 0x16a44498cff1931)))) (q (q (q (w 0x18840e785c29837 0x30ce24684830c32 0x3f4a61bc5ab1909 0x14145e14c39834a) (w 0x10845ed889308fe 0x313617a8c0a9883 0x14b2630c5af03a5 0x1c242d086fb0912)) (q (w 0xe2e1c580168913 0xc42636d0c90a51 0x2bba63cc2050712 0x278e2f289e30972) (w 0x19da577c49b1e7d 0x112459286dd0d1e 0x3ac56a4677895e 0x23742a590fc964b))) (q (q (w 0x32266678016990f 0x42d2649c5eb1f1d 0x10f468945eb8bd6 0x32763328eae9933) (w 0x2efa651c43d1d81 0x10842fd4bbf979e 0x19945a745fb8ada 0xe061c08016969f)) (q (w 0x23ea659c0f7002d 0x3a6c3a148fb89ce 0x17a464a4cbd8d62 0x3a60748016992b) (w 0x2d72174c2e9002d 0x1b8c64840f781ee 0x32461e5879296bb 0x5a217c759085d))))) (q (q (q (q (w 0x198c625434d869a 0x3ed41bc8d009897 0x1d5455d4ccf9fc6 0xe5400b4abb913e) (w 0x80e1018016872b 0x5a0fbc1f7002d 0xc5400b43118622 0x27664ec8016862b)) (q (w 0x5a4edc9db002d 0xdf400b43138626 0xe261c4801686fb 0x5a078c0f1002d) (w 0xc3c00b4317862e 0x27e64fc8016861f 0x5a07dc2f301f5 0xbcc08140f381e6))) (q (q (w 0x38607080168207 0x5a06ec0dd002d 0x3b400b40e581ca 0x3e607c801681db) (w 0x5a37ec6fd002d 0x1c0400b47038e06 0xc2e18580168e03 0x5a1a5c34b002d)) (q (w 0xd0400b41fd83fa 0xd0e1a180168683 0xe92172c2e5002d 0xb9c00b43a585e6) (w 0xe161c2801685cf 0x5a0ffc1ff002d 0xbcc1ab4205840a 0xd4e179835286af)))) (q (q (q (w 0x842105c2f30415 0xbcc109421185e6 0xe8617983a08427 0x5a186c30d002d) (w 0xe5c00b43998732 0x285650a8016872f 0x5a562cac5002d 0x2d2400b4ac19582)) (q (w 0xe0e1c180169693 0x5a631cc63002d 0x30b400b4be997d2 0x323e6478016985b) (w 0x5a622cc45002d 0x204400b4c5198a2 0x1fa63f480169023 0x5a5d5cbab002d))) (q (q (w 0x2c2c00b4af995f2 0x30ae61580169617 0x309a4fbc9f7002d 0x33a400b4c2785e6) (w 0xc6618c801699af 0x5a66fce35002d 0x273c00b4ce99a82 0x33fe6848016939f)) (q (w 0x5a681cd33002d 0x35a400b4d059ae6 0x344e6c480169a13 0x5a419c833002d) (w 0xd5400b4107820e 0x3446688801686ab 0x5a68dcd1b002d 0x33b400b44ff89fe))))))) (q (q (q (q (q (q (w 0x27f64fe801699db 0x5a508ca11002d 0x2f4c00b4a339466 0x15c62b8801697a7) (w 0x5a018c031002d 0x391400b4d219d22 0x34ce70080169a53 0x5a536ca6d002d)) (q (w 0x339c00b4d419c1a 0x2bde57b801699cf 0xe7a4acc959002d 0x3bc400b439f85e6) (w 0x327e1798c9e9aab 0x5a6b0cda7002d 0x1e7400b4d639bda 0x118e23180168f3b))) (q (q (w 0x5a6afcd5f002d 0x34dc00b40a7814e 0x329665280169a6f 0x337268bcd17002d) (w 0x3bec00b4cdd85e6 0x35ce7bb80169ad3 0x5a54aca95002d 0x3d0c00b4d759eaa)) (q (w 0x26e64dc80169af7 0x5a6c0ce3d002d 0x3e2400b4cd399a6 0x36167e680169b07) (w 0x5a6c3cfaf002d 0x3fec00b4bf797ee 0x362e7dc80169b13 0x5a6c8cfe7002d)))) (q (q (q (w 0xf1400b4d939fe2 0x2c465888016878b 0x5a6cbcfbd002d 0x213c00b494f929e) (w 0x29a65348016909f 0x5a538ca71002d 0x407c00b48a39146 0x305e60b80169b37)) (q (w 0x3e9a6d1d063002d 0x298c00b4da785e6 0x36b6847801694c7 0x5a6d8d053002d) (w 0x427c00b47318e62 0x33c667880169b6f 0x5a6dcc2f320f9 0xbcc14c427384e6))) (q (q (w 0x2cce59980168533 0x5a239c473002d 0x2f7400b4dbb9fca 0x36f67c9801697bb) (w 0xbfa438c871002d 0x303400b42ff85e6 0x305660a8016981b 0x5a3c1c783002d)) (q (w 0x11c00b4dc19ee6 0x2cde59b8016808f 0x5a31cc639002d 0xbcc4f046ab8d56) (w 0x7c60f8801693c3 0x18ca391c723002d 0x82400b463385e6 0x23604680168413))))) (q (q (q (q (w 0x5a0f2c2f303c9 0x31dc00b4d3f9a7e 0x31c6638801698ef 0x5a61acc35002d) (w 0x41400b4cbb9976 0x35de6bb8016820b 0x2aa2177c2f305dd 0x31ec00b4aa985e6)) (q (w 0x57e0af801698f7 0x5a6abcd57002d 0x2c3400b49039206 0x2a9e5538016961b) (w 0x5a089c113002d 0x2ec00b43918722 0x2a4e54980168177 0x5a668ccd1002d))) (q (q (w 0x23f400b4b5196a2 0xeee1dd801691fb 0x5a303c607002d 0x234400b47958f2a) (w 0x2ade55b801691a3 0x5a286c50d002d 0x2ee400b438d871a 0x33e667c80169773)) (q (w 0x17ea63ccc79002d 0x3dc00b42f385e6 0x5e625801681ef 0x33422fdc5651409) (w 0x312e094812d00b2 0x76c79e8547069a 0x371e4bf85531076 0xffc1438c271b7d)))) (q (q (q (w 0x2f9460083b90806 0x1d540ed84e10c46 0x22cc2ec88731232 0x154c41d8f3d0a8e) (w 0x24626e3cdc712fe 0x2f9430485c3018e 0x284c31084d509c2 0x3cf42a387551b8e)) (q (w 0x25fc2a9883b03b6 0x22c48c4dc7933e 0x25fc2a78dc70d86 0x371c1a389189b8f) (w 0x371e4bf85531076 0x24626e5c02b1231 0x218c5cd83ef87de 0x25fc6e5899d03aa))) (q (q (w 0x26546c5899e9b9b 0x3d7405189191b17 0x3d726e6c1db1b9a 0x16641af4dcf9b16) (w 0x309c6be83a486bf 0xee45fc8fcb0806 0x267c3aa8b171fd6 0x372c4598dcf0146)) (q (w 0x24647ae83291b9a 0xe946e38704874b 0x2c5e0668bac874b 0x28c0ed8bf9133d) (w 0x2fe64cd87051eba 0x14bc44c8873133d 0x151c2ad883b03b6 0xe940a0875d17f2)))))) (q (q (q (q (q (w 0x362c46f452f9336 0x76c41d839b1c62 0x50422c852f129e 0x5064cd83a51166) (w 0x14be2d185b517a9 0x17641dc8755189d 0x306485282e08bb3 0x31c1438bd50b4e)) (q (w 0x1d542ec83ff0806 0x267c2b583470772 0x22cc1d281410d86 0x31e1ea8aa11322) (w 0xb863a4877f0e8d 0x17940c886f10a89 0x2485445d98892 0x32fc3d0477f801e))) (q (q (w 0x1c3c17386f69133 0x135626a8c029543 0xf125fcc1f3061d 0x2d23ddc3830f76) (w 0x29a41394c0380c2 0x5de0bb86bc84e7 0x24ec22186f12265 0x6bc15e8b2e9277)) (q (w 0x30662be814c857b 0x365426a8bcf09a5 0x31b2269c5d50c42 0x309e2ae85010dfe) (w 0x1b262218ead0d91 0x1c6a627c5e90a85 0x157c67e4c6d86f2 0xd0c4ed4cfd8a02)))) (q (q (q (w 0x18cc00c840e9afb 0x3a3c2828bc308ea 0x2f6c44984211882 0x224e2ea86a48c67) (w 0x2f0e70d80e30909 0x28fc3718bd7137d 0x158c5e884430a02 0x1b8c5eb886c947f)) (q (w 0x22c6118af51bbe 0x158c2808d7108b2 0x23bc0e289be9883 0x2f5c00c89b50f62) (w 0x3584371852b06f6 0x22c6118ddf0846 0x14046b8846508b2 0x377a0e2cc410ac6))) (q (q (w 0x308c4e68bd70dc6 0x35c422c808b038a 0xae01585630a02 0xac0088a3f0eb5) (w 0x2f442ea81be8057 0x347a0e2c5631d56 0x6fc7a044658baa 0x714270846510ba)) (q (w 0x6fe2b185011ae2 0x2dc3698c690ec1 0x186430d847f03be 0x77c3b0861c88cb) (w 0x119427684ef18d2 0x7c0a48277015a 0x14ac2e685890032 0x108c66080090dc6))))) (q (q (q (q (w 0x1c57a8f3f1bbe 0x2842b18d710556 0x6fc0e2802b0a02 0x5264d38c668057) (w 0xac445889310b9 0x7142b185011ae2 0x24c3618bd48057 0x6fc0158bcf0127)) (q (w 0x282015c5010142 0xac48f40a18a02 0x284049402b9aa6 0xae015859b0b4e) (w 0x24e2ce85ad0501 0x2da2050c7511cc5 0x6fe2b184ed0eba 0x3d3a0e2c1371115))) (q (q (w 0x1c12211c6250e02 0x75c2354465827e 0x1c342ef874089c3 0x11b4238853c8b13) (w 0x223c155899c88db 0x24c2369c98d1356 0x297c5f1475b8c92 0x34d48308f8d1d9e)) (q (w 0x156c2f987071f32 0x2c646854893925e 0xbdc1394a3f926e 0x2f8c3828c0b019a) (w 0x16643e187f710b2 0x28fc3f687db0fb2 0x24bc2a788a1126e 0x20c42b28d4284e7)))) (q (q (q (w 0x8c45c98329066a 0x243c04689430baa 0x307c7f08dfc8f87 0x8c44188a2f0aca) (w 0x216445089430baa 0x9cc3e187048fb7 0x17542ba890f1282 0x24ec497854f0be6)) (q (w 0x9ce4a182311726 0x224c5f180d90fb5 0x2e4c49d892f0a9e 0x22847d18dbb0462) (w 0x3e3452f8d3520c2 0x17542f98f990e0e 0x15d6139890f1286 0x36417e83291255))) (q (q (w 0x1cb41b5907510b2 0x1e7c3ec862b0d0a 0x2c642ba87c50f82 0x3b9c52f86e9126e) (w 0x3e8c8308f8d1b76 0x1c1c0f38f991a6a 0x24ec48788a104e6 0x8c42f985d51726)) (q (w 0x309449842739286 0x9ce4a185d504e6 0x1d6c61285d51285 0x9cc46a4575867a) (w 0x23f429f42738aea 0x18ae0ec8ca48aeb 0x9323adc37b185d 0x126c509424d8e9e)))))))) (q (q (q (q (q (q (q (w 0x18f23e1c5d5113e 0x1f1620e868d0cd6 0x1f6e02c8567024d 0x1fb616c8753112d) (w 0x57c88486ed1a21 0x57e1cc8cb30b6e 0xb1e3a982c707f9 0x1fde335912308fd)) (q (w 0x1b62449c4fd0e09 0xc4a36ccb7917fe 0xfda44bc39901d2 0xdac35948d585ce) (w 0x19940c781cd07fa 0xd6c70383010b8e 0x1d4c4598855226a 0x26541a383b9018e))) (q (q (w 0xd921adc9331336 0xd6c48c4365868e 0x2674156886286b7 0x1ace4598c7f17be) (w 0x264441d8bc111bd 0x2464499814106b6 0x1ac4640873a9277 0x24ec3f68bf70d66)) (q (w 0x24640a083b91322 0x266c49987531166 0x441a0a0c35b1076 0x184423f435b81d6) (w 0x14043cd89890842 0x249a359c2a90ada 0x265239dc85706f6 0x126c2e047ed8a02)))) (q (q (q (w 0x284e25780089277 0x135c25782ef1329 0x1e6c281849b103a 0xbca177c5010d66) (w 0xbbe28082ef0c22 0x11ec24e84af1039 0x108437f866f1452 0x262428186f10ada)) (q (w 0xbce359879b0552 0x11ec64f89491425 0x19843f64a138de2 0x15b421082ef1426) (w 0x140c15486b31312 0x11ea177c2f30f36 0x126c40e84af0c22 0x262435982ef1a42))) (q (q (w 0x108415485030a02 0x2f52177c56d0f36 0x2f6c2d38ee319ea 0x222c02c8a310842) (w 0x15b417785270f36 0x198473b42f38dfe 0x2fc42bb893a895f 0x1114651854308ee)) (q (w 0x12bc4ca80590ada 0x1e6c44582f300b2 0x28c437f856d0a4e 0xbce21082ef06b6) (w 0x11fc23a8059081d 0x11ec22289948c23 0xbcc3358059095e 0x369a359c4210ada))))) (q (q (q (q (w 0x104c23d85c100de 0x13b4359840f0922 0xbcc33586110936 0x31141ad8a310a4e) (w 0xaa43cd856d05de 0x352177c4210dfe 0x3562e090ad0d16 0x218c4ce82ad1075)) (q (w 0xe7437f86f685e7 0x6407d80c30a86 0x140c2bb857b1c8e 0x126c27684d701aa) (w 0xbbc210847b08ea 0xab442040c38cd6 0x437c06a435b85de 0x22b433584211cda))) (q (q (w 0x110c433835b137a 0x3e944ca435b8be6 0x1bfc1ad82f30d16 0xbce06182ef0842) (w 0x26421adc5a91321 0x17c44ca452785e6 0x169c5ed84211ad6 0x2aa472345278a4e)) (q (w 0x170621080670032 0xac2f8c4431345 0x30e06182f30a4e 0xbce241858108ad) (w 0x1bc4282878701f5 0x1bfc06185290a56 0x30e33582ef0842 0x1f1402d8e71001d)))) (q (q (q (w 0x1bc42818c9f0822 0xaa42948b8b190a 0x30c33584210dfe 0x104426b84f68a4f) (w 0xaa4282881d193e 0x110227bc66b0842 0x244a220c00f09ae 0x1b2c03882430cb6)) (q (w 0x11d4570863d09e2 0x38c207841308f6 0x1bfc15484f71c8e 0x16d42d1844105de) (w 0x108433580c30a4e 0x1c42e087f680e3 0x108406185270b46 0x36c424540718cd6))) (q (q (w 0x1534378881d0882 0xaa46598ad51c8e 0x1c4023866b0dfe 0x13b406a40c38842) (w 0x122c2088475181a 0x19ac154840f090a 0x30c2108071008e 0x11042718ee08187)) (q (w 0x36c437889fc81c7 0x108407180c28883 0x30e33580710882 0x1c14071c33d0161) (w 0x15dc29f839c89af 0x140c2108071181a 0x369423d439d8186 0x2eec257447b888a)))))) (q (q (q (q (q (w 0x1b2c23d8995088e 0x15dc770839d0c7a 0x30c2818491181a 0xaa403880470882) (w 0x1c633584210dfe 0x30e038855f1329 0x157c0618d39133d 0x2992061c07108d2)) (q (w 0x3521cec7530e72 0x207206ac5b70b42 0x11e2220c5050a06 0x12f406a43f987f2) (w 0x29743a58a270dae 0x19ac210868b0f22 0x13da06ac0710ad2 0xe845bb44698a06))) (q (q (w 0x15dc2be8d79138e 0xe8654c870d0b46 0x24644ca8cc3133d 0x265223dc0710abe) (w 0x12be038855f2172 0x13de038855f133d 0xe84004843f1329 0x6c23c82f309ee)) (q (w 0x1bfc154820b0006 0x30c2af866b0842 0xbce23d84af00e2 0x1d4c39a83570641) (w 0xbcc0bc89948743 0x267a0bcc0710abe 0x1c42af817901aa 0x1c42af89190186)))) (q (q (q (w 0x1c42af891881ab 0xbce07186b882f3 0x5e40688d630e0a 0x151c36182ef08b2) (w 0x35606a80710a42 0x10fe14486af15bd 0xa1473c83a10dc1 0x1a3c31e86410de6)) (q (w 0xbbc21086ff1f86 0xe860bc80c30cd6 0x11e21fcc3c707f1 0x86402d82af007a) (w 0x9f410586b10586 0xfe437982eb15c2 0x2a64061866b0842 0xabe0bc82a90742))) (q (q (w 0x90423c8785064d 0x1bfc10584b304a6 0x2a64061866b0842 0xabc0bc82a90742) (w 0x90621f84568417 0x8b41fcc7531b89 0x90423c824b06ae 0x1bac37990a1064e)) (q (w 0x1084157820b15c2 0x1c42af866b05de 0xaa41d08a990186 0x90423c420b82f2) (w 0xc012801915c2 0x157c33584210416 0xe8454c80c300e2 0x1daa012c1790552))))) (q (q (q (q (w 0xaa41d080250c4a 0x146c0bc866b0dfe 0x1c42af899f00e2 0x12e47998028804b) (w 0xc00d84790512 0x1104234868f1c46 0x2b8431e87c50dda 0x143c0128dff1e62)) (q (w 0x19ac21086ff0552 0x35406180710abe 0x2344ca402582f2 0x1c42af8179004a) (w 0x1c654c8742804b 0x222a061c157015d 0x947868d6101ca 0x1c1c39b900481ab))) (q (q (w 0x2e842ea88ee82af 0x5e4746882a82f3 0x5e6058802b11b6 0x237a105c7511c5d) (w 0x16d46e1417982f2 0x236c45c88e48483 0x43f42ac85551056 0x237c280817911c2)) (q (w 0x92e26a861882f3 0x236a144c59918d9 0x3cc0b842a99da2 0x159429f407d80fa) (w 0xe860288124855f 0x51a21fc179190d 0x1cb20a3c2810d5e 0x1d344aa81e7204a)))) (q (q (q (w 0xe6439644698b62 0x16b436044798eae 0x22f43138aa1167e 0x1bf46c286a91956) (w 0x295c4aa8d051a26 0x1fe446f447b8baa 0x1d34463824a895f 0x2392125c5630baa)) (q (w 0x10fc47088ef095e 0x12be2ce8af0887f 0x2374058843f0551 0x16b454340b182f2) (w 0xaa62ed909482f3 0x25aa21fc54f18a9 0xc3a21fc43f1162 0x2f52259c34b03fa))) (q (q (w 0x23f46a044f78d2e 0x1ad483b450381e2 0x146e7728a990d76 0x44639481110e55) (w 0x5b4059809902a1 0x21241ba8ce482db 0x2102290c831108e 0xb9417983291256)) (q (w 0xbce4188fdd065e 0x89481b45279ce6 0x1706739883c8b03 0x2ec2293c527106d) (w 0x1f5431646118032 0x16ac41e463d8f42 0xf6c0c78ae901ee 0x7cc64b82b90c7a))))))) (q (q (q (q (q (w 0xe0c6af83550162 0xbcc41888291966 0x2cb207bc703107e 0x20ea31ec379032a) (w 0x2cb4574883d12a2 0xf2c1d482f306ea 0x3dc4258c291062 0x18f441183c91072)) (q (w 0xf2c412883f0d0e 0x30a441882f31096 0x316c41e40f78752 0x151c21f854b0886) (w 0x18f6287883b0e0a 0x212c61482f301ee 0x20f40d18c2481ef 0x2c45748e4d2082))) (q (q (w 0xbcc1d4884507b2 0xdd4361884b0796 0x68e6148831011a 0x151c17e8b7d0e35) (w 0x1e8454289e50e0a 0x2341ba85010346 0x212c31e88390dfe 0x3dc614883105e6)) (q (w 0x2c9a07bc8411076 0x349439b8edd09c6 0x19942218d6f0bb2 0x68e35488291532) (w 0x2c411dc04d0475 0x1da22ecc2150442 0x39744ff853d1a2e 0x27b42a3843f0dc6)))) (q (q (q (w 0x2f2c2ea87051c4e 0x20a4739883d0ea2 0x68c41b808d0d52 0x212c61482f31076) (w 0x18f642080f7108e 0x17643928f4d107d 0x303a2ecc19d056e 0x197c342883f03ea)) (q (w 0xb242798b9f0dba 0x319405885d90ffa 0x39cc41e87510baa 0xdd441d81a3106e) (w 0x211c42086a90c7a 0xf2c1e1882501ee 0xea441482f31096 0x32ea07bcc291062))) (q (q (w 0x68e3318809169a 0x2a8a2eccd9f122d 0x23dc435435186a2 0x2dec48b463d8c6a) (w 0x195c81786588cd7 0x1ae635b83ce8d67 0x16f6241848d0b79 0x3b6a360c0cd15a1)) (q (w 0x1d3439346cb8a9e 0x280c4ca47258e0e 0xdb448c47299166 0x1b0c37d8a0917e2) (w 0x142c39483d50282 0x35aa285c3331b96 0x5745078791129a 0x1bec2d4850f1166))))) (q (q (q (w 0x1b1c4cf415d8eae 0x76452846c78eae 0x1d5c27a899e8e53 0x12dc30444f5932a) (w 0xddc5288c011b5e 0x15bc33284f521b2 0x1b1c4ca875709da 0x24640ae899e86ef)) (q (w 0x576664837707c2 0x339a1bbc3ef1265 0x10341c5837d1832 0x1e743818bdd1a66) (w 0xd342b08e3f18a2 0x171409543e181e2 0x12de2b080f1069a 0xe3637e85710719))) (q (q (w 0x246a134c2690161 0xe2427ac77119fe 0xd34092456f800e 0x15bc30384f48c13) (w 0x1d1227ac9ad000e 0x24a42ea875517a6 0x4bc003801b1aee 0x13d40ed85651ec6)) (w 0x13d61f7834d01da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,548888),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,571997516975338937817461235764),(17,1103499020117516429),(18,132506520821961),(19,972885832146034821),(20,17047003220),(21,123709488275657),(23,8437762201608234147159511857963040),(24,77077913200372031916605492),(25,1393950400152331888523443982036940184256454676),(34,4381522934052738601693946410320017),(35,972894630654926900),(36,131954348261448),(39,46734143463449),(42,62871558931741709610090631),(56,77380661420844620061180066),(60,1022439175701061830),(61,1080987069898621072),(62,66497856775238581174181940),(69,1013416031312281672),(70,127008962437172),(72,139103657795741),(73,76472860120872193237770402),(74,3914977999496187675971710406951044),(75,8486470664937689784454),(80,77077913344504815265505425),(81,117657945186357),(82,39881383628527908515178591336019402887),(83,8265100717856723771444),(85,122608365469839),(88,1376296),(93,633901773564405265465680855092),(95,279807697917618074278758318112),(97,5517045693220848859899575601864712),(98,8264852992934283845665),(99,963876435411542112),(100,1966243),(101,106115288719412),(103,139654957113537),(104,869295340913229876),(106,8449577176790337634356),(110,84122639949876),(112,86321663205428),(113,11274756121),(114,117107988783156),(116,86321931657268),(118,84122639835188),(120,117108257234996),(121,86321663090740),(123,860288144343277592),(124,117107988668468),(125,5756068780064155664437),(126,77380144848955216427032752),(127,67103352950414751847989380),(128,13577880060690088665136),(129,7822122130718134927413),(130,138548733771828),(131,9002880406064718970932),(132,1139543210634780829),(135,1967621538214066015756288323223577),(136,633901773896676373164203671724),(137,15369682996),(138,968383331761192988),(139,9445872500154771898583),(143,9445872500154973249752),(152,194072191795292),(153,2150128559605231334346751075393563),(154,1144019871287582878),(156,1144037465621373086),(159,117661971980313),(160,140202094755904),(161,137455329755299),(162,76775054659769705311027358),(163,42540468476319232471564049845004607650),(164,7969961794035753451544),(167,981889732597473426),(171,631425893596650097140116676770),(172,1148538315798208669),(174,9335137992516650082369),(175,5152358509531364541649347306299444),(178,66800826099900788803485832),(182,2453378729302954468844127950761006718730174599),(183,139650862350389),(186,77380144830927622167199917),(187,72544367756486159990448306),(188,9445872508951267483836),(189,9408879933364500881543),(190,1044962122512515238),(192,77077581330132536032485542),(193,4564012633351515192303627992703111),(196,309519165702387845640869167172),(198,105565330546713),(200,9408884439714182652111),(209,69823915560819891239141428),(216,116558433886297),(220,67102135271651103913255057),(221,633902378027459205012183679138),(223,8892344071655152689311),(226,8855153314043402436740),(232,1148557009375387855),(233,77379554481080115515334801),(242,5111761502976050173704969630416949),(243,1148557008301646014),(244,1013428127148531847),(248,9335083923479846879284),(251,95119098552372),(254,92919806599220),(255,125905424130100),(257,95118829854772),(258,125905692565556),(260,69217939977452939333476404),(261,1148550411231813822),(262,995397782834733202),(263,626471413208899039531325980860),(264,1026913085091250229),(265,1026915284114505781),(267,1013427024684064904),(269,55617081744409742328144007),(277,819750800968704134),(278,1035923583082487942),(279,1035927981531652230),(281,67103315993893255029121177),(283,9408979014204631015586),(284,1148550411634647175),(285,180758893067882747121017028625),(286,309519165702428380786294259737),(288,64382863906313925882445969),(292,1148541614736023735),(293,77078356133921527313391817),(294,77078356151918331220648109),(299,711654512695975969),(300,53332018733109),(301,77077322994646862515134621),(308,8560118009300698333224),(309,1085494519158989007),(311,140200551833772),(313,8523409190180356620313),(314,711647910324084761),(316,7933005276386621071508),(318,102266259734690),(319,118761685950662),(320,8043748802220925706402),(321,631425591586592153365460287678),(324,1711436583582310429),(330,138554371768461),(332,42540427881791579919349884147113066549),(333,631425288912419899384035377314),(334,631421963886624947013768462493),(335,515045321926098099812703469702),(336,1144046262788145329),(340,77379554481075164693127313),(341,123709488275615),(342,563003283292266521),(343,1013431976379170969),(345,544758907139085354416674603140),(346,37783101241484723672686624),(350,309519165960538666685891289105),(352,972894631259168916),(354,77380661380305078804144288),(355,77077913200375332196516015),(356,1085469776657268881),(366,7933059319581075726472),(368,77077876509567861988524222),(369,11275010113),(370,12282388532),(371,12550823988),(372,12013690932),(375,125908377215129),(376,4612100397977322356756),(377,105563317280792),(380,126034243333491481809199157),(383,5111711971772292256281481385705525),(384,1148557009375518910),(385,1785000614852978234564148384178184),(386,4612172462717045055541),(387,77379554481079565960872095),(388,1080947480969543721),(389,134702590763060),(390,103914923008052),(391,846777896022474804),(392,9002857885867223318580),(393,9002857885867223187508),(394,9002839868169239298100),(395,9002857882567748780084),(396,633901771793477289898155343924),(397,8449599695888791928980),(415,4949482416688577880360226479358100),(416,101717107875892),(417,101717107744820),(421,106115288604724),(422,106115288473652),(423,72543482182154138043023513),(424,72846340790319256830156936),(425,864792845495894069),(426,604172774547339542973503406132),(427,864792844556238901),(428,8560329705974398378119),(429,1139532216122646624),(430,124809067028678),(431,4612082381927397695508),(433,860288146155643045),(434,633898145016045481903590228121),(435,96718677547953526220759057),(438,1148557007093506231),(439,8449622214436684669076),(440,5172640920344384834622034013593762),(443,14361821236),(446,106115557187636),(447,77077913200363785579372697),(448,1013428127953821748),(449,851275997957562420),(450,139100906020916),(451,1139514621251829917),(452,106115557072948),(453,106115556941876),(454,631425893006219158999434166324),(456,138546787024920),(458,103915459944500),(459,139100905906228),(460,139100905775156),(461,117661166673945),(462,77077913200374232416354473),(463,1135012671898640437),(464,6789122479188067098759),(465,9408974489714014150812),(466,123709421158593),(467,8302025743298309906577),(469,8301958157964865118341),(472,9408965504507206557855),(477,567034875710985559321076727860),(480,860288145685758111),(482,77075441242078467832651828),(483,896320791733747847),(486,117657945415736),(495,968374535534575763),(496,64987621986540568125145140),(497,35893517101962003942278245140034273412),(500,96718677764131257143500817),(503,14362878004),(504,1013427027905683604),(505,5172588922931881048809895034667170),(507,631419243840446821342454792354),(508,9408965510002818662575),(515,4888645092304779248445423617441966),(516,9335137996365948010692),(517,5906014249),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(524,309517654397539374763851644957),(529,8707903660210255069236),(532,65894427121817113412665477),(535,1139543211641413805),(536,954875284611965060),(537,1026932878649892996),(538,1026937276696404100),(539,1026937276964839556),(541,179225630400518),(543,116561655562329),(544,117112150016204),(550,959377233897791621),(552,1035945575865450695),(553,571993587560425658023180025988),(554,1035941177416278150),(555,1035945575865442438),(557,9408924972109620846761),(559,99136086609457797950652424),(560,109961364021304),(561,544758000333999643854560608308),(562,117661971709977),(564,77078356115907128467931293),(565,77077913200359937154424884),(566,4787215710103102958647505293967497),(567,563009333827764284),(569,4949363559028308842917982860976180),(572,76473450484242045186842676),(573,42540468506036745180642858722881978420),(576,855785096552194183),(578,923326993851793540),(580,5131999341297973902823682334802054),(581,932334193106534532),(583,77380550627777544346738844),(584,986377388634980484),(585,77380144799408472895103136),(586,574474001627545014367587459225),(588,8117540287063730528404),(594,65289927228437014676447367),(597,631424986422665533904655990951),(599,9335065932723051700289),(601,7121289982100498325556),(603,7933059324528877953076),(607,139652205051993),(608,9408807865323961450655),(610,9408807865324162777247),(612,106389641527147773028458513),(613,106389641527147773028835360),(617,77380661308242536896733344),(618,1080987620258488521),(619,11275010073),(620,101167352037523),(623,72845418376549429549342860),(624,77077913200359936684597300),(634,869278849648295988),(635,9335133495515099644110),(637,9408979014205570556066),(638,117661166739545),(639,8412688192242478899252),(641,68010194880087609308291124),(645,9408979005958292676649),(646,1085494519158644788),(648,940927521757086220897281835061),(651,562996687028002845),(653,633902378470248612377576964258),(654,117661166403609),(655,999917328870744217),(656,53174231592886008041485580397149683736),(657,123709756735703),(658,77077913330981370321977396),(659,900825488791707672),(661,990910679573102740),(663,1080985420899664029),(664,792315779695394465558586187805),(665,9261364524272049627284),(666,8449599694788474675347),(669,972895731307847815),(678,9002997515050206601364),(680,564564738362135384879714967593),(683,72846340893926240267346056),(696,77078356138407532338364468),(698,549710667369932775469790429236),(700,77078356178959722744389794),(704,824256600089026695),(706,11806208974137992618001),(708,1153061708313092311),(711,6004182571963509937407057484709929),(734,1008927826794635420),(735,1135030266232471708),(736,1008889884314107928),(738,972895731307323527),(740,106389051208818866430148639),(741,106389051208812818512216095),(748,1135023666544517213),(752,954848893110788124),(757,9408771827179080376465),(758,8855337954478413062225),(760,1008924527521488992),(765,1148541614736203929),(768,84628054292737532555853841),(770,1080969473349263401),(771,7121289984299857125428),(772,7121163872514838954036),(774,9408965510005369061569),(776,73752444958323253210849413),(777,8117540287059971874949),(787,15436906723),(788,631419243840559417930947117222),(789,68010047175509187411091508),(792,37783101282034714451451940),(793,315820090218097157039638397360840295776309),(794,954848891298914397),(795,139653077999769),(796,8449478085502699847732),(797,4612194980714980483113),(798,1135023664799686749),(800,1062977070777794724),(803,9408915956114407342271),(804,5704712217),(805,631423172849414610433667858594),(808,619043772936270750636528255154),(821,954863187030450269),(827,348489191548167299690793469059296006611112),(829,594283158466672309414565298359),(830,6510092313),(831,67102983902946036691493008),(832,68010268698602296885616785),(833,7969952807728494739589),(836,126457260597391),(847,1135039063399366828),(848,17046446169),(849,1135039063399170220),(850,77077913344508114606137545),(853,9002875900266068213812),(854,1035932929870848134),(857,631419546256495281921452195974),(860,631421661876526472489854222494),(862,1080995317645164718),(863,96721038947372691966205984),(864,368940287587982505048138915872),(866,73752592536779443454320793),(868,594281042293027104911529640089),(869,46734143660085),(870,116561655562296),(871,5829873724570430832665),(872,1135023664531472473),(873,1134975282261426206),(874,77380144799395826967511097),(876,5192928284428313665725987443679394),(894,16980549684),(896,16443547700),(897,16443416628),(904,869298643609600052),(905,1144052860663316666),(907,9445881521098324369567),(910,2535581007549728922207048773738528),(911,14020088505352013185053),(912,132506654941347),(913,1080950232232017972),(914,9408979022453854183644),(916,77380144799410671112626321),(918,1153060608667254972),(920,7859182273494391136308),(924,140200686117036),(925,1135007172124975157),(941,1711436583582212125),(945,1013427027301343385),(948,4949472509843348838667799039115412),(950,3481873),(951,1878034033720860692),(952,1148524020670759074),(953,3514653),(954,100065759141941),(955,3547409),(956,3252551),(957,7969898769482849132689),(958,2629913),(959,981897982155931678),(960,7969898751339095335045),(961,8855504620655411175476),(962,896314743211597958),(965,3449129),(966,3481897),(967,77380144799411771630887057),(968,1148557009375371469),(969,1153061707037786271),(970,40546322214301085594101120074528096308),(971,57728606233574892858769428),(972,69219305180665321144688788),(974,990910129816936500),(975,3547445),(979,77380144799410672119259281),(980,1040449724912705683),(981,134705074340055),(982,557139516568461730043227414661),(984,4612194980714644938793),(985,3481929),(986,3514697),(987,1026900988382969956),(988,14610298737421724516418),(989,42373604926609097886983108837594243124),(990,15385147560759407583300),(991,37783101282028116576018457),(993,77077323008161509956657305),(995,900800198816596040),(997,77077913371531360362569890),(998,15571148963),(999,3514721),(1000,1044941228771451043),(1002,3416421),(1003,231454446231620),(1004,3481957),(1005,7933005263191407755399),(1008,1335449),(1009,3481969),(1010,954843394345042004),(1011,1148541614467653830),(1012,9002839868169843277876),(1013,864771401797632064),(1015,1134987379439861884),(1016,229256563753020),(1017,9224385467181551575197),(1020,1148544913673740489),(1023,702640713217089569),(1025,1139534415213011092),(1026,657604719426961424),(1027,549707644132965457774102315142),(1028,1031430430090666036),(1031,9445881522747256512685),(1032,9445872477611964604468),(1037,77379554476576516424859807),(1043,9408924968811891458255),(1046,139101174472756),(1049,8117535783463230349364),(1050,684627416702812184),(1058,792319408243763261819905810473),(1063,4462585730052564090721055274074164),(1064,8523265057949247439010),(1065,9408879910273146044591),(1066,9408924972110560370878),(1069,6510256184),(1070,139647775719556),(1080,7859159753297231028276),(1081,1148541615004631244),(1085,711649014467035166),(1093,131951194325124),(1097,117661166739512),(1098,1139500325721391236),(1099,76473560930493464069742644),(1100,1445724207446794300),(1101,9445746397715736666272),(1103,9408852905719489896601),(1105,77078356030321140274765876),(1106,972885833756647557),(1107,117657543164036),(1108,9445746396616225054880),(1109,9408825870374608822429),(1111,1013428126947205273),(1112,109961364054101),(1114,77077913371520365246292130),(1116,1040449725517078681),(1117,1139532216055480416),(1118,77380661434358720095813794),(1120,869287647755051080),(1121,1139534415213011140),(1122,76472860084835697019748486),(1123,1148557008301678808),(1124,77078282130749906077515828),(1126,574473094970082794893888102536),(1128,9298118361792853803060),(1129,6896623450106886374054149231411285),(1130,5172586445540940328912192267370548),(1131,5906112553),(1132,100065357119620),(1137,1589839395522650204),(1139,1134990677303173161),(1140,7969952812678377611417),(1141,77380144830927622167339181),(1142,4868350298464477935338960794452081),(1144,5172586445541567549735895783719047),(1145,1153061707239350462),(1146,77077913371533560258347208),(1148,77077913371531361771774111),(1149,9335137992517187469517),(1150,7785390790849468727348),(1151,571996308418521763055471444113),(1152,72544072545535535401287812),(1153,959367336950964276),(1154,77078356138423477673304226),(1155,122060220711091),(1156,9445881515601102069975),(1157,12544348973408136634388),(1158,1080981019094589574),(1161,126453636186244),(1168,107),(1169,7748456757111532191891),(1174,1008886589873487968),(1181,9298167940976811319452),(1182,5172638446277362920366002385961119),(1186,7121222419309793493125),(1187,77078319244940828349309135),(1188,9335097462319832735945),(1189,9408978994412750373017),(1191,72846082535909921343668276),(1192,140202833797333),(1193,1044962121505898659),(1194,1148557009174143191),(1195,11363649245956555579433),(1196,7859141735599247138868),(1197,631425893449098665299034153170),(1198,1148557009039925461),(1199,1026915284316102793),(1200,76473782561670216627486877),(1201,7969961814929762754695),(1202,15385039454025237831721),(1203,1103486374659940518),(1204,1445688469493293076),(1210,69520835587228885514125495),(1211,999917328870219911),(1219,1013423728363823249),(1220,7785431311701242953865),(1228,1148557008301383839),(1234,9445746397715535339721),(1235,1335320),(1240,631418941572030871145016451229),(1243,1031444175261311109),(1244,9335178533710127669300),(1248,801732003606282268),(1249,37782510914146418796437529),(1250,4645206654018409934132038499246213),(1255,7932919675004526264372),(1256,116561655111769),(1257,123159665344601),(1258,15099961385),(1259,116011228913830),(1260,828757449729155124),(1261,104465954168884),(1262,6383316631413488566420),(1263,828762948696612999),(1264,41875144485144063628145144922815725621),(1265,77380661434343326463181007),(1266,3416445),(1267,9335137992517186986129),(1268,633902378470230605125892980893),(1269,1071984270166614182),(1270,1153061708313116883),(1271,25692071995771171616579613),(1272,544759509646406076895413289100),(1273,633901773527669425848832401556),(1274,9445881522748330311893),(1275,9408668240540165488692),(1276,56825417196149820548546612),(1277,123709488226505),(1278,7969952822025367101492),(1279,1040450275608535175),(1280,5172559208745083154613084496306308),(1281,9408979015304142626978),(1282,140202431152343),(1283,7969862735736350122120),(1284,9408979022452780179644),(1285,4612122903329531953181),(1286,96717644530287598515855377),(1288,1148557007965921332),(1290,9408979012007419551796),(1291,1135030266232471759),(1292,77078245444445487419154622),(1293,7933005266489204342919),(1294,9445881521099398504638),(1295,1148519072331514015),(1296,1148519072331612319),(1297,3416405),(1298,1589821251902939156),(1299,1148557009375502556),(1301,101715093749800),(1302,106115288473640),(1303,101709120864280),(1305,64382089098034530724585524),(1306,1040457422434017446),(1307,1017897083501608984),(1308,279804977834402326579178184733),(1309,1040450275608510665),(1310,279804977834505925314868682781),(1312,1144046262788145343),(1313,9445881522748867313852),(1314,999917878962102407),(1315,1148541614467653767),(1316,77078356151935922735431837),(1317,689132662241525788),(1318,869296994543542434),(1319,1153061707440677054),(1321,1148557009375502524),(1322,819739254820864052),(1323,1148557009375469775),(1324,557138005042184789482498416793),(1325,1143996224605945880),(1328,68010268680581851062206621),(1329,1139511871331786804),(1331,7933005284632488460420),(1332,631407152995700067127346233396),(1333,549710667369788647087642116230),(1334,9445872513898734166068),(1335,77380661164109754017243289),(1336,9408979020801700601908),(1337,15100215337),(1338,104465954168979),(1339,7305734904839054360711),(1340,9445818459157327061168),(1341,69521425950599287018160275),(1342,12349530275),(1343,101715093651496),(1344,8560262140434176327816),(1345,105015844151461),(1346,3416373),(1348,9445872508949925167261),(1349,5192928280801130306443337251930246),(1350,250091696476507745731731595284),(1351,13171430182774425428041),(1352,7969952819276588228755),(1353,594276508784246998313030852660),(1354,1139511321576022068),(1355,66800826302577616448790664),(1356,1148522920622260386),(1357,19647258430257288647573536),(1358,240188176162224716727684694036),(1359,1135007172125007933),(1360,9408938480159858057268),(1362,725165861937872960),(1363,72543482182159084301787188),(1365,1148518522240155807),(1366,534855084593248318369779728436),(1367,8302039254093500825732),(1368,116010826260646),(1369,1139534415481462938),(1370,7010483411371183726734),(1371,64987179224159199817785396),(1372,1148557008301629628),(1373,77077323008161510090875033),(1374,77379554463064067738771616),(1375,604181238061297195829993455729),(1376,8560158540048412770356),(1377,6509994009),(1378,7969862720892540354612),(1379,1507491),(1380,77078356138407532271313058),(1381,631425893596514969358139891865),(1382,3579091735397427044381),(1383,9445881510652360188111),(1384,279804976653788186213557207060),(1385,9003029042996780089491),(1386,7969952819276588228756),(1387,7969898751338826858641),(1388,9445881522747994726607),(1389,1139516819536814132),(1390,65288783381671362859958405),(1391,1148548762098712766),(1393,37783101282034714652876873),(1394,4612100382582213353508),(1395,4612122898381125484573),(1396,711652310518341665),(1397,240188176162202194881391362056),(1398,4685801184391377315352472852832388),(1399,7859254340435821404293),(1401,72845455256526777952116878),(1403,544758000333963606810868891700),(1404,1139514621251829812),(1405,9003074085041173471396),(1406,37782510954696409776357408),(1407,37782510945687010961489952),(1408,27808540860943397590433800),(1409,1139531116677685405),(1410,3726625148993387438105),(1411,1603336997244936233),(1412,1040455223410811033),(1413,76775792421429218662055988),(1414,69822255308806814402748468),(1415,89464680070542517336350758),(1416,58337091002022917866684440),(1417,139652473962631),(1418,106115154337945),(1419,5497692732303084060701),(1420,8412616123095850721344),(1421,8523265057949247488175),(1422,1080989267109322861),(1423,19647332235249631598247968),(1424,309514329740854972839673200669),(1425,106389641527147772021833753),(1426,7969952819276588228761),(1427,9445818464106941382829),(1428,37783101282012172315336733),(1429,1148555905367113890),(1431,37782916652441848634540064),(1432,12544240884268300673097),(1433,40546078805587566669428973854493220916),(1434,58490737831276090447835880844184715296),(1435,9408979012556504358964),(1436,633901471333153050184327233708),(1437,549700692219197857197966221469),(1438,8855464086055177527368),(1440,76170222706938443335114793),(1441,4612100385330992422932),(1442,1026930678417760325),(1443,37783101282014371540017193),(1444,9002857885867558862900),(1445,5608467797629438009409),(1447,9408924972110761762992),(1448,40546322221742024235257653771382063156),(1449,347127895785031967622521069173510711533751),(1450,99136086609457797950652484),(1451,4612172457770585071636),(1452,1013431426018943109),(1453,1040453574210543817),(1454,1130533264211607716),(1455,99135643847065983477424198),(1456,96716463925153882192470033),(1457,85766202359836),(1458,1148541614467260563),(1459,9445881518349948297423),(1461,900799097895395409),(1462,76171329606201894363226164),(1463,702645111263600673),(1464,7379355228705554898969),(1465,4612194980716322824252),(1466,5192853998656006569545431562518673),(1468,1153061709319880894),(1471,8560320698775009263749),(1472,1148550411634647111),(1473,77077802650515278864507046),(1474,89464237146016167200342024),(1475,62870636653085369849487502),(1476,9445881510652964102334),(1478,9224471039422963835027),(1479,4899282969),(1480,959367336615452819),(1482,1927573629621936148),(1483,5152252032179510946872818614304915),(1484,9335025395928627650713),(1485,562996686424023069),(1486,37782510954694208404054045),(1487,77077913376038260135559344),(1488,122060220833945),(1489,4612194980717128228937),(1490,113260906021007),(1491,96716463916146682937729041),(1492,7084252354570109820981),(1493,5111771392894879038907413972549684),(1494,4612082381927867457556),(1495,68010194893611054185111712),(1497,96718677547953526690521113),(1498,9445818464106941358256),(1499,113260906135695),(1500,633902376256387097212742672436),(1502,819740904289640469),(1503,574474001996506921287833665669),(1504,6509895705),(1505,4462664967283202742408972254486662),(1506,4462664967283387205360403575185556),(1507,1148541614467727558),(1508,8043730788922128744582),(1509,1148550411634614491),(1510,963875883843559485),(1511,1040455223679312073),(1512,118761685827731),(1514,131956026753228),(1515,9408965501208202059959),(1516,1013428127752831137),(1519,869298643609600157),(1520,9445881521098324426911),(1522,1080987620459790493),(1523,896317493198864519),(1524,140200686051380),(1525,9445746396065931976861),(1526,77380661380303427321823394),(1527,1139542661952815261),(1528,1139542661952872654),(1529,7969822193993922060423),(1530,9408979020801700765858),(1532,846777894947946533),(1533,42540468506037652317756449612856205505),(1534,77077876410483721310404806),(1535,105016045478050),(1536,77380587521266241387438240),(1537,62871558931734012827369605),(1538,563012082606833724),(1539,77380144799408473029337248),(1540,9445746392766927315089),(1542,8117540287063797563444),(1543,4612172442925030350884),(1544,1040432681274720391),(1545,972878685320454277),(1546,9224471039422762508340),(1547,9334881253798960111668),(1549,42540427933790804778676298471060422857),(1550,633883637721715641268445642897),(1551,8523395679932774629508),(1552,9408708773487305965734),(1553,80273342496881),(1555,69219305198682468769243342),(1557,633902378470018916152197267508),(1558,846777894210412596),(1560,5131994375935777747448446611333268),(1561,5192920848324896140774745310879897),(1562,101167352037428),(1563,9003024536647970824339),(1564,702640711069343769),(1565,8301967165713808564359),(1566,169881325043748),(1567,8302003208254991310984),(1569,1148541614534877394),(1571,4612172457770585071684),(1572,30528513220555479965835284),(1573,65289890370978214032121908),(1574,114852565058370486040698917),(1575,1148536666665304223),(1576,968391031027605556),(1577,9445881521095975510191),(1579,2535581005434293326934769056317472),(1580,77380144857962415681773744),(1581,1148541614534877382),(1582,1085494519158849702),(1583,1040457421426327604),(1584,9445746394416463192209),(1585,77380144655275689948479540),(1587,7969961802832651796612),(1589,105565330546729),(1591,9408924975956904779938),(1592,76472859846120726573711412),(1593,455617249381100922193300258951),(1594,954848893111279751),(1595,58337423106472138188800052),(1596,73752924474574033730773044),(1597,7121289979352054800436),(1598,61964864567030738534408327),(1599,1139516821281816738),(1600,1153061708312854707),(1601,139103657795777),(1604,9002857885867223064628),(1605,77380661380303427791585442),(1606,1135033560404074557),(1607,1148518520964980788),(1608,1153061707037728927),(1609,9408965491310919418015),(1610,77380661380299578292846751),(1611,125355601207437),(1612,972895730905194655),(1613,76775644847480476873769104),(1614,8892402627247341117606),(1616,9408668240540568223906),(1619,963856092365234197),(1620,77380661380311127124476073),(1621,633902378470167539338148495518),(1622,1144039663100141637),(1623,77380144799411770892746909),(1624,77078245336349749439611014),(1625,117108525670452),(1626,9408924968811555397777),(1627,348491185633614272747359012979740235178194),(1628,8560329705973458854023),(1630,77380661420846272885686447),(1631,1878069771674361916),(1634,633902376256387104909458383001),(1635,1040453574143320217),(1636,14361829433),(1637,117653449023553),(1638,7047444454062500708488),(1639,76170370343991461681528893),(1640,963854442897129524),(1641,68916889154713392757547060),(1642,77380144848956865694474416),(1643,968361341596360756),(1644,118211594469471),(1645,1153061709319749822),(1646,954848892909838389),(1647,8449437541009076674612),(1648,869296994543485073),(1649,138003206561990),(1650,96718234826097957221507104),(1651,968358592548855860),(1652,134698496589876),(1653,869295895434641567),(1654,106115154305076),(1655,12953575454),(1656,77380587498725151291490356),(1657,1148557007630377119),(1659,6510018585),(1660,73752592536779443454320692),(1661,77380661434362020106969276),(1662,1148536116775346377),(1663,106115624263732),(1664,981897982156210240),(1665,1139516820879081524),(1666,77078356138423475189858356),(1667,1148557008100139191),(1668,1148557009375043636),(1670,5111761499046045117776241871945888),(1671,1144038015041675409),(1673,77078356138419625489850420),(1674,9408979022453853921468),(1675,7859209280796557885492),(1676,8523395679932775022793),(1677,9002880406064718839860),(1678,999917329072144585),(1679,122060220833993),(1681,1144052850327527509),(1682,140202431144134),(1683,1148557009375445182),(1684,8449478083852492767284),(1685,1004420928631373854),(1686,77077913376038258994585776),(1687,1004420927289032734),(1688,70126220901798828529885329),(1690,1148557008704381135),(1691,7969822190145161551924),(1693,68009936535594184767242373),(1694,141295566585920),(1695,1013430326977044532),(1697,8191327264456402460838),(1698,9408924972110828986569),(1699,9408974489713611079710),(1700,9003002018100078477460),(1701,122609976393758),(1702,108312969494662),(1703,1040435979809603759),(1704,176480005619772),(1705,127008023158985),(1706,73751264200047356468568116),(1707,60150848751894729076154420),(1708,7637744768020833730696),(1709,77380144857966262831390865),(1710,5111771402567281864138860839272596),(1712,968391031362986036),(1714,9408924972660920434854),(1715,1135017065582436408),(1716,100617059246132),(1717,119861130412236),(1718,4219251282054889266484086431613062),(1719,9408924972110560551113),(1720,972895731106521223),(1721,104465886945332),(1722,9003020014902374563892),(1724,9408924967160811716770),(1725,1148518521837396020),(1726,104465886814260),(1727,1040453574143418569),(1728,1134998373884395550),(1729,100616455266356),(1730,633902378470167539337678536756),(1731,77077913330981368240701464),(1732,69218419633342799179481140),(1734,1004420927825969182),(1735,120411020517535),(1736,5608481308422950846488),(1737,127005875314740),(1739,77380661164101506740518964),(1740,37781330218940710730891296),(1741,55617007907890002828402740),(1742,53330676359193),(1744,1040450275608510599),(1745,4949479929624533570646901193703476),(1746,999917878961578119),(1748,574473094970082794893887996036),(1749,4868352776762445137906007257776264),(1750,9335079424828760195124),(1753,29319919527920164816551956),(1754,76473782561661418051313829),(1755,77078356138428422992183348),(1756,7084410015748688412725),(1758,7121289979352054923316),(1759,7121271975400315388066),(1760,824251650810110004),(1764,41875631369449486008200268956508528836),(1765,139103322161345),(1768,106389051190798420002734111),(1769,131406136795343),(1770,1148538315999994054),(1772,1076488417469587590),(1774,68010157747890537750462598),(1775,9003002018649834406021),(1776,7969961822626411634854),(1777,995412629462950021),(1783,76473450290564167573438617),(1784,8449631216137508806790),(1786,235303877705788),(1788,4612100397977322422332),(1789,37782658519639600973553724),(1793,9371954918371362455710),(1795,9408924972108614082722),(1796,9445881516150320775343),(1797,37782510954694208404062237),(1799,1044961020786016365),(1801,1071983720276877513),(1802,77380144799411771899830473),(1804,1148557009173881022),(1805,8117540287063193264261),(1806,1777720),(1809,1085494518957596873),(1810,9408884439714182586569),(1811,9445881521099398504670),(1812,1148536116774953113),(1816,5905915929),(1817,11363577191111296720925),(1820,5906014233),(1821,72846340934460285912645768),(1829,77380587633871627314798765),(1831,5608368697541545656344),(1832,9335065929974743187604),(1834,118761685926095),(1835,8301940144115842973841),(1836,6789163014883583885457),(1837,9002984002601856114836),(1838,9408879927867479834831),(1842,1080994217999245484),(1843,1013428677844263047),(1845,544759510679549850211432243333),(1846,1139528917520589001),(1847,1139528917520195737),(1849,6510157880),(1850,9002997515050206584980),(1853,138003609223383),(1855,53331213328409),(1856,13577312605487772540976),(1857,4381525419301992269964272550871172),(1859,69218973103238798703640712),(1860,1008926177124515936),(1862,4899405849),(1865,77380661308244735987212496),(1867,990898033108418612),(1871,9335047910074916995096),(1872,684615317376630808),(1874,68010194893606655735627935),(1877,122060287959187),(1880,1135039063399170237),(1881,122060489294039),(1883,13577880060688947748905),(1884,11363757335096391540772),(1885,77380661380308926490812592),(1887,1049465172316979241),(1889,5906112537),(1891,100617260679231),(1892,8302007711854417354900),(1893,1515608),(1896,5704851512),(1897,6789122481387425824901),(1900,711647912471830561),(1901,5906112565),(1902,981897982155882520),(1904,8560262142083443753095),(1906,77380661434355418943291554),(1908,869299193969426585),(1909,62266801009150399167463567),(1910,549711270947254738864305225870),(1913,1013431976379072665),(1916,131957436235919),(1919,67103352950413652806238343),(1920,950365636999438489),(1921,1148541614467629209),(1922,1603336998385950756),(1924,5704785945),(1928,96716463925153882997776413),(1930,15385147554160190070813),(1934,604184865318429938479321612437),(1937,8560329705974398263431),(1938,7933005263191407755409),(1939,69823768085953089964859545),(1945,77078245444448234050519202),(1947,15100870744),(1948,8744770122914773704864),(1949,1008859096579031064),(1950,117661972889689),(1951,990909029500002437),(1954,1148557009173881015),(1955,348491185633614272747026863485177120096416),(1958,1148550411634647206),(1960,1071984270166999175),(1963,134705074331846),(1964,72846304000435343800713412),(1966,15100870713),(1968,9408740281634817212446),(1969,7969862735186661417108),(1971,972895731106242695),(1976,96718234826099057001693225),(1981,1148524020133839001),(1983,1148524020133937305),(1986,869295895434641580),(1989,1139514621787897884),(1994,1035923583082487951),(1995,9408979013656820613184),(1996,1157565308946088000),(1998,140200685887641),(2002,9003096605238333579460),(2004,58336611337101117405700117),(2006,9408924972660920434886),(2009,119860593524918),(2010,1135026966690889852),(2011,126458468614348),(2020,8264848494286016135264),(2024,59243416400319521383055493),(2031,100065759395905),(2033,981897982155915292),(2038,869299743725289634),(2039,1144000073769394261),(2042,13171970619677512212553),(2046,8301940157860208124039),(2049,8302007711854551572628),(2052,633902378470253114877692625053),(2055,8892375605650314879142),(2057,76473450434699699634307231),(2059,58337681405931764137042065),(2064,1013431426018943123),(2065,105565330800681),(2069,8265145769249046364316),(2072,60150848751903525773131908),(2074,106389641527147773028409361),(2082,9408979020804116979894),(2083,1144000072963760149),(2087,1076464776895717551),(2088,77078356138431724748464290),(2091,11274756149),(2094,981897982156275784),(2101,8264843959344669401113),(2102,9335151509363181977757),(2108,5192928280801425499380663983726754),(2109,633901773896676373164203933905),(2112,1040432131183337631),(2113,9408884439714383716527),(2116,138001461469350),(2123,819740899793084437),(2129,141304224686176),(2136,15385039451826013151252),(2137,66498779238544706290983045),(2140,1040457422299799716),(2143,1026935627428962436),(2145,70125999545369695016329352),(2148,1031444175731146949),(2150,75566055071188231870718099),(2154,8265100695865148883040),(2158,11275010101),(2160,950363987329343654),(2163,77078356151936474907369655),(2165,1008889885857873961),(2175,70125556787483128968192145),(2183,455613017328971942351750791184),(2193,1085487370991116421),(2195,1040435979809603719),(2196,1008889885857873985),(2198,1080995317645107374),(2199,77380661375799829842084023),(2202,77077913376038257987870882),(2203,77077323003650213278130359),(2206,4899479577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755658 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175439c88551225 0x34dc445875d18c6 0x21742b2834d03b6 0xd340ed85651a6e) (w 0xc663ac83188adf 0xc4a363c38b061d 0x246a395c6fd105a 0x15bc3b5c9ad17d2)) (q (w 0x29b227ac3ef09ea 0x150c67181392056 0x28442538d148adf 0x127423b44a7905a) (w 0x1bf425347878946 0x1b943798312894f 0x7fe0ff80b08f37 0x2eb23e2c2291345))) (q (q (w 0x175449447ed8a9e 0x159409684a51b4a 0xd3427a876b03b6 0x142466c44f587de) (w 0x117c61185f70872 0x117e3e787b5099a 0x1dae074838b1b79 0x227403a84e11251)) (q (w 0x133c0d58afe8f6b 0x3144405863510ae 0x7402e876b06d6 0x15541a6801b185a) (w 0xdac22f8df48f9f 0x2494571891d0412 0x1ed42ec891701ba 0x15543e783e111b2)))) (q (q (q (w 0x10c38a834d122a 0x7cc3ec8f048413 0x3745988b110f82 0x42c42e898f136a) (w 0x47463343e193a2 0x213c31e445f81ba 0x34422f83e10b16 0x75c60e875f0d86)) (q (w 0xe24616873100ea 0x3fb41da83b90c72 0x82458a82e519fe 0x82638a85f3069a) (w 0xf8648a8b451601 0x3a41dd8d4b0315 0x6ac0cf885710ea 0x1a9c15d80bf031e))) (q (q (w 0x189462e865d124a 0x247c267834d186a 0x245c40584cf07c2 0x274461a89150bb2) (w 0x14401b80350072 0xd34104800d096e 0x82602187150162 0x19446c87a9123d)) (q (w 0xed41f143bb80b2 0xeec58a8c3519fe 0x824032856700b2 0x82627a83ef069a) (w 0x355c58686751b51 0x18e436180ed01e2 0x2c5467f80d10256 0xfbc2b38459069a))))) (q (q (q (q (w 0x150c2e38db28777 0x2954633854b088a 0x4ac06680ed01ba 0x181a1f1c89d0ace) (w 0x65c1f1445f8712 0x2b1442b88750b2e 0xeec1a68567140e 0xeee27a83ef0412)) (q (w 0xf8e22987211115 0x1f24511890b1309 0x181e5f4891e88a7 0x2fa448b4731937e) (w 0x1ed6078875f931e 0x3b446c8be910b9 0x33fc6a547cf81ba 0x17e45b1819719de))) (q (q (w 0xf542e387b5144a 0xeec4e880cd07de 0x13d407480f10c6a 0x1f6660889be8f6b) (w 0xd341728cff0772 0x1d2415881008fef 0x2c7463c877107f6 0x1bb437386f5124a)) (q (w 0x4642a287e308d6 0x242c60f844f0f82 0x1fdc3988b571252 0x3b41f7834d001a) (w 0x18d406682f106d6 0x245427a80e901e2 0x3c44e887cf0fee 0xee452d410189ea)))) (q (q (q (w 0x1ed4080891719fe 0x4061dd810b01e2 0x2b146ae85771741 0x1c0c3ce85610a02) (w 0xbc638a85f30ebe 0x4922bbcb6b0bd9 0x2ba2f6c57703ae 0x202c0aa82bb009a)) (q (w 0x24941ea8be916c6 0x2bfc3e98a250eee 0x63c0e681d70bfe 0x152c1a685ed0c12) (w 0x2be5f489150b22 0x1341f08b8115d5 0x13840c7880b099e 0x245448f80af08d6))) (q (q (w 0x16442a58f9d17d2 0x492057c0b105e2 0x13458041558382 0x152c4108cad099e) (w 0x18e40eb897d0b22 0x24a458a8cff024a 0xeec08082f1015e 0x13d41f7834d0412)) (q (w 0xfb42b740af8162 0x346c6ab8cff0232 0x2b6c1a686fd105a 0x37bc5a887308203) (w 0xd341728c890202 0x20b437e85f307de 0x143c057810515b6 0x24a2104c92909ea)))))) (q (q (q (q (q (w 0x1d2104c20919da 0x5542f38c2d12ee 0x325c5f78167041a 0x305c66983190dea) (w 0x3a40e68a63112e 0xfbc1a68dad0412 0x41456d882d0dfa 0x3fb467f4155815e)) (q (w 0x24a2102c2051252 0x20b437e8205020e 0x4140aa820595b6 0x1d6405d4155815e) (w 0x374174872a8177 0x8140824209869a 0x31cc3ca4205815e 0xb945a48c89192e))) (q (q (w 0xf4c04d80948577 0x75c0018051014a 0x296666827c812b 0x30b422f8c7b0042) (w 0xfec15d80951116 0x17cc1028dad19c2 0x82441686fd09ea 0x2b6c0aa81d70176)) (q (w 0x2561a680af020a 0x117c01080a507f5 0xb9c4458ce1185a 0x3a444b8c170742) (w 0x5540eb80bb012a 0x2b6c41686fd069a 0x25605781050412 0x3c42b084b71559)))) (q (q (q (w 0x20b44c780a5869a 0xd3405d8aa682ab 0x5541f740bb95b6 0x24a20aac0af020a) (w 0x20b405281cd0202 0x25405d81c10be6 0x2bc08284f502aa 0x46460f409587de)) (q (w 0x1ce41c68f4708be 0x40ac4848cdb0af2 0x129c56585bd17aa 0x15c43a78a110e0e) (w 0x20b456d80a5012a 0xd3405781050dfa 0x25627a85f307de 0x16f45ea902b1d65))) (q (q (w 0x228c50884a71596 0x324053834d0dfa 0xfec1278124814b 0x7343b581f70ee2) (w 0x3241a680e90716 0x1adc35d8454815f 0x2bf205dc7490a8a 0x4062e385e904ae)) (q (w 0x161c0a684c517a9 0x1a7c25681010176 0xdf438883e5011e 0x414064836b0712) (w 0x339c28485f300f6 0xfea03dcaa71116 0xc3c0fb824f0ee2 0x222c66f843500f6))))) (q (q (q (q (w 0x49402b806300d2 0x2bc31a85bf069a 0x3246cb80a5020a 0x17cc0538aa713a2) (w 0x2a84328862680f7 0x102047c70f05ce 0x1bc429b8f231df2 0x1063878749011e)) (q (w 0x23e2f485df0295 0xc4411f82510081 0x113c35e404185ce 0x10437385450896) (w 0x1c3c1b4808f0e92 0x293415f880905ce 0x31e2020c0c907f6 0x19cc2a287010dea))) (q (q (w 0x2b0412f8223007e 0x1ce439b83eb03ee 0xc341fa821a811f 0x3a0c04780410e22) (w 0x3b406e888b00ae 0xd345538d9700f6 0x2bc06485f3014e 0x1ee28a89168083)) (q (w 0x15dc2ff87c91446 0x114c2fc408f93a2 0x2ec2a589848177 0x362457685430b8e) (w 0x3242f980a714ce 0x2ee1a6812b019a 0x4660c7836b15fd 0x4646948b1d0261)))) (q (q (q (w 0x15dc2ff808f019a 0x2ea047c18f13a2 0xd3455b818f01da 0x23c13c806f0ace) (w 0x2bc31a804103ae 0x29c1a680a5020a 0x36a2020cbe90be6 0xd446c481fd14ce)) (q (w 0x159c03786711182 0x23e1a68459156e 0x35e431a836b0201 0x13841bf839d014b) (w 0x4141a681eb03ee 0x10404789d114e2 0x1cc2057c5f3014e 0x10405783510cce))) (q (q (w 0x2be27a809507de 0x11541d9870f1439 0x2f445028e55029a 0x339c235837f0242) (w 0x15c46c80110a12 0xb645378be9015e 0x1040478753069a 0x25427a85f3014e)) (q (w 0xdfc05240af87de 0x3b422f84b309c2 0x23c4e880af000e 0xfbc0208a71020a) (w 0x13d42f98095014e 0x24a46c989be8083 0xc4a020c0950082 0xff2047c6e30dde))))))) (q (q (q (q (q (q (w 0x2563b8827d18a6 0x246c43a84c91015 0x21940c98816814b 0x2c2053c2571106) (w 0x12d4056405780ae 0x9b41688945017a 0x1c9a057c05d03ae 0x3dec48f40bb996e)) (q (w 0x2c4c45f8c671ece 0x40616e88bf18ce 0x46646c8b1518cd 0xb7408c8da10201) (w 0x46613280b08203 0x4862b387a907c5 0x9ac32f8bb51d11 0x1b7424d84988297))) (q (q (w 0x1b8c3a187390d2a 0x14046d090d50ed2 0x2b3c41e89811d12 0x11642a3855b0a9e) (w 0x22dc70385890296 0x18320aac6a90ea6 0x64e2f281910dd6 0x116c333849d1d12)) (q (w 0x162445b8e071952 0x15120f5c6a90ea6 0x1aa42f2844913da 0xee448d42058ea6) (w 0x1c4210dc8550413 0x8fe06583fd1636 0xc841a383031079 0xdac1c78865014e)))) (q (q (q (w 0x84473581e0849f 0x10041fe8297068e 0x13ac40b804d049e 0x1a5436e849b093e) (w 0x8464d080b103ea 0x415c1088d4f0c95 0x1bb4377870f047e 0x1d0c48d86e30dd6)) (q (w 0x25bc0aa8e070296 0x7ac1028e89116a 0x22dc35487530b12 0x52e104821b0bd2) (w 0x126c36b41559322 0x3514221807883d7 0x8165408e8880f3 0x1bc42bf89891c46))) (q (q (w 0x2c2104c665116e 0x27da108d0571892 0x1224140421b8686 0x8fe22285011cda) (w 0xa5a127c6911d11 0x1dc4200425185a6 0x159455d42658ea6 0x9e63498e4a84d7)) (q (w 0x6cc44087171321 0x34c5d642978332 0x1104873827c8577 0xc0434886b10c4e) (w 0x323c44342f18df6 0x26411643019082 0x17a40dc818b04da 0x68418043038796))))) (q (q (q (q (w 0xc462b48c36861b 0xd0c4328c3f10c5 0x220c61f88808633 0x7dc6cd8319032a) (w 0x1a41a1818f04da 0xc060ca83008633 0xc344d3831913ed 0xc664208343191e)) (q (w 0x63c07680630249 0x67443d434d8686 0x29a44314351900a 0x159405343699ae6) (w 0x3740948a6906d2 0x63c1a683511ae6 0xd366e08343191e 0xd340d481951001))) (q (q (w 0x210464789a70632 0x219478188628633 0xdc01f812501d2 0xc046b48d83045a) (w 0xc3442083430632 0x2747ca403f831e 0x17741e5818b1ae6 0xb9461c884d1382)) (q (w 0xfc0d28199031e 0xb944d88886813b 0x175439e82968603 0xc0404e42978e6e) (w 0x21ea180c03f0332 0x29a410f89d901c2 0x288453e832313ee 0x27418083411ae6)))) (q (q (q (w 0x27601f819905ca 0x2aac6b983031321 0x22dc40b88830796 0x63c172809d10ca) (w 0x6940cc81b3035e 0x13c4b6403f807e 0x20ec0d28862809f 0x6940ca8824813b)) (q (w 0xc0436788228603 0x220c0cc883c8603 0x6cc4c8430395d2 0x24b40d68014861b) (w 0x6b40d0884c8633 0x3cec0ca8864869b 0x41ac41e4351869a 0x2dcc41b436996de))) (q (q (w 0x211c4a887f91072 0x20fc1c88379013a 0x177447c808d034a 0xfc18083691332) (w 0x25442f0870486fb 0xca41b4837d013a 0x27617283011442 0xc5c5ac86e31925)) (q (w 0x222c044820302e2 0x2cec1c18723026e 0x17740f688f9030e 0xf2c89390811556) (w 0x1fe443e408985ca 0x16ac43f8ed11102 0x4f443d43019eba 0x5c4041827d00fa)))))) (q (q (q (q (q (w 0x1c8c1c1830102d6 0x4f64378229044e 0x10dc44088ff10f9 0x83443f80051da2) (w 0x59c0b885af0b56 0x16046886f1eba 0x22040198a4710f9 0xc2c43f8a49111e)) (q (w 0x1406687231966 0x2a6414b83830106 0xc8c19383c30792 0x2c4172888d027a) (w 0x21bc13a8d931eba 0x224442888910f2 0xfc0468199031e 0x2f1c33b877e800b))) (q (q (w 0x35bc4f68caf05aa 0x1aa443785d50376 0x1444087511796 0x2246c9819904ea) (w 0x20d2002c18f007e 0x1c0c59990b30622 0x1fe436640338b56 0xe0c019883b027b)) (q (w 0xc9c11489a7044e 0x393c04682e501ee 0x364c7ae85f302a6 0x14412819d0ffa) (w 0x27401f818f0112 0x20ec371893c800b 0x3a7c41a8203062e 0x17ac04187bb13f2)))) (q (q (q (w 0x20f46c881b50ffa 0xf140c7815307aa 0x13a019c3830606 0x1b8c03082830bd2) (w 0x128418b8fd11302 0x1f410182410b72 0x3a244fc892d01e6 0x6cc40b85eb0106)) (q (w 0xf141c18033035e 0x420455588ab03da 0x1418183cb224e 0x63c1ea82e5013a) (w 0x1601f8d930162 0x3b6440b819d1e75 0x2edc2dd849b170e 0x2a0c4ee8a170afa))) (q (q (w 0x3a45198d9b109e 0x63c1728351152a 0x35a4647810b1b26 0xd0c4ed8d830fc2) (w 0xfc0028d7b04e2 0x5445b390208067 0x4a44ee859f0c1e 0x3a46cd884f0d56)) (q (w 0x35a41a18c8f1b26 0x13e6bd82710fc2 0x159443181951101 0xd0c64781290113) (w 0xfc0028033009e 0x21ea04ec3d5031e 0x3b406e8015032a 0xcc027809d02cf))))) (q (q (q (q (w 0x1464783431822 0x63c1ea82e5007e 0xce0c78128800b 0xcc0b38bf31869) (w 0xce1a1818f0112 0xd0c01fc2e513bd 0x26453b8f36809f 0x151c43181a9102a)) (q (w 0x2964228804f025a 0xb9461d8c111ffa 0x42c4d38343031e 0x1594668404f8066) (w 0x2261a18125025a 0x37408e814919a1 0x3cda04ec10b01da 0x218c0d488151cb2))) (q (q (w 0x27480185470aca 0x63c019804f0112 0x144cf40338686 0x4d4121895e809f) (w 0x276c19187011b36 0xd0c1728b0b1ad2 0x226074810b134e 0x140c786370251)) (q (w 0xce01980e90686 0x219204eced90189 0x366c3ff88170352 0x49402e801b1ad2) (w 0x269c1a1818f01da 0x24b2062c0330216 0x49447e803f1246 0xb8a08ec34301d2)))) (q (q (q (w 0xd0c0948e590a8e 0x47443281a9102e 0xcc1ea818f018a 0xc6460889a282cf) (w 0x220c08e816701ba 0xf541a1818f05ca 0x219a08ec0c50066 0x3a41a182e51822)) (q (w 0xcc07480dd0632 0xb8a0b3c1ad018a 0x151c0da81ad221e 0x4740b3818f0252) (w 0x2e5c42e419d8686 0xb940288d6913b6 0x80e1a188fd024a 0x27401f89231009))) (q (q (w 0x49447e819d0406 0x63c08e81b502ce 0xcc1ea8343000a 0x224092403f818a) (w 0x6540d0886501d2 0xd0c019803f02e6 0xce002818f07aa 0xcc01fc0051095)) (q (w 0x224204ec1990113 0x104204ec09d000a 0x276481885450fb2 0x335c53e89db0782) (w 0xb9404e804f0bae 0x6cc40b404f800a 0x6d441e409d8ffa 0x1d9440840c5835e)))))))) (q (q (q (q (q (q (q (w 0x3dc639839105aa 0x26b208ec2e5106a 0x2764041811d0366 0x335c53e89db0782) (w 0xc0c002818f07aa 0xcc02780c5013a 0x274186883a813b 0x21b2027c04f0066)) (q (w 0x13c04ec005034a 0x13e01980051096 0xfe019809d007d 0x2762d8869308f1) (w 0xca43768e1d0a7d 0x1b32062c04f0bae 0x258434e8bd513f6 0x1bf41948033018a))) (q (q (w 0xe04027809d0732 0x57a062c03f1606 0x119208eccb303e2 0x2240278329018a) (w 0x1401f809d023a 0x27617283d5031e 0xd540b580210389 0xe6437e872318e2)) (q (w 0x160459d40218b62 0xb94010899f0bae 0x103c2eb85448043 0x246b58013001e) (w 0x404c37687090d22 0x27401089b908f2 0xcc002818f07aa 0xfc2d8804f0682)))) (q (q (q (w 0x22cc2eb89e68043 0x1c00680c9100a 0x6bc01f80210022 0x2f2429f40218112) (w 0x27ec2b18a611b1e 0x5a204ec5d703d2 0x377407981b90106 0x335c2cf813b0922)) (q (w 0x2d6403e40c58bae 0x2f426f809900ee 0x13cc16a839515e6 0x2742eb81b90106) (w 0x63c467882119ae 0x13c1a08033000a 0x267c04481af007e 0xe6c7654077800a))) (q (q (w 0xfc60480890702 0xf5400280210ec2 0x31203ec077009e 0x17445ba81850132) (w 0xc1c2b940998276 0x2645ea81d309d2 0x188204cc0c917ca 0x2642ed84dd1c3a)) (q (w 0xfc1948033031e 0x8403b80050ec2 0xce03e804f07aa 0x2d402a80610915) (w 0xaa40c2813702c6 0x13e27785db013e 0x4dc0bf8c030909 0x21463e872302d2))))) (q (q (q (q (w 0x13c5f28bd50c3e 0x63c01984ef17d6 0x1dc3b080c9007e 0x20841ea80050042) (w 0x8604481af000a 0x6cc01080051359 0x66444840218112 0x1600280210112)) (q (w 0x25f2010c2911691 0x12fc2ad89ad0056 0x93a019c10b0ab2 0x290c0f385df1782) (w 0x744137874b1a4e 0x5e201fc6fd1a12 0x1c1c67d404f8eae 0x177c2f28bd480ab))) (q (q (w 0x1f62aa8fde80ef 0x247c0d181f70845 0x1dd4071891d0d0a 0x2c8c382823d0262) (w 0x243c48b8549113a 0x1c542ec810b00fa 0xe2c00b84d68113 0x1dd4382409988b2)) (q (w 0x2e8c48e8099013b 0x1f448789170a92 0x2240d388570216 0x43c00b8b448113) (w 0x66c382877501c6 0x24a46798a0310ea 0x243c48f8089124e 0x133422c889d00fa)))) (q (q (q (w 0x42c48b89190a92 0x3a5c89e890e802f 0x16440858549013a 0x5e48b80170b16) (w 0x1f62dc85a51f65 0x2172044c66d0811 0x27a204cc88b0e96 0x23647db885d20a2)) (q (w 0x1244245888b0132 0x3f8c3178ff5090a 0x1f1c108841701b2 0x122c45385470ace) (w 0x1edc0fa84850922 0x2664538c670162 0x1f94062c56118cd 0x244a04cc8a70132))) (q (q (w 0x43e206888b0e42 0x38c19d87d10fd5 0x3d3448940e38652 0x217420681ed1116) (w 0x1d745578618823b 0x4de2d3855d1116 0x228209dc7511d25 0x103409b89a7227a)) (q (w 0x42fc21a84330f8e 0x43e453810f023a 0x156420680e30e09 0x135a071c10f125a) (w 0x156444580e30cce 0x50a071c10f125a 0x1c0c5b68c210e26 0x7bc1948335113a)))))) (q (q (q (q (q (w 0x43e280827b03da 0x10344d380e31225 0x47644a87ee81c7 0x294c52182f111b1) (w 0x9e43b88bf516f2 0x1bec08e848b0e0e 0x21743f7888b0eb2 0x229c08e80c4826f)) (q (w 0x1fac461892d1696 0x229c3f780e3026e 0xcd432487e4818b 0x35144894137818a) (w 0x12446b5888b0826 0x4740a1c48b090a 0x58e33880b082bf 0x122c82e815f10b9))) (q (q (w 0x57e08e8491090a 0x104c445808921b9 0x3143f2854f01c6 0x1fba044c7ef02be) (w 0x124409b8edd0132 0x22408e848b090a 0x222c56488d88113 0x1faa04cc11d0fde)) (q (w 0x22442e80991db6 0x57c06287e50a9e 0x26627684d48113 0x21ca062c0110239) (w 0x159c64c411d8baa 0x57e7d48040826f 0x10a20b3c04111f9 0x1d7436a40f581ea)))) (q (q (q (w 0x5ae2b48abc82d3 0x2d6a0bcc70319f1 0x158c269417f8bca 0x68e37e8896833b) (w 0xb1a0d2c5650f85 0xef41fc41af877a 0x6d60208d868367 0x31da0dcc7070af1)) (q (w 0x142453d41c585ca 0x7a61a18d5683a7 0x36fa0f6c5671525 0x1d440dd41ef94fa) (w 0x7c619588448377 0x1b22101c0c9183d 0x1042ba420d8ace 0x2be00180ae8423))) (q (q (w 0x368a11ec5491479 0x71c0c142418082 0x71e1ba84728307 0x23ca121c0410a05) (w 0x72c022424f8ee2 0x9d637d8c1a808b 0x1b6213cc6fb17f5 0x1d3423d427b8e96)) (q (w 0x2ee37d80ba852f 0xaf2154c5690c65 0xcac01742bd865a 0xb945638ca0805f) (w 0xb2e16580b0858f 0x2c2166c2cd0161 0x7e405842cf859e 0x7de0fb80b083f3))))) (q (q (q (q (w 0x2c215fc2bf0161 0xb6405842d785ae 0xb8e33680b085b3 0x2c2178c6630161) (w 0x199c05843018cde 0xc2e33480b0860f 0x2c2186c3450161 0xb6c05843118696)) (q (w 0xb0e16180b085b7 0x2c2123c2470161 0x1b4058406980d2 0x1be03780b080db) (w 0x2c2031c0630161 0x14c058405f80be 0x16e02d80b080a7 0x2c20fec1fd0161))) (q (q (w 0xd0405843178692 0x97612e80b08633 0x2c212ac2550161 0x87405842198432) (w 0x88e11180b0843b 0x2c2110c2210161 0x80405841fb83f6 0x19e03380b08403)) (q (w 0x2c2129c2530161 0x87c0584245848a 0x98613080b0843f 0x2c212fc25f0161) (w 0x98c058426784ce 0x8ae118822a8163 0xb7a116c2310459 0x8c433c42638462)))) (q (q (q (w 0xcae118867485bf 0xd5a03ac23100e9 0x8c41a9432d8462 0x5b6005816c8463) (w 0x35ac1a0c5650291 0x236459b885c868b 0x22406284110826 0x16342e440898fde)) (q (w 0x1c040ff86428693 0xd4616c82668697 0x23621a9c2210cb1 0xcec19a87eb01a2) (w 0x159463343559846 0x24bc177893086af 0xee41b24369926e 0xdf6640831e86cb))) (q (q (w 0x244a1bfca2d1989 0x103c209888b1f5a 0x222c489830710ba 0xe0e63388a68703) (w 0xe0a1c0c7e10701 0x42c4538561134e 0x8ae151822a8707 0xe36172834310e1)) (q (w 0x152c20b8a8f0c5d 0xe560a1885c871f 0x7fc3db838f0f8e 0x333c074830f03e6) (w 0x121453f848b06d6 0x42c02089a70922 0x1f9449680890e2a 0x269c1ca439d8706))))))) (q (q (q (q (q (q (w 0xb8c1a543958216 0xe546fd87c68743 0x1f94496854b073a 0xe843db80890706) (w 0xe5644580e30826 0x12141ca83571ad5 0x42c4d3848b0922 0x16441a2892c86af)) (q (w 0x2241c187e506ae 0x269c2458491090a 0x42c1a043458216 0x216c4964341914e) (w 0xe0c3f283418682 0x1043f583450672 0xd5e3f08c66868b 0xe0c3f283330681))) (q (q (w 0x1c121a0c381068a 0x20d42a983318662 0xc1c6b243458682 0x217446c89130442) (w 0xd141c0c4131116 0x1f342078654868b 0x2174209888b0d52 0x20d40158b708707)) (q (w 0xe561a287e50682 0x20d41ca85591259 0xcd438283958682 0x2f7a1cec341106a) (w 0x2b1c19283fb0432 0xe0a1d9c30d076e 0x229a1c1c88b060e 0xc3420143bb873a)))) (q (q (q (w 0xf0637f8644877b 0x156c3f2802b0f8d 0xf161a088350aa6 0x43c07f8603129d) (w 0x157437b85290af6 0x38c44587030a02 0x1fac04487150826 0x20d446c82e50676)) (q (w 0x2f6207fc3bb0682 0x117421c8ac70822 0x166428c87c10f66 0x201400a804b01a6) (w 0xca404481dd03aa 0x1f9420b833b0fd6 0xe843db835501fe 0x20d41e28705067a))) (q (q (w 0x38c20983bb0682 0xee442e40159116 0x23643f5801502d2 0x20d444587050676) (w 0x20d200ac3c50682 0x54496834119ee 0x20d419e83808097 0x229c025c04b0682)) (q (w 0xd4c4a9840e8113 0x222c183804b0826 0x12e26c804a81a7 0x12a00dc01b04a6) (w 0xd42025c31700c6 0x1bc08c40e3861a 0x6044e640ff862e 0x110c32c86f3064e))))) (q (q (q (q (w 0x7e47f6410f933a 0x5a61868119063e 0x19fa129c3170645 0xd4655583cb0982) (w 0x1fc166805f0179 0xe0610f808886ab 0xe862a985590da5 0x3dec7bf86ef0955)) (q (w 0xd5405443c59e02 0x1854227840f0316 0x151430b84b9065a 0x1d2432582af0a7e) (w 0xbb41d8828317c2 0x422437486f30dea 0x232c50f83271b02 0x1c12196c3cb02e6))) (q (q (w 0xce40b988490742 0xd564a0832d0442 0xa0c3a486531de5 0xec627586da8743) (w 0x3ed41a882d50d2a 0x193c224812305c2 0x14fc2a283210ca6 0x1bbc3868b2b055e)) (q (w 0x89c1aa83a10dda 0x48e46583cb065a 0x9f216ac31107f9 0x3782161c2cf0586) (w 0x131c2e542e1843e 0x1bc0b1847c865b 0xd563a5900886a3 0xf4e110830d1841)))) (q (q (q (w 0xd605e80350171 0x34ea05eccb30d8d 0x120404443e180c6 0x80413043e3825a) (w 0xfae06d808887cb 0x7347b18c13094a 0x7e412f43ed868e 0xfd602b810087df)) (q (w 0x25d21fcc21f0649 0x1006280827f1caa 0xcbc49980c71231 0x217c2a788608813) (w 0x103e034812c881b 0x4b4094896307d5 0x104e6ea8e8887d7 0x26044c88d531345))) (q (q (w 0x15642ad896f0aa6 0xef61dc83bc882f 0x108e6b080471259 0x3a22214cde31c35) (w 0x1c0c6598ad50a9a 0x37542d18a008867 0x3a2221accfd0852 0x10de45b843519fa)) (q (w 0x112e4d08c051351 0x3ac56a84371321 0x10de20b883d0a8e 0x136419083c90459) (w 0x16404487a905da 0x1146095806500de 0x1bd437886290a85 0x268c229c8b90886)))))) (q (q (q (q (q (w 0x126c1c3820e88b7 0x1e1c3a1820d0ece 0x36ac744864d083e 0x1bb43738989008a) (w 0x110c0bf8227125a 0xc744d187a91172 0x28141f688b708b6 0x2ac50d420f88a2)) (q (w 0x1bd402287c5064e 0x2c6b88059148a 0x83e48d88b7041e 0x274a113cdd50409) (w 0x105c41e8437041e 0x1f1448d420f8a8e 0xcac2728e86863b 0x2a044eb84530156))) (q (q (w 0x179400785411236 0x286c2228a050a86 0x94c48d40ab80b2 0x150437a831d0156) (w 0x151c1078fc9088a 0x10dc4e98417107a 0x150c10489a28157 0x2ac2f88bd10a82)) (q (w 0x20f42a3843713a6 0x39744d140ab882e 0x8264c089910a02 0x824107ca051d11) (w 0x3ae449a42099322 0x268c3ee81550f3e 0x26ac0fa8333160e 0x1bfc4d087031cde)))) (q (q (q (w 0x14ac20a85011cb6 0x94a18ec0eb0b6a 0x268c48d83ed8442 0x3ac10482c1063a) (w 0x8264c0883d1322 0xdac1ba8aa51789 0x1c0c29584150896 0x151c72d85b50dfe)) (q (w 0x39bc4d580eb0a02 0x25bc2a789811322 0x83e72e820e863b 0x1404104831d1346) (w 0x25bc2a789911302 0x151c20b883d0156 0x826522822c8157 0xa0474485e50a85))) (q (q (w 0x14aa18eca05116e 0x22ea21bc5b5084e 0x1bec7cc8a0913c6 0xdec1b989ab126a) (w 0x9e2225c50106d6 0x28146ae42799f32 0x26ac3d889a10dfe 0x24d40aa89a904f2)) (q (w 0x368486a88650896 0xac41d842798a02 0xd9c1ee8685102e 0x26a43d08c0f0d52) (w 0x268431d81f512ca 0x28147448d5d0dfe 0x397422583331356 0x6542808da121aa))))) (q (q (q (q (w 0x38a4441886504f2 0x1bec45d852c8763 0x39746d090d50762 0x151c4c885011346) (w 0x7d46cc43b18156 0x1bfc19389a10752 0x3a246ae864f0582 0x435448d8a0504fe)) (q (w 0x9e472e8da1032a 0x21942a389ab1346 0x140419983b10156 0x14b213cce291106) (w 0x39746d088bb21aa 0xb7a22dc6fb0a02 0x3afa22fccfd03a2 0x281413f90c9088a))) (q (q (w 0x22ec296852921aa 0x9e437d845b08be 0x26441d885470a02 0x268c280820e84f3) (w 0x1c0c07885011cb6 0x83e2a382791322 0x9e645c86e71ae9 0xdcc0ca8ad11341)) (q (w 0x2a0449a89a90cc2 0x262406c8f7f1a8a 0x22e413c86f50de2 0x5fc74487a9116e) (w 0x110c6278883140a 0xec624d872c84f3 0x153c4b782791235 0x2ac432854713a6)))) (q (q (q (w 0x83e4d1820f1302 0x4ce0ca813302b5 0xca419780f10255 0x111c111865a82b7) (w 0x116e714899084f3 0x153c627844312dd 0x116c2a3898113a6 0x246a22dc8831346)) (q (w 0x1a40f1445f862e 0x1a0a094c12b0252 0x112c3cb446580c6 0x435407883f9065e) (w 0x219418b8129019a 0x151c4c8891b07aa 0x116c0ca8173041e 0x268a094c0ab10ca))) (q (q (w 0x268a225c4e51a62 0x78c18e844b0616 0x153c4b7806f025a 0x5cc1ea820f0a8e) (w 0x4a4055845b1302 0x9a2055c20f08be 0x2ac4e942db85b6 0x87c7bd40ab8252)) (q (w 0xb041e9891a8253 0x395486a8e8908aa 0x28142848bd11302 0x15c4b780890a9e) (w 0x83c2a3806f00c6 0xc764c880ab126a 0xbc4312820116fd 0x112e86a812a8403))))))))) (q (q (q (q (q (q (q (q (w 0x25bc1858443044d 0x397422589810a9e 0x83c51685471b42 0xc744c880ab126a) (w 0x110c0bf82048157 0x26042a7896f0616 0x151c05585010a0e 0x268c18e8991041e)) (q (w 0x303449d84768157 0x37547448e6d0836 0x2b4a102ccfd0a02 0xba46ae84430c4e) (w 0x299c68b80d51176 0x27f4102844508c6 0x33f428088b70e06 0x5560aa89a281ab))) (q (q (w 0x33f420d84670825 0x83e29d8422840b 0x2ae05584171079 0x35606a8205041d) (w 0x402102c0ab1359 0x14041a3800312c6 0x140451683f4841f 0xbac0b442278006)) (q (w 0xb2c15f821304fa 0xc2c11082670232 0x22e41108ab082d3 0xbac1614213862e) (w 0xc7618b825304ce 0x3b2170ca6705c1 0xfd6093812d0462 0x104e07681fd061d)))) (q (q (q (w 0x12a211c01d0c21 0x7fc18a404b8442 0x1c0c53f84ff05d2 0xc84151822c88b7) (w 0x99a151c2ed09b2 0xd8e192832306c6 0xbac192821904f9 0x2ba22fcca11532)) (q (w 0xbb47bf40af80fe 0xb2c03183ee88c7 0x1bd4176864b0112 0x4a411086e90de6) (w 0x32c21f7ca2d07a6 0x1bcc1fb86570616 0x9b413b86b70dde 0xfbc1e981290442))) (q (q (w 0x71c67241298772 0x9de002834305ca 0x98208cc3630231 0xb6a1f7c31f17fe) (w 0x52c4d142db80be 0x52e4d489ad126a 0x1a4436b827b0761 0x389c35485df1d12)) (q (w 0xec656c8707116e 0x6e402a85df1d11 0x22dc5018ad90df2 0x20f40af894a88cf) (w 0x26041998b051892 0x15437486fb07a6 0x341c2ef8e89094e 0x268445b8a0315b2))))) (q (q (q (q (w 0x7ba0afc99108ce 0xee41fe81af05a6 0x1c4410c81c483df 0x36dc48d41c58712) (w 0x119e4d588b71346 0x1c9c57c849b1979 0x1bf4383869100aa 0x177c71389a288d7)) (q (w 0x25ba239c7071322 0x197c33289a11892 0xce406c89a30762 0x11cc74487911302) (w 0x246a1d8c99103a2 0x3a241d8886506aa 0x24d445b846708e6 0xec64d5899103a2))) (q (q (w 0x1622233ca530c4d 0x11ac57c8d010d62 0x24e2239cbf503a2 0x11e638385df1c4e) (w 0x24e223dca5317ea 0x11ec68084a11f4a 0x74451386f90d16 0x31223dca5317ea)) (q (w 0x7aa062c007001a 0xc1c2c48d010d22 0x7ae0e889390d52 0x3404348827b0e59) (w 0x74435483070b12 0x7ae06281eb1272 0xccc06c85931519 0xd547c544858a96)))) (q (q (q (w 0x24c424288591512 0x11e4680879108d6 0x11ec0e8893703d6 0xc340f741eb818a) (w 0xd5632383fc83df 0x94405b81e104c9 0xd54516825504ba 0x1b7437081631bb2)) (q (w 0x1b9c24d84a905b2 0x2fd40848d150e5a 0x1c1c0d980ad0d22 0x7dc39c425183a2) (w 0x299c692800e84ab 0xfe2001c00b0006 0x38a005c3b9061a 0x97602d8163043e))) (q (q (w 0x9960b186a904f1 0x6cc3a186a90459 0xee47748f7f0dde 0x9e60fb82608367) (w 0xd56358821906f9 0xc4416a8255061d 0xc1c10e900e86fb 0x177c27b89f488f3)) (q (w 0x6e627d81b917e2 0xc3437d824d08bd 0x1bec56c83708913 0x3c009801486e3) (w 0x122e2d6859d0012 0xaba108c1e90421 0x2b6424588bd0dce 0x12462ea8715018a)))))) (q (q (q (q (q (w 0x31412580930fcd 0x139c68040938e2a 0x15942fd813b104e 0x127626d8c328277) (w 0xb8e17181ff0c81 0x38ec20f8eb30b85 0x58c1a8806f14ce 0x2d9427685630baa)) (q (w 0x1a341714351839e 0x2c9c14d42e3a192 0x127e3548b9f0537 0x2f52039c01900e5) (w 0x26ca250c909034a 0x7745dc44a9960a 0x93c1df80ae83bb 0x80c5ea84f9149e))) (q (q (w 0x9ac2b2889f034a 0x2d72057c5d50192 0x81e34d82070856 0xf8a127c26b0941) (w 0x15ac0ed83e108c6 0x2f521f0c30d0772 0xc92215cb89149e 0xee418684a18442)) (q (w 0x4c00783ba895b 0x9ac2fd84b38012 0x1c3425941a5834a 0x9ae2ea820b0e8a) (w 0x12d62cd85cf0c3d 0x4c00780090111 0x2ed4009c4db0013 0x2f2c18382d91a5a)))) (q (q (q (w 0x27b45e344b78d52 0x1b7225cc5d50d52 0x131627384c18d2a 0x12e625c84490012) (w 0x1326003800d0775 0x81c1dd83c7178d 0x6ec34a84071d7e 0x74c37686ef0992)) (q (w 0x139c2ea8bd71c12 0x9241dc820b0012 0xbb407d82c083a7 0x81e00884c881f7) (w 0x22124c48104bd 0x262203c81b0bb6 0x15a4310861d0b36 0x13260b5811d0903))) (q (q (w 0x1d1c22186ef02ed 0xee489b830d17ae 0xf9c13041778baa 0xa44001826b045e) (w 0x1f2c2ea8d7911d6 0x1ac475d8cd5040e 0x58c27682d90dbe 0x1a640fd863e8007)) (q (w 0x18c1dd426b8df2 0xa44134405780ae 0x2edc05943e78516 0x9a4133828f1ab2) (w 0x2aa059c069059a 0x3b6c49c428f93a2 0xe02267c28f059b 0x2d221b1c36303f2))))) (q (q (q (q (w 0xb1c57c84d383ee 0xb1e53f86fd1ad2 0xe0206ec0dd0d55 0x3743558d8301da) (w 0x1bf448f80dd94fe 0x20ba1c0c767099e 0x246c48a8925002e 0x87c029825e89ab)) (q (w 0x137e19a82f289af 0xe0414784e18e0a 0xc6410f8c3489d7 0xc641cb84d289eb) (w 0x134e18c845f0dfa 0x1d9c1c084d509d6 0xa1c13443818192 0x339c04480630826))) (q (q (w 0x1c046cd8673029a 0x13d406e827103ee 0x324647821b1ad2 0x2424275c91f14fe) (w 0xe064ca84cf0702 0x133e2f483cb225d 0x1c1427bc33b05e5 0xe04147893909f3)) (q (w 0x13ee73d87448703 0x32ac37b838508cd 0x242ef85071b0a 0xb1c3a58d1308d6) (w 0x1f8438381d10dfa 0xe163f887de858f 0x1c046468dfb135d 0x35a406e81f71b36)))) (q (q (q (w 0xca43f0891f0436 0x332416381050b22 0xa3c3828973065e 0x1c0406e43818702) (w 0x119e20a87bc81bb 0x13dc27fc28f0e09 0xe0649c89850702 0x268a281c5091245)) (q (w 0x153c16643818702 0x14de18b812c8a33 0x219a29dce391091 0x14644b940918122) (w 0x4bc03180148a33 0x159407481cf1dfe 0x17ec275454394fe 0x153c27c83810a32))) (q (q (w 0x26144b98939132a 0x146621f84f889d7 0x208a2a4c8fb0011 0xea441284691e22) (w 0x21240f389990d26 0x25ca234c2070376 0x122c396456f8d96 0x15c63a881d10d26)) (q (w 0x2413e83611565 0x74402785710d62 0x22027c1e712aa 0x17ec24e81cf1136) (w 0x79e2ea87510aca 0x127437a8be708a9 0x159418b82af1de6 0xb1e163810488ab))))))) (q (q (q (q (q (q (w 0x3144939045052d 0x13ac1638518852f 0x1fb448a42c78ade 0x33438a8857153e) (w 0x13ec62186f51756 0x29fc0f384550f56 0x15bc27587510aca 0xb1c38a83810baa)) (q (w 0x141c3f941e78a32 0x3400a42c78e1a 0x265200ac011000e 0x13dc74641e783ce) (w 0x115624588bc8703 0x79e49c81e71309 0xffe165873907fd 0x28b41bf8393039a))) (q (q (w 0xa9c774449d8e9e 0xdb47a283b90d7a 0xdb60f389bd123e 0x118c1ce80571da5) (w 0x73451680410016 0xd7e06c835e873b 0xd7c48f839d10cd 0xa3c0f3836d0082)) (q (w 0x13ae71c884086db 0xa3c0f384d517d2 0x2fd41b2436d86da 0x79c3a989bd123e) (w 0x9a21b2c36d0fc2 0x2a2a1b1c45f06c6 0x2c0cb8b210b8e 0x247c44388670772)))) (q (q (q (w 0x28b46628a6f0082 0xa3c3a982d90fc2 0x5541b281e706da 0x7ba1b2c1e706da) (w 0x212441784f797ea 0x247a27dc0c50ea6 0x3143a989bd09ee 0x7bc1aa8bde89ef)) (q (w 0x28bc41788230772 0x270a28cc75307aa 0x21040f7833506d6 0x13dc3038753123e) (w 0x268c0f3836d06ca 0xdb664189bc86cb 0x247c433830d0539 0xa7600a836d06be))) (q (q (w 0x7541c583ff0809 0x181a1b6c3110eaa 0x1d54127843f053a 0x1462127c1e706ca) (w 0x13a14ec4fb06be 0xa72202c01517ea 0x153c12780151c72 0x6960f38365034a)) (q (w 0x31d4356807304bd 0x7dc0ee83fd06fa 0xc44292836d0712 0x79c16c87550082) (w 0x694045891480e7 0x93c3618d7900e6 0x79c1b285d5002a 0x2cac353874880e7))))) (q (q (q (q (w 0xac416582bf1d02 0x7140f741a587f6 0x1cc4c241dd8ea6 0x79e0e68adc80e7) (w 0x50a039c0731329 0x114406d80e705c2 0x37420a1c567062e 0x34f40f5424f898e)) (q (w 0x2aa0f5c6c31282 0xd9616682e18a96 0x26f21bec1d10915 0x1e5c19044c78126) (w 0x114437a818f019a 0x175418b82af0a6e 0x247c037832f0ac6 0x154c42084c706ea))) (q (q (w 0x13b41a88620898f 0x1d4470a837d0ac6 0x81c26388410baa 0xb342a9807306ca) (w 0xb364ca89851272 0x219a15dc3790575 0x50c2288c8d162e 0x134c27c89bd0ace)) (q (w 0x1b0c064891f0632 0x50e17082cd00e6 0x3144e484d31249 0x11440f488cc818b) (w 0xc64037856701ba 0x22fc48f816309f2 0xb3403981431376 0x3764ca893905c2)))) (q (q (q (w 0x215a0a1c2111e05 0x50a0f4ca9f0e3e 0x21040a1c0150baa 0x3742b182cd123e) (w 0x2eb442b40dd80e6 0xaea108cbbd153e 0x162c1d342bb8aa6 0x24e478480dc859b)) (q (w 0x167c0a3800881bb 0x38542b180150b5e 0x1c1200ac5d50ea2 0xf9c3514147831a) (w 0xd2c31f841d08e2 0xc0638081ff0602 0x22206ec0dd1329 0x1e0088007001a))) (q (q (w 0x3649881b109f1 0x1c12008c0dd1309 0xd2e3ba80dd85c2 0x13aa1a8c2d7202d) (w 0x18f46d9436585c2 0x33435e8f451346 0x395410c818f0b8e 0x3ba41a7823308a2)) (q (w 0x1cc1ce85671e02 0xb84008830d0772 0x5da119c91f06ca 0x8cc3aa9137087a) (w 0x265448f801100e6 0x8ce3438b5682ef 0x261400881770c0d 0x9a4236864082ef)))))) (q (q (q (q (q (w 0x141c6bc81fb0d1e 0x3aec53c80090bbe 0xd963a9816305b2 0x9a4130805b045d) (w 0x6be16c8163035e 0x32543c981750011 0x5d63a98ebb077e 0xc34037846306c5)) (q (w 0x81c16c8163053a 0x9a4146845e845f 0xc3416c816300de 0x1cc170822e84d3) (w 0x8be008891f02ee 0x1b405b82950dc1 0xd9405681e109e2 0x58c16c8ebb02ea))) (q (q (w 0x8bc08589950ea6 0xd542018bf517be 0xee4186825d03de 0x1d4c16c8073123e) (w 0x2de103801102ee 0xe9404580030339 0x1b0c0398459016e 0xe00881770ea6)) (q (w 0x9a441c40b7922e 0x2f7c4c68861055a 0x7bc5fa83551302 0x2dc1dc830d0116) (w 0x1b0c22c82070006 0x440bb875300e6 0xb5412a81ae8007 0x344188875305b2)))) (q (q (q (w 0x78205bc4590d86 0x316400484f10bc6 0x382459c8bb50dbe 0xc438883a30d62) (w 0x20b402087531d76 0xc4405b83890716 0x5dc001816305b2 0xe00380730022)) (q (w 0x461478edb121d 0x88418b804b0231 0xc6178862506b2 0x1c12039c32f09fd) (w 0x2d7c05bc7af05f2 0x2c6449b8b530872 0xc41928ab10de6 0x20c451584cd04a6))) (q (q (w 0x1cc497893f126a 0xc0088221051e 0x9bc4eb864a8023 0x420c31286f904d6) (w 0x13fa039c22105e2 0x24ca008c011066a 0x4614780111db6 0x2452068c74d0921)) (q (w 0x5d64878edb0a9e 0x350a0bbc43f1db5 0x5dc0d7c565062e 0x5d400182210baa) (w 0x9cc41841778022 0x442ea81af02ee 0x4600181750442 0x444998ccb12d9))))) (q (q (q (q (w 0x5fc5408bd48023 0xc2c03785671baa 0xb8476d41758886 0x440ba84e082ef) (w 0xfca0f7c2e10006 0x3fc133828504de 0x884185806f062e 0x7bc0bb893281ff)) (q (w 0x1fe407f891883df 0x7bc00380030022 0x443fc832f079a 0x1fe449981ef0006) (w 0x46001801103de 0x7be11089eb04a5 0x246c5a285d91bf1 0x9ec52142078e2a))) (q (q (w 0x8be354874b20a2 0x1c1448781ef09bd 0x4418386a902ee 0x448a0bbc2e10006) (w 0x159c24a81211baa 0x3274132830700de 0x351437884430d52 0x1aa418381ee84ab)) (q (w 0x976273800883df 0x389c375849f0322 0x9965e587510baa 0x1c408e82cf0989) (w 0x88432b86eb0e82 0x1c63a883070d52 0x5dc132c2651232 0x1c0018011060e)))) (q (q (q (w 0x21d40cb8a9c8023 0x33cc84b88570cd6 0x20bc49384cd093a 0x1c4928915168a) (w 0x249448a80170022 0x280c1268094802f 0x65c05f40958e9e 0x19ac43a86a70562)) (q (w 0x280c70c83fd10ae 0x1d3c24e8cf3046e 0x249c00b84cd145a 0x1c492891509aa) (w 0x5e17080110006 0x1bbc17580950a75 0x8841e98ee912ce 0x1c00b83b9061a))) (q (q (w 0x5e17080110006 0x246c4d5874f02bd 0x44001801712de 0x3b4417a8630802f) (w 0x2454492891d040e 0x288c17b807a812b 0x1cd40d287df070a 0xdfa03dc0070e66)) (q (w 0x1adc5ef807b07fe 0x7345168003000e 0x2cac50c812c80f7 0x28b41fd82cb048e) (w 0x4c42338e0e817f 0x7ec05980a50f92 0x16441708739077e 0xc17881cd145a)))))))) (q (q (q (q (q (q (w 0x8745ef80be814b 0x2ce0e686570caa 0x294059807b0e09 0x215c04a862505e2) (w 0x249448a84d506be 0xb840088003000e 0x20fa03dc0170b22 0x2b0c41b88471746)) (q (w 0x7e4130409585e2 0x27ac35b864b0596 0x43843798383012a 0x2c26c8ee912ce) (w 0xee4186822107a6 0x44001800700f6 0xcd47464017802e 0x884774883d00f7))) (q (q (w 0x5c4b7891b0772 0xd4a00bc0110006 0xd2a04ac3d30de6 0xc2c221809502ea) (w 0x5e0018011002e 0xc00381291231 0x25b2052c0170022 0x99a051c0a31da2)) (q (w 0xe0c32580670596 0xbb44f584470d6e 0x2544b390e10de6 0xee4186822107a6) (w 0x1c051830b1232 0x5c05280110006 0x16240c98008802f 0x50204ac6a90ea6)))) (q (q (q (w 0x2ed404a86c307aa 0xb6418386a90ea6 0x5e0088003002e 0x1d5425b8175015d) (w 0xf4c3778bd68147 0x1dd4324882e814b 0x5c1d280a3014a 0xe0a008c0030022)) (q (w 0xb9c0fb824511e2 0x298c60b84130f36 0x29fc1cc80e90346 0x5c11e8856802f) (w 0x243c00182f1123a 0x1c26989151236 0x1adc7a840178022 0xb9c0fb838304fa))) (q (q (w 0x298c60b84130f36 0x29fc1cc80e90346 0x18940ff88d28147 0x8f43e4891d1446) (w 0x215c33581ad0bfe 0x245426680170146 0x1bf4269890f1236 0xb840018007020a)) (q (w 0x26aa00bc011018a 0x28e1c889410cfa 0x1c00b84d509a6 0x13e448740178022) (w 0xb8400384d3014b 0xc00b81750022 0x249c110810e8167 0xc00b830b0166))))) (q (q (q (q (w 0x2d142ec8c46802f 0x2ce38a891b163a 0xc3a05fc2e507d9 0x190c78e84a31d62) (w 0xbc40ff87010c7e 0x29fc05f80b30c4a 0x2e8c49b40b38e2a 0x43e27c80c5925e)) (q (w 0x4a649a82bb10c9 0x43c49f82bb10d1 0x2a6407b89d90252 0x136427a831f0706) (w 0xb9418c8221011a 0xc00380b309aa 0x5e00b82e10022 0xc641108181063d))) (q (q (w 0xc2c0ba80a505ca 0xb840088003002e 0x11ac2c48008802f 0xc52059c1d10e96) (w 0x11e478e827d05ce 0x189428681ff0e02 0x2fe2087c307000e 0xdac54f838f01d2)) (q (w 0x17640878207123a 0x2fc487891b122a 0x28c1708a7f04aa 0x5c00386a90166) (w 0x2d22051c0030022 0xe0c37281fd07de 0x88426c84f50cae 0x28c05282e50632)))) (q (q (q (w 0x1c00b86a9060e 0x5e17080110006 0x28e02d80670705 0xc64059c2210645) (w 0xc48c810f85ca 0x5e00b81298022 0xc3a0afc2e507a5 0x190c78e84a30f06)) (q (w 0xbc40ff87010c7e 0x13520bbc3110c4a 0x4400b815f0082 0x349400441818006) (w 0x249c3a784a715b2 0xc221801102be 0x2ff20c9c0170302 0x190c1808e250946))) (q (q (w 0x18940ff87010c7e 0x2cd20d1c4430616 0x2d5c086806d082a 0x40d4382880b188e) (w 0x16444178b1d0262 0x1240c987150346 0x60422c830b0886 0x57c188804105c2)) (q (w 0x4360018011002e 0x1aa41838bb50129 0x246a04ac2d90ea6 0x5c0af8095021a) (w 0x2462086c0030022 0xc008801702be 0x1d3422a4017821a 0xe041c8410d8baa)))))) (q (q (q (q (w 0x6064a0897b020a 0x1d3437e8d3508a9 0x1fe40c041938baa 0xc00880170326) (w 0xf3c2554181800e 0x2c453f8211058e 0xa2c1f3870d0a0e 0x153c4db826d04e2)) (q (w 0x128c3518431003a 0x190c62f8191121e 0xbc40ff87010c7e 0x1fe42ea8625011a) (w 0xc00880170326 0x150a058c181000e 0x7a427c85d516ca 0x2c7448e87d70fea))) (q (q (w 0x9ca0c8c90f168a 0x2fc18f80f71d86 0x64417283190442 0x24520c8c7f90326) (w 0x151c458854f0286 0x1fe400880b10322 0x6040038003002e 0xc1c13240b18252)) (q (w 0x5c00180070162 0x215c3df891c8163 0x249c492882f122a 0x12dc3fc819302ee) (w 0x57c3aa836d074a 0x4400b80b10082 0x2742008c003000e 0x5e00181b102ea)))) (q (q (w 0x5d4058cec31071 0x440018e7312d6 0x24c41978981002e 0x4a6008897f0022) (w 0x5de1dc82211dd1 0x4a40088003122e 0x60671c88388253 0x274a094c1290022)) (w 0x444c08129002e 0x2f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,548888),(1,140203169316904),(2,100609676443681),(3,163),(4,14631420108),(5,1148524020133584936),(6,954868684320153684),(7,119860593524871),(8,140201960316968),(9,1085491219885859020),(10,9408924968811555791005),(11,9408920464661970067496),(13,64986515060305552884154408),(16,73753219599961215282290740),(17,1103499020117516429),(18,132506520821961),(19,972885832146034821),(20,17047003220),(21,123709488275657),(23,1030000268751005144916731174944),(24,8523427204578262851624),(25,139652405862425),(26,7674638256168252833927),(31,5172640919436767939036089667624985),(32,12953264180),(34,534853873785721179591352139921),(35,972894630654926900),(36,131954348261448),(37,69823399006939383589814312),(39,77078356138425126604996770),(41,79723788034088),(42,9445881522748867059900),(43,689131016530862120),(45,110510113611816),(47,79723788017704),(49,84121834528808),(51,110510113595432),(52,84122371432488),(54,110510650499112),(55,110511187370024),(56,77077913371531359154356264),(57,77078356093391327206850600),(58,7379346223155702169641),(59,1148549861341847756),(60,77077913371529712101941449),(61,4899381273),(62,1139532215585521821),(68,9798992004),(69,1013416031312281672),(70,127008962437172),(71,1130506872912248884),(72,139103657795612),(73,9408979020254092648649),(74,9408924972110090608680),(75,8486470664937689784454),(76,123709689569481),(78,100065759395893),(80,77077913344504815265505425),(81,1040442024640192552),(82,105565331325016),(83,1008893188419747873),(85,140202765713497),(87,5192928280498935758538626259493017),(88,954846689792524353),(89,1040432681274720296),(91,12138412512447465816117),(93,5192923331761425220960975106777298),(94,7859182271294428389428),(95,1040432129504608296),(97,5517045693220848859899575601864712),(98,564561111289226873199542313024),(99,963876435411542112),(100,1966243),(101,106115288719412),(103,139654957113537),(104,9408979015306290323609),(105,69822845604613323811225640),(106,5172569111358703126988606445191220),(110,140202765623352),(112,86321663205428),(113,72846340790326953545629736),(114,117107988783156),(116,86321931657268),(118,84122639835188),(120,117108257234996),(121,86321663090740),(122,8043753310768690602117),(123,860288144343277592),(124,117107988668468),(125,4381527898809696953380541612195893),(126,77380144848955216427032752),(127,77077544301518804988665896),(128,4381532852988701921376667887009924),(129,7822122130718134927413),(130,138548733771828),(131,9002880406064718970932),(132,1139543210634780829),(134,77078356151935925487255714),(135,127005874356264),(136,633901773896676373164203671724),(137,15369682996),(138,968383331761192988),(139,9445872500154771898583),(140,8560118013149123248168),(142,140202833862860),(143,9445872500154973249752),(144,69823399088004176815374468),(145,5172638440534633195258145399890044),(152,194072191795292),(153,25942836127355921462632722268036149248402267545620),(154,1144019871287582878),(155,968387732828315801),(156,1144037465621373086),(157,631422266118201464904035278912),(158,77077544409622791587037240),(159,117661971980313),(160,140202094755904),(161,77077323008161508479934516),(162,76775054659769705311027358),(163,105565330800665),(164,7969961794035753451544),(165,1008924521547956288),(167,981889732597473426),(170,1148550411164590176),(171,631425893596650097140116676770),(172,1148538315798208669),(173,7969952790684923076665),(174,9335137992516650082369),(175,9408879915220947337256),(177,132506789158952),(178,66800826099900788803485832),(179,950360136957984820),(180,38386083265389311663699432132508557352),(181,9445746392767196111008),(182,299484708166864559185074212738830611579015),(183,139650862350389),(186,77077876478037715384999976),(187,9408879915220948164648),(188,8117540287063797243956),(189,9408879933364500881543),(190,1044962122512515238),(191,9408879927867479810249),(192,954846689792524341),(193,557130448407167381323044233351),(196,309519165702387845640869167172),(198,105565330546713),(201,77078356093389130331078708),(206,9445881507353758081184),(215,68010268676066154458062888),(216,116558433886297),(217,633902378027315072229908201513),(218,9408924967160810733592),(220,5192928284428276731693897231114402),(221,77077913344504263832076450),(223,8892344071655152689311),(226,7121294493397645951016),(227,604170356326697856801511579709),(232,1148557009375387855),(233,2854842513473838003716739957215601086857388073),(238,77077913200371482159906856),(242,5111761502976050173704969630416949),(243,65289115531151080688779397),(245,77077913299455619214614592),(246,72543482182154136499462196),(247,9408924972107942797352),(248,96718677764131257546350633),(251,95118829191208),(252,95118829854760),(254,90718635196456),(255,125905154768936),(256,1040457422299242536),(257,8855477608954795319428),(258,15033172057),(260,569519521424225362647801192489),(261,1148550411231813822),(262,72544072541028086879649945),(263,65289927318514506325500039),(265,8523364146486898270248),(267,1013427024684064904),(268,100617059360808),(269,9408663730892553003060),(271,100616522227752),(272,127005875298344),(273,127004801294376),(275,65289927318514504312086568),(277,860287595594170409),(278,1035923583015108649),(279,631425893596731168533163466914),(280,864792845494951977),(281,37783101282031965873807380),(284,1148550411634647175),(285,180758893067882747121017028625),(287,626464763231352861892042875042),(288,604184561574148333553710530612),(289,8302025742197590270004),(292,470472832268447833186288853032),(293,77078356133921527313391817),(295,106389641527145573401231391),(296,2854842515467903101423874040842643738259931176),(297,824256599484997672),(298,77077913371525862804103208),(299,711654512695975969),(300,53332018733109),(301,77077322994646862515134621),(302,1085491219885859022),(303,6789194543930004275240),(304,8560118009300832780328),(305,8855301943827497320489),(311,140200551833772),(314,5192923331761425207447977000059081),(315,435601974824732478070621283030394632306729),(316,70124486732196270561460264),(319,118761685950662),(320,8043748802220925706402),(321,631425591586592153365460287678),(324,1711436583582310429),(327,1148541064510505049),(331,631422266118178934260843380788),(332,42540427881791579919349884147113066549),(333,42540468501084985392467753092034994338),(335,515045321926098099812703469702),(336,1144046262788145329),(337,8486331036853009956905),(340,38552257106701313004455704974171766837),(341,123709488275615),(342,563003283292266521),(343,1013431976379170969),(345,544758907139085354416674603140),(346,37783101241484723672686624),(350,37783101313542317509124113),(351,106114751782952),(352,972894631259168916),(353,1085469776657268776),(354,77380661380305078804144288),(356,1085469776657268881),(357,106114751766568),(358,8302003217600772972637),(363,106114751537192),(364,132504104607784),(365,72846340749784110129520680),(366,7933059319581075726472),(367,1080992019110232105),(368,140202765656149),(369,596756317982466026143079628840),(370,12282388532),(371,12550823988),(372,12013690932),(375,125908377215129),(376,128108608659496),(377,105563317280792),(383,5111711971772292256281481385705525),(385,1008893188150665249),(386,4612172462717045055541),(387,132506789404712),(388,1080947480969543721),(389,128108608430120),(390,106115288719400),(391,846777896022474804),(392,106115287646248),(393,9002857885867223187508),(394,9002839868169239298100),(395,101717107744808),(396,101717106917416),(397,8449599695888791928980),(398,596757223385346958580060848168),(405,1080992019110461481),(406,106389641527147772424486943),(408,48382068727833),(415,4949482416688577880360226479358100),(416,84122438516868),(417,101717107744820),(418,657599221734219829),(420,106390084249004992301891615),(422,711654509541597217),(423,72543482182154138043023513),(424,58337681405931762861875240),(425,8560329705973257527336),(427,7969961797884849471620),(428,8560329705974398378119),(429,1139532216122646624),(430,124809067028678),(431,562998337637621789),(435,96718677547953526220759057),(436,7084238830028674629696),(439,8449622214436684669076),(440,5192928284428276740701096485855394),(443,14361821236),(446,9408979020803848511703),(451,1139514621251829917),(453,106115556941876),(454,959370087005102132),(455,3726679202636424093732),(456,138546787024920),(458,7932757550916841447477),(459,139100905906228),(461,117661166673945),(463,1135012671898640437),(464,42374254151904156969851315250955346073),(466,123709421158593),(469,8301958157964865118341),(472,633902378027454688764212543529),(473,58337423097458341394489384),(477,80273342496821),(478,77380661164109204261437480),(480,8707894651364685938852),(482,631419243692949433795942473881),(483,896320791733747847),(486,117657945415736),(489,9408879915220948369448),(495,968374535534575763),(496,77077322994638614969917480),(497,534847527736942039470343078020),(498,70126146975193350708174888),(500,96718677764131257143500817),(501,534855083523314630902953484420),(504,1013427027905683604),(506,534848132125961283849231048745),(507,631419243840446821342454792354),(508,855785096552177704),(512,569517707998593444808683356343),(514,9408979020803848462529),(515,633893310419688775145080750239),(516,963854439339728949),(517,5906014249),(518,954873082635034652),(519,7969822190145161535528),(520,950348591616016516),(523,15033114649),(524,309517654397539374763851644957),(529,9002984003701568512133),(532,7969952819826344042629),(533,77380661375804778315612350),(535,1139543211641413805),(537,554662427453350380565204566068),(538,631415616694129672019758039197),(539,8449581680390233628820),(541,179225630400518),(543,116561655562329),(544,117112150016204),(549,554662427453251274983714373728),(550,959377233897791621),(552,631414709962808406561548083348),(553,631419243471588509309004464281),(555,1035945575865442438),(557,534854479650565519360508985384),(560,109961364021304),(562,7969952807728494714920),(564,3568466359826716507429390720125462057767575576),(567,563009333827764284),(569,5192928284428313562117352792260660),(573,633902378470253128073979641920),(576,9445746397715535306912),(578,3726679198785985650717),(580,77078356012306742704881704),(581,1139534415615680718),(583,77380550627777544346738844),(585,77380144799408472895103136),(586,574474001627545014367587459225),(588,8117540287063730528404),(592,1040435979876753448),(594,65289927228437014676447367),(595,1148557006959288372),(596,594280131761154084429535453209),(597,631424986422665533904655990951),(598,1148544911525994536),(599,9335065932723051700289),(601,119860593524789),(602,77380661308244186030014624),(604,42540468476325277654109487246490337453),(607,139652205051993),(608,77380144857950869467300013),(612,9445881507353623863456),(613,106389641527147773028835360),(615,9445881515600095142047),(617,9408978988913782063144),(619,55617340003327623834951720),(620,101167352037523),(623,105563317280821),(624,105563317534773),(629,126454038462517),(634,100614374064168),(636,105563317534785),(638,117661166739545),(641,7932924197848627708051),(645,9408979005958292676649),(648,940927521757086220897281835061),(651,562996687028002845),(652,631422264937348600763418640408),(653,633902378470248612377576964258),(654,117661166403609),(655,999917328870744217),(656,53174231592886008041485580397149683736),(657,123709756735703),(658,77077913330981370321977396),(659,900825488791707672),(661,990910679573102740),(663,1080985420899664029),(664,792315779695394465558586187805),(665,9261364524272049627284),(666,8449599694788474675347),(667,7969817686545534091304),(676,76473450434700799884591310),(678,9002997515050206601364),(680,564564738362135384879714967593),(683,72846340893926240267346056),(699,1080973871396167761),(706,11806208974137992618001),(711,6004182571963509937407057484709929),(736,1008889884314107928),(738,972895731307323527),(768,84628054292737532555853841),(770,1080969473349263401),(771,140203169161268),(777,8117540287059971874949),(787,15436906723),(789,68010047175509187411091508),(797,4612194980714980483113),(800,1062977070777794724),(804,5704712217),(805,631423172849414610433667858594),(829,594283158466672309414565298359),(832,68010268698602296885616785),(836,126457260597391),(848,17046446169),(850,77077913344508114606137545),(853,9002875900266068213812),(857,631419546256495281921452195974),(860,631421661876526472489854222494),(863,96721038947372691966205984),(864,368940287587982505048138915872),(866,73752592536779443454320793),(869,46734143660085),(872,1135023664531472473),(894,16980549684),(897,16443416628),(904,869298643609600052),(910,2535581007549728922207048773738528),(914,9408979022453854183644),(916,77380144799410671112626321),(924,140200686117036),(925,1135007172124975157),(941,1711436583582212125),(945,1013427027301343385),(950,3481873),(951,1878034033720860692),(953,3514653),(954,100065759141941),(956,3252551),(957,7969898769482849132689),(958,2629913),(960,7969898751339095335045),(962,896314743211597958),(963,8744729581171271843976),(965,3449129),(966,3481897),(967,77380144799411771630887057),(968,1148557009375371469),(972,69219305180665321144688788),(973,1022420481855356980),(974,990910129816936500),(975,3547445),(979,77380144799410672119259281),(980,1040449724912705683),(981,134705074340055),(982,557139516568461730043227414661),(984,4612194980714644938793),(988,14610298737421724516418),(990,15385147560759407583300),(997,77077913371531360362569890),(1002,3416421),(1005,7933005263191407755399),(1009,3481969),(1012,9002839868169843277876),(1016,229256563753020),(1017,9224385467181551575197),(1020,1148544913673740489),(1025,1139534415213011092),(1027,549707644132965457774102315142),(1031,9445881522747256512685),(1043,9408924968811891458255),(1049,8117535783463230349364),(1064,8523265057949247439010),(1065,9408879910273146044591),(1070,139647775719556),(1093,131951194325124),(1097,117661166739512),(1100,1445724207446794300),(1106,972885833756647557),(1107,117657543164036),(1108,9445746396616225054880),(1111,1013428126947205273),(1114,77077913371520365246292130),(1116,1040449725517078681),(1122,76472860084835697019748486),(1123,1148557008301678808),(1124,77078282130749906077515828),(1128,9298118361792853803060),(1130,5172586445540940328912192267370548),(1131,5906112553),(1137,1589839395522650204),(1139,1134990677303173161),(1140,7969952812678377611417),(1142,4868350298464477935338960794452081),(1146,77077913371533560258347208),(1152,72544072545535535401287812),(1153,959367336950964276),(1154,77078356138423477673304226),(1155,122060220711091),(1156,9445881515601102069975),(1158,1080981019094589574),(1168,107),(1181,9298167940976811319452),(1187,77078319244940828349309135),(1188,9335097462319832735945),(1192,140202833797333),(1194,1148557009174143191),(1195,11363649245956555579433),(1196,7859141735599247138868),(1197,631425893449098665299034153170),(1198,1148557009039925461),(1200,76473782561670216627486877),(1202,15385039454025237831721),(1203,1103486374659940518),(1204,1445688469493293076),(1219,1013423728363823249),(1220,7785431311701242953865),(1228,1148557008301383839),(1234,9445746397715535339721),(1243,1031444175261311109),(1250,4645206654018409934132038499246213),(1255,7932919675004526264372),(1256,116561655111769),(1257,123159665344601),(1258,15099961385),(1261,104465954168884),(1264,41875144485144063628145144922815725621),(1266,3416445),(1270,1153061708313116883),(1271,25692071995771171616579613),(1272,544759509646406076895413289100),(1273,633901773527669425848832401556),(1277,123709488226505),(1279,1040450275608535175),(1282,140202431152343),(1285,4612122903329531953181),(1286,96717644530287598515855377),(1290,9408979012007419551796),(1294,9445881521099398504638),(1295,1148519072331514015),(1296,1148519072331612319),(1297,3416405),(1299,1148557009375502556),(1302,106115288473640),(1303,101709120864280),(1305,64382089098034530724585524),(1306,1040457422434017446),(1307,1017897083501608984),(1308,279804977834402326579178184733),(1309,1040450275608510665),(1312,1144046262788145343),(1313,9445881522748867313852),(1314,999917878962102407),(1316,77078356151935922735431837),(1317,689132662241525788),(1323,1148557009375469775),(1331,7933005284632488460420),(1333,549710667369788647087642116230),(1337,15100215337),(1338,104465954168979),(1343,101715093651496),(1346,3416373),(1352,7969952819276588228755),(1355,66800826302577616448790664),(1356,1148522920622260386),(1357,19647258430257288647573536),(1358,240188176162224716727684694036),(1359,1135007172125007933),(1365,1148518522240155807),(1368,116010826260646),(1370,7010483411371183726734),(1372,1148557008301629628),(1375,604181238061297195829993455729),(1382,3579091735397427044381),(1384,279804976653788186213557207060),(1386,7969952819276588228756),(1387,7969898751338826858641),(1391,1148548762098712766),(1394,4612100382582213353508),(1395,4612122898381125484573),(1399,7859254340435821404293),(1403,544758000333963606810868891700),(1404,1139514621251829812),(1405,9003074085041173471396),(1412,1040455223410811033),(1415,89464680070542517336350758),(1417,139652473962631),(1420,8412616123095850721344),(1422,1080989267109322861),(1423,19647332235249631598247968),(1425,106389641527147772021833753),(1426,7969952819276588228761),(1427,9445818464106941382829),(1428,37783101282012172315336733),(1431,37782916652441848634540064),(1432,12544240884268300673097),(1438,8855464086055177527368),(1440,76170222706938443335114793),(1441,4612100385330992422932),(1443,37783101282014371540017193),(1444,9002857885867558862900),(1447,9408924972110761762992),(1450,99136086609457797950652484),(1456,96716463925153882192470033),(1458,1148541614467260563),(1473,77077802650515278864507046),(1474,89464237146016167200342024),(1475,62870636653085369849487502),(1476,9445881510652964102334),(1478,9224471039422963835027),(1479,4899282969),(1480,959367336615452819),(1482,1927573629621936148),(1484,9335025395928627650713),(1485,562996686424023069),(1486,37782510954694208404054045),(1488,122060220833945),(1490,113260906021007),(1491,96716463916146682937729041),(1492,7084252354570109820981),(1495,68010194893611054185111712),(1497,96718677547953526690521113),(1499,113260906135695),(1503,574474001996506921287833665669),(1504,6509895705),(1505,4462664967283202742408972254486662),(1506,4462664967283387205360403575185556),(1509,1148550411634614491),(1510,963875883843559485),(1511,1040455223679312073),(1512,118761685827731),(1514,131956026753228),(1515,9408965501208202059959),(1519,869298643609600157),(1522,1080987620459790493),(1524,140200686051380),(1526,77380661380303427321823394),(1527,1139542661952815261),(1528,1139542661952872654),(1529,7969822193993922060423),(1536,77380587521266241387438240),(1539,77380144799408473029337248),(1542,8117540287063797563444),(1544,1040432681274720391),(1545,972878685320454277),(1546,9224471039422762508340),(1551,8523395679932774629508),(1555,69219305198682468769243342),(1557,633902378470018916152197267508),(1560,5131994375935777747448446611333268),(1562,101167352037428),(1563,9003024536647970824339),(1566,169881325043748),(1569,1148541614534877394),(1572,30528513220555479965835284),(1573,65289890370978214032121908),(1574,114852565058370486040698917),(1576,968391031027605556),(1579,2535581005434293326934769056317472),(1581,1148541614534877382),(1584,9445746394416463192209),(1589,105565330546729),(1591,9408924975956904779938),(1599,1139516821281816738),(1605,77380661380303427791585442),(1608,1153061707037728927),(1613,76775644847480476873769104),(1614,8892402627247341117606),(1619,963856092365234197),(1622,1144039663100141637),(1625,117108525670452),(1626,9408924968811555397777),(1628,8560329705973458854023),(1630,77380661420846272885686447),(1631,1878069771674361916),(1635,1040453574143320217),(1646,954848892909838389),(1649,138003206561990),(1650,96718234826097957221507104),(1652,134698496589876),(1653,869295895434641567),(1655,12953575454),(1656,77380587498725151291490356),(1662,1148536116775346377),(1665,1139516820879081524),(1666,77078356138423475189858356),(1668,1148557009375043636),(1670,5111761499046045117776241871945888),(1671,1144038015041675409),(1675,7859209280796557885492),(1676,8523395679932775022793),(1678,999917329072144585),(1679,122060220833993),(1681,1144052850327527509),(1683,1148557009375445182),(1685,1004420928631373854),(1687,1004420927289032734),(1690,1148557008704381135),(1691,7969822190145161551924),(1694,141295566585920),(1695,1013430326977044532),(1698,9408924972110828986569),(1699,9408974489713611079710),(1700,9003002018100078477460),(1701,122609976393758),(1702,108312969494662),(1704,176480005619772),(1705,127008023158985),(1706,73751264200047356468568116),(1709,77380144857966262831390865),(1712,968391031362986036),(1715,1135017065582436408),(1716,100617059246132),(1717,119861130412236),(1718,4219251282054889266484086431613062),(1720,972895731106521223),(1724,9408924967160811716770),(1726,104465886814260),(1727,1040453574143418569),(1734,1004420927825969182),(1735,120411020517535),(1742,53330676359193),(1744,1040450275608510599),(1754,76473782561661418051313829),(1756,7084410015748688412725),(1764,41875631369449486008200268956508528836),(1765,139103322161345),(1769,131406136795343),(1770,1148538315999994054),(1775,9003002018649834406021),(1776,7969961822626411634854),(1784,8449631216137508806790),(1789,37782658519639600973553724),(1793,9371954918371362455710),(1795,9408924972108614082722),(1797,37782510954694208404062237),(1801,1071983720276877513),(1802,77380144799411771899830473),(1806,1777720),(1809,1085494518957596873),(1810,9408884439714182586569),(1812,1148536116774953113),(1816,5905915929),(1817,11363577191111296720925),(1820,5906014233),(1832,9335065929974743187604),(1834,118761685926095),(1835,8301940144115842973841),(1837,9002984002601856114836),(1838,9408879927867479834831),(1842,1080994217999245484),(1843,1013428677844263047),(1846,1139528917520589001),(1847,1139528917520195737),(1849,6510157880),(1850,9002997515050206584980),(1853,138003609223383),(1855,53331213328409),(1862,4899405849),(1872,684615317376630808),(1874,68010194893606655735627935),(1877,122060287959187),(1883,13577880060688947748905),(1891,100617260679231),(1892,8302007711854417354900),(1896,5704851512),(1901,5906112565),(1904,8560262142083443753095),(1906,77380661434355418943291554),(1908,869299193969426585),(1909,62266801009150399167463567),(1910,549711270947254738864305225870),(1913,1013431976379072665),(1919,67103352950413652806238343),(1920,950365636999438489),(1921,1148541614467629209),(1928,96716463925153882997776413),(1930,15385147554160190070813),(1938,7933005263191407755409),(1939,69823768085953089964859545),(1945,77078245444448234050519202),(1948,8744770122914773704864),(1950,117661972889689),(1951,990909029500002437),(1958,1148550411634647206),(1963,134705074331846),(1964,72846304000435343800713412),(1968,9408740281634817212446),(1969,7969862735186661417108),(1976,96718234826099057001693225),(1983,1148524020133937305),(1986,869295895434641580),(1995,9408979013656820613184),(2038,869299743725289634),(2039,1144000073769394261),(2065,105565330800681),(2083,1144000072963760149),(2087,1076464776895717551),(2102,9335151509363181977757),(2108,5192928280801425499380663983726754),(2109,633901773896676373164203933905),(2112,1040432131183337631),(2113,9408884439714383716527),(2129,141304224686176),(2136,15385039451826013151252),(2140,1040457422299799716),(2143,1026935627428962436),(2145,70125999545369695016329352),(2148,1031444175731146949),(2150,75566055071188231870718099),(2165,1008889885857873961),(2175,70125556787483128968192145),(2195,1040435979809603719),(2196,1008889885857873985),(2198,1080995317645107374),(2202,77077913376038257987870882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755658 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254094cedb1261 0x25fc0088003002e 0x9544e841918022 0x5c0c889d30362) (w 0x5e00880031302 0x4620c8c5d5035d 0xbc40be86b30072 0x4a201cc2210c4a)) (q (w 0x604001801102ee 0x4a600889170022 0x8843fc8191087d 0x3fc41c417d8006) (w 0x1c0be813f1e7a 0x245c07fc0110006 0x5e0088129002e 0x4400180bf0019))) (q (q (w 0x26041ea8917002e 0x57c48b400d8022 0x5c001800d1262 0x2fc058400d8022) (w 0xc0af80ff1262 0x245c0068011002e 0xb0c13c40038022 0x88418f83c31532)) (q (w 0x3618382e50632 0x9b41e4904f1e65 0x1d2489689068023 0x102c00140178642) (w 0x4600880168163 0x8b200bc50b1265 0xf1c3a48327054e 0x26f41b98090817f)))) (q (q (q (w 0x24e41d481f11ee2 0x1bb437a8bd7017e 0x2462ea8f03055e 0xeaa07fc2a50459) (w 0x2fc14088670796 0x1bd428387a11e2a 0x3c0c4de83450dda 0x24c522851f0122)) (q (w 0x21044b9891f16ca 0x151c19980070baa 0x2c4170854f0aa6 0x2464ca89bb0006) (w 0x12aa049c3b90789 0x2c2094ca1f0dea 0x674057413f85c2 0x25ea057c75503b6))) (q (q (w 0x250478184430d96 0x5f61d0832682bf 0x241d589ef0819 0x2c247818443140a) (w 0x159419982b90816 0x21620c0c00302e6 0x28140048b9b0756 0x159419981811612)) (q (w 0x57e001815f02e6 0x223c79381230461 0x3c9c43a41238baa 0x2e6c42641818462) (w 0x240be83cb0756 0xabc50286ed0dea 0x6462b285d51612 0x2bc0af81230302))))) (q (q (q (q (w 0x1c06885650406 0x4fc2ea80910666 0x1b4438241238006 0x244199813c82bf) (w 0x48e0918003027e 0x4a651086ef0251 0x92c37c84a912f1 0x344245810d108e)) (q (w 0x2e6c43440d19a6a 0x28140b980090756 0x2bc4e48b090322 0x24942ea85650406) (w 0xc09180d10666 0x2be048813f000e 0x48c0578649108d 0x2522057c0030666))) (q (q (w 0x1c92068c6250cc2 0x42c2091c6f90d2e 0x264c431802f01b2 0x188c091818f039e) (w 0x3cf446380991ad6 0x265c199840b0a8e 0xe9449984af0e9a 0xa7a017cd350006)) (q (w 0x366035811d010a 0x109408e90cd0775 0x18fc32086e3083a 0x7cc0e78be503ca) (w 0xbf417d8863019a 0x26741ba83331c66 0x18943308e251266 0xe940178b411326)))) (q (q (q (w 0x2440578003027e 0x13bc06c8680827b 0x63c40a88630b16 0x33945d3875b0e36) (w 0x2a143cf87a10ff6 0x26741ba8333027a 0x38942a381731266 0x18940588f3d0cc2)) (q (w 0xe940178b411326 0x2440578003027e 0x2c479e86611972 0xbc5a089930c4a) (w 0x2bc001813f074a 0x271404440d98122 0x13bc03580c108fa 0x389465c80a91cae))) (q (q (w 0x151c79e86612106 0xf2c0c3818b0162 0x36444085dd0386 0xbc5a089930c4a) (w 0x2bc001813f074a 0xf3405789190122 0x266c05780030666 0x90449c402f815e)) (q (w 0xb9410d83971aaa 0x1c194833918d6 0x41437e80410006 0x2461708705005e) (w 0xb84054c8d70005 0x2bc7188ea0815f 0x2441708003005e 0x291407684108123)))))) (q (q (q (q (q (w 0xd0c29f84511d56 0x10449c40c18ace 0x210206cc0af005e 0x3641708705067a) (w 0x30406240d98006 0x235c8118041011a 0xc01780070082 0x3b606c809105c2)) (q (w 0xb8446b8e311061 0x6065f4882e827b 0xc01780ed027a 0x3b617080031c62) (w 0xcf44178be91061 0x4f638280030672 0x24dc382808d18d5 0x16442fc88d711c6))) (q (q (w 0x7b404680c48323 0x104194833918d6 0x1040c8818f0e0a 0x3b409e85c705c2) (w 0xb84001802f01b2 0x1ae43a040918122 0x31637782e70506 0xb8402088d71269)) (q (w 0xbc170809121d6 0x64c48f40918006 0x3662b28143020a 0x3b654f853110ad) (w 0x2442b28143123d 0x29cc0014105805e 0x220c8c091027b 0x153c48a8bcf02fe)))) (q (q (q (w 0xbc0a183ab0322 0x1754082820302e6 0xa22082c0910aca 0x3b43d0817393ca) (w 0x364082871510ae 0x15940a18041121e 0xbc048800313aa 0x1941fa40d9800e)) (q (w 0x1c142a78f6114ce 0x36443a88af0386 0x10400189d5000e 0x2442b2814316ca) (w 0x27542308065805e 0x210206cc0910006 0x2440018a730aa6 0x1fe406c406580ca))) (q (q (w 0x2fa032c09100ca 0x17546218c5b0dda 0x24fc19c80dc8123 0xc2205fc00300ca) (w 0xc17080bf0082 0x50a05fc065005e 0x154c09e40d98aca 0xbc05f80d9108e)) (q (w 0x196032892500ca 0xb8401788d706ed 0x312a05fc00300ca 0x44206ec343039e) (w 0x1bf46158a430042 0x1c72010c74d0e0e 0x26745e686870b32 0x264c06e88630042))))) (q (q (q (q (w 0x3cf441d83430226 0x1409e85470aa6 0x275401780071232 0xc05f83a51266) (w 0x474310402180ca 0x1d344638c010132 0x194010899a805f 0x1afa032c9850043)) (q (w 0x126c3c6872f0f4a 0x107c4c1820d161e 0x4840d080d10f0e 0x1b9c4c48d2b00ee) (w 0x110c66382150452 0x1943d484531172 0xce4010898b000e 0x152032c7070006))) (q (q (w 0x276c1cb80770e6e 0x33a41a1821b0182 0x151c0d889d100ca 0x245c003898d0152) (w 0x384a02ac0211302 0x1c6c4c285f51d6e 0x1e843d289e50fc6 0xdd431d8ce51306)) (q (w 0x292a032c9d10672 0x276c22883a91416 0x6c44e880650686 0x21fc0d080a90a8e) (w 0x15438a8767099e 0x262c00183d50672 0x1560108981122e 0xd1c1dc80930021)))) (q (q (q (w 0x102008cf7f0dde 0x132a032c0030816 0x38c441c40938b2a 0x196001802100ca) (w 0x27447808a3b1309 0xee403285470362 0x245c4c080551262 0x374c08640558042)) (q (w 0x5f4048406592aa 0x1944c681f10752 0x24c437686e70dea 0x15940a18011055e) (w 0x2462ea898b000e 0x191205fc13d00a9 0x7cc5848c1f136e 0x260c17d89850d0a))) (q (q (w 0x26341ba863b0e32 0x1e840328a8513ca 0x24450286e70de2 0x262c0038143055e) (w 0xc4ea8021122e 0x2fc2a380550baa 0x10fc3fc898480cb 0x8402a80bf00ca)) (q (w 0x10fc68c898480cb 0x24c45eb80110dda 0x175405f854700ca 0x84003891700aa) (w 0x15660983e28023 0x46008802112fd 0x502010c03b01fd 0x86a01dc6c303d6))))))) (q (q (q (q (q (q (w 0x1961c88ea11a12 0xc00380111782 0x26ac239803e8123 0x1c4e780650122) (w 0x1b0c69e81410006 0x104417403f8022 0x276c048cc6b00cb 0x1c140018329067a)) (q (w 0x2fa068c0b1017f 0x2fe17083a9027e 0x2fa06ec1551269 0xabc42040ed827a) (w 0x1aa4539855301ff 0x17543a287470dda 0x2fc082c0030ea2 0xa6a086c3a90022))) (q (q (w 0x1aa450e8b4f0cca 0x2654088c4ed0ea2 0x43407681139e7a 0x2fc00883a9000e) (w 0xb4c22c81d2817f 0x249c4a0808b0a4a 0x1d443618003000e 0x322a076c5d50022)) (q (w 0x1c12086c7510baa 0x275400880070226 0xb8406841138006 0x4fe6a3892681a3) (w 0x35e442b807d085d 0x3e5c01d84850772 0xc00381d108f6 0xfc00886c31a7a)))) (q (q (q (w 0x249c1dc894080fb 0xee01d801082fb 0x33bc0848acd10ad 0x177c004803b0772) (w 0x74401f807d0b8e 0xec201dc01102fa 0x34f401d891b0772 0x443618003015e)) (q (w 0x3d5c5a4403b81a2 0x37ec22e836b0872 0x1ef40f982350f5e 0x23449b8b19071e) (w 0x6d4060892f1272 0xca419e809101ee 0x16440088003000e 0x203201fc0b10e0a))) (q (q (w 0x2a640cf86951ab6 0x1cfc39b890f1a5e 0x1f62ef85e50012 0x1f439c8c6f0981) (w 0x1c2fb85f90986 0x1cfc39b85c70022 0x1f62ef85e50012 0x2340b388b91631)) (q (w 0x144c28a8939019a 0xcf404880f70772 0x1f2451187050666 0xc2c8803f00fa) (w 0x4401d80a901ba 0x8aa01dc0d105c2 0x50201fcf4d0472 0x1b0c001803b11ae))))) (q (q (q (q (w 0x26f201dc2e10022 0x1d4469387470d52 0x11a203ec5d50022 0x2d840cc881f196a) (w 0xdac0278927027e 0x2464ea83db07ae 0x1d4452b811f0a91 0x5443540af8baa)) (q (w 0x153c71980af12f6 0x1e8454287050a8e 0x44003807d0122 0xc01d89d5017e) (w 0x364682815e80fb 0x1c2ea807d052e 0xc01d89d50022 0x5741e6407d87aa))) (q (q (w 0x4403e8091933a 0x1f6001803b13aa 0x2a144f285110e09 0x2c61ba83d70f42) (w 0x1d1c37686a901fd 0x3062ea87510e8a 0x34648f80791229 0x30406880d901ed)) (q (w 0x1c142a385530a9e 0x1f405880110baa 0x2fc001803b13aa 0x1aa43328b2680fb) (w 0x3cf44ca8a9909da 0x1f448c87050226 0x27540088751000e 0x3b203ec0030076)))) (q (q (q (w 0x349c08687470d52 0x17540088751000e 0x4ec2a88472817f 0xdf40278a271c2a) (w 0x17543a88007080a 0x13c0be80be809f 0xea027c0030022 0x4140a040bf827a)) (q (w 0xec00886c300fa 0x247c1dc893881b3 0xee403c892e81bb 0x151c2a780d101ba) (w 0x5042ea80d9017e 0xec00886c300fa 0x1254271800880fb 0xdd457240d19baa))) (q (q (w 0x151c05789bc81b3 0xec4ea80110e0a 0xabc47340af8006 0x2d3c4aa89ed12f6) (w 0xac42ea80af0d52 0xc008803b0ea2 0x2754008809100fa 0x502048c03b0006)) (q (w 0xec00886c3009e 0x2f2c25c404f8122 0x3f2048c7510d52 0x32d441740af8d1e) (w 0x32d440940ed9016 0x20fa07ec011087e 0x3f40578819196a 0x154c2a780ed0376)))))) (q (q (q (q (q (w 0x1d441588007017e 0xc15b80110076 0x1846b640af80fa 0xea4060406180fe) (w 0xdd44b287a107b2 0x154c057804f13aa 0x153c07e819d031e 0x1f400182b7017e)) (q (w 0x1fe008803b0ea2 0xb943fe8aab00c1 0x8b4044807f0286 0x13b4522826d091e) (w 0x3f40dd8eab002a 0x151c2a9854f01da 0x1d441588007017e 0xadc02787150022))) (q (q (w 0xec2ea807d0006 0x2fc2a780fc802b 0xac40088015169e 0x1f400182b70076) (w 0x1e3c54b811c802b 0x20ec035872903b2 0xac42a385531e7a 0x5440a84f30ea2)) (q (w 0xec03e8003056e 0x30200ac0bf0022 0x1b0c00a814101ba 0x2fc2a9803b0022) (w 0x17540488d78809f 0x184768892e80c3 0x1f41588007169e 0x540a0800313aa)))) (q (q (q (w 0x13c01d80110d86 0x34201dc985002b 0x32746a284430de2 0x27444e9817f0cca) (w 0x1aa405485470362 0x5400889810076 0x27b4157843e809f 0x151c3a885d500f2)) (q (w 0x44203cc0110d52 0x3cf4276866520f2 0x1c01d86a900f2 0x2a4008804f0ea2) (w 0x20e2027c015122e 0x1c14199833d0082 0x54001804f1262 0x6cc7808d7080f3))) (q (q (w 0x245c03ec7530772 0x274c14789810362 0x13c49880790a8e 0xe00a80030022) (w 0x1f2c70380611e79 0x24c403c80030076 0x1c0088015009e 0x56197890e8007)) (q (w 0xee029805f1115 0x39b403b823f0a79 0x13e2af80c90a02 0x299c445805b08ed) (w 0x3034023852f1276 0x157c06485011ac2 0x1002029cbd50836 0x1c1202fc561062e))))) (q (q (q (q (w 0x25c2b085c502b6 0x18649c84f90006 0x11342a082dd14cd 0x157c280831700de) (w 0x14c06484e100ef 0x13c67e87671212 0x13e001891f00c2 0x74448285a10011)) (q (w 0x2e8442040538f22 0x38e403cc00300c3 0xc4a8804e80ff 0x2a639c87488123) (w 0x1fe048807f0c0d 0x1fc03c855b12e5 0x8142ac806080f3 0x1fc00180790056))) (q (q (w 0x39745f88dde80c3 0x1bec28085610406 0x15542ac883680f3 0x2461978e7280ff) (w 0x246c057c915121e 0xc0308d7f017f 0x8142aa89148183 0x1c3a783708193)) (q (w 0x215c39d841881a3 0x35fc2bb8927163a 0x63c0f3820101a2 0x28b4031812f03ae) (w 0x1584030820301de 0x80c031844b0006 0x14042b08da1145a 0x27406080610006)))) (q (q (q (w 0xc0308d7f0192 0x34a04ec00312a2 0x1514193844f05da 0x24441840c18442) (w 0x35fc064c83d106e 0x34e0018ba100c2 0x34c06ec4170e09 0x34e0018ba109be)) (q (w 0x211c4248c57107d 0xdac71c883d106e 0x14bc0f080a71a1a 0x742a38d490b16) (w 0x97c01d80190846 0x1adc32582cb03f2 0x259c37982010d6a 0x30426c8b830252))) (q (q (w 0xee418680d107a6 0x8846bf850101a6 0xc04e8ba100c2 0x760018951000e) (w 0x80c06281fd12b1 0x1d9c714856114fe 0x149c41e403b80f2 0x740308d7f0076)) (q (w 0xee00e80650006 0x1e601d8417028d 0x7fc20a81891239 0x1de405e88330876) (w 0x162c2cb87b910ae 0xd241278b230126 0x133449083111222 0x1e6c46a40938336)))))))) (q (q (q (q (q (q (q (w 0xe2c65981f70626 0x1c1888703017a 0xbc40ff8afa813b 0x238c098891d0d0a) (w 0x27442b8597014f 0xb4111844f0126 0x17fa016c0030e06 0x2bdc42b4093814e)) (q (w 0xb4049858b0b2e 0x249c43a84cd0336 0x1c0c28089151236 0xb61888003082e) (w 0x1e6c111844f11a9 0x14bc57b81f70626 0x140405e838b1966 0x27600383110e06))) (q (q (w 0x7dc04786b50151 0x2f41c58cb3013a 0x7418880610006 0x165c0d38092811f) (w 0x1c0c266892710ae 0x18404780d1003a 0xc6bf89150006 0xec20b891b00c2)) (q (w 0x43c4a8892500f2 0x760018061003a 0x10d45338a910501 0x1c67e855f0852) (w 0x7404a80ae8077 0x247c48d80031afe 0x1e603f870480c3 0x4ba047c0ab0e09)))) (q (q (q (w 0x153403182db03c6 0x116c00483411a9a 0x3c453f8e5d1cb6 0x14042b08da118a2) (w 0x18e04a83070e06 0x18c03f80950149 0x247c6bf801d00c2 0x292030c91b0006)) (q (w 0xc6bf8e2900fe 0x7448f809500c2 0x2ac894814a80c7 0x1b0c0308e2900c6) (w 0x13aa030c003003a 0x268c0018ba100fe 0x24e3a983bc80c7 0xc2808d1d00c5))) (q (q (w 0x137c6b389aa80c7 0x27406e80f6813b 0x88426f865715be 0x1aa418380951afe) (w 0x2e8400e805300c6 0x14e00380610006 0xc6438188d10d55 0x345c2a2406389ea)) (q (w 0x1c38185010d56 0x14c292831909ea 0x1c00e800300c2 0x1e200ec00312a2) (w 0xc5d0801d0666 0x210420b8e3080a7 0x2e8400e80531afe 0x102c00e40538006))))) (q (q (q (q (w 0x72029c0530156 0x18648a85552046 0x74718805300ca 0x14c030804100fe) (w 0x1e6718801c80c3 0xc68f8ba10a4d 0x14c68f806117d2 0x1fc03c40538006)) (q (w 0x347c02980031742 0x2e8487540538006 0x14c055801d0006 0x2ea00ec00312a2) (w 0x1c1c5f880538372 0x249c113874f04a2 0x1dd41978561121e 0x17a42ea80030a02))) (q (q (w 0x742f285df0012 0x39cc48d4061800e 0x14a03cc01d0baa 0x1c1c3c885b30e9e) (w 0xd02029c0070a02 0x18403c407f81de 0xca4250893880c3 0x242d98157065e)) (q (w 0x1bec00e85e50bbe 0x122204ec0070006 0xc04e80a7800e 0x5f40bb805e813b) (w 0xcd404e88491282 0x17a04ec003065e 0x203a02fc3170942 0xbac33d83f70e66)))) (q (q (q (w 0x1e4429c83270de6 0x177c00485b302ae 0x2a600386fb0bca 0x27fc48680fb064d) (w 0x1cc054852d1bbe 0x170420b804f0442 0x16cc053815700be 0xc28086fb0f22)) (q (w 0x17942ef80090baa 0x1ce0038459003a 0x742ea8e731355 0x18422c809d00e6) (w 0x1ce864831a80c3 0x37204ec18d05e5 0x170400e80a78baa 0x129c2d9879d013a))) (q (q (w 0x17942ef80090baa 0x1844938003003a 0x2be00384d28153 0x2a40578be900c5) (w 0x2fa030c00300c2 0x18e00e85d508b2 0x171c70588e910ad 0x158400e85d51236)) (q (w 0x3d408040a98006 0x65c405885700d2 0x15542b080a9033e 0x246c6a5882f145e) (w 0x17942ea80030a02 0xf54030801d0bbe 0xcd403c406380c6 0x17540aa406380c6)))))) (q (q (q (q (q (w 0x136448040a9803a 0x158418b822108ca 0xc28080c9009e 0x18b2057c01d0baa) (w 0x1f243ea89e5189a 0x1a1c26685550bfa 0x2f7c10c84d88177 0x1ff4042835113e2)) (q (w 0x2094186818f033e 0x2ec73940bd800e 0x2434039883f017a 0x242f485c70a5e) (w 0x2c00e85e50bbe 0x2bc1dc805f108e 0xc03180610aaa 0x2e7441140bb88b2))) (q (q (w 0xee402f88250176 0x171c0018555015e 0x18422c801d0bd2 0x5dc04b40bb80c6) (w 0x2bc05ec561041e 0xc05d80ab107a 0x18c22c801d0baa 0x2bc20b8e38815f)) (q (w 0xeea057c01d0baa 0x158436240bb94ea 0xfe419180f70dd2 0x177c00485b50a02) (w 0x87c001801d0bca 0x30476d8a2e8183 0x3062aa806300c2 0x20c204bc1ef012d)))) (q (q (q (w 0xc06080971db6 0x1554057806308b2 0xcbc5ce88588183 0x18400e85c70e0a) (w 0x34ba060c0c10aaa 0x155400e80c11db6 0x3b6c49a40c19cfe 0x742ea80c10156)) (q (w 0x1c70585188183 0x2a40c7855500f6 0x2c16c80970126 0xc03180af0182) (w 0x18422c801d0b8e 0x15840788e5a8017 0x1e2031c7030a02 0x1754027810f013a))) (q (q (w 0x177c004800b00c6 0x1554001801d0bca 0x155403180a4809f 0x17942ef80090016) (w 0x276a03cc003003a 0x343138c150e7a 0x13c17180790632 0x17942ef80090a02)) (q (w 0xc0058703003a 0x44a449a400d800e 0x18c2ea800d0156 0x17942ef80090016) (w 0x192006c003003a 0x13e006800b17d2 0x1754492802d123d 0x1c5422c801d0bd2))))) (q (q (q (q (w 0x340058be900c2 0x77448f402d809e 0x2c006802d012a 0x1554205800b800e) (w 0x2e3c17985c0801b 0x1754001800d00c6 0x742f285df0012 0x3403181810016)) (q (w 0x742f285df0012 0x15540058e310006 0x1b8c65e8bde801b 0x14ac72d8bc50946) (w 0x1c3a980eb039a 0x13e1818830805b 0x16d407584990059 0x20f42058062805b))) (q (q (w 0x17942ef80090006 0x175400680ab0016 0x2ac0058e31003a 0x2e00e85d5001a) (w 0x137c00a8077125d 0x1c0058003065e 0x21247368836801b 0x1860068704802b)) (q (w 0x1967378b2512f5 0x16cc48a815700bd 0x24001897b0df6 0x2c00e85e50bbe) (w 0x1dc4934079800e 0xc00a80791cda 0x742f285df0012 0xc1203cc0070016)))) (q (q (q (w 0x24bc4b88b3d082a 0x3ac59280730a56 0x177c00485b50016 0x24e001801d0bca) (w 0x20dc56a8d711785 0xc28085b50126 0x742f285df0012 0x25ca049c0070016)) (q (w 0xe546d08541088a 0xc28080df01de 0x11ba04ac5470016 0x105420d8971167a) (w 0x2400180730a56 0x2c00e85e50bbe 0x3c441d4805e80e7 0x25c465f87a1122a))) (q (q (w 0xdd4005897910be 0x177c0048e5b0dfe 0xc280801d0bca 0x5d403b891e80bf) (w 0x34001809500be 0x243a02fc0070a8e 0xc02f892f00ee 0x4ca02fc0070016)) (q (w 0xeb43e48773065a 0xdd4505876f172a 0x1b9451b40978b2e 0xad404b80cd1cb6) (w 0x210c41888230b2e 0x1e4049805f108e 0xc28080610a8e 0x17942ef8009092e))))))) (q (q (q (q (q (q (w 0x34000800b003a 0x209403b8d4a8003 0x17a400180011b1a 0x6003800b003a) (w 0x360b1806f0aad 0x2fa02fc00b12e5 0x742ea805f03de 0x177c0048561001a)) (q (w 0x36001801d0bca 0x138c23a84431081 0x20dc0b1855f0836 0x240018001001a) (w 0x2c00e85e50bbe 0xc05e89148003 0x11341dd400d8016 0x28b4006806f05ba))) (q (q (w 0x360018561044e 0x17e41b8d531081 0xc0058001001a 0x2b4421389708003) (w 0x396c4bc8529019a 0x1bec3c885b306e6 0x36497897b10be 0x3473688b91379)) (q (w 0x177c004850100ca 0x1584005801d0bca 0x30f44ab400d8006 0x25c420a806183ea) (w 0x16d407584370a56 0x2b9a032c3750666 0x1bfc4b8807983ea 0x217c70580951cb6)))) (q (q (q (w 0x171c2808065012f 0x742f285df0012 0xc2b083330016 0x196006800b125e) (w 0x43fc3028d5107b9 0x382c04a80731276 0xcac2a081150b2e 0x2c2ea85c70a02)) (q (w 0x106c00687150666 0x15840328b2505de 0x742f285df0012 0x2bbc1dd40738006) (w 0x14046d087a9041a 0x24fa04ac41b0ac2 0x143c03983690f62 0x19404a800d0016))) (q (q (w 0x742f285df0012 0xdd45d440738006 0x45403c89ae813b 0xccc00585010a82) (w 0x15840328b2505de 0x742f285df0012 0x3d6203cc00d0006 0x138c03c80a58886)) (q (w 0x2c9404e841b00e6 0x177c004856100ca 0x34001801d0bca 0x1e842cb87f0801b) (w 0xccc04985211046 0xdd441b8e6d0abe 0x400680151062 0x17942ef80090016))))) (q (q (q (q (w 0x210200ac003003a 0x106c2af84e3014a 0x177c004800b106e 0x54001801d0bca) (w 0x26f2006c001001a 0x14c005897b012a 0x177c004800d0ac2 0x56001801d0bca)) (q (w 0x25ec00a88b51379 0x342b080530016 0x742f285df0012 0xb0200ac0070006) (w 0xd1c7bf80bb01de 0x25cc48a8da10772 0x17942ef80090a02 0x2c0018561003a))) (q (q (w 0x2543d889ae80a7 0x742f285df0012 0x219a032c00305de 0x2c9404a806506f6) (w 0x1584005804900a6 0x742f285df0012 0xb404b40658006 0x177c00485c70a02)) (q (w 0xccc005801d0bca 0xb603280030ac2 0xb445a807d123d 0x1584000801500ca) (w 0x17942ef8009001a 0x17c0038003003a 0x21da000c0030016 0x361a68859032e)))) (q (q (q (w 0x566c681a1125d 0x542af8b25009d 0x37c1dd400d801a 0x111414f81270102) (w 0x95c03584e508ee 0x1584029841b164a 0x177c00485e90006 0x560c7801d0bca)) (q (w 0x157c411803b04fd 0x544128837032e 0x17540018001001a 0x17942ef80090bd2) (w 0x9fa000c00b003a 0x358420d804714ce 0x18c41b800d8abe 0x177c00480030002))) (q (q (w 0x1c005801d0bca 0x419a80a68003 0xcec06e4015803a 0x42ea892f005b) (w 0x2452000c01d0016 0x2c00a800117d2 0x240018015001a 0x1c00e85e50bbe)) (q (w 0x25bc03b891a8003 0x742ea80030016 0x20f2006c0070002 0x4055800d1c72) (w 0x23a006c01d0baa 0xccc00e85d50002 0x10cc06a400d801a 0x44b7855f001a)))))) (q (q (q (q (q (w 0x742ea85e50016 0x2e4df80018006 0x364e8800102dd 0x1ba402b8db504bd) (w 0x214412984d90596 0x2fbc1c989290442 0x123400089cd0e12 0x2c0068007145a)) (q (w 0x5601889b4801b 0x16442ff892911c6 0x272c2668001131e 0x2744000800b001a) (w 0x767f7898e801b 0x2a7449480311959 0x44c7801d208e 0xedc774401d93a2))) (q (q (w 0x133400e403b8442 0x400689cb0016 0x2172006c0011096 0x197200ec0db01ce) (w 0x2ac43798545097a 0x112418b822104a6 0x40058929008f 0x3400480011096)) (q (w 0x274471c800112fa 0x10e405b8b54801b 0x2ac44da8cad0a8a 0x26fc18b82210062) (w 0x250a018c0011252 0xc419785ef0076 0x212c7398929137e 0x27442f98001131e)))) (q (q (q (w 0x3600684870906 0x272a01dc3b707f1 0x274471c8001001a 0x15a006c00112fa) (w 0xc1c110831d09b2 0x24a44df8317009f 0x212c029c0070002 0x274471c800d0002)) (q (w 0x212c01889ca801b 0x212c02985c70002 0x1ba483640318002 0x20c148825302da) (w 0x3fb41d7821f09ae 0xe4c1a882d700d2 0x744948007145a 0x67c4108069024a))) (q (q (w 0x27342c58a2d031e 0x17e00089430b22 0xb2c15f801d1861 0x1c51683b30076) (w 0x273402f88911252 0x250c0c7858b0b22 0x2cc400a401d8002 0x1f245118929137e)) (q (w 0x272c266801d0bee 0xc476d80530002 0x344e880011096 0x274471c800112fa) (w 0x31fa00ac001131e 0xb5c77483fb0432 0x28bc4a1882119de 0x6b40d589cd1096))))) (q (q (q (q (w 0x24a41af81a7032e 0x1c0c7800110da 0x263c4e8800d002a 0x2744205800d8002) (w 0x76003804e802b 0xc6300877d0b09 0xee26e84e90011 0x263a027c1d9081d)) (q (w 0x174c61340539a46 0xa841f2405f8b9a 0x136432b84490112 0x1894110835306b2) (w 0x84193406385e2 0x8634485450dea 0x1c42032c007070d 0x1c57c4069800e))) (q (q (w 0x1de00388c480e7 0x28ca03cc0070821 0x1c772407d800e 0x23e0038f268103) (w 0x33c2049c0071491 0x1c4284095800e 0x2760039134812f 0x2fb2052c0071311)) (q (w 0x1c16440a7800e 0x11600380448153 0x299a055c0070551 0x1c28d40af800e) (w 0x2ee003822e816f 0x71205ec00702d1 0x1c03840bf800e 0x1e003811080e3)))) (q (q (q (w 0x62a060c443177d 0x12c410640218042 0x23b46638145114a 0x3163d484430ace) (w 0x113c095878504bd 0x82064c0571936 0x3aac29181c31dda 0x8677986890aca)) (q (w 0x72068c347069d 0x1bc4711401d862e 0x110c2b388b9028a 0x3562b28e6681a7) (w 0x17c06ec5a70011 0x430a02fcba10ba6 0x14ca036c41500da 0x28c05e40ed8dc6))) (q (q (w 0xf4c17680a3861a 0x3be04c825a817b 0x1e6028805d00f1 0x132203fc0df00fd) (w 0xd405640df8eaa 0xe7c1438083170e 0x449a041c17105fe 0x2ad402a40ad8306)) (q (w 0xd1c1db8f631dd6 0x19c02d808881ef 0x1abc593826e80b7 0x231c00440678416) (w 0x115a07dc79114ae 0x81207ec4751dc2 0x372c49940ff8aaa 0x41610c831e8203))))))))) (q (q (q (q (q (q (q (q (w 0x263a080c1011339 0x441d41099006 0x1ee03d810d9096 0x267a087c0011095) (w 0x544cf41118282 0x24a2089c003135a 0x47e48c81158002 0x6c1ac86f31821)) (q (w 0xb6418680e304c2 0x265200dc221060e 0x2672071c9bf0002 0x2242092c9cd0002) (w 0x24ca094c8810002 0x267a097c9430002 0x6e183809d0036 0x264404ec0011359))) (q (q (w 0x4e27380128263 0x157429580230a59 0xd6404440238a02 0x4ee1768f848267) (w 0x136c5c48067007d 0xfe3a888f50cbe 0x28a033c1011321 0x33c4d640a389b2)) (q (w 0x33e09280670002 0x4f64da80011325 0x4fe10085350111 0x25cc4ca802b1309) (w 0x1b44015899c8287 0xcc4cf414592f6 0x399402d847e8067 0xa6404c830b0a0a)))) (q (q (q (w 0xe6c1ad8275101e 0x25743a688c71a6a 0xcc00080110e0e 0x154c1028143028a) (w 0x1b0c71c85470ab2 0x44e5401180f6 0xac4c5405b9336 0x1c448c409992f2)) (q (w 0x50c019805b0002 0x38e42ac8553040a 0x4fa008c07b0022 0x14ba09fc6251972) (w 0x94312813f1c4a 0x564077413f8616 0x40198e3881df 0x5160f990b88287))) (q (q (w 0x27ca05dc6650175 0x266c1b5813d0d82 0x34d455c8299031e 0x231c01780fb0e9a) (w 0x38e42a38559040a 0x444cf8003002e 0x1ec0a1899512da 0xbe33080aa8023)) (q (w 0x460a180111339 0x4ba055c003133d 0xac4c740cf819e 0x3ee000897d135a) (w 0x15a4240816b080d 0x25b4000897c8287 0x21b40008862828f 0x88451a80a28297))))) (q (q (q (q (w 0x4fc05e40a3861a 0x47c051899f0006 0x1ec0a380e3025e 0x3b6c00882ad0296) (w 0xc4c740bd8ab2 0x1d540e4814282ab 0x3ec0aa8991133e 0x1fcc0044143828e)) (q (w 0xfc475280ed0882 0x4a2076c5ab0ad2 0x267a0a1c12f0286 0x51c08f80a3095a) (w 0x28e071812f00f6 0x1a076c1bd01d9 0x3b444041578752 0x3b6066802b194e))) (q (q (w 0x1a944a3859b01b9 0x205206ec163004a 0x1a1c15e846f00da 0x1b62b4802b06ea) (w 0xbc21086ff1b91 0xc2c036813d0c4a 0x266c05180110e2a 0x51c05e81310056)) (q (w 0x4720acc99500f6 0x37403880fd0836 0x58c2768025128e 0x56406ec5690056) (w 0x1c54015899f023e 0x4c403d81470022 0x263a07ec153017a 0x4407e80030a2e)))) (q (q (q (w 0x1b409e40fd8146 0x3744cd830b027e 0xac38a899f023e 0xd4a036c02b132a) (w 0x26fc185844306ba 0xc4cf8563023e 0x4c407e814b00da 0x1ec05e80a3028e)) (q (w 0x82c004406d8022 0x177464883cb134a 0xcc0aa80a38ea2 0x28440a40bd8aa6) (w 0x13b40158569133e 0x20841668b428143 0xc40508003133e 0x552018c375066a))) (q (q (w 0x1ec0a380d701da 0x2f407d89188143 0x4a42f981470aa6 0x4bc0df8110817b) (w 0x4a405080bd0062 0x1ec0a3806d0022 0x55c58f403180b6 0x66409e81f5132a)) (q (w 0x5540a0802506ea 0xcd42a9803301f6 0x38e402d85f3028e 0x1ec03680110062) (w 0x218c4b48bb2804b 0x55407783750572 0x154c019814301f6 0x4a42f98147066a)))))) (q (q (q (q (q (w 0x4419a80a10e0a 0xc6036802500f6 0x4f44ca81451535 0xdd40cc82b90c76) (w 0x169c01740a1866a 0x2ca409e89950856 0x47c0ea83b910c6 0x28409780df0eaa)) (q (w 0x154c01980fb02aa 0x51c0368011066a 0x9436185f300f6 0x4619a87050062) (w 0x1b400884170661 0x961ba8cbe8023 0x4441d8011021d 0x26740ae80668023))) (q (q (w 0x1c44cf402f9322 0x264448c899b132a 0x4400e89288063 0x12c29b401d8002) (w 0x7402d4033894a 0x205200ec0e30062 0xc5c027886307d2 0x11bc20a89190ec6)) (q (w 0x1a1c01283750f42 0x47a012c0110ad6 0x1fc6dc8223064e 0x27cc37a829301d6) (w 0x25743a6895b1572 0x1b0c1ea8025133a 0xc2b589930812 0x960088991133e)))) (q (q (q (w 0x9449983e11231 0x26444ca899f0006 0xc92012c01d0022 0x13c1298de10192) (w 0xc5c110808f09b2 0xc600885650002 0x159401881db0065 0xc607189290022)) (q (w 0x94000801d0d86 0x113c0fc8088804b 0x15c165867b04be 0x136404b86f31482) (w 0x84c02382531dd2 0x4451680010442 0x9601281308067 0xbbc48c83170071))) (q (q (w 0x444ca899f0006 0x40184025804a 0x4c400e86c3004a 0xc5c1108118803b) (w 0x1bc1858d531232 0x2440a340258022 0xca012c01d004a 0x5dc00d899f00c6)) (q (w 0x42c517811f025e 0x2ac012c0250022 0x3410989288063 0x7401280030062) (w 0x764ca800d8022 0x45c603825d0c45 0x3ac3cc4025a146 0x3400540318a02))))) (q (q (q (q (w 0xf7c057400d803a 0x17bc70185831e7e 0x3d40a4401d9742 0x140c1ab40339722) (w 0xe60db87810fb6 0x14042e28e550065 0x39cc0a340339b1e 0x140413f8e55003a)) (q (w 0x26b4008800d0666 0x9644c7401d8002 0x44d6801d008f 0x1404589807e803b) (w 0x11c025c0110002 0x44d6801d009f 0x49c0198112803b 0x4408581b70072))) (q (q (w 0xce08a812f003a 0x1bec09286a11c15 0x39542e380091cb6 0x4400085011742) (w 0xcc0a581ad008e 0x746c78001135a 0x26b40278115025e 0xccc70e8001025e)) (q (w 0x20c03a401d801a 0x39540118613217e 0x16ac3b18e510b8a 0x34280802b0062) (w 0x440e78565024e 0x12cc27387608047 0x45d7861d0c36 0x175c00888af0aca)))) (q (q (q (w 0x5243d489be8063 0x408580590f02 0x440e78565024e 0x3b440a34033803a) (w 0x8c4c78033008f 0x74000800d0666 0xe4023898e8047 0xccc08a80230556)) (q (w 0x742b28001001a 0x25a45d340238022 0x3b1a019c00d0666 0xac405480b105d6) (w 0x2d401a8761176e 0x2084687808518c2 0xccc09283750066 0x44c780cd001a))) (q (q (w 0xfac08d812901d6 0x47c291800f039e 0x22400e80d50aca 0x4401180db01ce) (w 0x1e1c37389608073 0x2240578d7119c6 0xccc019836b008e 0x1594291800f001a)) (q (w 0x13e044801101aa 0x98c373869d12c1 0x26c671854100ca 0x21405a8035007a) (w 0x9402788211a1e 0x46c00785af0072 0x4a408f83eb0a46 0x17cc000800d131e))))))) (q (q (q (q (q (q (w 0x3ac06681cf0aca 0x39c044801d01aa 0x96008802301b6 0x3ce40b089610061) (w 0x1eac00781850b5e 0x175c291803d1cf6 0x22406a8025115e 0x73c01180db01ce)) (q (w 0x3e008801d0aca 0x14242e98df10ded 0x8e5e88eab05da 0x8e011870b0299) (w 0x263c4ab805f0279 0xcc3d09047150a 0x148c006833306ce 0x1594000814b06e6))) (q (q (w 0x1e245c240258022 0x4f41938965042a 0xf7c02f814d06c2 0x2e6c044898f05da) (w 0x49c021805100ba 0x52c000800d0666 0x440ec85650a46 0x12c5cd898e8063)) (q (w 0xccc01288210062 0x52c1b98929001a 0x442b280010252 0x3348238108804b) (w 0x1be401140318002 0x3124044813d07be 0x263c0a3805100ba 0xccc4018f25024e)))) (q (q (q (w 0x15942918001001a 0x8e00881d90062 0xa7c00f8121137d 0x343c0ec89fb00d6) (w 0x442b280010a46 0x12c66e898f008e 0xc401988210046 0xdcc4948025024a)) (q (w 0x3419981290296 0x4400e85650002 0x4204403401f801e 0x29ac010814f1612) (w 0x49c77f8079014a 0x148c75581c3001a 0x175c15786f50aca 0x12ec5d240218022))) (q (q (w 0x29ac0a7818b064e 0x2e6c09240239d56 0x343c0b2809f0916 0x40c01180190f5a) (w 0x148c4c786f519ba 0xaac75582af0042 0x70c2eb814b023e 0xccc007801f115e)) (q (w 0x742b28001001a 0x3e00089430022 0x76c04586c301a1 0x6622c800f0022) (w 0x2c06980c50091 0x4408a83470032 0x2e22c800f0002 0x4541a3877b01ed))))) (q (q (q (q (w 0x159c00581c1026e 0x4aa005c00f0022 0x380c03f82b30c26 0x2e841078e550272) (w 0x541a385610a02 0x3c00080110be6 0x15200ac1150016 0xedc67582ed1c3a)) (q (w 0x5404e40198382 0x12cc04380b8802b 0x136422482d1176e 0xec5e882a30276) (w 0x4b425280750112 0x76c2b285231826 0xd1c005800d002a 0x640088115001e))) (q (q (w 0xccc0088115068e 0x2204005c00f001a 0x44017899a801f 0x2c48c40158016) (w 0x1bec05d89948033 0x266c4cf88930016 0x267400c800d0666 0x76005899112fe)) (q (w 0x110400fc17b1329 0x2e645928abf0de2 0x1bec005854709fa 0x218c38285b70022) (w 0x267c4c880190666 0x34005899d12fe 0xbbc4c94021803a 0x8446b8a3909fa)))) (q (q (q (w 0x264400e899f002e 0x267400683330022 0x24a00bc00b12fe 0xdc193899f0792) (w 0x9c37a8089042e 0x73c3b18c371732 0x442b586fb0032 0x5c005897f133a)) (q (w 0x2a6c0fa8992803b 0x2dc6b581950246 0x25744638293001e 0x267c55c89990e9a) (w 0xae400e886306e6 0x4042d48015005e 0x25fc00b85f30ad6 0x6400683330022))) (q (q (w 0x2aa007c00b133a 0x3e005800f0a1e 0x255c354858f1325 0x265427e8a850f16) (w 0x1c143d087a3133e 0x3419982b7141a 0x5600783750016 0x72c075856d15ad)) (q (w 0x4400a88151126 0x266c431800d0666 0x5600580ab0016 0x3ac0e6856d1ec5) (w 0x2c00a8110802f 0x224a00ac00b1322 0x18ec00ec99305de 0x2644007800d0666)))))) (q (q (q (q (q (w 0x5600a80110016 0x5449980171125 0x218c00c800d0666 0x2ac008800b1322) (w 0x176c1e840158016 0x186c1368271064e 0x209c26d89e1006e 0x11044538045042e)) (q (w 0x10b42968c370dea 0x31c0e786ff06de 0x1d8c075800b0be6 0x5e008856b0b56) (w 0xdd4006833300c1 0x54416f833e8043 0x1d841388aab02f6 0x85c45489e1006e))) (q (q (w 0x1bc422088a7008a 0x14b461b854d0dea 0x1bfc1b7842d002e 0x1054010899305de) (w 0x3ac3b185ab0ad6 0x73c0078715001a 0x17cc063893310c6 0x2c0088019002a)) (q (w 0x3200ac00b0156 0x7d406c40178816 0x5c27e82ef1326 0x3419980110b2e) (w 0x5e00a800f0016 0x344cf803f1329 0xdbc6b540218016 0x264417780208047)))) (q (q (q (w 0x2c4cd8011002e 0x162c3d388148043 0x1e8406c875106ce 0x264c0fa8965133e) (w 0x34199899b0042 0x15ac007801506f6 0x4400580171322 0xbf4061871a8043)) (q (w 0x1e9454289e50eda 0x6a4268804d0f42 0x541bd833306ce 0x9600682b9001e) (w 0x1e2013c00b133d 0x162c15981270a0a 0x1c6c2168427019a 0x2a144f283c105fa))) (q (q (w 0x2cbc3d081f30d0a 0x3419983dd1536 0x8a017c01105de 0x2b40c3807f1cea) (w 0x22041e585dd130e 0x2654312802f032a 0x9440a81d9004e 0x264c17786ff12da)) (q (w 0x15ac0108b410572 0x441ea80171322 0x1c5400c800b001a 0x3c00a837b02a6) (w 0x860058110802f 0x31c0108b470039 0xccc00880171266 0xdec00c800b001a))))) (q (q (q (q (w 0x2c055800f002a 0x124c25a80088017 0xc52006c751058a 0x266a007c2e901ca) (w 0x2c00740118132 0x5615c8bb2801f 0x47c005808d01c5 0x2c2d58178802f)) (q (w 0x7600583148033 0xc3a010c00b0195 0x2c65940238016 0x9e00580e4804b) (w 0x1c0a017c00b01f1 0x2c17240318016 0xd600583968067 0x1a201bc00b1429))) (q (q (w 0x2c5f440398016 0xf600587e88077 0x232201fc00b00e5 0x2c68140438016) (w 0x11e0058106808b 0x34da024c00b00f9 0x2c04a404b8016 0x13e00586aa809b)) (q (w 0x240a028c00b1869 0x2c1c840558016 0x1660058d3e80af 0xd0a02ec00b01c1) (w 0x2c074405f8016 0x18e00580f080c3 0x18aa032c00b01e5 0x2c02040678016)))) (q (q (q (w 0x1a600583108083 0x12035c00b03f9 0x2c12140058016 0x1be005831880db) (w 0x35a2038c00b03ed 0x2c1c640738016 0x1e6005827680eb 0x2fa03dc00b09e9)) (q (w 0x2c6be407d8016 0x19603280888017 0x81203fc0031095 0xbc04440838a96) (w 0x1ac00e4027804e 0x142017c031005e 0x1cc2b38cc70412 0x4ec044408580be))) (q (q (w 0x1ec034807100d6 0x17602e806480d7 0x3b22032cbf30111 0x1bc4099406180c2) (w 0x3042218a3b17a2 0x1da038c5630cca 0x10c5c64077804e 0xf2408240438112)) (q (w 0x10a043c06f0066 0xc8a021c031004e 0xbc0248043043e 0x10e043806f0066) (w 0xa024c0011231 0x5c31389bf0086 0x1bc01983d50166 0xed41244087823e)))))))) (q (q (q (q (q (w 0x22401c821f057e 0xc40178047001e 0x250c03481550052 0x3e4948033010e) (w 0x14c017c0cd0465 0x1f40228023139a 0x24a403489b500d6 0x212c00785530a1e)) (q (w 0x5c04389430082 0x272c00d89be808b 0x21c4a180450037 0xbc01140459252) (w 0x1664034807d00d6 0x8c02e886d0036 0x33c03d806b00fa 0x24a40078553008a))) (q (q (w 0x26d402080691096 0x3e00b80871286 0xcc059401b8092 0xec021402380de) (w 0x55400d80230c4e 0xa00dc017001e 0x3e007801b0a1e 0x104031805f009d)) (q (w 0x47c0aa810d0062 0x6c5e0800e8037 0xbe015899e8047 0x10e01189ad12fa) (w 0x2462011c0230261 0x12601180458056 0x641f888270881 0x13e2b480250b56)))) (q (q (q (w 0x1c5a783c30151 0xf5408581df132a 0x1d44264802b0036 0x8c02480a3009e) (w 0x44401180110086 0x1472003c0230056 0x8c4ea80070002 0x554007801b0086)) (q (w 0x1546ce884a800f 0x8941934011801e 0x7401c8027076a 0x444a18021008e) (w 0xa44d689290066 0x3fc46b40118062 0x3a00ec00f000e 0x40884021971e))) (q (q (w 0x460aa801d0022 0x263c01480551095 0x29c301800c803b 0x17c01e801300da) (w 0xcc03180590ad6 0x55408680310ea2 0x36008811f003a 0x1c00789d51d19)) (q (w 0x1e02d8011001a 0x17c03a8853007d 0xcc02b8995021a 0x71c44c40018002) (w 0x43409e807900be 0xce40198031000e 0x740008017001e 0x3b82000c155023e))))) (q (q (q (q (w 0x1c1c01b907b1cca 0x1d342d4895d00ee 0x3600b85690062 0x492008c02d0001) (w 0x2452009c99f1572 0x1adc040401d808a 0x3401a803f0656 0x267c09280130e9a)) (q (w 0x1b0c00b800f0056 0x360088007003a 0x344be895112d9 0x114008400d8022) (w 0x1bc400f80088027 0x642a68ad5157e 0x15a401880250b56 0x226400a40098056))) (q (q (w 0x264c0048863179a 0xbc015833707aa 0x440008017001e 0x51c0098007001a) (w 0x84000400782aa 0xec4cf4001800e 0x3ec08f8001025e 0x6c74680230be6)) (q (w 0x6007802313aa 0x20c38240078a1e 0x3c00089430672 0x3603889be8013) (w 0x1343d081731399 0xae4305860307b6 0x4d400689cb069e 0x1419c80850bae)))) (w 0x2c1d480731286 0x17c2b280610296 0xc00f0002 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,76775091548746555581718681),(1,2089172),(2,12281454625),(3,213),(4,17047486656),(5,12752183449),(7,40),(32,1581209),(37,972878685320454291),(40,12349530278),(47,12416639129),(50,65288783413198209519075460),(51,8302007711854148853893),(63,14228324376),(85,1753300),(285,180758893067882747121017028625),(607,139652205051993),(1816,5905915929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2755658 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x764033804b00c9 0x44be823b1042 0x2c02883a9042a 0x1594494800500be) (w 0x2405589430672 0x1c12000c007001e 0x250c19c8001097e 0x1c0018007001e)) (q (w 0x1c03f80018082 0x1425f8e30800b 0xc0008007001e 0xe) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h59 h60 h64 h75 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,Z1656,Z2463⟩,⟨⟨Z286,(R Z3971 u43 43),Z286,Z286⟩,(R u21 Z1078 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z509,Z4042,Z509,Z509⟩,(R (R Z1313 u25 25) u58 58),(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨⟨Z770,Z4115,Z770,Z770⟩,Z1530,(R u101 Z2316 101),Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3917 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,Z1752,Z2486⟩,⟨⟨Z336,Z3988,Z336,Z336⟩,(R u85 Z1159 85),(R u101 Z1936 101),Z2802⟩,⟨⟨Z609,(R Z4059 u27 27),Z609,Z609⟩,(R (R Z1390 u75 75) u123 123),Z2156,Z3192⟩,⟨⟨Z787,Z4133,Z787,Z787⟩,Z1549,Z2361,Z3615⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z3933 u51 51),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1017,Z1798,Z2590⟩,⟨⟨(R u65 Z437 65),Z4006,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,(R u101 Z2000 101),Z2858⟩,⟨⟨Z654,Z4077,Z654,Z654⟩,Z1422,(R (R Z2220 u75 75) u123 123),(R Z3258 u123 123)⟩,⟨⟨Z809,Z4155,Z809,Z809⟩,Z1591,Z2379,Z3712⟩⟩,⟨⟨⟨Z180,Z3950,Z180,Z180⟩,Z1037,(R Z1844 u52 52),Z2676⟩,⟨⟨Z491,Z4025,Z491,Z491⟩,Z1231,Z2048,Z2911⟩,⟨⟨Z703,Z4096,Z703,Z703⟩,(R u85 Z1487 85),Z2253,(R Z3312 u124 124)⟩,⟨Z825,Z1634,Z2421,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,Z929,(R u37 (R u1 Z1666 1) 37),Z2470⟩,⟨⟨Z290,Z3975,Z290,Z290⟩,(R u85 Z1105 85),(R u101 Z1892 101),Z2768⟩,⟨⟨Z517,Z4046,Z517,Z517⟩,Z1328,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨Z774,Z4119,Z774,Z774⟩,Z1537,Z2325,Z3509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3921,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,Z1756,Z2541⟩,⟨⟨(R Z349 u69 69),Z3993,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R u101 Z1940 101),Z2837⟩,⟨⟨(R Z614 u75 75),(R (R Z4064 u27 27) u63 63),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1394,Z2164,Z3206⟩,⟨⟨Z791,Z4137,Z791,Z791⟩,Z1553,Z2367,Z3620⟩⟩,⟨⟨⟨Z158,Z3938,Z158,Z158⟩,Z1022,Z1808,Z2624⟩,⟨⟨(R u65 Z450 65),Z4013,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,Z2023,Z2887⟩,⟨⟨(R Z665 u69 69),Z4081,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1428,Z2234,(R Z3263 u123 123)⟩,⟨⟨Z813,Z4163,Z813,Z813⟩,Z1597,Z2386,Z3759⟩⟩,⟨⟨⟨Z184,Z3957,Z184,Z184⟩,Z1041,Z1849,Z2683⟩,⟨⟨Z497,Z4029,Z497,Z497⟩,(R u121 Z1271 121),Z2052,(R u121 Z2934 121)⟩,⟨⟨Z719,(R Z4102 u63 63),Z719,Z719⟩,Z1496,Z2260,Z3321⟩,⟨(R u21 (R u1 Z842 1) 21),Z1640,Z2427,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3905,(R u65 Z31 65),(R u65 Z31 65)⟩,Z933,(R u101 (R u65 Z1703 65) 101),Z2474⟩,⟨⟨(R Z296 u69 69),(R Z3980 u63 63),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1898 101),Z2793⟩,⟨⟨Z588,(R Z4051 u27 27),Z588,Z588⟩,Z1336,Z2130,(R u121 Z3150 121)⟩,⟨⟨Z778,(R Z4124 u43 43),Z778,Z778⟩,Z1541,Z2341,Z3519⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,Z989,Z1760,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z398,(R Z3997 u43 43),Z398,Z398⟩,Z1182,(R u101 Z1986 101),Z2841⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,Z1408,Z2168,Z3210⟩,⟨⟨Z795,Z4143,Z795,Z795⟩,Z1582,Z2371,Z3654⟩⟩,⟨⟨⟨Z172,Z3942,Z172,Z172⟩,Z1028,Z1812,Z2632⟩,⟨⟨Z471,Z4017,Z471,Z471⟩,Z1222,Z2030,Z2897⟩,⟨⟨(R Z670 u69 69),Z4085,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1437,Z2238,Z3298⟩,⟨Z817,Z1603,Z2412,Z3763⟩⟩,⟨⟨⟨Z188,Z3963,Z188,Z188⟩,(R u85 Z1062 85),Z1859,Z2692⟩,⟨⟨Z501,(R Z4034 u27 27),Z501,Z501⟩,Z1282,Z2056,(R u121 Z2942 121)⟩,⟨⟨Z723,Z4106,Z723,Z723⟩,Z1511,(R Z2270 u124 124),Z3333⟩,⟨(R u85 (R u65 Z875 65) 85),Z1644,Z2434,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3910,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,Z1732,Z2482⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,(R u21 Z1140 21),(R u101 Z1932 101),Z2797⟩,⟨⟨Z604,(R (R Z4055 u27 27) u43 43),Z604,Z604⟩,Z1340,(R Z2143 u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z783,(R Z4128 u43 43),Z783,Z783⟩,Z1545,Z2348,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3929,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1013 u52 52),Z1765,Z2583⟩,⟨⟨Z403,Z4001,Z403,Z403⟩,Z1200,(R u101 Z1996 101),Z2851⟩,⟨⟨Z647,(R Z4072 u51 51),Z647,Z647⟩,(R u60 Z1412 60),Z2201,Z3251⟩,⟨⟨Z805,(R Z4149 u51 51),Z805,Z805⟩,Z1586,Z2375,Z3665⟩⟩,⟨⟨⟨Z176,Z3946,Z176,Z176⟩,Z1033,Z1818,(R Z2644 u123 123)⟩,⟨⟨Z478,Z4021,Z478,Z478⟩,Z1226,Z2044,Z2907⟩,⟨⟨Z691,(R Z4089 u51 51),Z691,Z691⟩,(R u85 Z1475 85),(R u60 Z2242 60),Z3305⟩,⟨Z821,(R Z1629 u64 64),Z2416,Z3780⟩⟩,⟨⟨⟨Z192,Z3967,Z192,Z192⟩,(R u85 Z1068 85),Z1867,(R Z2698 u124 124)⟩,⟨⟨Z505,Z4038,Z505,Z505⟩,Z1302,Z2060,(R u121 Z2977 121)⟩,⟨⟨Z753,Z4110,Z753,Z753⟩,Z1516,(R u101 Z2307 101),Z3399⟩,⟨Z921,Z1649,(R Z2458 u64 64),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,Z1657,Z2465⟩,⟨⟨Z287,Z3972,Z287,Z287⟩,(R u21 Z1080 21),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z510,(R Z4043 u51 51),Z510,Z510⟩,(R Z1314 u58 58),(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨⟨(R Z771 u75 75),Z4116,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1532,(R u101 Z2317 101),Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3918,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,Z1753,Z2487⟩,⟨⟨Z343,Z3990,Z343,Z343⟩,(R u85 Z1166 85),(R u101 Z1937 101),Z2803⟩,⟨⟨Z610,(R Z4060 u27 27),Z610,Z610⟩,(R (R Z1391 u75 75) u123 123),Z2158,Z3193⟩,⟨⟨Z788,(R Z4134 u51 51),Z788,Z788⟩,Z1550,Z2362,Z3616⟩⟩,⟨⟨⟨Z141,Z3934,Z141,Z141⟩,Z1018,Z1799,Z2591⟩,⟨⟨(R u65 Z440 65),Z4008,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,Z2011,Z2859⟩,⟨⟨Z657,(R Z4078 u63 63),Z657,Z657⟩,Z1423,(R (R Z2221 u75 75) u123 123),(R Z3259 u123 123)⟩,⟨⟨Z810,Z4159,Z810,Z810⟩,Z1592,Z2380,Z3713⟩⟩,⟨⟨⟨Z181,(R Z3951 u43 43),Z181,Z181⟩,Z1038,Z1846,Z2677⟩,⟨⟨Z492,Z4026,Z492,Z492⟩,Z1232,Z2049,(R u121 Z2931 121)⟩,⟨⟨Z706,Z4099,Z706,Z706⟩,(R u85 Z1488 85),Z2254,(R Z3313 u124 124)⟩,⟨Z827,Z1635,Z2424,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3902 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,Z930,(R u37 (R u1 Z1672 1) 37),Z2471⟩,⟨⟨Z291,Z3976,Z291,Z291⟩,(R u85 Z1106 85),(R u101 Z1894 101),Z2790⟩,⟨⟨Z565,Z4048,Z565,Z565⟩,Z1330,(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨(R Z775 u75 75),Z4120,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1538,Z2329,Z3510⟩⟩,⟨⟨⟨Z87,Z3922,Z87,Z87⟩,Z983,Z1757,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z350 u69 69),Z3994,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1941 101),Z2838⟩,⟨⟨(R Z615 u75 75),Z4065,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1405,Z2165,Z3207⟩,⟨⟨Z792,Z4139,Z792,Z792⟩,Z1556,Z2368,Z3644⟩⟩,⟨⟨⟨Z159,(R Z3939 u63 63),Z159,Z159⟩,Z1023,Z1809,Z2626⟩,⟨⟨(R Z455 u75 75),Z4014,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1219,Z2025,Z2888⟩,⟨⟨(R Z666 u69 69),Z4082,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1431,(R u60 Z2235 60),Z3292⟩,⟨⟨Z814,(R Z4164 u63 63),Z814,Z814⟩,Z1598,Z2391,Z3760⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,(R u21 (R Z1059 u5 5) 21),Z1851,Z2685⟩,⟨⟨Z498,Z4030,Z498,Z498⟩,(R u121 Z1274 121),Z2053,(R u121 Z2939 121)⟩,⟨⟨Z720,Z4103,Z720,Z720⟩,Z1500,Z2262,Z3322⟩,⟨(R u85 (R u65 Z862 65) 85),Z1641,Z2428,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3906,(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,(R u101 (R u65 Z1704 65) 101),Z2475⟩,⟨⟨(R Z297 u69 69),Z3981,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1901 101),Z2794⟩,⟨⟨Z589,(R Z4052 u27 27),Z589,Z589⟩,Z1337,(R (R Z2138 u41 41) u58 58),Z3155⟩,⟨⟨Z779,(R Z4125 u43 43),Z779,Z779⟩,Z1542,Z2342,Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3926,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1000,Z1761,Z2568⟩,⟨⟨Z400,(R Z3998 u43 43),Z400,Z400⟩,Z1187,(R u101 Z1987 101),Z2842⟩,⟨⟨Z621,(R Z4069 u43 43),Z621,Z621⟩,(R u60 Z1409 60),Z2169,Z3245⟩,⟨⟨Z796,Z4144,Z796,Z796⟩,Z1583,Z2372,Z3656⟩⟩,⟨⟨⟨Z173,Z3943,Z173,Z173⟩,Z1029,Z1813,Z2639⟩,⟨⟨Z472,(R Z4018 u27 27),Z472,Z472⟩,Z1223,Z2031,Z2903⟩,⟨⟨Z671,Z4086,Z671,Z671⟩,(R Z1442 u124 124),(R u60 Z2239 60),Z3299⟩,⟨Z818,Z1605,Z2413,Z3764⟩⟩,⟨⟨⟨Z189,Z3964,Z189,Z189⟩,(R u85 Z1064 85),Z1860,(R Z2694 u124 124)⟩,⟨⟨Z502,Z4035,Z502,Z502⟩,Z1288,Z2057,(R u121 Z2943 121)⟩,⟨⟨Z724,(R Z4107 u51 51),Z724,Z724⟩,Z1512,(R Z2273 u124 124),Z3337⟩,⟨Z883,Z1646,Z2435,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3911 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,Z1749,Z2483⟩,⟨⟨Z332,(R Z3985 u27 27),Z332,Z332⟩,(R u85 Z1156 85),(R u101 Z1933 101),Z2798⟩,⟨⟨Z605,(R Z4056 u27 27),Z605,Z605⟩,Z1369,Z2147,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z784,(R Z4129 u43 43),Z784,Z784⟩,Z1546,Z2356,Z3568⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3930 u43 43),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u52 52),(R (R Z1791 u43 43) u51 51),Z2586⟩,⟨⟨Z404,Z4002,Z404,Z404⟩,Z1201,(R u101 Z1997 101),Z2852⟩,⟨⟨Z648,Z4073,Z648,Z648⟩,(R u60 Z1413 60),Z2207,Z3252⟩,⟨⟨Z806,(R Z4150 u51 51),Z806,Z806⟩,Z1587,Z2376,Z3668⟩⟩,⟨⟨⟨Z177,Z3947,Z177,Z177⟩,Z1034,(R Z1839 u52 52),(R Z2645 u123 123)⟩,⟨⟨Z486,Z4022,Z486,Z486⟩,Z1227,Z2045,Z2908⟩,⟨⟨Z694,(R Z4090 u51 51),Z694,Z694⟩,(R u85 Z1478 85),(R u60 Z2243 60),Z3306⟩,⟨Z822,(R Z1631 u64 64),Z2417,Z3782⟩⟩,⟨⟨⟨Z193,Z3968,Z193,Z193⟩,(R u85 Z1069 85),Z1868,(R Z2699 u124 124)⟩,⟨⟨Z506,Z4039,Z506,Z506⟩,(R (R Z1310 u25 25) u58 58),Z2061,(R u121 Z2978 121)⟩,⟨⟨Z754,Z4112,Z754,Z754⟩,Z1519,(R u101 Z2310 101),Z3433⟩,⟨Z922,Z1653,(R Z2459 u64 64),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3899,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,Z1658,Z2467⟩,⟨⟨Z288,Z3973,Z288,Z288⟩,(R u85 Z1103 85),(R u101 Z1890 101),Z2753⟩,⟨⟨Z511,Z4044,Z511,Z511⟩,Z1325,(R u121 Z2100 121),(R (R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R Z772 u75 75),(R Z4117 u51 51),(R Z772 u75 75),(R Z772 u75 75)⟩,Z1533,(R u101 Z2320 101),Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,Z979,Z1754,(R u121 Z2516 121)⟩,⟨⟨Z344,Z3991,Z344,Z344⟩,(R u85 Z1167 85),(R u101 Z1938 101),Z2804⟩,⟨⟨(R Z612 u75 75),(R Z4061 u27 27),(R Z612 u75 75),(R Z612 u75 75)⟩,(R (R Z1392 u75 75) u123 123),Z2160,Z3200⟩,⟨⟨Z789,Z4135,Z789,Z789⟩,Z1551,Z2365,Z3617⟩⟩,⟨⟨⟨Z149,Z3935,Z149,Z149⟩,Z1019,Z1800,Z2592⟩,⟨⟨(R u65 Z441 65),Z4009,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,Z2017,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z660,Z4079,Z660,Z660⟩,Z1425,(R (R Z2222 u75 75) u123 123),(R Z3260 u123 123)⟩,⟨⟨Z811,(R Z4160 u63 63),Z811,Z811⟩,Z1595,Z2381,Z3715⟩⟩,⟨⟨⟨Z182,Z3952,Z182,Z182⟩,Z1039,Z1847,Z2679⟩,⟨⟨Z495,(R Z4027 u51 51),Z495,Z495⟩,(R u121 Z1265 121),Z2050,(R u121 Z2932 121)⟩,⟨⟨Z715,Z4100,Z715,Z715⟩,(R u85 Z1490 85),Z2256,(R Z3315 u124 124)⟩,⟨Z830,Z1636,Z2425,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R u65 Z26 65),(R u65 Z26 65)⟩,Z931,(R u101 (R u65 Z1692 65) 101),Z2472⟩,⟨⟨Z292,Z3977,Z292,Z292⟩,(R u85 Z1107 85),(R u101 Z1895 101),Z2791⟩,⟨⟨Z577,(R Z4049 u63 63),Z577,Z577⟩,Z1331,Z2112,(R u121 Z3143 121)⟩,⟨⟨(R Z776 u75 75),Z4122,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1539,Z2332,Z3512⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z985,Z1758,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z352 u69 69),Z3995,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1171 85),Z1957,Z2839⟩,⟨⟨(R Z616 u75 75),Z4066,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1406,Z2166,Z3208⟩,⟨⟨Z793,(R Z4140 u63 63),Z793,Z793⟩,Z1561,Z2369,Z3645⟩⟩,⟨⟨⟨Z160,Z3940,Z160,Z160⟩,Z1026,Z1810,Z2627⟩,⟨⟨Z459,(R Z4015 u63 63),Z459,Z459⟩,Z1220,Z2028,Z2889⟩,⟨⟨(R Z668 u69 69),(R Z4083 u43 43),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1432,Z2236,Z3293⟩,⟨⟨Z815,(R Z4167 u63 63),Z815,Z815⟩,Z1599,Z2409,Z3761⟩⟩,⟨⟨⟨Z186,(R Z3960 u63 63),Z186,Z186⟩,(R u85 Z1060 85),Z1854,Z2686⟩,⟨⟨Z499,Z4032,Z499,Z499⟩,(R u121 Z1277 121),Z2054,(R u121 Z2940 121)⟩,⟨⟨Z721,(R Z4104 u43 43),Z721,Z721⟩,Z1501,Z2264,Z3325⟩,⟨(R u85 (R u65 Z868 65) 85),Z1642,Z2430,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3908 u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,Z1712,Z2478⟩,⟨⟨(R Z298 u69 69),Z3982,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨Z590,(R Z4053 u27 27),Z590,Z590⟩,Z1338,(R (R Z2140 u41 41) u58 58),Z3158⟩,⟨⟨Z780,(R (R Z4126 u43 43) u51 51),Z780,Z780⟩,Z1543,Z2343,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3927,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1003,Z1762,Z2573⟩,⟨⟨Z401,Z3999,Z401,Z401⟩,Z1197,(R u101 Z1988 101),Z2849⟩,⟨⟨Z622,Z4070,Z622,Z622⟩,(R u60 Z1410 60),Z2197,Z3246⟩,⟨⟨Z797,(R Z4147 u63 63),Z797,Z797⟩,Z1584,Z2373,Z3658⟩⟩,⟨⟨⟨Z174,Z3944,Z174,Z174⟩,Z1030,Z1814,(R Z2641 u123 123)⟩,⟨⟨Z474,Z4019,Z474,Z474⟩,Z1224,Z2042,Z2905⟩,⟨⟨Z688,Z4087,Z688,Z688⟩,(R Z1445 u124 124),(R u60 Z2240 60),Z3300⟩,⟨Z819,Z1606,Z2414,Z3776⟩⟩,⟨⟨⟨Z190,(R Z3965 u27 27),Z190,Z190⟩,(R u85 Z1065 85),Z1865,(R Z2695 u124 124)⟩,⟨⟨Z503,Z4036,Z503,Z503⟩,Z1299,Z2058,(R u121 Z2944 121)⟩,⟨⟨Z747,Z4108,Z747,Z747⟩,Z1513,(R Z2275 u124 124),Z3339⟩,⟨Z898,Z1647,Z2446,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,Z1750,Z2484⟩,⟨⟨Z334,(R Z3986 u27 27),Z334,Z334⟩,(R u85 Z1157 85),(R u101 Z1934 101),Z2799⟩,⟨⟨Z606,(R Z4057 u27 27),Z606,Z606⟩,Z1372,Z2152,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z785,(R Z4131 u43 43),Z785,Z785⟩,Z1547,Z2358,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1015 u52 52),Z1796,Z2588⟩,⟨⟨Z405,(R Z4003 u51 51),Z405,Z405⟩,Z1202,(R u101 Z1998 101),Z2855⟩,⟨⟨Z650,Z4074,Z650,Z650⟩,(R u60 Z1414 60),(R Z2217 u123 123),Z3253⟩,⟨⟨Z807,(R Z4152 u51 51),Z807,Z807⟩,Z1588,Z2377,Z3708⟩⟩,⟨⟨⟨Z178,Z3948,Z178,Z178⟩,Z1035,(R Z1842 u52 52),(R Z2646 u123 123)⟩,⟨⟨Z488,Z4023,Z488,Z488⟩,Z1229,Z2046,Z2909⟩,⟨⟨Z698,Z4092,Z698,Z698⟩,(R u85 Z1481 85),Z2250,Z3310⟩,⟨Z823,(R Z1632 u64 64),Z2418,Z3783⟩⟩,⟨⟨⟨Z284,Z3969,Z284,Z284⟩,(R u85 (R Z1075 u69 69) 85),Z1869,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z507,(R Z4040 u43 43),Z507,Z507⟩,(R (R Z1311 u25 25) u58 58),Z2062,(R u121 Z2979 121)⟩,⟨⟨Z760,(R Z4113 u63 63),Z760,Z760⟩,Z1527,(R u101 Z2311 101),Z3434⟩,⟨Z923,Z1654,(R Z2460 u64 64),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3900,(R u65 Z22 65),(R u65 Z22 65)⟩,Z928,Z1659,Z2468⟩,⟨⟨Z289,(R Z3974 u51 51),Z289,Z289⟩,(R u85 Z1104 85),(R u101 Z1891 101),Z2764⟩,⟨⟨Z513,Z4045,Z513,Z513⟩,Z1326,(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨(R Z773 u75 75),Z4118,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1536,(R u101 Z2322 101),Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,Z1755,Z2537⟩,⟨⟨Z345,Z3992,Z345,Z345⟩,(R u85 Z1168 85),(R u101 Z1939 101),Z2806⟩,⟨⟨(R Z613 u75 75),(R Z4063 u27 27),(R Z613 u75 75),(R Z613 u75 75)⟩,(R (R Z1393 u75 75) u123 123),Z2163,Z3205⟩,⟨⟨Z790,Z4136,Z790,Z790⟩,Z1552,Z2366,Z3619⟩⟩,⟨⟨⟨Z155,Z3936,Z155,Z155⟩,Z1021,Z1801,Z2593⟩,⟨⟨(R u65 Z449 65),Z4010,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,Z2019,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z663,Z4080,Z663,Z663⟩,Z1426,Z2223,(R Z3262 u123 123)⟩,⟨⟨Z812,(R Z4161 u63 63),Z812,Z812⟩,Z1596,Z2382,Z3756⟩⟩,⟨⟨⟨Z183,(R Z3954 u51 51),Z183,Z183⟩,Z1040,Z1848,Z2680⟩,⟨⟨Z496,Z4028,Z496,Z496⟩,(R u121 Z1268 121),Z2051,(R u121 Z2933 121)⟩,⟨⟨Z718,(R Z4101 u63 63),Z718,Z718⟩,(R u85 Z1493 85),Z2258,(R Z3316 u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1638,Z2426,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,Z932,(R u101 (R u65 Z1698 65) 101),Z2473⟩,⟨⟨(R Z294 u69 69),Z3979,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1896 101),Z2792⟩,⟨⟨Z579,(R Z4050 u27 27),Z579,Z579⟩,Z1335,Z2117,(R u121 Z3144 121)⟩,⟨⟨Z777,(R Z4123 u63 63),Z777,Z777⟩,Z1540,Z2335,Z3515⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3924 u27 27),(R u1 Z91 1),(R u1 Z91 1)⟩,Z988,Z1759,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z379,Z3996,Z379,Z379⟩,Z1180,(R u101 Z1985 101),Z2840⟩,⟨⟨Z617,Z4067,Z617,Z617⟩,(R u60 Z1407 60),Z2167,Z3209⟩,⟨⟨Z794,(R Z4141 u51 51),Z794,Z794⟩,Z1580,Z2370,Z3653⟩⟩,⟨⟨⟨Z161,Z3941,Z161,Z161⟩,Z1027,Z1811,Z2630⟩,⟨⟨Z463,(R Z4016 u63 63),Z463,Z463⟩,Z1221,Z2029,Z2893⟩,⟨⟨(R Z669 u69 69),(R Z4084 u43 43),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1434,(R u60 Z2237 60),Z3294⟩,⟨Z816,Z1600,Z2411,Z3762⟩⟩,⟨⟨⟨Z187,Z3962,Z187,Z187⟩,(R u85 Z1061 85),Z1855,Z2689⟩,⟨⟨Z500,(R Z4033 u63 63),Z500,Z500⟩,(R u121 Z1280 121),Z2055,(R u121 Z2941 121)⟩,⟨⟨Z722,Z4105,Z722,Z722⟩,Z1504,Z2267,Z3331⟩,⟨(R u85 (R u65 Z873 65) 85),Z1643,Z2432,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z962 u27 27) u51 51),Z1726,Z2480⟩,⟨⟨Z308,Z3983,Z308,Z308⟩,Z1128,Z1905,Z2796⟩,⟨⟨Z591,(R Z4054 u27 27),Z591,Z591⟩,Z1339,(R (R Z2141 u41 41) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z781,(R Z4127 u43 43),Z781,Z781⟩,Z1544,Z2345,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3928,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1011 u52 52),Z1763,Z2574⟩,⟨⟨Z402,Z4000,Z402,Z402⟩,Z1199,(R u101 Z1995 101),Z2850⟩,⟨⟨Z645,Z4071,Z645,Z645⟩,Z1411,Z2198,Z3247⟩,⟨⟨Z804,(R Z4148 u51 51),Z804,Z804⟩,Z1585,Z2374,Z3663⟩⟩,⟨⟨⟨Z175,(R Z3945 u27 27),Z175,Z175⟩,Z1031,Z1817,(R Z2642 u123 123)⟩,⟨⟨Z475,Z4020,Z475,Z475⟩,Z1225,Z2043,Z2906⟩,⟨⟨Z689,Z4088,Z689,Z689⟩,(R Z1446 u124 124),Z2241,Z3304⟩,⟨Z820,(R Z1628 u64 64),Z2415,Z3778⟩⟩,⟨⟨⟨Z191,Z3966,Z191,Z191⟩,(R u85 Z1066 85),Z1866,(R Z2697 u124 124)⟩,⟨⟨Z504,Z4037,Z504,Z504⟩,Z1300,Z2059,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z748,Z4109,Z748,Z748⟩,Z1515,(R u101 Z2304 101),Z3395⟩,⟨Z920,Z1648,(R Z2456 u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,Z1751,Z2485⟩,⟨⟨Z335,Z3987,Z335,Z335⟩,(R u85 Z1158 85),(R u101 Z1935 101),Z2801⟩,⟨⟨Z608,(R (R Z4058 u27 27) u51 51),Z608,Z608⟩,(R Z1389 u123 123),Z2154,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z786,(R (R Z4132 u43 43) u63 63),Z786,Z786⟩,Z1548,Z2359,Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1016,Z1797,Z2589⟩,⟨⟨Z406,(R Z4004 u51 51),Z406,Z406⟩,Z1213,(R u101 Z1999 101),Z2856⟩,⟨⟨Z651,Z4075,Z651,Z651⟩,Z1421,(R (R Z2219 u75 75) u123 123),Z3257⟩,⟨⟨Z808,(R (R Z4153 u51 51) u63 63),Z808,Z808⟩,Z1589,Z2378,Z3710⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,Z1036,(R Z1843 u52 52),Z2674⟩,⟨⟨Z489,(R Z4024 u43 43),Z489,Z489⟩,Z1230,Z2047,Z2910⟩,⟨⟨Z700,Z4094,Z700,Z700⟩,(R u85 Z1482 85),Z2251,(R Z3311 u124 124)⟩,⟨Z824,Z1633,Z2420,Z3827⟩⟩,⟨⟨⟨Z285,Z3970,Z285,Z285⟩,Z1076,Z1870,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z508,Z4041,Z508,Z508⟩,(R (R Z1312 u25 25) u58 58),Z2063,(R u121 Z2980 121)⟩,⟨⟨Z765,(R Z4114 u43 43),Z765,Z765⟩,Z1529,(R u101 Z2313 101),Z3436⟩,⟨Z924,Z1655,(R Z2461 u64 64),Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
