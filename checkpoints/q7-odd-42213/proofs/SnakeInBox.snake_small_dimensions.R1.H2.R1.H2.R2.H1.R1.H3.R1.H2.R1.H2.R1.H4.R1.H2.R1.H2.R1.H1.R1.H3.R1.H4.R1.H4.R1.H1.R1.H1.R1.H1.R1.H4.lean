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
private def s2755658 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12886237248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 12101460473106039095364) (lf 68727060930605)) (node (node (lf 112710479126669) (lf 13087801408) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783057) (lf 114912724066449) (lf 16980549813)) (node (node (lf 14429905043) (lf 2080998) (lf 14429905043) (lf 14429905043)) (lf 106115288719513) (lf 14832853203) (lf 3490073)) (node (lf 35736342749201) (lf 140200551833759) (lf 123710025212065) (lf 116557896908816))) (node (node (node (lf 11074117765) (lf 16107462768) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 140203907735783)) (node (node (lf 7674638247921714299016) (lf 15033983072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320592) (lf 14295916691) (lf 208915598639164)) (node (lf 84628054252200188107194376) (lf 9224227824150620029082) (lf 139103053766869) (lf 3473729)) (node (lf 123705863954577) (lf 106115557171361) (lf 1876069) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 131952670539816) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 14027432077) (lf 1657386792662171696)) (node (node (lf 46732801187861) (lf 17047289928) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608667668) (lf 9002984002601856041108) (lf 141304358887615)) (node (lf 981871590655615122) (lf 106115557138605) (lf 9298167940976811278492) (lf 3440993)) (node (lf 319523) (lf 55531042054213) (lf 131407277777123) (lf 12215091228))) (node (node (node (lf 92919001325701) (lf 138550545711156) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 16040714383) (lf 9445818464107209818288)) (node (node (lf 6641530511650192507012) (lf 16913186940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552530086) (lf 53332287234073) (lf 141304224555201)) (node (lf 8117414157133615890572) (lf 1564735) (lf 122610245099679) (lf 3219847)) (node (lf 125906229436549) (lf 1630279) (lf 128108608430249) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 13423108168) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 119310502125765) (lf 139104396091597)) (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 97318390276241) (lf 132506252353737) (lf 729145)) (node (node (lf 14429905031) (lf 2081003) (lf 14429905031) (lf 14429905031)) (lf 101716973658265) (lf 14698569883) (lf 3408169)) (node (lf 35736342732825) (lf 11806208975238779568176) (lf 141302345474265) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 1794253) (lf 140203907735727)) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (lf 12550840499) (lf 8043744303020015894674) (lf 139105067180221)) (node (lf 12416393353) (lf 35738221977645) (lf 139103322218709) (lf 3408201)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 1603340847750348836) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 105565196386356) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 15906611405) (lf 132507192107217)) (node (node (lf 117108525670547) (lf 15436775508) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 14967054551) (lf 1153061709118554302)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 53332690034719) (lf 3391845)) (node (lf 1859747) (lf 125908377215173) (lf 128108608413863) (lf 116558702215196))) (node (node (node (lf 110511187435657) (lf 1597622) (lf 110511187435657) (lf 110511187435657)) (lf 16040452239) (lf 62128917192781) (lf 2007267)) (node (node (lf 7822230220957683957892) (lf 15033262176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362543157) (lf 119311441764553) (lf 1157564759124213952)) (node (lf 12819112095) (lf 106115691405471) (lf 140202699579551) (lf 3473789)) (node (lf 8412526037914533249156) (lf 113812943986823) (lf 132506789159081) (lf 15436333086)))) (node (node (node (node (lf 1335443) (lf 1753251) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 128107668906183) (lf 139104127590573)) (node (node (lf 113810124972175) (lf 15772155968) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 8855446076609906966728) (lf 16980598971)) (node (lf 1253401) (lf 12819341499) (lf 68725987057749) (lf 3309867)) (node (lf 53330676293661) (lf 106115691421881) (lf 9445746397716005191888) (lf 86871619387416))) (node (node (node (lf 1122439) (lf 109962437656616) (lf 1122439) (lf 1122439)) (lf 1417379) (lf 1925327) (lf 131407143362735)) (node (node (lf 1728659) (lf 14362935368) (lf 1728659) (lf 1728659)) (lf 12550824083) (lf 1531272257522401300) (lf 9445872513900345131196)) (node (lf 32437673631771) (lf 68723839311901) (lf 139103322218653) (lf 3293515)) (node (lf 106113677861009) (lf 9445602264933327044768) (lf 130307766132933) (lf 15771828248))) (node (node (node (lf 92918464454791) (lf 116560312827956) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 14027448519) (lf 132507057856721)) (node (node (lf 117108525703317) (lf 138552693194836) (lf 117108525703317) (lf 117108525703317)) (lf 9002839869819446395028) (lf 1777753) (lf 141304359002353)) (node (lf 121508719730843) (lf 139100905971869) (lf 123710025195679) (lf 3539301)) (node (lf 95119098552453) (lf 117111747289221) (lf 1044962122311188646) (lf 131951865233436))) (node (node (node (lf 7379382255801213173892) (lf 15033876576) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446957) (lf 62128917192721) (lf 2056403)) (node (node (lf 14429659283) (lf 17047486560) (lf 14429659283) (lf 14429659283)) (lf 35737953443865) (lf 119311441666201) (lf 3416479)) (node (lf 1318945) (lf 140200686117047) (lf 9371950412022486253726) (lf 85771570872336)) (node (lf 100617059377319) (lf 127008023109831) (lf 1080992019110232232) (lf 17046945822)))) (node (node (node (node (lf 10000343173) (lf 1884195) (lf 10000343173) (lf 10000343173)) (lf 128105521160357) (lf 7969930299079227113608) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 13423370312) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607889) (lf 8855446076609906933904) (lf 9372081034554964132026)) (node (lf 10330428900450345582600) (lf 12819325083) (lf 68725718556701) (lf 3506485)) (node (lf 53330676293649) (lf 106115691389089) (lf 9445746397715736690848) (lf 98966247473176))) (node (node (node (lf 11208351879) (lf 125355600674856) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 1679437) (lf 9372026984762365821102)) (node (node (lf 29139004497941) (lf 13422649416) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286613) (lf 121510330671253) (lf 9445872510601273245884)) (node (lf 120407060603027) (lf 139101174472891) (lf 139103053652125) (lf 3490133)) (node (lf 7084274890716363292816) (lf 1630403) (lf 8707908163813707907236) (lf 86871887822876))) (node (node (node (lf 110512261111943) (lf 15436513332) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 14966972615) (lf 141303419117745)) (node (node (lf 99516339626117) (lf 1884374) (lf 99516339626117) (lf 99516339626117)) (lf 12416639143) (lf 5973385289) (lf 141304358904001)) (node (lf 8117288054694580748428) (lf 9298023808194401697948) (lf 140202833862863) (lf 3482023)) (node (lf 125905424130181) (lf 7822338331541218279556) (lf 128108608659657) (lf 92369580261406))) (node (node (node (lf 86321394720901) (lf 1925302) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446929) (lf 132506252353743) (lf 1728691)) (node (node (lf 12282175623) (lf 1884267) (lf 12282175623) (lf 12282175623)) (lf 106115288719541) (lf 123709622395033) (lf 3457297)) (node (lf 53328528793629) (lf 140200551866551) (lf 12986944728738332016672) (lf 12214992912)) (node (lf 127005875314855) (lf 8486430125394151096454) (lf 1925347) (lf 12080930868))))) (node (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 12101460473106039095304) (lf 139104396091621)) (node (node (lf 95118293049477) (lf 109964048269376) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607919) (lf 132506252353741) (lf 16443547861)) (node (node (lf 12282224775) (lf 16108052592) (lf 12282224775) (lf 12282224775)) (lf 101717107875993) (lf 16846135515) (lf 3522841)) (node (lf 53328528793617) (lf 140200551768223) (lf 123710025179297) (lf 14362476560))) (node (node (node (lf 13221601413) (lf 16912769148) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 132507192058063)) (node (node (lf 7674638256168252850312) (lf 15302418532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497287824) (lf 14698602707) (lf 1711436585126035516)) (node (lf 10805780629) (lf 1548349) (lf 121510733455517) (lf 3522881)) (node (lf 123708011454623) (lf 106115557105825) (lf 195720318328900) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 138549740404776) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 14832738501) (lf 1657386792661942320)) (node (node (lf 99516071190675) (lf 14363033684) (lf 99516071190675) (lf 99516071190675)) (lf 103915996995749) (lf 9003002017000365523092) (lf 140204578693311)) (node (lf 981886983952621714) (lf 106115557138589) (lf 9298154428528259072156) (lf 3473761)) (node (lf 1351843) (lf 117111747322053) (lf 128108608643239) (lf 105563585773596))) (node (node (node (lf 110511187370117) (lf 17047126068) (lf 110511187370117) (lf 110511187370117)) (lf 11745419407) (lf 8781650092566125265038) (lf 9445818464106941382832)) (node (node (lf 7822122132367603810436) (lf 2080982) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1515577) (lf 6510288921) (lf 141303419248833)) (node (lf 1302559) (lf 35738356244511) (lf 140202699612319) (lf 3391869)) (node (lf 6641602578041397330052) (lf 1468216364241534982) (lf 132506789388489) (lf 109961766567966)))) (node (node (node (node (lf 1204359) (lf 14227767331) (lf 1204359) (lf 1204359)) (lf 10920724719606218145828) (lf 110514274869385) (lf 139104396091565)) (node (node (lf 918828891648401540) (lf 125357211287616) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 123709085524113) (lf 720952)) (node (node (lf 819742003801768070) (lf 138554572243056) (lf 819742003801768070) (lf 819742003801768070)) (lf 106115288604825) (lf 9224371956933029675162) (lf 3424553)) (node (lf 53328528777241) (lf 11806208975238779568160) (lf 123709890961569) (lf 138548129792016))) (node (node (node (lf 7231862348606289805445) (lf 12215189544) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034107016) (lf 1925325) (lf 132507191861423)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 1744981) (lf 141304224522429)) (node (lf 14563877001) (lf 35738221977629) (lf 123709890928797) (lf 3424585)) (node (lf 106113677893777) (lf 9445602264933595545776) (lf 130307766132963) (lf 125354526933016))) (node (node (node (lf 40133852274697) (lf 12080144436) (lf 40133852274697) (lf 40133852274697)) (lf 12684992677) (lf 14832738445) (lf 132507192107185)) (node (node (lf 117110136283283) (lf 14227955796) (lf 117110136283283) (lf 117110136283283)) (lf 6936804533563976614036) (lf 14564384967) (lf 1153061709118423230)) (node (lf 88521223397525) (lf 139101174472861) (lf 53332689936415) (lf 3424613)) (node (lf 1351717) (lf 117111478853765) (lf 131407143297191) (lf 14362574876))) (node (node (node (lf 110512261177481) (lf 13423263816) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715618958) (lf 62128917192777) (lf 2007251)) (node (node (lf 7822230220957885309060) (lf 15772418144) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339638497305) (lf 119311441764505) (lf 1157563658807279808)) (node (lf 14966595743) (lf 140200686117051) (lf 140202699514015) (lf 3506557)) (node (lf 8412526040113556504708) (lf 127008023060679) (lf 1080992019110461640) (lf 15771877406)))) (node (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 128106595147913) (lf 130307497500845)) (node (node (lf 113811198713999) (lf 131954281152576) (lf 113811198713999) (lf 113811198713999)) (lf 106114751733905) (lf 8265082710607389065360) (lf 17114816731)) (node (lf 31338296188949) (lf 12685107379) (lf 53332555767837) (lf 3391797)) (node (lf 35736342700049) (lf 106115691421873) (lf 8302034753247350751392) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 116559507521576) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 1794243) (lf 140203773255855)) (node (node (lf 12013756563) (lf 123158724870216) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 12544200349672429617172) (lf 9445872513900345000124)) (node (lf 50029859676187) (lf 68723570810909) (lf 139103053717709) (lf 3391829)) (node (lf 123705863905425) (lf 9445602263833815416992) (lf 128108474179749) (lf 131951596797976))) (node (node (node (lf 110510650499207) (lf 14362771508) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 14966989007) (lf 141303419347121)) (node (node (lf 99516071190661) (lf 17047388244) (lf 99516071190661) (lf 99516071190661)) (lf 9002857884217955877012) (lf 53332287332425) (lf 141304359002337)) (node (lf 121506840682645) (lf 139100905906333) (lf 123710025162959) (lf 3408241)) (node (lf 125905692598437) (lf 125907840311429) (lf 1071984270166769830) (lf 138548935098396))) (node (node (node (lf 7379454313395251101828) (lf 15302312036) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416572945) (lf 123709085573321) (lf 2056371)) (node (node (lf 10671562887) (lf 15436906596) (lf 10671562887) (lf 10671562887)) (lf 4362543145) (lf 123709622493385) (lf 3449251)) (node (lf 18144022470681) (lf 106115691307167) (lf 1843297) (lf 86871082516496)) (node (lf 96218610196615) (lf 127007486173319) (lf 1080992018976014504) (lf 11274616867)))) (node (node (node (node (lf 11074084997) (lf 1884323) (lf 11074084997) (lf 11074084997)) (lf 128105521225897) (lf 8560226109437932765320) (lf 9298240007368015970476)) (node (node (lf 82209907429036952849055752) (lf 14228676692) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7084346957107568115856) (lf 8855446076609772716176) (lf 2072701)) (node (lf 10330573015638421438472) (lf 16845889723) (lf 123709890978005) (lf 3522869)) (node (lf 88521357631633) (lf 106115691323553) (lf 9445746396616225063072) (lf 12215058456))) (node (node (node (lf 13355835527) (lf 15436415016) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 46731190542357) (lf 15772221512) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674337476644) (lf 9003002018649834406084) (lf 141304358985967)) (node (lf 120409073885339) (lf 103916399665309) (lf 9298167940976811344076) (lf 3539285)) (node (lf 8264866511433774596240) (lf 1728707) (lf 9003056068993060733092) (lf 10940022812))) (node (node (node (lf 84122371432581) (lf 12080472116) (lf 84122371432581) (lf 84122371432581)) (lf 12819243183) (lf 16040714439) (lf 9445818464107210014928)) (node (node (lf 117108525670533) (lf 1753195) (lf 117108525670533) (lf 117108525670533)) (lf 12819292339) (lf 48933972287513) (lf 141304358772929)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 123710025097375) (lf 3539313)) (node (lf 99517413499013) (lf 8412634141899923931268) (lf 128108608659625) (lf 98966650126366))) (node (node (node (lf 95117487743109) (lf 16107618416) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 123709085573265) (lf 1126034062429536434)) (node (node (lf 14429659271) (lf 1925350) (lf 14429659271) (lf 14429659271)) (lf 101717107974313) (lf 977398781112287384) (lf 3408153)) (node (lf 18144022437905) (lf 140200551866527) (lf 12986944727638820388896) (lf 105562780467216)) (node (lf 127004935774343) (lf 8486466154191170060422) (lf 2056427) (lf 1490979))))) (node (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 12101460473106039078920) (lf 132507057823949)) (node (node (lf 112710479093893) (lf 116561118134336) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849681) (lf 123709085556881) (lf 16443547829)) (node (node (lf 14429708423) (lf 16913358972) (lf 14429708423) (lf 14429708423)) (lf 106115288703145) (lf 14832853147) (lf 3490077)) (node (lf 53330676293663) (lf 7084410014100092207262) (lf 123710025113761) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 2080803) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 1695949) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 1884355) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827363070096) (lf 14430134419) (lf 1711436585126035516)) (node (lf 10805780617) (lf 35738222026805) (lf 139103053766813) (lf 3547567)) (node (lf 88521223381137) (lf 141300197728433) (lf 195720318328868) (lf 116558433779736))) (node (node (node (lf 22541666164743) (lf 17047027752) (lf 22541666164743) (lf 22541666164743)) (lf 11879686309) (lf 15906480325) (lf 1657386792527724592)) (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447589) (lf 9003002018649834291348) (lf 140203773386943)) (node (lf 1286173) (lf 139101174472885) (lf 9298167940976408625308) (lf 3514795)) (node (lf 1368227) (lf 125907840344261) (lf 131407277777095) (lf 13087506460))) (node (node (node (lf 110512261111941) (lf 12886392896) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 7822230220957885309074) (lf 125359358771296) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35737953542185) (lf 5973286937) (lf 1157564759124345056)) (node (lf 10805829787) (lf 35738356146207) (lf 140202699579599) (lf 3416479)) (node (lf 8412526040113757855906) (lf 118211393167559) (lf 132506789388457) (lf 14362591262)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (lf 10920724719606218145800) (lf 119311039013063) (lf 132507057627309)) (node (node (lf 918828892453732493) (lf 15436611648) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751766673) (lf 132505178546321) (lf 17114833147)) (node (node (lf 963857191877623942) (lf 17047617648) (lf 963857191877623942) (lf 963857191877623942)) (lf 864792845495992488) (lf 1810525) (lf 3195179)) (node (lf 35736342732817) (lf 11806208975238511067168) (lf 141302345474257) (lf 17046831120))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 1695939) (lf 140203773452495)) (node (node (lf 1269907) (lf 2080963) (lf 1269907) (lf 1269907)) (lf 12550856883) (lf 1531274456747122756) (lf 139104664527069)) (node (lf 101715631349897) (lf 68723839311925) (lf 139103322218701) (lf 3457353)) (node (lf 123705863938193) (lf 9445602264933595545760) (lf 130307497681093) (lf 15436283928))) (node (node (node (lf 40134926016521) (lf 13087703092) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 15906480269) (lf 132507192074417)) (node (node (lf 86321931657349) (lf 15772319828) (lf 86321931657349) (lf 86321931657349)) (lf 9002857885867424759972) (lf 14967038151) (lf 1153061708313116862)) (node (lf 103914654638235) (lf 103915996946589) (lf 123710025195735) (lf 3457381)) (node (lf 55528894308389) (lf 125907571875973) (lf 1071984270166999238) (lf 123155772080156))) (node (node (node (lf 110512261243017) (lf 14228570196) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 53331750363153) (lf 2007219)) (node (node (lf 10671562899) (lf 131956428636256) (lf 10671562899) (lf 10671562899)) (lf 3825639465) (lf 123709622509769) (lf 3227907)) (node (lf 10671579279) (lf 106115691372719) (lf 8265145767599913156766) (lf 3539325)) (node (lf 1368103) (lf 118210990497927) (lf 1080992019110461608) (lf 131951999451166)))) (node (node (node (node (lf 873787397950718084) (lf 15033720928) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402149) (lf 119310502109321) (lf 139104127393965)) (node (node (lf 113811198828687) (lf 138551351017536) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607913) (lf 8855378520966094717072) (lf 17114816699)) (node (lf 31337759285257) (lf 12685107355) (lf 68725987057741) (lf 3424565)) (node (lf 53328528744465) (lf 106115691421857) (lf 9445746397716005191840) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 14362673192) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 1925339) (lf 9372026984762366017742)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 121510599237829) (lf 9445872513899808129212)) (node (lf 102815008792731) (lf 106115557187765) (lf 121510330736797) (lf 3424597)) (node (lf 123708011454617) (lf 581699) (lf 9003074085041039229124) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 123157382692916) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488437388) (lf 16040730831) (lf 132507057660081)) (node (node (lf 117108257235077) (lf 15034138720) (lf 117108257235077) (lf 117108257235077)) (lf 9002857885867424645268) (lf 6510288981) (lf 141304359002305)) (node (lf 121508719763613) (lf 7084401006900703232156) (lf 140202833862871) (lf 3441009)) (node (lf 99517145063557) (lf 125908377182341) (lf 1071983720075411622) (lf 17046929436))) (node (node (node (lf 7379454317793767399558) (lf 1884342) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 62126769446953) (lf 132505178595529) (lf 1859795)) (node (node (lf 12282224793) (lf 15772450916) (lf 12282224793) (lf 12282224793)) (lf 4362543129) (lf 123709622493337) (lf 3514795)) (node (lf 18144022470673) (lf 140200686117039) (lf 12986944728738600517664) (lf 10939924496)) (node (lf 127005338443943) (lf 127008023044231) (lf 1941739) (lf 11275624488)))) (node (node (node (node (lf 13221568645) (lf 1925155) (lf 13221568645) (lf 13221568645)) (lf 128104984289417) (lf 8560262138234951729288) (lf 9298226494919463764140)) (node (node (lf 6493974569610265067656) (lf 1753155) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 14430150867) (lf 208915598770268)) (node (lf 10330573028833030774804) (lf 12550824091) (lf 139103322218715) (lf 3408193)) (node (lf 123705863954589) (lf 141300197744801) (lf 15504023779) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 11275165736) (lf 1368199) (lf 1368199)) (lf 1532067) (lf 14832771277) (lf 1974385)) (node (node (lf 46730922074117) (lf 131954818023496) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674337476628) (lf 8117540287063797563540) (lf 141304358985951)) (node (lf 120409073901723) (lf 139100906021045) (lf 8265136760400524181660) (lf 3318163)) (node (lf 8265006124671624773776) (lf 1859779) (lf 9003074083391570215076) (lf 92369446043676))) (node (node (node (lf 92918464454789) (lf 15772057652) (lf 92918464454789) (lf 92918464454789)) (lf 11879702671) (lf 13893165199) (lf 9445818464107210014896)) (node (node (lf 117110136348821) (lf 1925334) (lf 117110136348821) (lf 117110136348821)) (lf 12282388647) (lf 5973385241) (lf 141304224686305)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 140202833862815) (lf 3252619)) (node (lf 125906229502117) (lf 8412670170696942895236) (lf 132506789404873) (lf 12215107614))) (node (node (node (lf 112709673787525) (lf 16912924796) (lf 112709673787525) (lf 112709673787525)) (lf 97318524493969) (lf 123709085556937) (lf 16980549861)) (node (node (lf 14429905049) (lf 16108011632) (lf 14429905049) (lf 14429905049)) (lf 101717107974297) (lf 1008925627771322520) (lf 3424537)) (node (lf 35736342749209) (lf 105015642808479) (lf 123710025212121) (lf 13087408144)) (node (lf 100617059360903) (lf 8486466157489704943750) (lf 1941613) (lf 1491107))))) (node (node (node (node (node (lf 1335429) (lf 13422362659) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 114912455614661) (lf 132507057823917)) (node (node (lf 112711552835717) (lf 14362869824) (lf 112711552835717) (lf 112711552835717)) (lf 106114751766697) (lf 132505178579089) (lf 16443416757)) (node (node (lf 14429905055) (lf 2080875) (lf 14429905055) (lf 14429905055)) (lf 106115288703129) (lf 16846151899) (lf 3211559)) (node (lf 18143888220177) (lf 1581121) (lf 123709890961617) (lf 15436218384))) (node (node (node (lf 13221666949) (lf 2080931) (lf 13221666949) (lf 13221666949)) (lf 8560118005452542083208) (lf 1679555) (lf 140203907735759)) (node (node (lf 1220755) (lf 1925315) (lf 1220755) (lf 1220755)) (lf 12282405043) (lf 14698569875) (lf 139105067180253)) (node (lf 14563942553) (lf 68723839311931) (lf 123709890928845) (lf 3227975)) (node (lf 106113677893785) (lf 141300197728417) (lf 195719848296484) (lf 14362542104))) (node (node (node (lf 22541666164741) (lf 12215287860) (lf 22541666164741) (lf 22541666164741)) (lf 12685025453) (lf 13758931085) (lf 132507192107241)) (node (node (lf 99516339626131) (lf 125358553464916) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447573) (lf 122610110881991) (lf 1153061709118554334)) (node (lf 51131384569869) (lf 106115557073053) (lf 1826911) (lf 3539297)) (node (lf 1466531) (lf 112713432342661) (lf 131407277777063) (lf 109961632350236))) (node (node (node (lf 92919001391241) (lf 1491011) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 62128917192783) (lf 2056437)) (node (node (lf 7822230218758660702340) (lf 15436873824) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737953542169) (lf 123709622509781) (lf 1157564759124345024)) (node (lf 122606352326811) (lf 106115691405495) (lf 122609976598687) (lf 3441021)) (node (lf 8412490009117514285188) (lf 127007486189767) (lf 128108474212521) (lf 123155906297886)))) (node (node (node (node (lf 1597575) (lf 1753123) (lf 1597575) (lf 1597575)) (lf 10920724719606218129416) (lf 114912455614601) (lf 139104127590605)) (node (node (lf 96217938927759) (lf 12885778496) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607917) (lf 132506252353681) (lf 16980599003)) (node (node (lf 963870386419810438) (lf 17047715964) (lf 963870386419810438) (lf 963870386419810438)) (lf 864792845495894168) (lf 68725987057755) (lf 3244331)) (node (lf 53328528777233) (lf 11806208974138999439392) (lf 141302345474209) (lf 85772107743256))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 1794255) (lf 140203773452463)) (node (node (lf 1466515) (lf 116561655005256) (lf 1466515) (lf 1466515)) (lf 12282388627) (lf 1531274456747122708) (lf 9445872513900345131228)) (node (lf 7969822190145161560200) (lf 68723839311917) (lf 123709890863261) (lf 3244363)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 130307497681061) (lf 10201423896))) (node (node (node (lf 40134926082057) (lf 109963242962996) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 8707854109071898083468) (lf 132507191877809)) (node (node (lf 99516339658901) (lf 131955623329876) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424759956) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 103914386186389) (lf 139100905971885) (lf 140202833862875) (lf 3506533)) (node (lf 99517413531813) (lf 125908377247941) (lf 1071984270166999206) (lf 15436316700))) (node (node (node (lf 6198790635083801870468) (lf 1753270) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 62127843385361) (lf 2056419)) (node (node (lf 12282175635) (lf 138553498501216) (lf 12282175635) (lf 12282175635)) (lf 3825639449) (lf 123709622509721) (lf 3252619)) (node (lf 8191210140627843104910) (lf 106115691372703) (lf 9371954918371161129118) (lf 83572547584016)) (node (lf 1324083581831888902) (lf 127007083520135) (lf 1049465172316979368) (lf 138549069316126)))) (node (node (node (node (lf 9463472261) (lf 15302156388) (lf 9463472261) (lf 9463472261)) (lf 128104984289445) (lf 8560262142083443769540) (lf 9298240007368016167084)) (node (node (lf 927828394321764486) (lf 17047224384) (lf 927828394321764486) (lf 927828394321764486)) (lf 132503030800529) (lf 8855446076609906966672) (lf 16846119099)) (node (lf 31338296188937) (lf 16845873339) (lf 68725987057693) (lf 3473717)) (node (lf 53330676293657) (lf 141300197744829) (lf 9445746397716005126304) (lf 92369177608216))) (node (node (node (lf 1171591) (lf 123156577386536) (lf 1171591) (lf 1171591)) (lf 1433763) (lf 1053962173398220994) (lf 8855513644349823500462)) (node (node (lf 46730922074131) (lf 15436677192) (lf 46730922074131) (lf 46730922074131)) (lf 33538930286629) (lf 121510599237781) (lf 9335178535360133824700)) (node (lf 120407194837147) (lf 106115557187741) (lf 139103053717661) (lf 3473749)) (node (lf 123708011454609) (lf 1614019) (lf 9003074085041039229092) (lf 17046896664))) (node (node (node (lf 110511187370119) (lf 125356405981236) (lf 110511187370119) (lf 110511187370119)) (lf 4228243495) (lf 14027448463) (lf 141303419314353)) (node (node (lf 117110136316053) (lf 15302574180) (lf 117110136316053) (lf 117110136316053)) (lf 12819308727) (lf 53332287332377) (lf 141304358904033)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 123710025162911) (lf 3457393)) (node (lf 125906229469349) (lf 8412670172896167502018) (lf 132506789404901) (lf 10940039198))) (node (node (node (lf 7379454317793767399556) (lf 1491051) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 62125695639569) (lf 114912858284177) (lf 1859763)) (node (node (lf 14429708441) (lf 17047519332) (lf 14429708441) (lf 14429708441)) (lf 3825541145) (lf 119311307448473) (lf 3547567)) (node (lf 35736342749213) (lf 140200686117023) (lf 12986944728738600452128) (lf 98965710602256)) (node (lf 100616656707719) (lf 7896134315035445444742) (lf 1958123) (lf 12080021539)))) (node (node (node (node (lf 10000375941) (lf 1925283) (lf 10000375941) (lf 10000375941)) (lf 128105521160329) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 1753283) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855234388183685070992) (lf 14698586323) (lf 208915598770236)) (node (lf 10330573028833030774792) (lf 16845856923) (lf 123709890977949) (lf 3440961)) (node (lf 106113677910169) (lf 106115557171377) (lf 8634112179769926238370) (lf 10201096216))) (node (node (node (lf 1630343) (lf 15771959336) (lf 1630343) (lf 1630343)) (lf 1053944579064430754) (lf 15906513101) (lf 1657386792662171728)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 1387139475112755220) (lf 9003002018649834406036) (lf 141304358887647)) (node (lf 837756402579759250) (lf 139100906021021) (lf 9298167940976811344028) (lf 3408225)) (node (lf 1335331) (lf 1613893) (lf 9003074085041038983332) (lf 98966515908636))) (node (node (node (lf 110510650499205) (lf 131953475846196) (lf 110510650499205) (lf 110510650499205)) (lf 16040468655) (lf 16040845519) (lf 8892402629997261095088)) (node (node (lf 117110136283269) (lf 16107880560) (lf 117110136283269) (lf 117110136283269)) (lf 12819292327) (lf 6510288969) (lf 141304224686273)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 140202699612375) (lf 3449251)) (node (lf 125905692565637) (lf 8412670172895966150788) (lf 132506789404841) (lf 105563719991326))) (node (node (node (lf 95118293082253) (lf 2080950) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 132505178579145) (lf 16980549845)) (node (node (lf 12282224787) (lf 16913318012) (lf 12282224787) (lf 12282224787)) (lf 106115288719529) (lf 14967087323) (lf 3473689)) (node (lf 53328528793625) (lf 140200551833775) (lf 123710025212113) (lf 109960827043856)) (node (lf 127005875364007) (lf 1646665) (lf 68727060930661) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244626f84d5115d 0x244e46184d511a9 0x245637e875f0e81 0xb2e165866d05a9) (w 0x245e06c81db069a 0x246606c81d50595 0x246e125824d02ad 0x1d2c37987670d39)) (q (w 0x16a62ff83c10b52 0xdae1b58375047d 0x1ad2379c7650e91 0xb3a35ac6b90cce) (w 0x159426746b9860e 0x24763b287628e93 0x19a42df491f8e7e 0x19dc2e745b98b72))) (q (q (w 0x248633886c68b7f 0x12fc301802707b5 0x19fc34786af0976 0x2a409f4923893e) (w 0xc540a1414b8296 0x12f2492c15902c2 0x12fa25ec4c50cd6 0x19fc35784c58ce2)) (q (w 0x19fc34686ae924f 0x37c1e584c09253 0x24b633886671257 0xda61b48373047d) (w 0x24be34686d50d65 0x1c72498c0d7097d 0x1a3435949338eca 0xd14340892e926b)))) (q (q (q (w 0x24e636d8594926f 0x1b4c346834f0d65 0x22cc27b88c49277 0x13e427a88ae927b) (w 0x1d7c38a493d927a 0x24fe31086c88e2b 0x1cfc4a0c7650e65 0x25162f385b49287)) (q (w 0x251e416830310c9 0x2526180830b1055 0xbfc3ce4947928e 0x251e4a3879b0f2e) (w 0xfac4a5c1f90ba1 0x253e1f585d0929b 0x1e9c3d1894d0f2d 0x1c4a4a8c79b0f5a))) (q (q (w 0x17844a849539266 0x25463d687a30f2e 0x15ea39ac75f0e69 0x255639986f10e7e) (w 0x1ac24abc3c30975 0x1a1c49849598d1a 0x256e36989349263 0x1f224aec1cf047d)) (q (w 0x8fa4afc7bf01ae 0xf0c25e4961850e 0x2596244859a92c7 0x1ad24b3c3610719) (w 0x1bd438249698c06 0x1a0433f88508deb 0x1c4439e87308e0b 0x8fa388c22d0846))))) (q (q (q (q (w 0x1cf62fb87318c52 0x32c4b5c2ab059d 0x25be14a83aa92db 0xb2a4b8c3ed0029) (w 0xd143594973839e 0x12fa4bbc68112eb 0xdac1d54979893a 0x1aca4bdc345039e)) (q (w 0x8fa4bec3510d02 0x344428497f8d22 0x12fa4afc95f019e 0x211a4c0c5370cfe) (w 0x20aa4c1c8290606 0x260e4c1830905fa 0x261620e843b083d 0x1c4a4c3c245047d))) (q (q (w 0x182435a49898eca 0x1c624c6c5391317 0x264639c898f8e8a 0x1d6439b4993857e) (w 0x32425e49958e9a 0x174a4cbc3c30a6a 0xd44167499983f2 0x26761bc823e9337)) (q (w 0x12ca4cfc953071d 0x1d1439c49a192aa 0x21540da88488e73 0x25c61dc89708e8b) (w 0x268e46a81b5110d 0x89a4d2c2950455 0x142a4d3c1c3038a 0x14b42c849a98d1e)))) (q (q (q (w 0x19fc294895a9357 0x17840fd8228935b 0x26c6298897c935f 0x1aba4d9c45b0c75) (w 0x4e428549b58cda 0x73c1154139894e 0xa541d849b7850e 0x3ec07880149373)) (q (w 0x69c067812e9377 0x1f5c3f08014937b 0x26ec07e87fc8fc3 0xa9c340899a9377) (w 0x3e407780149337 0x17a414a8228937f 0x69c1a583b29383 0xfc41f388b09387))) (q (q (w 0x1c5638a8766938b 0xccc4e3c6a1057a 0x1a824e4c0b90a2e 0x267c16047158e2a) (w 0x19ea4e5c1cd04ea 0x14d44b149cd8a06 0x27461ea84c0939f 0xe2c499c9330ec5)) (q (w 0x2756066812e93a7 0x275e385875f0e3d 0x19ea4ecc3c90b75 0x1c5415d49db8d2e) (w 0x277e199851713bb 0x1caa4f0c1850f21 0x100c395c7410ebe 0x278e34686c68e83)))))) (q (q (q (q (q (w 0x186a4f2c04d0edd 0x279e2da85bb049e 0x1c2a4f4c34f047d 0xcf44f4470b8ebe) (w 0x1bc43b186a093d3 0x27ae48f86a08ec7 0x257416849ed8af6 0x1ccc3b2872892bb)) (q (w 0x27c602e822a93df 0x27ce09b85250a15 0x8fa4fac60f0b69 0x12b219fc33f06a6) (w 0x19ea399c6f10e66 0x31c4b549f7855a 0x27e60e6820a92d7 0x12ba4fdc68f0cf5))) (q (q (w 0x15ea4fec5130182 0xd9c1d6491f923e 0x222c1e0888293ff 0x280e4a185749403) (w 0x281643985ff10f5 0xe2a4e9c9d30d41 0x11ac2bd4a0792a6 0x114430684369413)) (q (w 0x282e1dc86630cba 0x196a4f5c9eb0ae9 0x1874506c6630492 0x1a5411f4a0f8cb6) (w 0x284e499869e9423 0xe3a50ac32d071e 0x1bdc3814a1784da 0x28661e084ac8e07)))) (q (q (q (w 0x15ea50dc0bb0f7d 0x1cd43b34a1d88ca 0x1bbc37680008e6b 0x98412c83aa8003) (w 0x198c21f861c8ddb 0x17fc45e46ef8cba 0x128c4ed4a1f916a 0x288e19689c69443)) (q (w 0x289643983c110d5 0x2172513c2a70599 0xb9c5114a29854e 0x7d411f4a2b817e) (w 0x1c6e37b871a945b 0x16ea517c72b0af5 0xac433d4a31877e 0x1c3c11642b18d2a))) (q (q (w 0x1a7439a84ae8e1f 0x108e39784229467 0x8fa397c335047d 0x1a9219dc34d0676) (w 0xc5c4ae4a359266 0x1d5a4aec5fb0ce6 0x1d0e3a187578eb2 0x1a4c2b181370a15)) (q (w 0x1c4c3b286fa946f 0x28e637987288ecb 0x1d6a4fcc27513f1 0x1bde39186450dee) (w 0x1cb251dc24b059d 0x286a396c6ff0eb2 0x2cc1594a1b817e 0x28fe3968120947b))))) (q (q (q (q (w 0x290623584710efd 0x1bea521c6110b6d 0x144c2ba4a459282 0x29261b886c8948f) (w 0x472508c5fb1421 0x12ba525c4af148a 0x1d7c37e4a45948a 0xc82526c71f0dfb)) (q (w 0x1a343644a4f855a 0x294e28987c094a3 0x295605a850d097d 0xd6a52bc3d50b75) (w 0x1b3a52cc251062e 0x1c4c15e4a5b8702 0x263c15e46f18de2 0x1cb408f47018e02))) (q (q (w 0x263e1ea84bc8e27 0x297625082af0cf5 0x297e43281f91059 0x27a38cc7190579) (w 0x14dc25f4a6180b6 0xccc06089c694c7 0x281e50382ba94cb 0x299e199817913d5)) (q (w 0x2982534c5ff0d39 0xc541ab4a6180f2 0x29ae139838e86af 0xd6a397c3410e5d) (w 0x8cc1af4a6d8496 0x155c2c9435986b2 0x16ec22285b686bf 0x29c624e84c094df)))) (q (q (q (w 0x29ce1988189071d 0x1972532c51914c9 0x26253ac663087e 0x340864a7784c6) (w 0xa043974a798022 0x1f0253dc3b1075a 0xa341b54a7d8176 0xb3253fc3ad0766)) (q (w 0x9243588673048a 0x2a0e04a816e9503 0x1c42542c519095d 0x952098c1310266) (w 0x432099c28f0c8e 0x8fa388c0050006 0x91c14f4a878c5e 0x2a261d883ad04be))) (q (q (w 0xd6a4f7c9ef0809 0x9406c8a270622 0x2a362a984ce9517 0x21c0a1834702bd) (w 0x15342674a8f8466 0x9141654a918946 0x15543654a938766 0x1243bf4a9586e2)) (q (w 0xd1c11f4a97809e 0x15743654a99866e 0x2916522811a9537 0xb3254eca010961) (w 0x2a7e11982a903ce 0x1cb6201872d0235 0x18e2550c5430b21 0x16742e74aa388b6))))))) (q (q (q (q (q (q (w 0x4bc00d82d0954b 0xa0c1d84aa781a6 0xecc1b68a989553 0x2a644ff4aab8762) (w 0x2aac1478283047e 0x2ab623e859a93ff 0x1d7c3a54aaf8a5a 0x1d7e4ca85a28e97)) (q (w 0x1662558c4790b31 0x154c2cc45578aae 0x147c2ca4ab388f2 0x18c4ea4ab58a9a) (w 0x2ae62ff869e956f 0xdc436485c705c1 0x1d363ac874c9577 0x29b255ec50d0979))) (q (q (w 0x29b616882cf0622 0xec255fc0cf0595 0xa3c11f4ac184b2 0xeb41d9836706da) (w 0x2b160ff82e09587 0xdb417081ff0f59 0x1ec43ca82e30e5e 0xbb43cc879b054e)) (q (w 0x2b261b3823e958f 0xb82565c1350641 0xb8c3db8acd86e2 0xbb43cc879b054e) (w 0x2b461b887b6959f 0x2b4e00c801b0595 0x1edc54ac6db1529 0x2b563d3879b0cce)))) (q (q (q (w 0x1eb256bc0a70029 0xb3c0128ad70402 0x2b1c5678ad5144e 0xbb43cc879b054e) (w 0xb8c3ca87a10f3a 0x1b6c43f4ac785ee 0xb7c01e8202959f 0x180c3584ad584c2)) (q (w 0x2b66277886e95af 0xaa44c3c25b130d 0xb561d982cf05aa 0x26fe07e889f137d) (w 0x21ba56dc0d70981 0xdac43f4add9376 0x1cd639a869c95bf 0x34c56e4ae1895a))) (q (q (w 0x2b7643481b5025e 0x2b8e2ea866f0d91 0x2b9633486770599 0x2b9e334867705a1) (w 0xdac366825f0761 0x127456d4ae98aaa 0x97c3644aeb8d0e 0x2bbe1b583b115db)) (q (w 0x198a578c43f0b35 0x21fa579c5e30912 0x2b4c1a0872f15d2 0x21bc43481b51376) (w 0xa0c39749bb95ba 0x2b3c56c89ba95bb 0xb824ddc87905c6 0x261a567c36d1582))))) (q (q (q (q (w 0xeb41d982cb06ce 0x6d41718acf0e5e 0x26fa56cc9bb054e 0x26fe4dd8ad901a6) (w 0x237256cc6671491 0x26ec4df8ae981fa 0x2bd607e88e2937f 0x26ee4dd89bf0db6)) (q (w 0xecc1d8836d0e5d 0x2bde1b88908937f 0x2be648682770f19 0xb8431486210409) (w 0xdfc4ce4afb8d92 0x2bf628c86a0933b 0xb4257fc23906b5 0xb82580c68503c2))) (q (q (w 0xdfc3648b0384ca 0x3f44434b058d1a 0x26ec1798b0790ca 0x28ee51d82d09377) (w 0x43e0028003021d 0x2192584c3170cf5 0x1c943914b0b85e6 0x1c9623786448e47)) (q (w 0x27a24ddc9bb158d 0x1b22563c2a7160a 0xc0714b059422 0xbcc4dd4b0d8016) (w 0x1ff407e88109377 0x1e52588c9bb161f 0x26ee4dd8b1105ee 0x16d2588c529097d)))) (q (q (q (w 0x8fa589c605078a 0x214a58ac3490672 0x26ec1768b1781fa 0x8bc11c835c9633) (w 0x2c5412f8a509637 0x2c7e33986c8963b 0x1302590c59d0b99 0xbb44234b23803a)) (q (w 0x2c664dd8b19164b 0x2c9e17682f70f31 0x1f024ddc9bb1632 0x284258cc87d0662) (w 0x2ca636686cb0c52 0x26fe4df8add1585 0x2b0e1a0828f0765 0x1abc56ec66f0b79))) (q (q (w 0x8fc1bd86ca9657 0x17d43584b2d9422 0xeb416782d50ce6 0x9340f342d5868a) (w 0xe453b4b2f8042 0x29de0e28ad48073 0xaca56ac1c3165d 0x17ec34c42b3838e)) (q (w 0x18ee2fb863a8d33 0xff231ac5f70c69 0x17dc31b43fd8772 0xfe61dc83f88c6f) (w 0xfda2cfc3bd0b3d 0xedc1eb43f78772 0x12a61dd84a887af 0xf621efc3b707bd)))))) (q (q (q (q (q (w 0xedc1ed43d9876e 0xf761db83dc87b7 0x81a101c1c50405 0x7141024207838a) (w 0xfee1dc83fa840b 0x186231cc5f70c71 0x17d430d46198bea 0x185e2fa86168c37)) (q (w 0x79a30ec5f50c39 0x70c0f141e78386 0x7a60e181e883c7 0x7920f5c1c303d5) (w 0x17dc4d941e58386 0xc7618e8a3c9367 0x2baa51ec6a914b1 0x70c4c34a5989d6))) (q (q (w 0x2a8e2fb8aa2930f 0xf8a0e0c1c103dd 0x1a0449d41ef876a 0xf8e18389bc876b) (w 0x26da49dc059135d 0x1a0c4ec49af860a 0x26f633e8a42936f 0x295a0d2c1a514c1)) (q (w 0x1a1c56d49d98d06 0x27e617289f89487 0x2a0252bc67d1655 0x8d45054a61869e) (w 0x2576333895c9417 0x248a540c23d153d 0xb944e549238866 0x299e28b8a669397)))) (q (q (q (w 0x2c72547c429151d 0x70c4bd4a9f874a 0x8b6386822c92f7 0x8b237cc7590df1) (w 0x1d74393422d8ec2 0x1c9e45380148e1b 0x52216c42d0029 0xedc00a43bb8776)) (q (w 0x1d664018014876f 0x521dcc3b90029 0x109c00a43bd877a 0x10ce2198014884f) (w 0x523aec82f0029 0x226400a47619146 0x20be44d80149007 0x52440c8810029))) (q (q (w 0x22b400a48999156 0x228e45480149137 0x5244fc89f0029 0x229400a486990d2) (w 0x1e863d08014914b 0x52450c8a10029 0x1df400a484d909a 0x563e280148efb)) (q (w 0x10da009c013086d 0x2421b47c5900a 0x3e00784368013 0x1c9a21bc81f0f89) (w 0x7242cf4727903e 0xc760e3831c8b3f 0xef23acc1bf0eb1 0x1fd43ae43bd8392))))) (q (q (q (q (w 0x1d8640b87608ebb 0x20ba3e2c8091005 0x20044404803901a 0x207e4118898900b) (w 0x228a417c8271135 0x204444f48819042 0x21a63fe88689133 0x1e8244dc81b1149)) (q (w 0x205445047a18f2a 0x21363fc884c913f 0x523bac7750ef9 0x1a0453040158f76) (w 0x1eee21489228efb 0x2a7a450c005151d 0xc144bd48a38726 0x229e0e682be914b))) (q (q (w 0xeea454c1cd0575 0x12fc25e84a10796 0x79a455c67f0a52 0x22b61688a3b0036) (w 0x1082491c9891151 0x25ee2f18489079a 0x298607c80ef076d 0xaea547c6f10e39)) (q (w 0x17fc34f876d0e36 0x15640074a9f839a 0x9443594adb8a9e 0x19c458ec61915d7) (w 0x19fc25f84bd088a 0x7aa493c529124e 0x178449d8227048a 0xd6c167493b83f6)))) (q (q (q (w 0x2cae33986951476 0x1c9613c85ff0e49 0x1972597c2e9108d 0xe12598c5df0c42) (w 0x1a344f186cb04ce 0x23dc1e088c09667 0x2cde0ea82d0966b 0x2caa59cc681054e)) (q (w 0xcc43df4b2b8cce 0x2c743574b3b865a 0x156423c8590963b 0x24c425083b6967b) (w 0x111458e4b3f897a 0x24a43468b418976 0x261a5a1c5290cfe 0x8a411382e106f2))) (q (q (w 0x7e431085df0b7e 0x2d1e48e8ab8968b 0x2d2607c80ef1099 0x18845a5c1f90b9d) (w 0x2d3e2f2859d169b 0x1c5e38b874d0b49 0x228c5a8c3750761 0x267c15d48a3962a)) (q (w 0xa041468ac8933f 0xec2564c3b3075a 0x2c541408b5386da 0x228c1d64b559592) (w 0x28262708a089147 0xaa45abc0250599 0x96c11f8a819502 0xb541d983ad0efa)))))))) (q (q (q (q (q (q (q (w 0xb2c56a816085ab 0x2d6e05d84b296b3 0x26825aec46b0809 0x10125afc5130176) (w 0x28bc2024a3f947e 0x11241278618945f 0x1acc124897e96c3 0x1a34365497f8d6a)) (q (w 0xd1434082d496c7 0x9412781e685ab 0x1acc33982cd059e 0x7b41054b658d6a) (w 0x2a04167420b8396 0xa0411f4a818552 0x15242ba4b67851a 0x2b2e1548aca8a93))) (q (q (w 0x27ca5b4c275071d 0x158634785610946 0x27ce43f83770fb9 0x27cc1b783710fe1) (w 0x2de05b811c93e7 0x18625b5c2f9144d 0x171c20d4b6d8892 0x15a41bb8b6296df)) (q (w 0x138c3454b718daa 0x2dd606e84be96e7 0x1d225bbc4490d65 0x14cc4ab4b7987ca) (w 0x2df606f84be96f7 0x2400780131009 0x24007882e96ff 0x17c0524b819212)))) (q (q (q (w 0x1b545b14b8380f2 0x11a6234857a970b 0x47a022c045023d 0x4244174b87809e) (w 0x2e2e2ff85a29713 0xecc1d483710dc9 0x2e3e1b886ce971b 0x2e46223802307b5)) (q (w 0x24aa5c9c4e9097d 0x1b544ac492b8d0e 0x182c1b58b62972b 0xc3a5cbc6df172a) (w 0xc3e16582d3054e 0xb3a5ccc3eb099d 0x278a5cdc2a705f2 0xe045b14b9d8da2))) (q (q (w 0x1ff45cb887a973f 0x2d8a5cbc87f10f2 0xd045944ba18da2 0x1b6417c83710756) (w 0x424080881e9747 0x90612086a4974b 0x11e02380bd0241 0x2f634083451735)) (q (w 0x289a5d3c6210cc5 0x2ea617c8681068a 0x24007801310d1 0x2e5c27f84490aca) (w 0x1a041a2892f12b2 0x21f4432887f10f2 0x2eae1b883aa972f 0x21f443286df10f5))))) (q (q (q (q (w 0x2e4e24e8b92975b 0x2ebe36886d51125 0x2ebc44b86df1219 0x225436c890e975f) (w 0x1b325d7cbaf1216 0xfac2e64bb18c42 0x2ed631085dd1767 0x130a3f7c3810fdd)) (q (w 0x15a43ee4bb7893a 0xa41db4bb990fe 0xc9c1b1838a9777 0x9061218240864f) (w 0x1b2c36786210dd5 0x2ef606f881e8487 0x130a5dfc6210ba5 0x2eea5e0c49d01ba))) (q (q (w 0x22445bf4bbb8386 0x1304221854096ff 0x2f1631389e29787 0xd3c5e3c60b12b1) (w 0x1b4449a4bc98d02 0x2f2e00983b8926b 0x173a5e6ca770d9d 0x2f462ee8bcf8c42)) (q (w 0x2f4e31281ff0b9d 0x2ca25eac6d11791 0x1b641b88ba3051e 0x2400788989747) (w 0xeaa5ebc8dd0026 0xeaa5ecc2f906da 0x2825edc2f906de 0x1cac2024bdd8132)))) (q (q (q (w 0x275c10644058af2 0x19bc367472b871a 0x2efc2e68a7713af 0x10625efc3eb0c42) (w 0x26743654be18786 0x2f8e34686d11792 0xe2a3a0c7410af5 0x2ca237ec6fd0e3e)) (q (w 0x2c125f2c6d906d6 0x1b64147828306d6 0xd0c06e8b9a960b 0x17745ef4be78d0e) (w 0x2fa649084ce97bf 0x2c142ee862114e9 0x2e625f5c6d90c42 0x107a5f6c4e9093a))) (q (q (w 0xf6a5f7c5dd07d6 0x2fc625f84c10886 0x1ac25f9c0050196 0x99c5964bf58d22) (w 0x2fde5e48b6313c6 0x11405b80470001 0x1160078bba8003 0x1304221800907b5)) (q (w 0xe0c5944047897e 0x145c19889d2816f 0x284e509838a93a7 0x271631189c50ba5) (w 0x2e0648480131701 0x15d25fcc45b0d9d 0xa0c11f4bfb8a22 0x70c1664bfd851e)))))) (q (q (q (q (q (w 0x2f241b54bff838e 0x300633982d09793 0xeaa601c15301c5 0x144443e4c0597fa) (w 0x1cce2888732980f 0x2f2a604c2990765 0x55a5e5c3e507da 0x2202605c2d315aa)) (q (w 0x30364818013001e 0x24aa607c0cb0771 0xf1c2104c11893a 0x180451a838e9827) (w 0xf7c20e4601865e 0x9941014a35930a 0x167a60ac5d10b9a 0x7420b459f8bf2))) (q (q (w 0xf7c20b4c17883e 0x306e06584c09833 0x15d44a1c943095d 0x2d5e5ab82ce983b) (w 0x278c60fc2670c6d 0xc420c4c2196c6 0xf1c24084189847 0x140c34c4c2580be)) (q (w 0x283e3138a0e984f 0x24a2614c6290d91 0xb3a615c6090a66 0x3012616c0dd0676) (w 0x14442d44c059502 0x30be22283da8b53 0xb82618c54b0af1 0x157c2674c3383e2)))) (q (q (q (w 0x30de0ea822a986b 0x1a7a5a6c5df1699 0x116c1fc4c39865a 0x13341fb4c3b8b8a) (w 0x50a61ec03f08b2 0x2c42544c3f815a 0x1514214853e9883 0x151626a8a468a7f)) (q (w 0xff2523c4730b31 0xdc44224c4388b2 0x18c069812e988b 0xdac1a08a92988f) (w 0x3f441a4a938db6 0x180c3574c499056 0x228e1b888a29897 0x1dae39c876b0d41))) (q (q (w 0x1d2c2d14c4d895a 0x31463108b04989f 0x16e2629c3711055 0x18143324c558bfa) (w 0x114422a8be898af 0x316607e882a97d3 0x316e28b833313d5 0x2c541d5864b1729)) (q (w 0x228a62eca510c52 0x172c1024c5f8daa 0x2942630c04104ca 0x2bbc54c4c638daa) (w 0x15c1dd4aef868e 0xc4569875c98cb 0x190c3a1857a98cf 0x2b0c1b583ac98d3))))) (q (q (q (q (w 0x1cfc48e869c98d7 0x31be018812e98db 0xa409783a70595 0x137c4f54c71803a) (w 0x247e48f86a498e7 0x27aa63ac687059d 0x31e60b88c778646 0x31ee30381dd0b6d)) (q (w 0x2fea63ec59d0b6d 0x99c5814bfb89ae 0x31fe063875c9607 0x320606f80cb0eb9) (w 0x320e62482f50f2d 0xa7a642c2ef1051 0xeac12f824916ce 0x321e3fa883f18c6))) (q (q (w 0x2d6a644cbc918b9 0x2f9c4154b5b8782 0x31243cb82ef1052 0x18bc58f8acc9917) (w 0x322c3de4c8d83fe 0x322e28885171066 0x812647cc83105a 0x1b6457d4c91807a)) (q (w 0x199c63685ff1082 0x1d740bf8b570aea 0x20d408381010fb2 0xdc41a18c8f0fea) (w 0xb8c1538acd007a 0x1e5c17788291056 0x324e641882d1892 0x6ec19081671651)))) (q (q (q (w 0x2ff414786670cda 0x31241d58c050532 0x20fc3fa82e318d6 0x320c416857318a6) (w 0x31b20b3cc930b42 0x314e4208c058bfe 0x1ef40c5857502ce 0x323c62487971926)) (q (w 0x314e36c8c5282cf 0x24740b383230d41 0x62c2ba8c530e7e 0x31243cb8c930f7a) (w 0x3214641882d191e 0x20ea0b3cc490f2e 0x2e6c629c72f03fe 0x1a143fa883f1902))) (q (q (w 0x1e5c17788291056 0x320c416803d1892 0x323e4a084ae9903 0x62c2a280bb1285) (w 0x20b46458c490f2e 0x2d5c63f45459906 0x15143de83431736 0x2b3401e8c811066)) (q (w 0x20a44158685054e 0xb8c0b3883905de 0x320c4168c490f2e 0x3124271879682cf) (w 0xd2c29b892e8a8b 0x54c27f81408f7b 0x321c0b58321014e 0x2f45ca8b6318ba))))))) (q (q (q (q (q (q (w 0x24dc1b882a71146 0x20a44158681068a 0x210c36a868d05de 0x1fd441f854502ce) (w 0x20b4624879705c6 0xf43ae41679906 0x21122a2c2e1014e 0x9241d5416782ce)) (q (w 0x250e24e84ba9147 0x284262ec2f51059 0x267436686cb1606 0x287650e841a98ff) (w 0x32066248c5d0f2d 0x45651781151341 0x106c0138bbb0595 0x171c27e857b08ca))) (q (q (w 0x8142678c6d18ce 0x31842ff8c8b0e5e 0x1b3c41c88431606 0x19ac34286870d02) (w 0x138c2b9883f0cce 0xa9c1718acd188a 0x151c3fa8ba31082 0x59c42281010eba)) (q (w 0x20ac08387d902fe 0x1e5c17788291902 0x20fc62941679892 0xb8c4228acd0fea) (w 0x20a441582a71902 0x1f66624879705de 0xa9c5ab85451735 0xf40b388348a8b)))) (q (q (q (w 0x211456687d90a8a 0x20a441582a7188a 0x1e5c1718c8105de 0x2a5442241679892) (w 0x199c0b38837106a 0x323441d47d99056 0x59c41b82e30db6 0x20fc397882b06da)) (q (w 0x12ea0b3c8450fea 0x25e23fac4f30792 0xdc42a2483989ce 0x59c3ec82e31056) (w 0x15161b3898682cf 0x289a3ecc2590409 0x14a435a45458a8a 0x261e24486649087))) (q (q (w 0x2d520b3c1671089 0x59c6424a2f836e 0x2d6a0b3cc490f2e 0x3645804b5589b6) (w 0x1e5c0b38c5c96b7 0x9041c741679892 0x12242cc4241865e 0x2a7a622c4ed065f)) (q (w 0x9c25f4c49865a 0x1844ea4c538976 0xb3c1558bba98bb 0xd0c2618c618596) (w 0x18a43664c6781ba 0x24c627a89309903 0x320e24484ed0b21 0x321606d83cb0979))))) (q (q (q (q (w 0x12fc643c4d10d15 0x1b7424785969917 0x32561f385cc9927 0x18843634c978c5a) (w 0x326e04289249933 0x189c64ec5590d99 0x32861e68418993f 0x78a651c0c10579)) (q (w 0xd2c35a4ca5849e 0x32a631685d4994f 0x32ae0eb83050595 0x1b32656c3c90981) (w 0x305c60c4caf8aba 0x32c61a486b09833 0x32ce308867d0d1a 0x2c424d8c68d1361))) (q (q (w 0x11ec2cc4b118cfe 0x32de38d8750996b 0x32e625f84430981 0x1d225e1cbc3097d) (w 0x9cc1c64cbb87e2 0xc7c18c86ca997b 0x32fe0d08598863f 0x1862660c03f099d)) (q (w 0xf642dd4cc3888a 0x1b1c60f86ca998b 0x1541858228983f 0x19e435582ce998f) (w 0x13dc06b8a43097a 0x332619582bc8d57 0x2dea656c6831959 0x12742748b7b8cfe)))) (q (q (q (w 0x19fc0688a629997 0x333624e84eb14c7 0x1a2a667c4750841 0x189c3664cd189be) (w 0x33561f7841c99a7 0x3302625c67d1895 0x2bc435a4cd78ce2 0x336e23e859299b3)) (q (w 0x1a2a66ec2950cc9 0xf2425e4cdf89ca 0x1642671c0d719c3 0x128425f4ce58aaa) (w 0x33a63018bf499cf 0x186a675c25b0cc1 0x12846564ced84a6 0x33c62ce85ba99df))) (q (q (w 0x26a2679c55b0b25 0x1b844ba49a98a9a 0x2b5e33e8ad692eb 0x1b323dec67f0f79) (w 0xee267ac45308aa 0x19c43574cf79982 0x10ec21f84bb19f3 0x18c20c4cfb8cfe)) (q (w 0x33fe1f585d299fb 0x3406297819d0b25 0x186a65fc55d197d 0x128c6604d0384a2) (w 0x341e23a86629a0b 0x105a5fbc6d117ed 0xf9423a85e30792 0x342e10485ee9a13)))))) (q (q (q (q (q (w 0x2742686c6270cc5 0xfe426749d181aa 0x150421784ff1a1f 0x7ec1134d119972) (w 0x338e27b8ce29a27 0x25e606b84eb12f1 0x2a524a1c3c91285 0x13643454d158d1a)) (q (w 0x3466171868a9a2f 0x19d42dd8ca50b69 0x12242104ca58cd6 0x34760fc82269a37) (w 0x2272677c0c519dd 0x1a2a44ec86701fa 0x1b744b44d1f85da 0x180c36886ae9a43))) (q (q (w 0x12ea691c67d0d1a 0x24a2692c5290cfe 0xb42693c5290da6 0x1a2a694c0d70d0e) (w 0xc4435a4d2b9376 0x34be179868a9a5b 0x2562698c0d70179 0x1a1416848a39146)) (q (w 0x30c1684d33854e 0x2f1269ac68503ae 0x9340f14bc58ab2 0x34e617d82ce9a6f) (w 0x34ee17d81d71a65 0x1a2a69ec2f70d15 0x1941134d3f85de 0xbd43454d418bc2)))) (q (q (q (w 0x351602f84189a87 0x105c60b844507bd 0x109423c8a0e9a8f 0x4c4014a0f8dae) (w 0x3526466800f0012 0xb821bdc37b1595 0xcec397835b0622 0x2b2e15382cb048e)) (q (w 0x352e297808102b1 0x35360eb82a90599 0xf7a4b0c27b12c1 0x280a25cc0270972) (w 0x27f628989fd02f2 0x2fc3e1897d1091 0xa40f14a038176 0x35461a887c29a9f))) (q (q (w 0x27826a9c59d1295 0xba434549e1832e 0x3c00987a09aab 0x26a26abc7b10012) (w 0x2a6a4d4c51d0946 0x3a6acc6710da6 0x29426adc47308fa 0xc4411f4d5d933a)) (q (w 0x357e35986af04a2 0x303648180091819 0x5e01080170441 0x946b0c0190441) (w 0x250e34189429ac7 0x16f261ac4a31869 0x176c6a94d658c26 0x255e29389569aa7))))) (q (q (q (q (w 0x118613484610c6d 0x2bbc567c673159d 0xdc436d83ad1532 0x3f44074aef8602) (w 0x1bf637e811c9acf 0x2cda6b4c36d1865 0xb826b5c68701be 0xb4451d8215133a)) (q (w 0xbec153881d037e 0x35be084880e9adb 0x35bc3ac8101101d 0x30462748c109ae3) (w 0x35ce4058d71101e 0x28444fb849d101d 0xb842e181ff047e 0x28ec580899d0bde))) (q (q (w 0x35b4153881d037e 0x202c3438d7101be 0x1e4a2e1cd73104a 0x170c17182fd19be) (w 0x1a2a2e1cd73100e 0xbf43c985ef89ba 0x17ba6b6c5c305c6 0x359c3c94d7185e6)) (q (w 0x35c62e18d711aeb 0x35c43f985e11031 0x359c6a187929ae3 0x170c6b8880709b2) (w 0x1e4c26e8d3c9ae3 0x170e2e187f31ace 0x170c6b3c1f91031 0x35b46b887ff159a)))) (q (q (q (w 0x1fca2e1c2a7104a 0x13746a147f39a7a 0x75400c82268fff 0x35b46b787589adb) (w 0x29c17d85c305be 0x35bc6b382e09adf 0x4326b7c2fb054e 0x88a6b8c1f7015a)) (q (w 0x40412d875903aa 0x4242e181f105c2 0x88a6bbc2a705f6 0x1d640ea8b391596) (w 0x170c40e81bf0202 0x35dc17d81091ade 0xe2a0dfc80f1ace 0x13dc495438b82ee))) (q (q (w 0x13746b988068b87 0x7fc552475989ca 0x35d43ac87f2903b 0xfac40c41bf837e) (w 0x1fce07e87928eb3 0x337a40cc0490241 0x13a46564aa585c6 0x18845284acb893a)) (q (w 0x35be2ce8bb29acf 0xf620dfc1bf0ff5 0xcd46a64d73888a 0x2aa26bac3050d0a) (w 0x31ac561872f06d6 0x31ae1b889b89553 0x35de2e7845b07ed 0x35e634183c90985))))))))) (q (q (q (q (q (q (q (q (w 0x8aa683c6271a0d 0xab41704d7b83a2 0x259627c89649afb 0x35fe22682530c31) (w 0x130a4cac9951431 0x18a458a4d818ce2 0x3616229859a9b07 0x361e24484f30b35)) (q (w 0x271a6c4c2490c31 0x3f43fd49c78a22 0x1840974d8b901e 0x16744a64d8d8616) (w 0x363e1778cd0929b 0x33626c8cd8b0f25 0x123c2cc4cd98a5a 0xd2c4c64d938366))) (q (q (w 0x365e2718d909b2b 0x58425e86831721 0x1fcc3fd4b91897e 0x203c0df87f705de) (w 0x1fce6cb81bf8d16 0x1d644128555099d 0x1d663f98813101e 0x201a3f9c3e5099d)) (q (w 0x362c3c984e50eb2 0x1d66407849d09a2 0x1d6440584dd1b21 0x22743cf41bf837e) (w 0x1e4e2268cec8eb3 0x32ca25cc4430971 0x1b446b3479f8daa 0x1fee27489428fef)))) (q (q (q (w 0x25e2403c4f719dd 0x1b7c6ca480b8d0e 0x204e17d8b38901f 0x2f02412c6d71679) (w 0x1a0c3fa489d8d0e 0x250e21e8cfa8feb 0x25d24bcc67d19d1 0x1a1c5be49758d02)) (q (w 0x2cf60d68d4a9673 0x35325bec4e91a11 0xc2469a4bc18d0a 0x25362ed894c9967) (w 0x22aa3ddc5210f75 0x1a3459548ab89e6 0x2fce3438bf29657 0x2292507c431141d))) (q (q (w 0xbe44df48a58daa 0x24ee001893a937f 0x2cfa5a1c6d31685 0x2eb45cb4b3f81ae) (w 0x274e0c889d2972f 0x2d925d6c6871859 0x9c6384b658d02 0x2aa636c8aa8985b)) (q (w 0x1aaa5e4c6d91791 0x1b8451746ab8d0e 0x319e3438c66945f 0x2d7a577c1a715dd) (w 0x9c43004b5f8316 0x180636c8c8884e3 0x1d603a800300ed 0x1de151822f0549))))) (q (q (q (q (w 0xa8e24d84250931 0x396072800501d5 0x32ca075c2f302cd 0x12845f942a58556) (w 0x126e02c893a8933 0x30b249dc42b17d5 0xdfc6464beb860e 0x2d7e26b8b5e97e7)) (q (w 0x572300c6810c01 0x2ea2223c443088e 0x2c6014c2d839e 0x4c0224c038006) (w 0x2a5c4f287a2808b 0x2a5e6bf816093cb 0x27bc2564c718d6a 0x322636989e293df))) (q (q (w 0x323630582910cc9 0x169a659c4450d69 0x33a615f8cb7996e 0x32e401485b307b5) (w 0x11ac2ff891e8b67 0x33be346867a99db 0x33ee24484f30b21 0x34262aa84ef1b25)) (q (w 0x34d602a81f7044d 0x352e07d80f1105d 0x12fa607c0df181d 0x102660784c30812) (w 0x353627a81b5025d 0x88439781f51a21 0x67c1d18435021e 0x1a1c0978c531786)))) (q (q (q (w 0xa9c0308003000e 0x7541658343068a 0x35ac33c85c301ae 0x1b24471419f860e) (w 0x21e43974d1184ca 0xe8c1d382211a22 0x19cc0308007072a 0x35c0ea82cb054e)) (q (w 0x344627583071ad6 0xec4364890912c1 0x158c43c80089acf 0x43c43f86cf0ad6) (w 0xddc48483689aff 0x362e132822086d3 0x36462fb872f12c2 0x19cc01583d11afd))) (q (q (w 0x43c1b482a91b22 0xb2c1a08d6b054e 0x5ba6bfc00703aa 0x13fc282872f04c6) (w 0x130c2258541086a 0xe941108d7f0046 0x19e433986871ace 0x43c1b482a91b22)) (q (w 0xd141a18d6b054e 0x1c0ea82cb0682 0x1840cf84eb1a22 0x130a087c30701ae) (w 0x109c21983b70a82 0x89c14a85ea833f 0xf401f85d50442 0x19e41558d91033e)))))) (q (q (q (q (q (w 0x1a1c1688ae7038e 0xda61a18335068a 0x10a428183db0985 0x1a1c2fd8aa90d32) (w 0x1a1c33d8335068a 0x18bc37283b09a23 0x19ec2ea895d04ce 0x1a1c10b8d110bd6)) (q (w 0x85e16181c3068a 0x70c19a887912c1 0x170456f826a8587 0x85c2fc859f0e5e) (w 0xdc01f82c3198e 0x49c1a080f9007a 0x13dc09583690386 0xde06b8307021e))) (q (q (w 0x235c46f8ced1161 0x1f743e081790a2e 0x2aa210bc4d110fa 0x85c0e188e311ba) (w 0x67c07780ed042f 0xc8c2758687006e 0x70c0938343068a 0x43c27b812b06d2)) (q (w 0x85a01bc0d7060e 0x12841dd80f301f2 0x35c1b481c3006e 0x13ac27b810f060e) (w 0x49c1a183450646 0x23744b040378256 0x19e40cf803d0442 0xa940eb82d1038e)))) (q (q (q (w 0x35c343812b006e 0xd14275810f060e 0x1b3a01bc343066a 0x2e6c43740ed8c5e) (w 0x13ac06b8687006e 0xdc27588d4806f 0x8fc0f98220806f 0x67c21a805512c2)) (q (w 0x71c33c82ab1786 0xd041a283350686 0x35c34382cb05a2 0x3ce01b810f060e) (w 0x21ba0cfc3bb033d 0x13041db81f381f6 0xb3c5cd86790556 0x43c18380d70d0e))) (q (q (w 0xde07981c3006e 0x2384458851718e5 0x3e40f942178f96 0x3c4077886e83e7) (w 0xd141a181f3033e 0x43c07981c3006e 0x1ee201bc0d70d0e 0x1dc2079c773031e)) (q (w 0x3ce07981790306 0x1754087c5f7150d 0x7ce26f88b0833f 0xa96238846d1179) (w 0x165a161cd850b29 0x34921b4c4830a5e 0xddc54d45c189ce 0xbfc0fc8acc8dcb))))) (q (q (q (q (w 0x25761538d388ee3 0x2a42541c3831505 0xf2c6a24a8787d6 0x121423d800895bf) (w 0x331e3698b9e98e7 0x344658e86110d5d 0x34e633486750985 0x1c3a098c1bf0261)) (q (w 0x6fc116470f837e 0x60df8000845b 0x35ba0dfc4ff0ad9 0x73441a4d458bb2) (w 0x50c0af4d6791ae 0x35be00280250042 0x227a6bfc46b0c85 0x23ac0098009001e))) (q (q (w 0x182423f865a9b0b 0x13fc22f8d569b23 0x112436a8c6316c6 0xd143408b95126e) (w 0x36541b8879a9b2b 0x32ce2218cb29b2b 0x1ac435a868f0a79 0x360e6c18c629b2f)) (q (w 0x3666114801b0445 0x59a4dac6731369 0x2e43e44b27964e 0x6d4277859a9b37) (w 0x94c12881609b3b 0x28b60e28a2c9b3f 0x16c5b3807b0139 0x94412483ae9b43)))) (q (q (q (w 0x36960ef85b89b47 0xd526d3c307188d 0x289a6d4c22f0472 0xfd42e84dab85f6) (w 0xbf45804dad83f6 0x26743674daf81a6 0x36ce129808c9b63 0x230a651c32b1945)) (q (w 0x12f26dac8b109b2 0x36de1e580d509ee 0xf2c25e80190831 0x35ae17d8d6a9b73) (w 0x36ee34380df0985 0xfda57bcaf710f1 0x2d2c43c4dbd806a 0x36fe2eb85ce9697))) (q (q (w 0x17326e0c5db0b6d 0x17dc6e1c5cf0082 0x2ac3934dc58bf2 0x17ec5ab82cf0cf6) (w 0x29c09740ab8bf2 0x371c07d87269b8f 0xb026e4c12f01aa 0x32441704dcb839a)) (q (w 0x353606a8d4c9923 0x19ea6e6c0d5025d 0xa9c2fc85fb093a 0x2b7c3934dcf8d0e) (w 0xa7c101848b0202 0x17542f085dd007a 0x23ac46683eb1766 0x138c26e88bb17ae))))))) (q (q (q (q (q (q (w 0x8ec2fb823509ca 0x17e421a84310856 0x374647d872789a2 0xb8c1778a2905c1) (w 0xbdc41f887903f2 0x20fc6e8868a907f 0x10ac21884351aae 0x190241fcaf711f6)) (q (w 0x3f441f46418bfe 0x10ac218843517ae 0x353c2da442b90f2 0x26ec0b344318b6e) (w 0x20fe01e8202886b 0x28a62ee85e10539 0x136446e88bb1766 0x17e411d85f7046a))) (q (q (w 0x8d45144af78856 0x2422514c42b0476 0xa6c14e86571a12 0xa6e215823b046a) (w 0x86c15081b31b91 0x23ac14d821d0bbe 0x28a445d84df11ba 0x1344215823b046a)) (q (w 0x2bdc46687270f62 0x17e42fb8b4b0437 0x8745748202843b 0x17dc10d85cf1b8a) (w 0x1c9c3d885f90476 0x9c05483b88437 0x8d624e85c0843b 0x14a433f849d18a5)))) (q (q (q (w 0x3f46a187b08477 0x21e421588910436 0xa9c170421b91ba 0x86e10d88fa8537) (w 0xb82150c9530711 0x3304687442b8cda 0x1c9e34185b68b83 0x28aa514c1970719)) (q (w 0x28e42004a2b8a22 0xec1fc4a398b46 0x1b241b888788077 0x2ba62fb86d90bf6) (w 0x29262fb85fb1491 0x240c4488ae91211 0x2bde19182bc95d3 0x13945a5cd4315d1))) (q (q (w 0x2ed446e4bb38f62 0x17e42b986e911f6 0x240c45d869b070e 0x23ac36b89088bf3) (w 0x2ba44818bb30bf2 0x23ac24488ba8bf3 0x1a2c374c4e309ca 0x17d42fb85f90cc2)) (q (w 0x2ba417a89030436 0x138c5a545f98f62 0x17e448286dd11d6 0x2d2a2fcc7b11206) (w 0x17dc2fc86610dd2 0x1ec4481821b0bea 0x17d633f8b928437 0xd7a2fcc4e31a85))))) (q (q (q (q (w 0x122c2c9435f89da 0x15545f688fa8dd3 0x2a546a1889091f7 0x23ac3d885fb1212) (w 0x23ec484490391ba 0x137427288cd1176 0x237447587b11206 0x1ec45b988bb90f2)) (q (w 0x242436a8a4891d7 0x23ac17a889110f2 0x2aa47dc7b1120a 0x301419188f50d0a) (w 0x5fc2888bfb13d6 0x373c08487eb119a 0x217415388dd020e 0x23ac17182ef10f2))) (q (q (w 0x1ec445d84e311f6 0xbfc1d840ab8436 0x165424584fa8437 0xdbc10d47eb8b2e) (w 0x17dc2fd8b8e8437 0xbd444888791212 0x2ac2a387b111d6 0x1b842988ca68157)) (q (w 0x17ee06d898e8bef 0x1ec6209840b0b71 0x175242ec0eb0d15 0x3f443c4891899a) (w 0x331a055c8dd0156 0x1b4c5b148798aba 0xe0436b86cc9177 0x23761a28d50919b)))) (q (q (q (w 0x21943ef8879112d 0x9407148eb9112 0x2d92071c0bd1752 0x21fa47ac3450dc2) (w 0xb0247dc87d126e 0x26c2481c1cd0656 0x1edc3c787b50da6 0x2302482c7990f52)) (q (w 0x242643587e310f2 0x105a4c7c0f50fcd 0x105a4d8c5dd0912 0x178c3324a498bba) (w 0xbf44cd4ae98c06 0x263c4384b4b819e 0xd1437083b2931f 0x1ed46ca87b6971f))) (q (q (w 0x8042e84b938f32 0x329e2ee8bbe9767 0x2e3e18381b5171d 0x331e2eb86211641) (w 0x353e3e0834b10c9 0x2ac1b888011339 0x180c2f185b89aa3 0xd8c1b2870e9b2b)) (q (w 0x218c05e887e86c7 0x372618382ca9b8b 0x2ca44f183110e61 0x2b5c6ca81c30496) (w 0xcba398c0ab0d1a 0x8469b432f89f2 0x2e161b88b849a6f 0xb826cac8731116)))))) (q (q (q (q (q (w 0x22226e7c1c7038a 0x36fa6e8c6d50da6 0x1b2a6dfc59d0c42 0xc045664dd386e2) (w 0x23ee47d88469bab 0x375e42a86dd10bd 0x374a4c7c98f0f51 0x218c42388490d1a)) (q (w 0x376643188490daa 0x16d26edc62f1911 0x18440f14ddd8bae 0x37762ce8ddc9bbf) (w 0x8fa1b5c0ab06d5 0x2ac452423f8156 0x1bbe05586ee914b 0xcea19fc0ab067d))) (q (q (w 0x2ac4f3433b8156 0x1cbe055872e93cf 0x2aaa54cc0ab1531 0x2ac4df4aab8156) (w 0x2676055899c937f 0x27a258ac0ab1629 0x2ac59649e98156 0x2b1e0558ac6965b)) (q (w 0x2d1253dc0ab14f5 0x2ac0044b458156 0xb5605582d48013 0x29fa564c0ab1591) (w 0x2ac4bf4a7f8156 0x2d9e0558b6692ff 0x4a007c0ab001d 0x2ac56d40138156)))) (q (q (q (w 0x2f8e0558be295b7 0x2c125fbc0ab17ed 0x2ac0234b058156 0x2f960558be4808f) (w 0x2a4a5d6c0ab1759 0x2ac3004a938156 0x2ff60558bfc8c03 0x2f22554c0ab1551)) (q (w 0x2ac6284bc98156 0x317e0558c5e98a3 0x2f2a4ffc0ab13fd 0x2ac63f4bcb8156) (w 0x28be0558a2e98ff 0x2bba2a2c0ab0a89 0x2ac6af4aef8156 0x35760558d5c9abf))) (q (q (w 0x356a4b0c0ab12c1 0x2ac6394d5b8156 0x116055804498e7 0x36826d8c0ab1b61) (w 0x2ac5164da18156 0x2ae0558d82945b 0x209c4108dbf1035 0x1e6a40bc1c5102e)) (q (w 0xb2c6c1c2f9060e 0x6d43e64de18e5e 0x1b8c4df4de3834e 0x3796004884c937f) (w 0x1e6a6f3cdd510d1 0x1a926f4c7951746 0x2ffc16a46a58a32 0x218216ac3450d02))))) (q (q (q (q (w 0x4c4344deb9bb2 0x3c44d4ded8012 0x1dc26f7c0090026 0x178420b4df1854e) (w 0x1b6c36c88ec9be7 0x2efe2ef8bbe9beb 0xecc6fbc34106d5 0xdac1d64df98762)) (q (w 0x37e413d82870e5e 0x4c0078de49bf3 0xecc143836a9bcb 0x3046f14dfb875a) (w 0x74c30385b89bc7 0x7146f34dfd8bca 0x440e38007001a 0x229415489609bcf))) (q (q (w 0xd145ff82cb059e 0xce44b048a58d02 0x2f265e4896e9bff 0x380600480130eb9) (w 0x380e1b589610761 0x1b546fd83490672 0x2ffc36a8bc89c0b 0x38125e4c681068a)) (q (w 0xd9c4b04e07836a 0x2d4a704c3b3075a 0x382419c8b1512c2 0x382e1548b3296a7) (w 0x19f4644864918e1 0x165c34686b30d6a 0x383e6a886ca9c1b 0xc8417081651ae1)))) (q (q (q (w 0x33c26b8c23f055a 0x1b443984cf18bb6 0x1e3c06087988e63 0x20430c4e119436) (w 0x1ade0b086b700fe 0x1ad2709c38301d9 0xbd43cd4e15867e 0x25ca70cc68b1c2f)) (q (w 0x25ce1bf899d0676 0x1dba70dc0ad02b5 0xd1c7014e1d8302 0xcde36d8dfb066e) (w 0x380e369833f1c19 0x383613f828b047d 0x1f0a62fcde718bd 0x36aa70fc1b50352))) (q (q (w 0x86a710c68503ae 0x2e4c3ce421b9bfe 0x9ec1438d709bff 0x1b1a6b8c3710756) (w 0xff422c8e2388b6 0x19243148e149c4b 0x4c00780149c2b 0x29f43cd4e278012)) (q (w 0x38a60e585a494fb 0x38ae34089e90d65 0x1e3c06380d90f41 0x38be36b8c989c5b) (w 0xec2701cddb1c05 0x38c636d8371050e 0x3802701c5311c05 0x3c6f64e01801e)))))))) (q (q (q (q (q (q (q (w 0x38ce1b3823e9bdb 0x38d644d85e11295 0x213271bc1f905c1 0x2ea44114e39814e) (w 0x86c7044e3b8386 0x8aa10dc6e10346 0x75c6ba85e712c2 0x38ce1b68e329c7b)) (q (w 0x38d61de8e350f89 0x38fe4f4825b0441 0x390636e84790b2d 0x2a624ffc6e313fd) (w 0x390e7048aab04f6 0x173a6bbcd770ba1 0x1d0c3214e459546 0x884123899c8c87))) (q (q (w 0xf1c20c474385c2 0x35a43974e4788fa 0xb261648e3e9c93 0x38fe33d81f11421) (w 0x5ba724c2a71c91 0xff420d446188c2 0x39360e989bc9c97 0xdea727c6250b9d)) (q (w 0x166a1bdc23f1422 0x11ac4aa4e51891e 0x1b7462549559432 0x2afe1a88abe9ca7) (w 0x344a4dec9bd047d 0x2b944de4d138bc2 0x8ac12c89e91782 0x75c03685e7044e)))) (q (q (q (w 0x33c19d82ca937b 0x144c0c889549783 0x16dc0138d7292ab 0x1646894d738b76) (w 0x147c29780129a27 0x17fc3af84ac9cab 0x1efc1a588488ebf 0x396631986ce9caf)) (q (w 0x2cb272dc267067d 0x6bc72140b7816e 0x390e3168c88965b 0x397630283c50b71) (w 0x35ca72fc4ff0a79 0x3792730ccab15ca 0xfda731c51d0a5a 0xf342dc4e658c5a))) (q (q (w 0x38a2733c5e703b2 0xfc1dc474b8e96 0x34762ed8d1c9c53 0x1d7a734c45d0831) (w 0x11c42bd475f8782 0x156431b4e6b832a 0x28443654e6d8ee2 0x166a737c2870726)) (q (w 0x11fc3324e718906 0x2cb617f8b2c9ce7 0x1b2473782ad1cd9 0x351c4c34e6d9422) (w 0xcde0d783369a8f 0x2ae26fdca991bf5 0x2a641d94e6f8646 0x69c6fd4e75834e))))) (q (q (q (q (w 0xdd413d83b09bf7 0x7141114dfb9bf6 0x69c6fd4e778386 0xab408785be9bf7) (w 0x9f411f410f85c2 0xcfc4ad427d8512 0x38cc1d5495b8a62 0x39e617f82950c16)) (q (w 0xbfc5a9868d1ae1 0x14742968dec9ae3 0x25fe12d897e9cf7 0x264e0e68993095d) (w 0x1b2c3cfc79f06d5 0x19363268b049cfb 0x1a34364845f16c5 0xb843768c90960b))) (q (q (w 0xeb4124836a9cff 0xd2c0d389c312b2 0x3a061ef841a9387 0x3a0e3fb860b1339) (w 0x19f42da8ddf0b75 0xf340f085ba9bbf 0x3a1e58a83ae9d0b 0xf1402284750cc9)) (q (w 0x16dc2da868f17fa 0x3a261768166808b 0x269e4d389610451 0x2b5c4bc866f0089) (w 0x318a022c6030cfa 0x18bc2e74e8b8c5e 0xf340ec8cf09d1b 0x97e12f881c9d1f)))) (q (q (q (w 0x174a722ce450ba1 0xdac7454e9187ce 0x112745cb150692 0xbfc10d40458bc6) (w 0x30b66168e328437 0x1f12574c48915d1 0x3a4e0098009001e 0x2b323b2c7650581)) (q (w 0x2ff274ac7fd05fe 0x75c730497992f2 0x14b45bf4e61860a 0x28b47464e978a3a) (w 0xf144fa4e8d847e 0x18843118b8093eb 0x3a6e305823e9d33 0x357264ac6231929))) (q (q (w 0x3a7619f83530c52 0x31f274fc1890f99 0x11dc04f4ea18bae 0x3574317833e9d47) (w 0x18dc528433f86a6 0x1abc5788b1c86a7 0x27c12e829c95e3 0x14e43574ea5814a)) (q (w 0x10fc58e4ea78c1e 0xd4e58283529d53 0x2072754cea90d5d 0x11346d94eab8c5e) (w 0x2a1e2768a869b67 0x36ba6b5c2a71ad5 0x139c11d4daf854e 0x39762f18e5c8477)))))) (q (q (q (q (q (w 0x2f1269ac3031a69 0x15ac5414bc58da6 0x342636b8d089507 0x2292372c6db0dc9) (w 0xc145e448a5860a 0x3a163428e849793 0x3252574c6dd15d1 0x19f47534c958bba)) (q (w 0x2fde2b48bf69d4f 0x39222a2c3930a89 0xc1471e4e49860a 0xdee19d837a9c7b) (w 0x37e2704c2ff1c11 0x6bc4ff4df9860a 0x31ae36c8c6a93ff 0x26f2718c2ff1c61))) (q (q (w 0xc2c6fd43098612 0x2d4e17f8b52937b 0x10226fdc6d11d39 0x1c6d044098d0e) (w 0x382e1538e0a9b43 0x38524b9c2fb12e5 0x1b544e14e158da2 0x39e636f8e789387)) (q (w 0xb22730c6851cc1 0x1b546b842c9858e 0x1a041a8896a9ae3 0x151617c854492d7) (w 0x31aa624c2e51891 0xc0462f4c6b85fe 0x36860d88da098bf 0x12c24b3c72312cd)))) (q (q (q (w 0x14c45b24e9d8782 0x1a4474d4ead86a2 0x198a74dc6b30d6a 0x348a315c4750c56) (w 0xeca73dcbc51cf6 0x2bda6c4c6b11b12 0x11cc0044af79312 0x2ddc4ac4eaf88fa)) (q (w 0x3ac625c841896ef 0x3ace0c881970f1d 0x15ae2b583831cb1 0x1f0272cc0911d45) (w 0x3ad64238ea38182 0x36a41a983110709 0x6d418382d49b53 0x2f544ce87f685ab))) (q (q (w 0x33ce2398cf29d6f 0x1674750824b0861 0x38345058e8c8497 0x3ae617a87989c1b) (w 0x7140e48bcf104d 0x4c00483bc9d77 0x19a43594ebd801e 0xab47464ebf8cde)) (q (w 0x7e44ce82e10cee 0x3ae61748eb89d83 0x702761c989114d 0x95c1168707005e) (w 0x1aba017c3250652 0x92c69041c18d1e 0x164a116c5d70c06 0x190c2bc424b88f6))))) (q (q (q (q (w 0x324250898084af 0xca61b88b04864b 0x12f2321ce8b125d 0xf544ec8707804a) (w 0x1a3457589289303 0x7fc11f4aeb8cfe 0x5b4639809e9a43 0x14b46a4416d826e)) (q (w 0x17644db4ec58a3a 0x25fc1d94ec78b3a 0x93c0f5497f875a 0x8fa764c2231b32) (w 0x7644ec4ecb84b6 0xee44a54ecd8b3a 0x6740b6494b877a 0x10ec1ed416d80f2))) (q (q (w 0x3b4624584209d9f 0x1752769c0c91099 0x13cc6704ed588aa 0x3b5e0d68c9299c3) (w 0x10dc0078013076d 0x1a2a76cc3d5079e 0x5fc3ed4edb964e 0x3b7e09c80129dbb)) (q (w 0x3b626fdcdfb1319 0x10a42b64ee18c5a 0x3ae4345456d884a 0x14842998de49dc7) (w 0x8c00e809e9dcb 0x73476387aa9dcf 0x3d44924ee98396 0x35444f4eeb8046)))) (q (q (q (w 0x11540074eed818a 0xedc6924eef8876 0x2400984370776 0xb0c3dd8483001e) (w 0x13d429489650b36 0x19f47504ef18dba 0xa8615088a89d43 0x19fc290849f0975)) (q (w 0xc2c03689c09de7 0x3bd633c82e09383 0x7c40dd806b0451 0x3be60a083209def) (w 0x3bee14a83050755 0x3bf618281cf0599 0x2ae1a4836b0155 0x198277fc2ad19dd))) (q (q (w 0x3c06229860b048e 0x3c0e11782330709 0x3c1dd80e10985 0x3b6421b80130012) (w 0x357a782c67f0c1e 0x482783c68d0706 0x100a3b2c0b90eca 0x3c044f144038e26)) (q (w 0x3262389c6271aba 0x2d5c0f34f018a9e 0xd141538ba905f2 0x1ae606b86b89e13) (w 0x361274dcb151d35 0xb32785c5210a66 0x70c0e38345060a 0xbbc17a88489e1b))))))) (q (q (q (q (q (q (w 0x71c0e28e949e1f 0x3c4623985909d2b 0x210a789c0a701c1 0x19cc1a28efd0c32) (w 0x210e33f8529163a 0x3c56279847d0b21 0x198278bc2f911e9 0x33e46924f198c76)) (q (w 0x14a433f8ed91e0a 0x3c1621b83ba99f3 0x17ec3388ea7001e 0x3b6467c8d25064a) (w 0xbfc5d543258a52 0x33e62ac8e429757 0x2672692c30b1c0d 0x34f43d44e07941a))) (q (q (w 0x1f545cf87c09c87 0xa16142823e973f 0x1862753c1670d15 0x237472b4da39b46) (w 0xa76123829c91bb 0x108272bcb0b0d15 0x12ea78dc4f700d2 0xb8278ec3c909ee)) (q (w 0x2ffc3fc4f1f8402 0x3c8627b8cac97ff 0x27060e289c11011 0x106a66ec6df19b9) (w 0x2202791c5e70792 0x3bea792c05900ca 0x30b61a28c2d0dbe 0x1a2a793c1d71751)))) (q (q (q (w 0x241dd4f299e1e 0x3cb605480e09e57 0x269e4d383671af9 0x3292797c4350d15) (w 0x840f14f3181aa 0x1b4c7838d589e67 0x28de24f8a369ab3 0xd62108035082d)) (q (w 0x19e458a83951865 0xe2e195838a9867 0x22783c0df0f41 0x1ba279ac47508fe) (w 0x19dc60a46e9835a 0x3cde1b38a4e982b 0xa6e0fc82fb0535 0x16f279ccd430f51))) (q (q (w 0x22a279dc1e107aa 0x644195838f12a6 0x3c263408f0892a7 0x133a79ec3c10e65) (w 0x216a79fc55509da 0xbbc447883d1be2 0x8fa41ec2f505ee 0x1a545e985cd1416)) (q (w 0x3144364866f0d26 0x223e1b886d90c42 0x282e54a86711e7d 0x1eba7a0c2fb0445) (w 0x1a2c41e8f4381fa 0x23e448388db10ee 0xbec3a182ca907b 0x1d0e15381f903aa))))) (q (q (q (q (w 0x3d161f585e10ba1 0x33a27a3c2f116e5 0x2fb2674c1cd0782 0x23a445c8f498aaa) (w 0x137427184e51196 0x21dc47c883d1e86 0x2c0241ec90711b6 0x139c267487781be)) (q (w 0x13946a148b9893a 0x23a63118b209197 0xeaa47cc66b099d 0x305c1db42118422) (w 0x152e2a58576920f 0x15de25e8f310975 0x254a125c55b0495 0x984560495384ea))) (q (q (w 0x2c863698c209583 0x2b418a814d027d 0x52c0154f3182ca 0xee41198253049e) (w 0x330430c8407081e 0x1acc35a867d099e 0x101e05681651e62 0x10a421787bb0929)) (q (w 0x12243fa8ea8881f 0x127c28e868f081e 0x2a6c471440f8cfe 0x14740b285948f77) (w 0x20446ac88e29e87 0x1a3c7a189a90a16 0x5942854d598a3a 0x16543478d590cd6)))) (q (q (q (w 0xcfc46c41658a3a 0x26a4408886f11c6 0x17bc3d34d59829a 0x142c11884071e87) (w 0x1ad4335867d0c32 0x25f475c8d590d66 0x165434784290372 0x1644245848902ca)) (q (w 0x4fa6acc3870a3a 0x2b42038f4b847a 0x10a425189a91e9b 0x164424481650d1e) (w 0x3d3e28e85950352 0x2b9c1fe812d0839 0x16742d585af0b5a 0x3aa4688867b06aa))) (q (q (w 0x10a421786b30d5e 0x4fc155800b0d1e 0x344418a83550296 0x142434784290d66) (w 0x1ad41198618825b 0x19f40568f31027e 0xe1c28e8429025a 0x238a096c4890352)) (q (w 0xe3a284c31116c6 0xd5418484350dee 0x344419185fd0a12 0x19ac35986af1d52) (w 0x237c13c812d0a16 0x35640d48f4f1022 0x5c43478429070e 0x12240b284650b2a)))))) (q (q (q (q (q (w 0x268a096c51d0b22 0x14742ca85731e9e 0x25dc69f88528613 0x221c3d384dd0d1e) (w 0xbbc3cd45098a3a 0x12247a685948b57 0x200420345af8b22 0x128c4d485af035e)) (q (w 0x10a409683090a12 0x12240b285950d1e 0x1e1a096c51d0b22 0x1e0c54385910916) (w 0x14742c8848b025a 0xc2666083f8825b 0x3264203c0fd10fd 0x6cc24a84a30b82))) (q (q (w 0x1a3c21785910b2a 0x142609684290a3a 0x14244718c9911b1 0x10a421781b3092a) (w 0x14742ca85910d1e 0x71411f4509825a 0x42c1fc85cf17a6 0x194432484cf1982)) (q (w 0x53475f86b50c16 0x10bc25189a90276 0x4e40b285910b2a 0x278a2d7c51d0d1e) (w 0x16bc40888e31c2a 0x4b40b285950372 0x14742c8848f0a12 0x137426c87a28def)))) (q (q (q (w 0x1e5c76187288f0f 0x1ad473c8401086a 0x2b4798810b07c2 0x26a41e084cf1982) (w 0x1e9c3d587990946 0x164423287a30f2a 0x394c096878702ca 0x6bc34789771c22)) (q (w 0x142428e85950dee 0xeac16c85ce8803 0xd9c32a86510c92 0x42c09f8ebf0d6a) (w 0x170466080ad1e62 0x164421784a31352 0x14742ca81af02ca 0x12c1e08a3e8ca3))) (q (q (w 0x235c42982ef1162 0x384420086510f06 0x123c37b8977035e 0x16540b8868f1ca6) (w 0x1e1c28e859108ca 0x1e9a200c12d0a12 0x1e1c32ac8871a86 0x8cc33e86188def)) (q (w 0x3cc409f86b30d6a 0x6b437b89a9015a 0x14242008495036e 0x1a3c214842f025a) (w 0x59428e85950b22 0x123c32881b8825b 0x1ad4119867d0c32 0x2b4798813f0d66))))) (q (q (q (q (w 0x16442ca868f0852 0x10064d481650a3a 0x10040d685af0929 0x16442ca8429085e) (w 0x326446944018a3a 0x6cc2e0840f092a 0x10a421784a30802 0x14742ca85910d1e)) (q (w 0x103c4614401825a 0x16442ca81b30a13 0x16be200812d0a3a 0x214c285833d0295) (w 0x1474347849f1622 0x1e946da8d428297 0x1a3c38286b30296 0x16bc28481b7110e))) (q (q (w 0x14742ca859102ca 0x142a0a5c12d0802 0x127c5888c531e5a 0x52c15a88c30cfe) (w 0x1a3c2d78509035a 0x4b428e85950b22 0x404436414b8802 0xc540a6813f1186)) (q (w 0x103c0b285950a16 0x16440a5812d0916 0x6b6347851d0d66 0x103c0d684a31185) (w 0x14742c8814b0916 0x3cc42ca41ad825a 0x6b4347866b0a16 0x3d3c46144018a3a)))) (q (q (q (w 0x16440a5848b081e 0x4fa284c12d0a3a 0x259c36545af815a 0x9e432288d30eb6) (w 0xbbc2d781af110a 0x186411985090f4a 0x142c20086b50bfa 0x6b4335867d0e0a)) (q (w 0x122c2078781119e 0x594096814b0912 0x16542c8817108ca 0x4b628e868f0852) (w 0x25f442882ef190e 0x52e3d2868f0a3a 0x23620b2c0990139 0x5340a788e31c06))) (q (q (w 0x139c40886b30a16 0x1a3c0a5867f093e 0x19ea0a5c12d0a3a 0x2a42618c2f0b5a) (w 0x1abc09f80050166 0x2a633f86b3062a 0xd5405483730f75 0x142c18a8251047e)) (q (w 0x13cc24f86b30d5e 0x1a3c40888c30cfe 0x2a60a5812d0a3a 0x1a3c05489750ca9) (w 0x2a609684d10a3a 0x22144698a9510d9 0x2a427387a51a86 0x2a609684d10d1e)))))))))) (q (q (q (q (q (q (w 0x2a427a84ef1185 0x13bc47140a9825a 0x238a059c879025a 0x19f46d1414b90f2) (w 0x368a0a6c6b30d6a 0x182c47581a306de 0x23aa0a7c1630ae6 0x15cc0a786b50692)) (q (w 0x264474e414f82c6 0x24245cf88f71946 0x3ae443c816310c6 0x134428e8429029e) (w 0x2a4708812d09da 0x3442059c0b30ac2 0x8fc0598c4b0cfa 0x147434784291c56))) (q (q (w 0x209c0a589a9027a 0x41c3dd40b390f2 0x2ce059837d0d1e 0x4f60e381c90cf5) (w 0x1dca0a7c2f510c9 0x1dea0d6c19302fa 0xd560d687df02f6 0x19f430c82330b5d)) (q (w 0x3cc435986b51cf2 0xdf60088f4a86e7 0x79401581090865 0x234359867d07ae) (w 0x10a409f8233062a 0x1d4056837d0d1e 0x3941be837303cb 0x10a40d181b7035e)))) (q (q (q (w 0x1a3c4d4851d12ee 0x4b427684e709de 0x1ad21b9c6e10a9a 0x7921ebc60b0692) (w 0x796347897701ca 0xb5c09f83150299 0x7945178c930202 0x13bc4d4868f0852)) (q (w 0x147409684ed09ce 0x5363708b530a9a 0x7960478b671d0d 0x2ff43058e33075d) (w 0xdb40018164862b 0x1fc5b380e70032 0x125454b8da30c32 0x4ec359867d062a))) (q (q (w 0x53409c834b0bee 0x25dc214842f020e 0x139c27789a90d1e 0x1b842cb812d09da) (w 0x22a0a6c54d0a3a 0xd2c63881611dae 0x39c059867d06fa 0x8c40088007027a)) (q (w 0x14744bb8429029a 0x13bc25189a90d1e 0x1b842a6812d09ce 0xbbc3d340b386e6) (w 0x5962a78dd2829b 0x1a3c0b280b311c5 0x25841d540b38dc2 0xa7c37682e0862b))))) (q (q (q (q (w 0x77471983ab12f2 0x2ea415383450dc2 0x1a6c71d82f9145e 0xdf608080e286e7) (w 0x3ab447a85291186 0x100637082f906e6 0x103e4618d1511a5 0x139c11d80e11621)) (q (w 0xb0c21b4509893a 0x14a41a581af1966 0x203427382350a12 0x158637080111022) (w 0x16b60848101076d 0x23622d7c2350476 0x16bc2e0c8e30c86 0x39022d7c5290cfe))) (q (q (w 0x16bc20746198aa6 0x100605984010ac2 0x1ad452b83491e65 0x11f41e2860f089e) (w 0x154c78845af8dc2 0x22e40808cf68c8b 0x139c11d83250aa6 0x19fc2e04651893a)) (q (w 0x158432886558a52 0x100405986e11e4e 0x195640886548ca3 0xd146168cb31085) (w 0x1bb6370869b1c76 0x158459681010a11 0x194432a82350dda 0x103c20080b30dc2)))) (q (q (q (w 0x250459a84b08803 0xb6c18a440f8df6 0x258216dc2ff055a 0x291218ac3ab0642) (w 0x93c110804309ba 0xc54719839b05be 0xbfc35886b30a1a 0x2cb40a08b5302e2)) (q (w 0x1b8416d80b30436 0x74400b82548963 0x1a9c00bc4cf0772 0x142633885810b16) (w 0x164420984510929 0x103c08d4413899e 0x104c03284d1081f 0x10c5c08553085a))) (q (q (w 0x18541278ec90442 0x1ad474d86110827 0xdb471982df0a12 0x19c434889610756) (w 0x28bc68a80b30962 0x286c5a9817105fe 0x12c608486e1165a 0x2cc3568e790825)) (q (w 0x5c417f8a2f1a2a 0x1b845968a1b16a6 0x5a209c67d0cd6 0x104c35a85810b16) (w 0xc54719839b05be 0xb6c25886670cd6 0xbfc080814116a6 0x2cc10d86e1165a)))))) (q (q (q (q (q (w 0x116c13540178212 0x133c1dc800908ba 0xb6e29685810b16 0x1644228843f0011) (w 0x12c4604315899e 0x1374207839b8f1a 0x182430786351e8a 0x154c04b800904d6)) (q (w 0x109c5c04097862a 0x286c0b88097085a 0xbbc15e409785b6 0x46c37d898910c6) (w 0x25c26884ed0736 0xb8433b82db136a 0xe8c58a8c3303e2 0x42400b8323072a))) (q (q (w 0x5c41be8a1b0202 0x2cb410d8b53145e 0x100425580b30dc2 0x345441382ff1a2a) (w 0x25e22d8660802f 0x5e00b8d150f6d 0x38e05e80a701c5 0x5c4088d7111c5)) (q (w 0xb6e380811c8437 0x214c10d832305de 0x5c405d84dd01c6 0x1e9c5968b530f96) (w 0x12ac37080171022 0x2f442940178802 0x238a071c0b5017e 0xdcc784824f12b2)))) (q (q (q (w 0x1b843408ba9068a 0x19f4321421b802e 0x238c46c88d70a1a 0x262440888a7095e) (w 0x214c41a86fb1282 0x16dc1268430862b 0x103e2ce88d88737 0x2d9a1cdc67d0736)) (q (w 0x2362209c39f17ea 0x2941cd84318bb2 0x19f40db88110826 0x238a1cdc6e10916) (w 0x183c209cbd70652 0x28bc02180b30736 0x1e0c02788b11022 0x86c18a81210092))) (q (q (w 0x1e9c07184dd086a 0x1b842008017106a 0x12c638b88a68737 0x1b84059852d0825) (w 0x170456c85708827 0x28c04981e504d2 0xce458a8391073e 0x17f420986b50fd6)) (q (w 0xe6c46b8d670962 0x22c40db8a2f0916 0x10c024804f0f06 0x2cc37083150242) (w 0x20d440884350956 0x1e9c07184dd002e 0x13e200821b10a6 0x1f2c0b9814b0fc9))))) (q (q (w 0x13e02787a70bee 0x183c46b8d670961 0x1b84471832917ae 0x5c41a84350166) (w 0x86c42987a701c6 0x13e02785fd0802 0x24e2a984ed0fe5 0x1cec38d88a710c5)) (q (w 0xdf2051ca1b0966 0x38e02784010956 0x211447b8b350145 0x38c3c387b7086a) (w 0x13c68a80170802 0x51c5310a1a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8052809885671217246543739221180441),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,9335065917328345866392),(23,32038932580277570557501449),(26,8560262142083443753095),(27,8265100717857529208985),(28,113260906135695),(29,1035941177416278159),(34,633901773564567404400195633314),(35,4949472509843348838667799039115412),(39,9335065928873889161368),(58,900812294652559497),(59,1080969475564830864),(73,1013428127752904905),(75,77380144848943670346965168),(81,626466576952150691612978503832),(84,9445872500154973249620),(85,9408979020801700765858),(89,1139534415481282743),(91,77380661380303426583543967),(94,1139516820879220884),(114,954862087519273109),(117,11274821689),(118,9408965504507206680751),(121,711654512695975969),(135,5172588922931881048809895034667170),(138,16118755648478780452339254958772977689),(150,9445872500154973249752),(152,2150128559605231334346751075393563),(153,596759340850327303037004316812),(156,9224371956933029240979),(158,137455329755299),(166,117657945186357),(167,105565330546713),(178,77380661420837475651690679),(179,11274756136),(182,68007944125088694094856325),(207,631419243840446821342454792354),(210,7674552683927042113669),(214,711647910324084761),(223,8265145769249180598430),(224,9445872510601273245915),(241,810742502202318980),(243,1026915284316102788),(244,1026919682362613892),(245,1026919682631049348),(247,179225630400518),(249,117661166739545),(257,819750800968704134),(258,1035923583082487942),(259,1035927981531652230),(261,10921224683487293210665),(264,633883637795520632512018964645),(267,623986464710581285568318504992),(270,7342691439533838475398),(278,5132053817309347941824291428270248),(282,1139534415213011140),(285,1139534415213011077),(287,102266259734690),(288,940931148534558564588303261728),(289,631425591586592153365460287678),(293,68010194893606652984156305),(299,279807697917627081478013059104),(303,8560329707621518287023),(312,37783101241484723672686624),(318,837766848812695697),(322,8892168410377017901201),(333,1040435979809628329),(334,8855301950424768430248),(336,250083535267882065161221439529),(337,1080987069898621072),(338,1080973868241920017),(344,9408938480159858057363),(345,837769598330101906),(353,9445746396616225054880),(356,5131922579947303091869184766943368),(357,846777897163456660),(362,633901773084934039686385827993),(365,26598581893041405328302100),(388,569519521424225367597751271623),(391,604172774547398091968487817364),(398,100067639189659),(399,1153061707239088283),(402,42540427881791579919349884147113296024),(403,96718677547955176494858271),(404,9445881522746383933623),(407,77380144799411770624311449),(411,77077322904561673680732317),(413,851279847053607069),(415,633902378470208070085325897885),(425,77380661434356521609183406),(426,864777999537676313),(427,9298023808193998979227),(428,1135012671898681500),(431,68010194889103605864071327),(433,14610298723676822274079),(436,77380144799411770892746909),(437,1148524020670759074),(441,76473007712827085587652776),(445,77075699505508196780597405),(453,96716463925153882997776413),(474,9408979012007419617453),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(491,9445872508950931841197),(492,954875284611965060),(493,1026932878649892996),(494,1026937276696404100),(495,1026937276964839556),(497,7969862734086948462728),(507,963883583378350214),(508,1035941177416278150),(509,1035945575462789254),(510,1035945575865442438),(512,9335065917328345727060),(513,217901628124159138489723723784),(514,240188780625112002195844497416),(515,17047412889),(516,544758000333999643855835906182),(519,15369789654),(529,14610298737421724516418),(531,923326993851793540),(533,1103486374659940518),(534,932334193106534532),(536,128108474319049),(537,986377388634980484),(538,15100870713),(539,119860593524899),(547,7564052382712339865754),(560,594283460661206683532781674650),(564,106389641527147773028835360),(588,8412688192242479177875),(589,69823878703367138647023751),(596,981902380739747986),(600,32644723624128595989135380),(604,125359158239381),(606,990910679573102740),(610,9261364524272049627284),(671,1135030266232471708),(674,9002880407713986551985),(676,106389051208818866430148639),(677,106389051208812818512216095),(683,77379554463065167451390111),(693,1148555357825917087),(694,1008928926440464542),(699,40546159957511018193840255936633307289),(719,15436906723),(724,37783101282034714451451940),(725,100065759141941),(726,968382234062241924),(727,5132016674272060165488319137218728),(729,4949484888639168088682494141178004),(732,1062977070777794724),(735,1071984270166614182),(737,7859258841835083341957),(759,5704712217),(762,9335043411426850447508),(763,1139540463197888669),(764,6510092313),(765,8449599696438547423365),(768,77078356138407532338520226),(779,1135039063399366828),(780,76473450434699700171563168),(781,1135039063399170220),(782,1135037413527748780),(789,77380144830928721678827695),(795,1080995317645164718),(796,1144046262788145326),(797,1144045712428351662),(800,13577366650333441073200),(801,77078356151939224357576866),(802,77379554481080116186833097),(806,9408924973208125710498),(844,1144052860663316666),(850,14020088505352013185053),(853,636377652609994393283309510809),(858,1153060608667254972),(859,344407298648360227072717044857660658319505),(860,73752334178765874249744537),(882,1148555359034024095),(884,68010268698602296885616785),(887,633901471333153050184327233708),(888,1878034033720860692),(889,3416421),(890,3514653),(892,3481873),(894,217897094246462178012434735124),(897,3547417),(898,139104663273524),(899,8117540287062857785477),(901,3449129),(902,3252551),(903,1783483730447679532),(904,117658348617861),(905,633902378470253115977607078050),(906,169882935853116),(908,1927573629621936148),(909,3547445),(913,3547457),(914,111225787599526599590420497),(915,8707908163813708046500),(917,160950945523554994069216428040),(918,217901628124159125295114387464),(919,869298644079460514),(920,77078356138427326098120900),(921,15385147560759407583300),(922,187475122028636),(924,3514709),(926,9408924976506190790818),(928,240188176162202194881391362056),(929,5172586432544360533714927474507909),(930,6641553030194527731764),(932,9408812373322977894598),(933,231458271494245),(934,3481957),(939,3481969),(940,548888),(942,756685010740740136),(943,37783101282031965873807433),(944,1026900988382969956),(945,229256563753020),(946,1785000614852978234564148384178184),(949,187475121897532),(952,9408879915220948369577),(954,657604719426961424),(958,9445872477612233072813),(963,109961364054101),(969,138554573168781),(975,9408979014204631015586),(976,684627416702812184),(984,8707894637619850805385),(990,1148557007496159389),(994,900800198816596040),(1004,1035925232349929606),(1008,711649014467035166),(1015,9408974489713611079710),(1018,8449622216635707965641),(1019,1148557009375518910),(1021,1031445275377049801),(1023,5704785945),(1025,954843394345042004),(1026,864771401797632064),(1027,1031441426146336915),(1029,990910129817165977),(1031,1139543210634780829),(1033,9334876759545986842757),(1035,10939662436),(1036,693273020434064477219409002513),(1038,8781695141208258961583),(1039,1134987379439861884),(1042,9408924968811891458255),(1047,139647775719556),(1052,9003024538847128756372),(1054,107),(1055,100067236446375),(1062,810728206269186100),(1070,11275010113),(1076,100065357119620),(1083,8449568153646822473861),(1084,1148557008301383839),(1088,1080944183911415920),(1095,77077913376038257987870882),(1096,8781690634859450130598),(1100,117657543164036),(1101,126453636186244),(1102,8117535783463230546077),(1103,1008886589873487968),(1104,544755581855044992760196268165),(1105,5192928284428424143503154749046957),(1106,9408978994412616229012),(1108,11363649245956555579433),(1109,76472860084835697019748486),(1110,604183654732200676539210301577),(1116,1013431976379195590),(1117,1148557008301703358),(1125,4899479577),(1126,77077913403056559163367583),(1134,1139514613868953628),(1140,8892375605650516467910),(1148,1103503968993730758),(1149,990898033108418612),(1153,762601591975068479025706147860),(1154,5608368697541545656344),(1155,4706053881015717925533906032017542),(1160,116561655111769),(1161,123159665344601),(1162,2892057),(1163,828761848849604741),(1164,6936804533563372576901),(1165,6383316631413488566420),(1166,3416445),(1167,309517654397557393561750044704),(1168,1153061708313116883),(1169,15385039454025237831721),(1170,544759509646406076895413289100),(1171,633901773527669425848832401556),(1172,9445881522748330311893),(1173,7969952822025367494789),(1174,9261238419633185661061),(1175,9408979022452780179644),(1176,8302025742199402438809),(1177,3121473),(1178,9408979022454189686972),(1179,1148557007965921461),(1180,77077323035185857238147232),(1181,77077913371520365246292130),(1182,977365238222061640),(1183,9445881521099398504638),(1184,3416405),(1185,9445872495206566863053),(1186,73753182891143743537709225),(1187,101709120864280),(1188,106115288473640),(1189,574474000446768720772995268740),(1190,8523427204579471057065),(1191,8560329705974398525606),(1192,1017897083501608984),(1193,279804977834402326579178184733),(1194,279804977834505925314868682781),(1195,73752777004220180550230217),(1196,9445881522748867313852),(1197,77078356151935922735431837),(1198,9002857885317668872340),(1199,689132662241525788),(1200,869296994543542434),(1201,8117540287063462060180),(1202,77380144799410671112683673),(1204,9445872508951536042172),(1205,1139511872942481555),(1206,9002970478057333629075),(1207,77380144655278989490192553),(1208,7933005284632488460420),(1209,631407152995754114171500994708),(1212,633901773564567400001813487778),(1213,72846230253995843654844549),(1214,9445872513898734067869),(1215,5192923329947298464132501670740128),(1216,70126147164368727669645445),(1217,101715093651496),(1218,8560262140434176327816),(1219,77380144848956865694474416),(1220,3416373),(1221,9445872508950931939516),(1222,9445872508949925167261),(1223,123151745007640),(1225,250091696476507745731731595284),(1226,13171430182774425428041),(1227,7969952819276588228755),(1228,8781695141206178586793),(1229,9334881264245931221140),(1230,1148522920622260386),(1231,19647258430257288647573536),(1232,240188176162224716727684694036),(1233,963858841211764800),(1234,72846340790327503502999688),(1235,70124818809623892112752776),(1236,1139534415481462938),(1237,77380587521269540660576461),(1238,1148557008301629628),(1239,8560158544446727987336),(1240,72846304040972138493558980),(1241,1144045712428294318),(1243,8560320698775009566884),(1244,77380144655278989221634208),(1245,15099961385),(1246,77380661164101506740494489),(1247,72846082535909922618753184),(1248,8892199931175758929992),(1249,631425893596514969358139891865),(1250,8892375605649039736904),(1251,37782510914146418796437524),(1252,4612122898381125427225),(1253,279804976653788186213557207060),(1254,9003029042996780351666),(1255,7969952819276588228756),(1256,73752924578172770226217093),(1257,4612122903329531953181),(1258,65288783381671362859958405),(1259,1148548762098712766),(1260,8560320698775009263749),(1261,9003029041896664555698),(1262,4612100382582213353508),(1263,4612122898381125484573),(1264,711652310518341665),(1265,1153061709319880926),(1266,900803498021822473),(1267,623995533130310267332200071364),(1268,1139514621721690274),(1269,37782510954696409776357408),(1270,37782510945687010961489952),(1271,27808540860943397590433800),(1272,70124486732194071404748933),(1273,12953575454),(1274,76473561146694288360972489),(1275,9224471039422762541239),(1276,89464680070542517336350758),(1277,9335151503865624019122),(1278,29319919509904114892136477),(1279,72846082535910472508784797),(1280,8412616123095850721344),(1281,5192923331760687188994212902412309),(1282,1080989267109322861),(1283,19647332235249631598247968),(1284,106389641527147772021833753),(1285,77077323003650213278130359),(1286,9445818464106941382829),(1287,77078319244940828349309135),(1288,1148555905367113890),(1289,37782916652445147639250976),(1290,37782916652441848634540064),(1291,11806713380046312505376),(1292,12544240884268300673097),(1293,810733700538114069),(1294,58490737831276090447835880844184715296),(1295,8855464086055177527368),(1296,9003029041897000100018),(1297,4612100385330992422932),(1298,1026930678417760325),(1299,9002857885867559002276),(1300,96717644530288698027540505),(1301,4612122914324849532953),(1302,1040433780048076967),(1304,9003056068993060470853),(1305,4612172457770585071636),(1306,574473094970082794893887996036),(1307,9408830389920711565469),(1308,32644723768258629619728452),(1309,9002839869819446468756),(1310,1130533811484336284),(1312,900799097895395409),(1313,7969952822025031950489),(1315,77379554490087314904653984),(1316,72846304000435343800713412),(1317,27808540860930200699084820),(1318,2629913),(1319,9224227824150620070042),(1320,1153061709319880894),(1321,819740900598718549),(1322,9002984002601855197205),(1324,968391031027835033),(1325,9408965508355497320607),(1326,9224471039422963835027),(1327,1040437078246555688),(1328,887309742778818692),(1329,9335025395928627650713),(1330,562996686424023069),(1331,37782510954694208404054045),(1332,1711436585461653596),(1333,96716463916146682937737233),(1334,5111771392894879038909064716451988),(1335,9003056068993060806820),(1336,9002984003701568995476),(1337,96718677547953526690521113),(1338,9445818464106941358256),(1339,12819169447),(1340,117658684211352),(1341,633883637795502616463772221585),(1342,819740904289640469),(1343,633902376256405123706014400657),(1344,73752887558569537844977832),(1345,9408771818932743168154),(1346,12544348968460132524052),(1347,1040455223679312073),(1348,5192891141994123632034088530215056),(1349,41875631250594849086752067006770618501),(1350,8302007728900404797638),(1351,1445688469493293076),(1352,1013430327178879174),(1353,5172571580286572660634116523557012),(1354,9408965501208202059959),(1356,869298643609600157),(1357,9445881521098324426911),(1358,841868142865338989790854905876),(1359,37783101282014371540017193),(1360,42540407589477549259031706479166587036),(1361,1144046262788087982),(1362,12415737881),(1363,604180027954741832651149353093),(1364,77077913200372033191690400),(1365,633883637574137181230851162269),(1366,77379554481080115515695264),(1367,77380587521266241387438240),(1368,77380144799411771631329440),(1369,77380144799408473029337248),(1370,77379554476576516559077533),(1371,65289410679057909577621637),(1372,1711436585461653564),(1373,5192928283521324121560996096958642),(1374,972894630654935133),(1375,9334881263145278742681),(1376,9445602261634188107936),(1377,77380144655275690485457056),(1378,8523251547150365376687),(1379,633902378470018916152197423266),(1380,633883637721715641268445642897),(1381,1031442526463664276),(1382,9408708773487305965734),(1383,77380513590157164810723488),(1384,869299743725125656),(1385,846777897163235461),(1386,125355601207437),(1387,9445872513900143747260),(1388,9445881518350417797303),(1389,1148541615004549255),(1390,9261364533069014925476),(1391,65289853509024612403519621),(1392,4612172457770585071684),(1393,77380661366797577248817318),(1394,1022420481855627428),(1395,1022418282630906004),(1396,9335137994716411928752),(1397,9445881522747256512685),(1398,9445881521095975510191),(1399,77077322904561123455115417),(1400,42540427933790804778689814218214670496),(1401,77380144857962415681773744),(1402,17047150745),(1403,1878104952220852244),(1404,1144046256411516969),(1405,348491517940605776222563223910101816721542),(1406,1711436583582269469),(1407,9298023808193663434908),(1408,8449437547608159715461),(1409,1076461478293684399),(1410,1153061709319626942),(1411,12886155328),(1412,9003029036947452944562),(1413,105565330546729),(1414,954848893111279751),(1415,1335449),(1416,9335065929974743187604),(1417,73753367372096930460573897),(1418,1139516821281816738),(1419,100617394790452),(1420,1135007172125007933),(1421,1135011022027219100),(1422,633901773896676373164203933900),(1423,1153061708312854707),(1424,77078356133924276428062926),(1425,73752444949314401467441285),(1426,100067638190121),(1427,98967322034233),(1428,77380661380303427791585442),(1429,77078282130749907755303060),(1431,100067638255673),(1432,77380661380311127124476073),(1433,633902378470167539338148495518),(1435,73751264213560905203613829),(1436,8117540287063797440645),(1437,810733703222796349),(1438,8301958157414907936913),(1439,544758907138954726934582444164),(1440,348491185633614272747359012979740235178194),(1441,631425893449098665299034153170),(1442,77077913371508819166044296),(1443,1878069771674361916),(1444,824257698124038196),(1445,1139511323186667673),(1446,9408924972110828724393),(1447,9408924972111030050985),(1448,77380661164109754017374368),(1450,102762421323924269040902169),(1451,9002857885867424759941),(1452,4624934140076169162931527503552660),(1453,8449437547608159789189),(1454,99136086609457797950636040),(1455,3579051200253008257049),(1456,1080994217999442085),(1457,1153061709319749822),(1458,633901773084911518939671339176),(1459,869296994543485073),(1460,96718234826097957221507104),(1461,9002880406064719110308),(1462,1080994217999442092),(1463,591805161919245383289701458056),(1464,1148557007630377119),(1465,6510018585),(1466,73752592536779443454517405),(1467,77380661434362020106969276),(1468,9408812373322977894601),(1469,9335025395928628043977),(1470,8892362086054467592393),(1471,981897982156210240),(1472,139652608147660),(1473,62871559003799854209179781),(1474,1148557008100139191),(1475,84628054328774576985866265),(1476,1144032515134210180),(1477,1603350194404761668),(1478,5111761499046045117776241871945888),(1479,9335065917328211706009),(1480,4462664967283387205360403575185556),(1481,869278299288141848),(1482,9408979022453853921468),(1483,7932919706341413355584),(1484,8523395679932775022793),(1485,9002880406064719110292),(1486,1148557009375576286),(1488,1148557009375445182),(1489,77077913330981370322133154),(1490,1135025315879354492),(1491,77380661380308928101482672),(1492,1139516820879220900),(1493,77380661164111953510400169),(1494,64382089111547529435299997),(1495,141295566585920),(1496,9445881516150925017278),(1497,8560329705973257527431),(1498,9408924972110828986569),(1499,9003002018100078477460),(1500,122609976393758),(1501,108312969494662),(1502,76170185763930494244798588),(1503,9408924972108949561510),(1504,55617266207344130883035289),(1505,5111771402567281864138860839272596),(1506,1148557009375469775),(1507,77380661434358721370620077),(1508,9408979020801700700329),(1509,65894390187793823386845316),(1510,9408965508355497197735),(1511,9408924972660920434854),(1512,9408924972110828871846),(1514,1148557009375109293),(1515,119861130412236),(1516,77378373745326066475860143),(1517,77378373745326066475860127),(1518,4219251282054889266484086431613062),(1519,77077913371529712034717864),(1520,65289853509026811628535944),(1521,77078356138423475190014114),(1522,9408924967160811716770),(1523,959372835784401053),(1524,77380661294731738014687439),(1525,77681453790995008613195909),(1526,1040453574143418569),(1527,72846304000439192561197192),(1528,604183655912936430039030988932),(1529,77380661335251488196714671),(1531,77078356138419626764943519),(1532,9408965499558397796542),(1533,106390084249006641368006681),(1534,1085473625552068770),(1535,1098981675520778292),(1536,9261364504478491115668),(1537,8154415732221512163463),(1538,1589839395522650204),(1539,1135007168165814357),(1540,77380144655277889709932689),(1541,40546078726349731936860903593536077972),(1542,1080983771162443888),(1543,7859209291242790887558),(1544,968391031363379333),(1545,70125667467949770584162437),(1546,70126220825223339737153670),(1547,8560262142083443769477),(1548,574473094970082798742581878982),(1549,73752444949314404689027219),(1550,29319919527920164816551956),(1551,77380661420845722727334094),(1552,77380661434356521609445582),(1553,7969930299079227113607),(1554,7969916788280344584325),(1555,1144052860663341242),(1556,9445881521099398168751),(1557,9445881522748665798861),(1558,76473450290564168848580770),(1560,106389051190798420002734111),(1562,1148538315999994054),(1563,70124486754715918167769221),(1564,1711436585125814325),(1565,1076488417469587590),(1566,14966915271),(1567,119859250970779),(1568,119861130461395),(1569,1035950524204638342),(1570,77380144799411771564171424),(1571,65289410679069454651039877),(1572,4612194980714980483113),(1574,4612100397977322422332),(1575,231454446231620),(1576,9408924972108614082722),(1577,9003002018649834406021),(1578,1044961020786016365),(1579,77380144830940816776732848),(1580,118208775528488),(1581,37782510954694208404062237),(1582,65288783422205409042309253),(1583,9408978994412750373017),(1584,73751743860435318383739014),(1585,1148557009173881022),(1586,63778253305456582278062212),(1587,544758000333963606812479692934),(1588,279807697917618074278758318112),(1589,9408924951217222000800),(1590,194072191795292),(1591,7969822190145161560199),(1592,5192923328738667914020240177209492),(1593,1013429776952729733),(1594,7859159753297432559764),(1595,57126357099710502968950816),(1596,57127685391386249024733272),(1597,73753367372096930460377261),(1598,9003074085041173471396),(1599,633902377326298265033976938658),(1600,9445881516150320775343),(1601,77380144799411771899830473),(1602,8117540287063193264261),(1603,1777720),(1604,1148557009174143198),(1605,9003002017000365129784),(1606,77380587593332631719485585),(1607,1878051628054650900),(1608,69520245219352135872135336),(1610,1085494518957596873),(1611,9408884439714182586569),(1612,9445881521099398504670),(1613,4462669916623847844076646281920645),(1614,9445881514501254799550),(1615,9445881516150522241214),(1616,69218973103236599478550661),(1617,11363577191111296720925),(1618,70126147096801536703266948),(1619,9408924972109151125670),(1620,9408879933364501004454),(1621,8449478083853298245780),(1622,8449581680390569533588),(1623,9445881514501254660255),(1624,77380587633871627314798765),(1626,77379554490087314904318097),(1627,169881325043748),(1628,9002984002601856114836),(1629,9408879927867479834831),(1630,96716463925153882192478225),(1631,77380661308242536426627217),(1632,999917878962176135),(1633,1080994217999245484),(1634,4949482416688578056024804088381572),(1635,1148550411634647238),(1636,11363487114170745462804),(1637,1139528917520589001),(1638,1139528917520195737),(1639,72846340893922941463986312),(1640,6510157880),(1641,9445881516150320914622),(1642,70126220906298579530875015),(1643,1130525566757953671),(1644,77380587521266241387331744),(1645,68010268698602297154412704),(1646,76473450484245892672528553),(1647,4899405849),(1648,8449622216635707891860),(1649,8449599694788474871961),(1650,77380661308244735987212496),(1651,9003002018649833898131),(1652,30528513220555479965835284),(1653,77380144857966262831538351),(1654,2535581005434293326934769056317472),(1655,9408979022453182972082),(1656,9003051565391419875492),(1657,68010194893606655735627935),(1658,1153061706366836926),(1660,1148557008704381135),(1661,77380144799411771899814089),(1662,65289669010057028514816133),(1663,8781695141207319584934),(1664,68010268680583500598075549),(1665,1135039063399170237),(1666,999919528296767623),(1667,77380661380308926490812592),(1668,9408924968811555397777),(1669,1049465172316979241),(1670,77380661380308926557970608),(1671,569519521424225367597751271558),(1673,8523301086745326813319),(1674,9408979012007084171447),(1675,5704851512),(1676,1515608),(1677,72846340934460285912645768),(1678,69823915520293541906776200),(1679,5906014249),(1680,8523233532201361793186),(1681,1148557009375502556),(1682,77078356066349937293803673),(1683,1148557009039925461),(1684,7859141737249454194841),(1685,15100215337),(1686,9445872506202152755387),(1687,5906112553),(1688,9335011874132817518745),(1689,8449437548707872800916),(1690,8560113501852780404871),(1691,98967322140813),(1692,1022438075987951764),(1693,1031424932129874068),(1694,5905915929),(1695,5906014233),(1696,69822882502617717389164677),(1697,5906112537),(1698,1071983720276877513),(1699,348489191426497603892315798599155198771376),(1700,981901280825409620),(1701,139652406386820),(1702,68009936535594184767242373),(1703,1139514621787897884),(1704,1148522920622260288),(1705,1040457421293019305),(1706,5906112565),(1707,981897982155882520),(1709,1013429776953188487),(1710,77380661434355418943291554),(1711,633901773896676362166604251298),(1712,55617081717386495296446597),(1713,6789194545579406041221),(1714,73752924623204367514050724),(1715,1026938374059368485),(1716,7121271975400583848105),(1717,959367338091946117),(1718,70124486754712069675851909),(1719,544759510679549850211432243333),(1721,604184865318429938479321612437),(1722,1031430430090764457),(1723,70126220951341722898841734),(1724,8449599694789079015572),(1725,70124486732196270763475077),(1726,855786745887121574),(1727,13577312605487772540976),(1728,9261364524271848161428),(1729,106115288703000),(1730,1008926177124515936),(1731,77380144799410671918325920),(1732,348491185633614272747026863485177120096416),(1733,72240106916522971331068040),(1734,65289115463598735545761925),(1735,53331213328409),(1736,77380587593335931865243849),(1737,77380144799411771630887057),(1738,9408979013656820613184),(1739,5192923329947888899567644306800796),(1740,8560118009301034123397),(1741,7822122094977765023765),(1742,77379554481079565961142425),(1743,8744747577974843482260),(1744,58337533764408135539343493),(1746,8707908163811694452869),(1747,65289410719601851297374341),(1748,348491518001450541242993035496662464970908),(1749,9002857885317668872356),(1750,8560329705974398263431),(1751,1031424932129742981),(1752,77078245444448234050519202),(1753,130302598054029),(1754,117661972889689),(1755,990909029500002437),(1756,66498890031625530464845957),(1757,8117526774614708363397),(1758,963883583378350217),(1759,1148550411634647206),(1760,73753182900152593737392292),(1761,1071984270166999175),(1762,1144053406526242868),(1763,7969822190145161552008),(1764,7121289988698641997972),(1765,93091014622876103306715156),(1766,65289853400915678338285701),(1767,104465954168995),(1768,1157565308946088000),(1769,9445881521098123124919),(1770,9408708772937214509209),(1771,9482765963555997745204),(1772,1139532763595538484),(1773,9408979015306290380975),(1774,9003096605238333579460),(1775,626467786025566774630070681732),(1776,58337349301477046526050328),(1777,58336611337101117405700117),(1778,981897982156111924),(1779,140200685887641),(1780,77077913330981370187677720),(1781,999898081644773428),(1782,119860593524918),(1783,126458468614348),(1784,9408879915220948394153),(1785,69823436013043914066395305),(1786,1157565304919687264),(1787,9408708777335999340706),(1788,77380661164108104280064160),(1789,633902378470253114877692625053),(1790,1085493417432424617),(1791,684615317376630808),(1792,981897982156013608),(1794,77078355922229801415622816),(1795,5192928280801425499380663983726754),(1796,77378373745326065670439072),(1797,633902378470167539337812926622),(1798,2854842513474000280329566383196065650500247714),(1799,77380661420835823968157760),(1800,810733705034899477),(1801,9408965504507206557855),(1803,100065759207481),(1804,100065759395905),(1805,8117414157133615890579),(1806,5608458752490387791896),(1807,1013398437112578076),(1808,1031427681043259561),(1809,9445881521098123239623),(1810,77380661420840224095264902),(1811,981897982155915292),(1812,109412279795844),(1813,77380587633858429484122274),(1814,6678405983748827086872),(1815,9408965510005369086174),(1816,77077322904561124193411232),(1817,869299743725289634),(1818,59848580340443732211957832),(1819,8523251547150365376681),(1820,810729855536627764),(1822,69218419633349396719222920),(1823,42374091833199857571224011742536589474),(1825,1008889885857873961),(1826,76775645027646455489609894),(1827,68010047270111171421732997),(1828,7121294493398921978018),(1829,4706088545150464936051577227116678),(1830,9335097462319832473769),(1831,8892375605650314879142),(1832,77380144799410672119316625),(1833,9335178533710396661980),(1834,1013431426018943123),(1835,105565330800681),(1836,62569327476838052316414088),(1837,9335128966624020021405),(1838,1085493418036633764),(1839,8265145769249046364316),(1840,574473397053909698367259582633),(1841,9335065932723052249140),(1842,77077839584549018143350918),(1843,1062975419631083653),(1844,65289669037080275546398856),(1845,106389641527147773028409361),(1846,191585237966976778585435395355861429008647042396135586),(1847,1711471770639147109),(1848,77380144799410672119685280),(1849,77380144848956864352297136),(1850,633883637574105654933947916441),(1851,1044936280432255139),(1853,9408979020804116979894),(1854,633902378470293660471095992482),(1855,5192866369290580309388714533339304),(1856,4706083592785844875715963922743428),(1857,77078356138431724748464290),(1858,8560320698774204096645),(1860,11274756149),(1861,9408979015304142626978),(1862,631419546256495266526410383522),(1863,9003051565391755419781),(1864,8781695141206782714022),(1865,981897982156275784),(1866,140200685936803),(1867,9335065932723052347456),(1868,1085498917339742412),(1871,8264843959344669401113),(1872,9335137998565105508516),(1873,819740899793084437),(1874,4868293345967529398097962876371080),(1875,11275010088),(1876,633901773896676373164203933905),(1877,9408884439714383716527),(1879,1013429776953188485),(1880,564567459035597412695129890952),(1881,702645111263600673),(1882,819754098697609237),(1883,77078356138428422992339106),(1884,98966247579705),(1885,132506722295971),(1886,124809201172684),(1887,1153060608063275196),(1888,631419546256306113692793381026),(1889,15385039451826013151252),(1890,9335065932723455115348),(1891,1040457422299799716),(1893,860289795288826018),(1894,8560329707623531487365),(1895,1026935627428962436),(1896,70125999545369695016329352),(1897,64381941429492603098791988),(1898,8523413690482456838310),(1900,1031444175731146949),(1901,98967322034264),(1902,6641539488606366998553),(1903,75566055071188231870718099),(1904,77077839584557265688633541),(1905,98966247768129),(1906,9335047913926496256052),(1907,7674732831760427630725),(1908,571992680866015859921358463000),(1909,36558191937182472307359565104614097029),(1910,8265100695865148883040),(1911,1076480171736342663),(1912,9335137992516583030937),(1913,1139531116745236676),(1914,950363987329343654),(1915,2587191369430899255883743288975474436217208984),(1916,5071142200200959281524266887250066),(1917,77380144655278989490167977),(1918,73751596286481079238762665),(1919,77078356151936474907369655),(1920,77380661420846272550281435),(1921,864796144030818462),(1922,65894242622850078675615876),(1923,64381978300462753186365464),(1925,9335061429123894853728),(1926,9335151485721131688099),(1927,105565196328985),(1929,810733705035423876),(1930,77379554490089514330595529),(1931,626466576952146184164389331112),(1932,5192925804921273132636621099106478),(1933,70125556787483128968192145),(1934,73752924596187168736092313),(1935,8523251547150365376647),(1936,8449568167941815607444),(1937,69218862422772157221511304),(1938,8855342471824217809008),(1940,105565196582937),(1941,65894242622850079749456006),(1943,15100870744),(1946,1085487370991116421),(1947,9224241334949502181530),(1948,1008889885857873985),(1949,73753182891143744342892677),(1950,126035128835760413435666505),(1951,9408852905719624179910),(1952,70124449861227770748911780),(1953,117657945415736),(1954,8523413693780588830886),(1955,53330676359193),(1956,9408879932815282184393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e4318ce91181 0x38440278d15086a 0x5c0518f170802 0x21140278d1511ee) (w 0x52e00b804f1a2a 0x38c0278d1511ed 0x13c68a8435108a 0x5c0518f170802)) (q (w 0x355c05f8de481c7 0x584638844d0c32 0x17dc0d780e3016a 0x28c78b814b0696) (w 0x5c20080b30dc2 0x41c61f40a3809e 0x4c00480e702b6 0xdcc02784ab0166))) (q (q (w 0x183c0d78401002e 0xd2c35986910bee 0x22a071c67d0dc2 0x30fc0ae815b003e) (w 0x154c2cb847b020e 0x183c308869101c6 0xd2c2fb81af0d66 0x19f402780b30dc2)) (q (w 0x71416c897e8117 0x38e75f89010baa 0x16742ea81c51a41 0xce41a489010297) (w 0x165c22a845101c6 0x28c33e8d150dc2 0x26a071c04f0aa6 0x1be415e84af028e)))) (q (q (q (w 0x1bec37f89891282 0x1e344f2846f0242 0x1f54460890d15f2 0x240411687b7108a) (w 0x10d40718171036e 0x38443c3804f1a2a 0x28c33e83730116 0x1bea04dc401002e)) (q (w 0x183c09086b515ee 0x1edc4228b8113ca 0x1f540c3878c81c7 0x38443c380e30f6e) (w 0x166c264859681c7 0x2cc3708b81090a 0x38c0db804f1a2a 0x10d405986e10136))) (q (q (w 0xdcc045804f1a2a 0x371420080170146 0x3454255808b01ca 0x5c0518373009e) (w 0x323c384408b8802 0x1f540b987f08137 0x345421a81071496 0x38442868787009e)) (q (w 0x28c1b9808b0a62 0x34543db8401002e 0x14b42d7408b809e 0x19142868a4a8147) (w 0x28c071cb8109da 0x2cc37083731c22 0x13c68a8017086a 0x5c420084dd0116))))) (q (q (q (q (w 0x10d407140a3835e 0x2f450d40e389ba 0x3b0c47b40e5816a 0x12409086fb10c6) (w 0x14b478b88450f1a 0x6bc05180e501c6 0x2cc3708171036e 0x22c68a8017086a)) (q (w 0x5e20084dd009e 0x28e2768553148d 0x1b8400b8aaf1702 0x22c2768d150166) (w 0x2f2c4d84017809e 0x246068def076e 0x22e276800f0026 0x13c68a80170f6d))) (q (q (w 0x6d462f8af4802f 0x1cc0974017802e 0x2b0441f404f81d2 0x133c33a85d48167) (w 0x39633a84ce81c7 0x3a60718c891201 0x166422884550166 0x3c402780090aa6)) (q (w 0x6d400b86e101f6 0x1474298852d09de 0x114400783f8809f 0x19ac5e386368167) (w 0xdac1ba839108aa 0x1b845b18c89099e 0x1b842cc80b31202 0x147429684ef036a)))) (q (q (q (w 0x1554480404f809e 0x5c6f6404f809e 0x48628e852d0167 0x13413b809b0419) (w 0x1de443d8eb509b2 0x7b4469886b1056 0x33e42cc845501c6 0x484559855307e2)) (q (w 0x1b842868531009e 0x13bc0da8435002e 0x26e00b886c809f 0x1554090c01710fd) (w 0x1b840da84ef0b2a 0x133a027c04f028f 0x10dc0c3c3b90776 0x15fc639800f0026))) (q (q (w 0x147429684ef08f6 0x16642a98dec83cb 0x1b8427781b5002e 0x3a2106c51d0a5a) (w 0x71421b845108aa 0x13bc2bf81e5009e 0x51c28e852d0956 0x13a074c147041a)) (q (w 0x3b144068553196a 0x13bc0da86e10a52 0xedc11a404f81d2 0x35240078013086e) (w 0x12520a3c48518e6 0x51c04d8ef11286 0x36742ca82c30a9a 0x6d437080e9009e)))))) (q (q (q (q (q (w 0x154c65a404f89de 0x96c28e829f1bda 0x25e41d68cd912fe 0xc1c1a28bff0efa) (w 0xad43408b8f05aa 0x13bc0da8017009e 0x3494090404f8dc2 0x4b204dc04f046e)) (q (w 0x1ff458a40e98a9a 0x1b84277801719b2 0x349443f4147836a 0x5c04d8147086e) (w 0x13bc02786e101d2 0x11546448120809f 0x154c0da86e10b32 0x2ca027c4ef009e))) (q (q (w 0x28c27780e9155e 0x13e37081b5009e 0x28da04dc0030215 0x132c1fd40a38a46) (w 0x18b41f885cc8167 0x7962aa88ba828f 0x10666380411b7d 0x83676c85270975)) (q (w 0x86e33686791971 0x8b634380dd1071 0x1a7a134c679099d 0xb3a161cc4f0ece) (w 0xad4191833112be 0x28441898aba85ab 0xec41d68247047e 0x2ff218ac37117e6)))) (q (q (q (w 0x32441d88339855a 0xdf6053810c86e7 0x252a1c8c19314d5 0x7e41138d3500c2) (w 0x17421cdc0ef0606 0xfac200c1c50392 0x157c6f244139022 0xf4483446f8aca)) (q (w 0xfac07884f1082e 0x132e14a8e7688f7 0x3a82284c32d0711 0x19fc09e45618c06) (w 0x13bc2cc457f893a 0x16be07e88688b17 0x7240e2800d1aed 0x15fe346857e8b83))) (q (q (w 0x22622fbc5551911 0x70c39346158b5e 0x2c3c3ca46198392 0x194630785bc8c6b) (w 0x195634686d115ad 0x26da34fc52f19b5 0x1ab60e481c30bc6 0xfe2370c3f91171)) (q (w 0x11cc21b46ed88a2 0x16542cc851b0a4e 0x1be62938aac8def 0x1bdc2ac854f086e) (w 0x1a045ff46f78db6 0x162a37fc7f9068a 0x29ba2c5c6db0aaa 0x18d2380c1c90386))))) (q (q (q (q (w 0xccc54f47179a86 0x1d6e05f8ce88e4f 0x209a3b9c4e30c69 0x1bfc400457f8afe) (w 0x1dee17182f505de 0x1df63fc83070dfd 0x1d723ddce89153d 0x4400386351a7a)) (q (w 0x1c5a3efc773001a 0x3a5441347178ee6 0x1c5c40087df0ee7 0x1f7e209881a8e2f) (w 0x155a3f5c52b0979 0x42c37685578346 0x3741ad47f3899e 0x71c1188bff05a2))) (q (q (w 0x20ae3fc823d0386 0x1a2c41cc4e50f89 0x1dec2f7880c9087 0x15fe44c857f0c6a) (w 0x1dee0068011000e 0x2a12453c4e51a79 0x10d245dc5190ed6 0x2b323b9c68b0ee6)) (q (w 0x44413886905f2 0x7140068007038e 0x23d628d859491d7 0x153437049078a9a) (w 0x23ac1ad46e1885e 0x8c6118823d0ef6 0x70c0e383071a51 0xb4c34388029213)))) (q (q (q (w 0x71c00880b50176 0x250e0e1800d000e 0xefc4a5c5ff0585 0x1c3fd84bb0ec2) (w 0x2054273800d0022 0x10da4afc49d0e2e 0x255c4af851b0126 0x127438b881509ce)) (q (w 0x208c19886871086 0x18d440282f50ef6 0x3400a889911d6 0x22ea4afc0070022) (w 0x250c4af880d09ba 0x23ac40286350662 0x543bd88230462 0x8c60068011000e))) (q (q (w 0x20023bdc7ff1019 0x1c5c40a877b0ee6 0x20623b9c80d09ba 0x14ac116477b8326) (w 0x18d438b88150ee6 0x1bda116c8110462 0x146c21b423189e6 0x114476a46f78a4e)) (q (w 0x21a23b9c1c9038a 0x1c5c40a83eb1416 0x3400880071132 0x136474a8f2e9033) (w 0x4400388190f8a 0x226c38b8815001a 0x20660088007001a 0x206431a8f0f0bdd))))))) (q (q (q (q (q (q (w 0x18d2406c22d101a 0x226a40cc22d1e52 0x2064272880917da 0x1c5c40a85550c6a) (w 0x440038899101a 0xdc43664819801a 0x68c31b810b11d7 0x441188bed0126)) (q (w 0x155424e8237001a 0x116c47542318db6 0x1b6c2aa83f90fe6 0xbbc1188842846f) (w 0x8b4426863d0222 0x440038899101a 0x1c5c40a8819001a 0x16543b986f6845b))) (q (q (w 0x1e540da858b1036 0x139c40c86db045a 0x1c5c40a8555101a 0x3400880071132) (w 0x122c1af422d904e 0x13bc6a187a08463 0xeec1dc84cf09a2 0x1bde2aa882e86bf)) (q (w 0xd7e116855506bd 0x10b417a85af1aad 0x1a2c1168433084e 0x10b41af8d8509c6) (w 0x1e841168433084e 0x33ba1afc86901fa 0x1e8238bc2a70d02 0xd7c41747738bf2)))) (q (q (q (w 0x1734132863886bf 0xbdc5b947f38ba2 0xb841088daa901b 0x84618282a71c92) (w 0x12ea40cc08f1531 0x392471048438d0e 0xbbc434875d109a 0x10b41af8b7f05ee)) (q (w 0x1e8411684270866 0x45c2bd48eb8b5e 0x3cf4394873f16ba 0xf04270846b0a22) (w 0x4562708114822f 0x14344be82ef1099 0x2dc43f0817f022a 0x207c713868d0daa))) (q (q (w 0x2dfc1e0811716be 0x109c219842d06be 0x16bc3d0882f045a 0x1ca6475876108d6) (w 0x2b343438efd1c7d 0x1d7442682a71c92 0xef417b82ef10d2 0x1d72475c2e30776)) (q (w 0xee417b88691c6a 0x23ac4018729045a 0x2dfc41785af0f42 0x109c219842d06be) (w 0x199c1084729845a 0x21a44268a9506e2 0x84621a86db05de 0x1e8410887291b09))))) (q (q (q (q (w 0x10b41af8b7f0b5e 0x20bc11684270866 0x1e8427182118d16 0x20bc2aa8d850b5e) (w 0x8b4213842d0866 0x2dc45c2810a8e53 0x133c268821091d7 0x8b41dd83b90e52)) (q (w 0x1ca603f81568423 0x19ea4a1c0b51579 0x7e42f9495f854e 0x1faa4b3c5d50b9a) (w 0x8445eb47eb89ea 0x8b4219842d084e 0x25de2a68cc092eb 0x173249cc1b51271))) (q (q (w 0x19bc34986951c1a 0x1b5c64c86210bbe 0x16ec2eb8d0292fb 0x78479d82f9061e) (w 0x34ec1538b0107aa 0x28f42de497f8b3a 0xd6a4dac2c51323 0xd6e188822f06ea)) (q (w 0x106a4f2c6d30259 0x93c21f81e30036 0x1302517c9e70b6a 0xf45664a3781aa) (w 0x1d0a51ec2a705f2 0x3e444c80d300c2 0x23643d3874381de 0xbd4075885311c6)))) (q (q (q (w 0x20443458d5510de 0x1d0c46c4a3f89b2 0x22623a1c81111c6 0x31d2522c0ef01f2) (w 0x1d0c4294a4781ae 0x3ac17487a710de 0x24cc5b4474385ea 0x66453546a38d46)) (q (w 0x9cc0c0838e8333 0x295e288890e9267 0x1302474c3f111d1 0xa438345b38b66) (w 0x29422b809c8e0f 0xa061408a9894d7 0x279a284c2750a11 0x29c4174a6f8a4e))) (q (q (w 0x2a16012887f0212 0x101c3db4a979596 0x2aee34584e5155b 0x234c55d8a971181) (w 0x218c0eb8844952f 0x1edc54b82ef05ee 0x2aee0128d4b152f 0x13ac26080291a95)) (q (w 0x234c55d8683093a 0x173422f84ce9577 0x2a5e55d8a96957b 0x2255dc1011711) (w 0x2ab2560c5350a46 0xbdc5564af596e6 0x2a361f88a8c955b 0x1c1c293851b0011)))))) (q (q (q (q (q (w 0x2bdc55d887e95ef 0x2bd447884e7151a 0x24044228aad093a 0x16b443f4aad91a6) (w 0x21fa57ac8270052 0x1a1c60d4af98202 0x16457c882e965b 0xfac4804af98036)) (q (w 0x17a457c841d166b 0x3d1257ccaad15ea 0x19a443f890103f2 0x2d4e24e80250982) (w 0x20bc33480a70981 0x107422980590fe6 0xfac5f685e11be6 0x2be45a98901093a))) (q (q (w 0x1fce4698aad15ea 0x2a1624e8a850981 0x1da415f894314d1 0x16943a8874d0e36) (w 0x19fc431890f0bfe 0x72c4868a850d0e 0x1d462938e70857f 0x250e26080251575)) (q (w 0x250a534c49d0cfe 0x1c1c6a54943893a 0x1a84272850d0f6e 0xaec38d876d0d16) (w 0x250c3438863065a 0x29a448781cb112e 0xbfc6cc8aba9287 0x177c0fc8943052a)))) (q (q (q (w 0x230415f887f1202 0x2ab457a88f70fe6 0xafe64388d3152e 0xbbc43181d51575) (w 0xafc43f84070f6e 0x16742e842bf955a 0x29c05681568fe7 0x2e419982c09287)) (q (w 0x50e28281428583 0x2cb215fc2bf11c5 0x13cc2c94a698942 0x5641ab8160950b) (w 0xcc40c6838e82b3 0x626b8000831b 0x26c21abc4e1170d 0xf2c51b438f87d6))) (q (q (w 0x138629184be89af 0x2a123f5c0d10fd5 0xd146814a378a56 0x2a5e0c08cbc950b) (w 0x1a8a556c6d7174d 0x9bc5144af59676 0x904000870f06c6 0x1c8c381891d064e)) (q (w 0x2fec3ed87470e7e 0x216c42585470ad2 0x39ca000c511032e 0x10bc2a042418c1a) (w 0xf94004426f884a 0x10f46f243279796 0xd5a1b1c4ff08a6 0x326a1abc579122a))))) (q (q (q (q (w 0x1d12229c4290a5e 0x1efc28c817115ea 0x1b22387c5730352 0x6cc72847239512) (w 0x3ec078884c8e8b 0x11dc73481a48e8f 0x5a42cc41a580c6 0x212e00180e088ef)) (q (w 0x302242dcf1317e1 0x120c6f249158356 0x4044264a2988f2 0x305c4264a898212) (w 0x2be6453884e95eb 0x16624f8c29313e1 0xce41d54b2d99ea 0x69c5a88e748673))) (q (q (w 0xd1c31286ee9677 0xa0456446259532 0x3f442342819556 0x3b6a564c8531557) (w 0x824564879909ba 0x2d4e23f8c5696a3 0x25e61418b1512f1 0x13ac26080d50e8d)) (q (w 0x37925aec49d0d06 0x19ea106c683041a 0x29c25f8503015e 0x2d7e2ce8683093a) (w 0x3a325c0c6051bb9 0x314c71c42b18562 0x83428d8977097e 0x836341849d151a)))) (q (q (q (w 0x19ec31c82390565 0x141c23785d50212 0x127401e8cc107ea 0x34f441442b38852) (w 0x1e6467884e3170f 0xf5426080d5004a 0x12745af82b3109a 0x83442a859d0d06)) (q (w 0x13063a380e08567 0x13040628d3d0f31 0x94414884f09be 0x16d42de85db0bb2) (w 0x32e425d85350892 0x12741598de51db2 0x83442a859d0d06 0x2c9c0bf8356804b))) (q (q (w 0x1d1a159c8290f32 0x137c23582b313a2 0x176c2ec87db109e 0x133c55e85470ace) (w 0x83442a802507e2 0x217c2ce8683093a 0x13ac2688eda804b 0x354c42342b3804a)) (q (w 0xc742854357898e 0x3b64349867b14ba 0xac40e985bb096a 0x51c2ed859d0d06) (w 0x218c2ed859d093a 0x36b4766884d06ae 0x1fe401282b30bb6 0x40442340258b3a)))))))) (q (q (q (q (q (q (q (w 0x36b4766884d0563 0x962ce80250bae 0x1344271820d10a9 0x8340128b86841b) (w 0x2d741ea8746804b 0xfe2106c0250f32 0x3b8a159cc351a0a 0x133a18ec79909ba)) (q (w 0x1f6a1abc49d09d6 0x6540c1879901ee 0x2aac75c8dd8832b 0x12d642983f98d16) (w 0x21443a3849d09ad 0x138c26a88f90f32 0x11cc42a84b509a2 0x1306228885306c6))) (q (q (w 0x2154428823b0e8d 0x139426f84d90f32 0xd8c42783f910a6 0x37621fcc8530982) (w 0x12d2260c68b05ea 0x398c428885509aa 0xfe61b183f91dca 0xdbc1d4881902dd)) (q (w 0xb8c59388470526 0x1041fb42938ff2 0x2a1c6f244b5998e 0x2fb442944c788e6) (w 0xa4c345456786c6 0x13c4282885509aa 0xd8c1f58501099e 0x10bc24b853f0356)))) (q (q (q (w 0x214c26383f90a76 0xa4e21e856710a2 0x2c9c42b894d108d 0x125e2bd868b180a) (w 0x65c3ed82931091 0x13c43cc849702fe 0x14ec26a8501099e 0x214c26383eb10aa)) (q (w 0x1434232856710a2 0xfe4430843d06c6 0x41c423429390be 0x215a280c853092f) (w 0x214c29d8c05004a 0x12440bf842f0af6 0x10f4286846510aa 0x13941fc886110be))) (q (q (w 0x1f6c149884f0f32 0x248443144918a02 0xd8c22a8853151a 0x140624885870b1a) (w 0x3c3c4238a9510c5 0x379428188530d16 0x1e6427284910a02 0x2b24149884f087a)) (q (w 0x140c64c88628527 0xa4c1b1858d1452 0x140636c8c988923 0x2aac3cc8f2910c6) (w 0x14ec281829306c6 0xfe61fc843d0922 0x19bc59385df0b99 0x1e6479485010d16))))) (q (q (q (q (w 0xfe41b1845106ae 0xd5e14988630c42 0x3ae459780671689 0x1a2c42482e301d6) (w 0x379424985030a02 0xfe45f6886306ae 0x1244149843d06c6 0x2fb4428429390a6)) (q (w 0x137c26a8853109e 0xd8c24888550526 0x1184367429390b2 0xd8e490874886af) (w 0x28e21fcc6071bb9 0x1dac25744618bfe 0x1e6470884dd0923 0x51419885191592))) (q (q (w 0x1b7c58a80448927 0x159e36f89788a7f 0x214c3fd8b7d1dc9 0x2124564831c8b0f) (w 0x161c42887f90ace 0x3ac7338b48863b 0x1a2c3018eb9165e 0xc74574885509aa)) (q (w 0x7022c3c58710a2 0x19943158de50526 0x212436f853f16a6 0x180c2f1831d0b0e) (w 0x21620e0c67d0ff2 0xc763fc88630c86 0x39f229fc79f1609 0x1b5429f45878daa)))) (q (q (q (w 0x305474789748c57 0x19ec01e80af05ba 0x18b44fa8de50946 0x35142ce85d90ba2) (w 0x70442f867d07d6 0x2be42c868d10a6 0x218a0e0c0570831 0x17bc42840af815e)) (q (w 0x215216ec85317da 0x3ae416e85550bf2 0x2aac42988630f32 0x2c8216ec85910a6) (w 0x18c63248198aaa 0x27461f5885892f3 0x4d40738b671705 0x14e4240815d0d6e))) (q (q (w 0x1e472c40e78102 0x39c4ba8de500be 0x1efc46e87db020a 0x1fe43cc818b02fe) (w 0xb74424863d015e 0x128c252866b0ce2 0x6543bb8171093a 0x2be4298aab10a6)) (q (w 0x144c60e85471bb1 0x214426a87bf1c22 0x11ba073c853093a 0xc744318dd90a72) (w 0x2b24073884910a6 0x2be33582dd015e 0x2154073c017108d 0x2be16e8849015e)))))) (q (q (q (q (q (w 0x39e16e80e71091 0x214c6f28b7910c5 0x30d44314105815e 0x214c4e8810510a6) (w 0x4d64e88852820b 0x9b413b8bab1051 0x187c3bb847104ae 0x25d4631817f184a)) (q (w 0x42408083710fb6 0x1e642a38b711d16 0x133c4318859108e 0x214426a81351556) (w 0x214c3fc81051996 0x215405782dd1092 0x1b5443140af81ce 0x2be16e8849015e))) (q (q (w 0x3762073c371108d 0x214c05782dd0992 0xf1c042844e815f 0x13b47318590820b) (w 0x214c42a8dd70912 0x337209ac0af10be 0x4d20aec8290bd2 0x21544318bc50aaa)) (q (w 0x4d6057885f10a6 0x1b443468c9910b1 0x65643180af10be 0x2bc42f8b5102b9) (w 0x3644310885882bb 0x95e057885f0da2 0x212412b85e910b9 0x332c42884d502ba)))) (q (q (q (w 0x654237847f0c12 0x2bc42f885310c6 0x15945ce40af826a 0x175c47441358c4e) (w 0x65609384ce82bb 0x95e2cc82930b29 0x197c33286d90c75 0xa4e084884684ef)) (q (w 0xb7602c83e91e45 0xf2425080c90985 0x354591465f8d06 0x155436d82568d6f) (w 0x237606d8ed290bb 0xf2c28580ad0865 0x1d42474c49d064e 0x2c42549d18dc6))) (q (q (w 0x12ec10e850a9097 0x218c273885c843b 0x5fc24b87da90bb 0x1e640b8885d10aa) (w 0x19fc18e44979556 0x1efc286851710c2 0x25f421d84948fb7 0x100c05a8b27097a)) (q (w 0x1bb4272804b0e5a 0xf843cc87f9109e 0x100e3bb846508a2 0x3794396c693183d) (w 0x100c23e84c70912 0x33042c88451036e 0x155436d88b904ae 0x218c555849d09ce))))) (q (q (q (q (w 0xf0c4744257892e 0x237425f84bd0cce 0x1fe42748293099e 0xdc40854403893a) (w 0x38dc423485d86ee 0x1a2c1718b2710b2 0xe7470d885c91d3 0x1e6427188e9072e)) (q (w 0x23a66e98846872f 0x28a634183d5176d 0x2edc3aa83bf189d 0xe5c2ff866d0c7e) (w 0x1b3c30f8a2910ae 0x11ac158884d10ba 0x2aac47486d910be 0x215443187bd10c2))) (q (q (w 0x2374201884f04ae 0x1d9c737815e872f 0x17fc0838c4f187e 0x21345148857108e) (w 0x1b64669415f91ba 0x2174011815f10be 0x1ef44308aab109a 0x218c3498de50d2a)) (q (w 0xe5c3338bb7077e 0x57e14982b111ba 0x113a158c6d91761 0x249430b81ab0546) (w 0x213404283d11142 0xdc408381010562 0xa4c46e84290f7a 0x9443182570806)))) (q (q (q (w 0x57c4238aab0f32 0x404492402590b2 0x6ae0d5815f8102 0x10141df84c90979) (w 0x6ac3bb846d0096 0x11bc2af879909c6 0x95c42a85470ad2 0x6ae5558863092e)) (q (w 0x6ae0d5810911b9 0x13a41e188dd0979 0x211a149c84f0526 0x9423782930356) (w 0x218c12b88550fb6 0x1b4461540258a1a 0x357c13389e28357 0x1b4412bc68d0d96))) (q (q (w 0x1cf46d842938cfe 0xe5e5f688588547 0x16b2201c2670c71 0x33422944058796) (w 0x3932066c1a9000a 0x16e231fc59d0bb6 0x64013822b0c96 0x75417d8d3b0bca)) (q (w 0x6401888028e7b 0x19cc1704755814e 0x3bc40147778d9e 0x91c76547bd81f2) (w 0x13943d247db8622 0x133c252810a90bb 0x19a45e8410b8aaa 0x1e9c05c87ca9143))))))) (q (q (q (q (q (q (w 0xfdc22c8bf891bb 0xf4403e844e91d3 0x24961f78bb280fb 0x276a4e6c4a71399) (w 0xb6416744a7894e 0x2c4c1fb49db854e 0x116c55181010026 0x1a5c00585d10b9e)) (q (w 0xa9c058867b1422 0x8e400886850b3a 0x29c4ed4a398466 0x2c433d83171472) (w 0x2c634282a70b3a 0xb4a4edc9130d15 0x1a140ee85b704a2 0x3aac08088e29473))) (q (q (w 0x2c40538a39047e 0x2c6153859d0022 0xb4c11f84a91611 0xfdc6b98607085e) (w 0xc0f08e850b6e 0xfc2e84aa38d0a 0x22642ce8abd8402 0x15844104ae98162)) (q (w 0x17422b0c1c3045a 0x7fc40e863107ee 0x3a146b982d313d2 0x1674574800303c2) (w 0x8fa574c685054e 0x28e4169861b067a 0x16ec2db8d7307a6 0xee40f08e851546)))) (q (q (q (w 0x173440e81c50402 0x1a14153859d0b9e 0x24941ec481d8162 0x279c2db81e11776) (w 0x19ec25484290c36 0x1a14153859d1422 0x20743108ae90162 0x35cc49283b68953)) (q (w 0x77451c85bb004e 0x2c434282a70b3a 0x279c25488e293cf 0xee474283f68953) (w 0x7fc31885d1007e 0x2074058859d0952 0x12a411688168953 0x1ab42e044a98b42))) (q (q (w 0x31ea40bc22d1042 0xfc1fb481d8d0a 0x78444c4a398c46 0x27641db4aa38402) (w 0x8045518ae98b76 0x1a140588a390ba2 0x28e625488170b3a 0x8041dc81e115d1)) (q (w 0x1a142ce85cf0b9a 0x2a8e25488170162 0x784582c9751101 0x2c4e3428ae91613) (w 0x205c058859d157a 0x3a1444c44a98952 0x2a8c2548a39124a 0x15ba254c0b10b3a))))) (q (q (q (q (w 0x10b466381071362 0x13a45f68b130866 0x3a141f583c90826 0x12a4058859d124a) (w 0x296445387a08827 0x7845dd875d0f8a 0x12a40588ae903ae 0x15be20986850b3a)) (q (w 0x1e544538f410eb9 0x36fc613864b1016 0x18642b088090b9e 0x71411e822d1042) (w 0x2c42b780070386 0xa9c254849d0cf6 0x104e20986850b3a 0x186a2b0c3f51765))) (q (q (w 0x16dc004833d0c46 0x9c5dd83d305a6 0x15be342859d076e 0x8442138e991101) (w 0x28842b785bb03c2 0x10040ff89e7047e 0x1a1415385d10b9a 0x12a42b084130162)) (q (w 0x1aa430d44018b3a 0x8fc33d81ff1c9e 0xb4c0048a210946 0x16ec2db8d7307a6) (w 0xa9c4f383b903c2 0x158420980b10d0a 0x10041f883eb0b3a 0x1c0466240b18952)))) (q (q (q (w 0xfac05880070386 0x12a42b084130802 0x2082058c6850b3a 0x4041dc4401845a) (w 0x175c1fa84010827 0x34f43d944a98162 0x175c4208daf0ac3 0x22f426c80b10bb6)) (q (w 0x15be05885d70bb2 0x194230cc4a313f5 0x12a2311c00907a6 0x2c42eb88cf0ade) (w 0x1a140f086228953 0x188e3c3868a8adf 0x15bc325c1010421 0x1a14153859d0c32))) (q (q (w 0x15be25483f107ea 0xa9c0808b5b1c51 0x19462ec86228c33 0x175c200861905c6) (w 0xb8c31146198162 0x17242ec82a705c2 0x194405846a98162 0x7841e985bc8ca3)) (q (w 0x21c12a47018d0a 0x38a439781dd0c26 0xdb471985450202 0x94454540878d0a) (w 0x38a45368b570e02 0x21c32882e30202 0xa9c2ce86190d52 0x2c42eb84010d0a)))))) (q (q (q (q (q (w 0x340c2de40878ade 0x7845808b57004e 0xa9c2ce81011c52 0x2c42eb84010d0a) (w 0x151417186508a8b 0x192a043c56f010e 0x229c3d245459b5e 0x21c41988af0adf)) (q (w 0x17641fa84a90a8a 0x432043c0b10bb6 0xbe4170803f06de 0x36bc3de436f854e) (w 0x176441988af0ade 0x38a2254c0b10bb6 0x1bf22a2cdaf01de 0x2ec0c484dd05ee))) (q (q (w 0x1f2c41a87a7110e 0x267419186991336 0xa9c51d82cf1c66 0xc6e18d83610802) (w 0x3645ab80271321 0x29c1b783b903c2 0x10bc620867b0636 0x1674170803f07ee)) (q (w 0x176c2ec8685054e 0x175c20085c90a8a 0x1a2a18dc0870162 0x1764171836f9b6a) (w 0x12a418d80870162 0x1e9c45388b0810f 0x15142ed85d9106a 0xc6e05885d70802)))) (q (q (q (w 0x3cec28184490011 0x19ec20986851452 0xfd41f8849d181e 0xa9c2ce80870636) (w 0x2c42eb84010d0a 0x8461088880810f 0xb4c35384491a05 0x1a1451481e11e76)) (q (w 0x404108431b81be 0x19ec084831b0423 0x1a14153859d093a 0xb4a18dc0b10bae) (w 0xfde34281dd069e 0x1a2c209c4e51161 0xbf42a2c7a70953 0x1866581814a8adf))) (q (q (w 0x2e6c51d83350e5e 0x100434282a705f2 0x192e04380b10bae 0x194618b8619047d) (w 0x1004153896d1476 0x32c04380b10bae 0x1a9e2ce868514ba 0x176418d80ef0a89)) (q (w 0x321c2d946a98162 0x1a540cf45b385a6 0x1a9c17186a88dfb 0x1a6421786388d4f) (w 0x1aa43498ee08d53 0x3cec1db82010baa 0xb4c1a68251136a 0x1674117823303ba))))) (q (q (q (q (w 0x175c2008685054e 0x1aa635380870162 0xa9c33d8c271915 0x16ca3aec6850b3a) (w 0x176437e875d062e 0x21c05885d70802 0x1a142ce82a70cf6 0xc5c58482d28b67)) (q (w 0x16cc2e382010296 0x21c05885d70d52 0x1674153867b0d4e 0x14cc26145b38d0a) (w 0x8fc3188ed917ae 0x1a3c34883f70296 0x2c42eb84010b66 0xa9c33d831b010e))) (q (q (w 0xb3a1fbc6850b3a 0x19ec1fb8a3b0ca2 0x100434282a70b3a 0xfde04380b10bae) (w 0x52c11f856f1605 0x175c20085d9054e 0x52e18d80870162 0x1512261c17716d1)) (q (w 0x151618d80b10bb2 0x15be34281dd1ac9 0x15122d9c0f90a89 0xfdc2d983bb1b5e) (w 0x2c42eb84010c96 0xb1c77c43f78d4e 0x1a544ce82e10206 0x100415382390c72)))) (q (q (q (w 0x12a43db42c78402 0x8042ea82c7033e 0x37c06b80dd084e 0x175c20085d907ee) (w 0x1a9c18d80870162 0xf3c2b78429084a 0x267420142c78b3a 0x10041008f1f0baa)) (q (w 0xc6c43b84268637 0xf3c2b782c705c6 0x1004153859d084a 0x1a9c04380b10bae) (w 0xc6e17b87b2858f 0x38cc39781dd16d5 0x3ac3ce41dd8d0a 0x3e40ee82f707ef))) (q (q (w 0x80478f85d504ce 0xb8c0b38877160a 0x10042ed82a70b3a 0x1a9c04380b10bae) (w 0x15be0be87b88807 0x151607c84030a89 0xb4c308833d0295 0x36bc0f08f3b12fe)) (q (w 0xb1c2a28b0501be 0x175c34282a70b3a 0x52e20186a70162 0xbe478f8b0303b9) (w 0x2c42eb8401054e 0x21c2ce82010baa 0x1cbc1a0861883bb 0x29c5828b57066a))))))))) (q (q (q (q (q (q (q (q (w 0xa9c17c864b03ba 0x2c42eb84010d0a 0x3e45824087810e 0x77605885d71b5e) (w 0x2c42ed80eb1a2d 0x3ac0ee8622858f 0x40405885d90bb6 0x2c42ec82c71162)) (q (w 0x77466f87a4858f 0x52c2ec88af01d6 0x230a075c0b10bb6 0xb1c0a580eb0202) (w 0x3f4453879c81d7 0x176444185db105a 0x21e04380b1110e 0x2c606380d91609))) (q (q (w 0x16d2043c0eb010d 0x113a075c6831db2 0xfcc654414b9a6e 0xcb416141dd8402) (w 0xb1e0658f068403 0xfe219ec2730319 0x10721f9c6830792 0xee41db8b050bba)) (q (w 0xf0c23f842087f3 0xb3c15589748807 0x1516165868503c2 0x2224449897d1059) (w 0x177475d45b39002 0x8b611688210c23 0x18661b887fd06d5 0x2022116c22d1035)))) (q (q (q (w 0x200417a822d19be 0xbfc6b4422d8c6a 0x18e675d84008c63 0x3c32325c6ad0801) (w 0x1b5419446518d02 0x1a462948f0a8653 0x1002353c5db1d99 0x132c20046a99382)) (q (w 0x2ce01f80b28997 0x25b2356c0fd1489 0x153c4f2475d8d0e 0xb1e06b82c68f7b) (w 0x27d240bc2331b41 0x1a1c35c48218cfa 0x22062938f148d73 0x3c72328c6511859))) (q (q (w 0x13cc4ab496d8d06 0x162e0da858a92af 0x19120b2c69302c9 0x128c4bb464589da) (w 0x6860d0823092ef 0xe3a118c5e316a5 0x15945f4438f89da 0x11636f804492ff)) (q (w 0x240a389c6d10e25 0xbc41c8490385ca 0x26462698f3c8723 0x114a3adc2eb0eb5) (w 0xbc43bd4453800a 0x131e23e84c68ef7 0x1bf21b1c56506c5 0x10dc04546fd8cde))))) (q (q (q (q (w 0x10de0e2847a8117 0xa8223dc2090f75 0x1a0c2bb42a185ca 0x1eee0138eea8aef) (w 0xfea4cdcda906b1 0x3244b14237846e 0x27c12e809887f7 0x1224556409f814a)) (q (w 0x1e4c6cf815884bb 0xf861f08cc682b3 0x52e302814b1cb9 0x1a5c54c813b1e6d) (w 0x1a5e1e28b808277 0x1e4e36b86931e01 0x35f24dac99d1651 0x8b44ce49c1933a))) (q (q (w 0x3144556422d8c32 0x284412c85ce93cb 0x2458242598cde 0x21ac043884e93cf) (w 0x2a1c1e2808a93eb 0x27ee31e838f02ba 0x113a514c22f15fd 0x18dc6d84a398c1a)) (q (w 0xb82522c2330472 0x2992545c2f91c66 0x17644a74aa39d12 0x34c6e4494f8b3a) (w 0x2ba62aa8cc0957b 0x2bfe28d85271d25 0x21d2580c0c919cd 0xba45324b09802e)))) (q (q (q (w 0x23d62a888f49643 0x1662591c97f0b31 0x23e2597c595087a 0x112c05243098612) (w 0x2d463178a10968b 0x2d4e20b84431831 0x2cda5aec52b1909 0x142a59bc2a705f6)) (q (w 0x1fd25afc1370a3e 0x88a5c0c49f0a36 0xc140eb8d7512c2 0x2e1e07e887c9707) (w 0x1946bd4b8991c2 0x2e6e0ec822a971f 0xd5e349813706ad 0xa7a395c2730e55))) (q (q (w 0xeb41238723159e 0x1b2a14fc3710762 0xff2391c6930ac6 0x19e45534acf8bba) (w 0x1b645d346b78d6e 0x3b1c1e48a2e973b 0x24c2517c6830b3a 0x22fa498c49f0a36)) (q (w 0x199c6004b9f99a2 0x2ec61f4841e974f 0x1a2a1a4c3491145 0x236226dc2f709b6) (w 0x7e44d348a3810e 0x94c226861c934f 0x138c564879884a7 0x2ece1068858889b)))))) (q (q (q (q (q (w 0x2c9c42c82951661 0x17f442f868b0db2 0x15d25e3cc6d180a 0x2f2e2a385691dba) (w 0x217c07382b110b1 0x1e644318bcb1412 0x113401284971556 0x39c1cb884e81cf)) (q (w 0x1e64012844d1796 0x215a073c8631556 0x11340738bc71766 0x9643180251556) (w 0x190c299846f0981 0x2aac3cc844d0ff2 0x218443184ab0e0a 0x37aa012c859004a))) (q (q (w 0x1a6c1c3844908de 0x2564745885881cf 0x1fe436a831d01ce 0x11c40c1857a81cf) (w 0x3b1c10585ce863b 0x33ea105c5d90b3a 0x9e40c643978dae 0x2c9c58b8b24831b)) (q (w 0x113434544718412 0x125a260c855092f 0x11c468b449788e2 0x2184057884f0e0b) (w 0x139c5a18862964b 0x21545928851093a 0x214c31e85a1092e 0x2fb457c449790c2)))) (q (q (q (w 0x130455587990aaa 0x2164238885110a6 0x1d1c1868ab68b43 0x13743cc80fd0e1e) (w 0x17fc10484ed0d16 0x1c144278853070e 0x11c424b84930f7e 0x218c23885a10982)) (q (w 0x124e23885ee861b 0x94431855510a9 0x212442c885317da 0xc362498851061a) (w 0x11c41868cdf109d 0x12f2186cac90f32 0x2c0c648447187a2 0xa1614882848927))) (q (q (w 0x304a148c66b0611 0x28c4256430980ca 0x28244c8873e892f 0x1094217853a895b) (w 0x329400d89b68983 0x7446a045a18cea 0x1b8c0d18d868e0b 0x131c0808af48e1f)) (q (w 0x74c1cd44c789da 0x746d2439b8bb6 0xa2412487b100e2 0x74c1cd82231a3a) (w 0x354c2ed803f1d82 0x3c3c66f439b83f2 0x3ae466f4747850e 0x218408b88508f7f))))) (q (q (q (q (w 0x2a5442a80e7004a 0xe6c42b8cdf10a6 0x10ac42f884f0ff2 0x1dc433981f906e2) (w 0x177c3df884910c6 0x1843cc87470446 0x1e62012c84f03f2 0x7e41108747162e)) (q (w 0x2134080885281cf 0x39c0188025022f 0x1efc3cc4025909e 0x42442940e79692) (w 0x21243b882af109a 0x213c01281d101ce 0x30f4367402590c6 0xab411f819f0c5e))) (q (q (w 0x267471b86730cee 0x7e443187f9004a 0x3b043828116804b 0xe6c01285e10936) (w 0x960fc88630ff2 0x21544288f4910a5 0x1e6468c84e309ba 0x218c10480251306)) (q (w 0x39c552884e81cf 0x82401289830f32 0x39e36d8164804b 0x45e11f8a1113ed) (w 0x126e5558cdf0f31 0xfac237847f182d 0x213c5ef85dd09d2 0x215c186885f0936)))) (q (q (q (w 0x20a4555820d164e 0xbcc0008798841b 0x223c42a884901fa 0x1fe45ef85dd0aaa) (w 0x2144012882910c6 0x3b6a000c0af10c2 0x131c42a844d01fa 0x217c18688570bb2)) (q (w 0x20a442783eb0002 0x3b6a000c003004a 0x834428800109b2 0x3f4012886310a6) (w 0x21644298a8910a6 0x960328b9a8003 0x1b6c19b8281053d 0x8362ec8a2e815f))) (q (q (w 0x26f2000c001108d 0x177c5ce42818db2 0x10ec25e429f852a 0x15740ce8a36861b) (w 0x1136217872c866f 0x2ff201dc45d0075 0xd1434085671502 0x25a45b2445d852a)) (q (w 0x126e451886e88df 0x2aa2263c5591561 0x1f6c3304567860e 0x189c23c86cd0e0b) (w 0x14742968bd70ab2 0x2044729860315ae 0x1c1435a472d8d1a 0x159c00047058c12))))))) (q (q (q (q (q (q (w 0xb8c4dc84348acf 0x1dc639780008e8f 0x1e6624485dd13c9 0x1c123dfcd750001) (w 0x32645eb85850b02 0x1fdc3c9862119f2 0x2f5a2c2c68d1022 0x2a2382c51d0a5a)) (q (w 0xd1400040a98a9e 0x153c2ac8bd68ff3 0x146c23c8bd69053 0x211e3a885950b32) (w 0x2ef2424c4db1185 0x229c3da484d8196 0x21461fa819e909f 0x20762ce85d71039))) (q (q (w 0x1b2a429c4e7120d 0x144c46848558d26 0x216631088cc90af 0x8fa42fc6dd1355) (w 0x101420e4317862e 0x2186583879c880b 0x2c12431c0fd10c9 0x1274588823b018a)) (q (w 0x218627288609147 0x2466c52708e1 0x49435b49079656 0x34a2092c6870256) (w 0xeca095c2a705fa 0x113235bc34508ba 0x32458249698abe 0x2fc4e3499181b6)))) (q (q (q (w 0xe7e1cf86249357 0x39fa312c261040d 0x2d7a4dcc371111e 0x4e44b845518aa2) (w 0x2c1209cc6930abe 0x13c407883eb0382 0x258e29389628383 0x2c124dec4f901ae)) (q (w 0x279607889c781f6 0xfa420b49f7988e 0xc1c27889f687d3 0x1a1c6308a70945f) (w 0x186450883209463 0x2d841654a81847e 0x2a261a28b95126e 0x3bda552c0fd11bd))) (q (q (w 0xbe41a1872f0746 0x2ac608088de9557 0x2ac479289af1515 0x6ea4d7c401054e) (w 0x27c60ea891913e2 0x7dc4f88ab11609 0x58c2008aab135e 0x178447e49af85f2)) (q (w 0x21ec0008aa5135e 0x203442049af917a 0x21ec55287b3135e 0x13544fe49af91da) (w 0x27f62718d3e93e3 0x21ec4d78aa50f66 0x27f447649af91da 0x2aac55287b29557))))) (q (q (q (q (w 0x28bc46f4aa590f6 0x23f46f88840945f 0x138c345831b121a 0x4517887b0f66) (w 0x23b445e89af154a 0x21ec08388de8637 0x218dc31b0fda 0x17b421047ed85f2)) (q (w 0x23346dc801907d6 0xf2c276847d0a4e 0xfac505890c9083 0x42410848fd91fa) (w 0x21ec47e88de8423 0xbfc2f089a691fb 0x22f447e831a934f 0xc245c7861c8637))) (q (q (w 0xa542f48987004a 0x1b8c1718435004b 0xbfc01243098912 0x9624486e3002e) (w 0x324247ec5551369 0x26be58d835d0626 0x240219cc3391cfd 0x12242668c170bba)) (q (w 0x1b8c00388fd09da 0x2a96224861c945f 0x177424982a7135d 0x5c1d189870cc2) (w 0x305a555c4890dc6 0x150a558c5dd07d6 0x154e2a986451172 0x18ec4d98425085e)))) (q (q (q (w 0x1edc26e88d28c8b 0xce41b889009367 0x122455880070dc6 0x1982564c4ed004a) (w 0xdb41c982510c8a 0x122437180171c66 0xa0c1d183728727 0x2aac117864486e7)) (q (w 0xec424480170cc2 0x28bc64146458dc6 0x5c3718251154a 0xe4c1b98644945f) (w 0x124a1b9c9ff0dc6 0x155454a86cd0ce6 0x64699464586e2 0x28bc4d781e112f6))) (q (q (w 0x5c19c837304a2 0x2ac4322800713fe 0x1b8c27680250912 0xce41c98ac88673) (w 0x1c37189ff0c8a 0x12242768ab1004a 0x1e3c26e87c88673 0x1ed426e88d086e7)) (q (w 0x166c29780088727 0x1b8c0d78ab51566 0x13b455889008c8b 0xf942a9497b8912) (w 0xdca2a9c425085e 0x47e08f81190172 0x1bec4c482c10f9d 0x366a08fc11f0583)))))) (q (q (q (q (q (w 0x1e021b9c0011436 0x47426e88330092 0x408f82c106e6 0x4cc0e588ff0f5a) (w 0xe8412088810896 0x241478171036e 0x1b3447e8c450b22 0x25ec1b8855502ca)) (q (w 0xbe418086450aa6 0xc240128ab10672 0x1224371801709da 0xa3c1204025800e) (w 0x230c55187ca8093 0x5842ee839e823b 0x73425880b51192 0x47e1778833118e))) (q (q (w 0x359c41a84b111ad 0x1b8c177811f017e 0x4140a585fd035e 0xbfc08e852f010a) (w 0x23841e380070912 0x41615a8017004a 0x17a403289a71c95 0x47e1e384250006)) (q (w 0x1c08289ff0239 0x944708489023e 0x2b3c7234105802e 0xc27c80631a36) (w 0x230a08ec3c7084a 0x68c388411f89ba 0x1e9c0828001137e 0x416012811d000e)))) (q (q (q (w 0x36e42b8893b07f9 0x13cc44085270e1e 0x1b8c2128429020a 0x9400180070912) (w 0x59464f8008820b 0x26c208ec6e306e2 0x474471413387ce 0x9618d8025020a)) (q (w 0x416371816511c5 0x2f5c4718371193d 0x41618d86e3020a 0x4042d683b9082d) (w 0x12243ef84ed0212 0x40437b8186823b 0x206a0a5c10909da 0x4140a5811d0bba))) (q (q (w 0x206a082c0250636 0x183478c411d8c22 0xd9c719836d17fa 0x404213414b884a) (w 0x47608e81090583 0x2184c4f312c5 0x24ec46c43399746 0x41408e881111c6)) (q (w 0x3a4a012c31b004a 0x4163718165193e 0x230208ec0251161 0x22da1b3ce9302ca) (w 0x12742738367151a 0x155446043678dc6 0xd9c24185270b22 0xc6c371811d09ce))))) (q (q (q (q (w 0x8dc267411d804a 0x404158867119ae 0xd9e1b88555152a 0xdce00082ef14c9) (w 0xd9e45883671181 0xdc42aa83690209 0xc6c46081af0dc6 0x22fa082c0251162)) (q (w 0xe7e45780171546 0x26fc2c18ba31181 0xd9c404839f0002 0x39245d588c086cf) (w 0xd9c14a83731012 0x1b8c3d181050f8e 0x22bc00b88bf0636 0x22c407e8025023a))) (q (q (w 0xdc44604025804a 0xd9e07e88b0820b 0x12421b9c6d91181 0xc54447439f8666) (w 0xe865f38000862b 0xbbc41886510001 0x22cc3d18b7305ee 0x19441a2846e8853)) (q (w 0x1e8a237c6df05f2 0x1a0c5db44b193fa 0x9425888b28ae3 0xbbc4e444b186ce) (w 0xd0c1b98efa8b5b 0x26e432683aa86e7 0xd0c1b988c10db2 0xa9c17c81051012)))) (q (q (q (w 0xa6463b83aa86e7 0x2e8c2a3816b0376 0x230417c86d91552 0xdcc3e3818b0a2e) (w 0x10a445f84b10002 0xd9c3d184e3020a 0x9418d88091166 0xa665c487b4820b)) (q (w 0x1f221b3c1db1579 0x30da1b9c5110a2e 0x1f62214c2950bd2 0x12c61d58efb18a2) (w 0x15b402f8101113d 0x178c129861d0142 0x191624686630cc2 0x19140dd80fd11a9))) (q (q (w 0x1cbc1d1862904c6 0x5ac25883430682 0x2aa45d18a3d159a 0x205447883711bea) (w 0x27aa322c2a705f2 0x3f45e1891306e6 0x5c45c48123024e 0x15b402f82c08c9b)) (q (w 0x178c129861d0142 0x6ec24686630cc2 0x5ac33885070c9a 0x2e8c57d8ad90a8e) (w 0xa9c17c86d91552 0xd0471983430646 0x7f40f8833517fa 0x714397826504c6)))))))) (q (q (q (q (q (q (q (w 0x1cbc7198ac51202 0x191415382f9038a 0x209c545416b8682 0xbe41a0816b159a) (w 0x10a4422416b854e 0x2aec3db8ad3101a 0x191417c88e301fa 0xc6c012810502d6)) (q (w 0x2b346e784b083fb 0x7f41b886d9147a 0x414012831b02d6 0x5ae00082a705f2) (w 0x11fc12085dd0295 0x10b431d414b86e2 0x323420c85dd00a6 0x6ec714848d0cc2))) (q (q (w 0x365c698875d096e 0x79c1b8860b0296 0x2f645ed81530972 0x11bc5ab80450756) (w 0x2ea405e86b708ba 0x1b7c3408651068a 0xbe4153816b0dfe 0x414012831b0002)) (q (w 0x138c26a87a4808b 0x41626e88c480a7 0x220a5c4a70025 0x153c42a415387a6) (w 0x3214580897482d7 0x18b41f8836283fb 0xb06288875e84cb 0x2ba17cc0f70fb9)))) (q (q (q (w 0x1cd45aa40af835e 0x220a19ac5ff0a32 0xd1644588850eb6 0x2b12214c37f1589) (w 0xbc107436d86da 0x1c245b4838d13f2 0xbe13a81cd0e3a 0xd22107c5110959)) (q (w 0x3124470434986e2 0x50c0ab445d910e 0xd161a2879c88df 0x129e297851f0011) (w 0x1902256c33b02c1 0x145c48f44b984ea 0x146c54680468a0f 0x18765f580008adb))) (q (q (w 0x11c60048ac108e1 0x10742e98eef083d 0x18ee392876e883f 0x2f5a320c62d1939) (w 0x24007801306be 0x28c4000435f8a5a 0x193626982c08c8b 0x194653f8df714f5)) (q (w 0x5ba270c49f09c1 0x1ca21c1c08f0706 0x4dc709837b0676 0x1fc1bd41378d26) (w 0x174a35bc38302ae 0x3abc60b40338066 0x11cc6ad8f2a8e13 0x24782470f88fa))))) (q (q (q (q (w 0xc401e841e8e4b 0x221c19887ca883f 0x1cbe00789e68e53 0x1cd62978e550a3e) (w 0x278a397c0130e5d 0x1e223c0c62d0aca 0x3c39242a5854a 0x1cba0a5c14b0e4b)) (q (w 0x1cba3c4c5250a72 0x190c3ecc5210a66 0x202661a872e8fbf 0x30e2413c47d0e5d) (w 0xcb415d871b0eda 0x20644bf8476923f 0x388c14844778aaa 0x2a82148c66711f2))) (q (q (w 0x307c363842508aa 0x2dec58e4963889a 0x1c3a4bdc5290fea 0x2e043fa84210942) (w 0x356c5d849af8792 0xadc55c49b18e5e 0xa7439a81609373 0x3b9c052808f0122)) (q (w 0x1e40cd8027003a 0x19fc10e84be811f 0x2048c68f0a42 0x155460f419b8686) (w 0x876335866716f2 0x15943a4845b13c5 0xd0e21e8db6853b 0xfea347c0d1139d)))) (q (q (q (w 0x8421fdc53509d2 0x3a9a3a4c4e9190a 0x24e4c83309aa 0x199c6c049e796ae) (w 0x27fe2ee8cfe93f3 0x15de27b83c90aed 0x164212ec5dd04b9 0xfb40188d5b1d62)) (q (w 0x374000497792ee 0x217e241885e9437 0x28be3148ceb0d91 0x205bc569016d) (w 0x157c15940cf819e 0xaac00042b3885e 0x37606e84ac8557 0x2332217c66715b9))) (q (q (w 0x1c8a256c4f501aa 0x1b7c1eb48cd8702 0xc1e183800087af 0x25fa518c5db1cc1) (w 0x2532c58b0db6 0x76c000434d869a 0x73e0e7800083b7 0x2166c2cd0001)) (q (w 0x245c00042d185a2 0xb3e1678000922f 0x21a0c3410001 0xb4c00040d781ae) (w 0xb2e165800085a7 0x38248cc9190001 0x36400040e1856a 0x31e063800081b3)))))) (q (q (q (q (q (w 0x2061c0c30001 0x34c00040cb8196 0x37e06f800081a7 0x2340c6810001) (w 0x1a1400046878d0e 0xc1618280008d0b 0x20eac1d50001 0xbf400042fb85f6)) (q (w 0xa9e153800085fb 0x21aec2b506b9 0x75c00042a98552 0x7860f0800083af) (w 0x78a496c92d0001 0xad40f441e3856a 0x7ae15a81ea83d3 0x21acc2b506b1))) (q (q (w 0xd4400042c5858a 0xd3e1a7800086a3 0x21dac3b50001 0x289c00043e387c6) (w 0xcee19d8000944f 0x253dcac30001 0x290c0004a7f95a6 0x296652c80009487)) (q (w 0x251dca3b0001 0x27a40004a6d94da 0x2a86563800093d3 0x2551caa70001) (w 0x2b9c0004aa795ca 0x2ac615a8b1a9557 0x2409c8130001 0x22b40004ab5967e)))) (q (q (q (w 0x2aee5cb8000915b 0x205ec0bd0001 0x2f8c0004abd9752 0x2b165ea80009587) (w 0x2563cbf70001 0x2dac000489d913a 0xc3e18780009593 0x224cc4990001)) (q (w 0x24dc000492b9256 0x2b4e5d68000926f 0x2549ca930001 0x2d6400046018c02) (w 0x2b66605800095af 0x256ecc470001 0x338c0004aa99552 0x2b9e655800095cb))) (q (q (w 0x2355c6ab0001 0x2d6c0004af59672 0x2bee633800095f3 0x2583cd6d0001) (w 0xad46524b179a52 0x2c7660880009637 0x22e1c5c30001 0x202c0004b259a76)) (q (w 0x102620480009017 0x24aec95d0001 0x303c0004037806e 0x2cae6d38000964f) (w 0x259ccd6b0001 0x36ac0004b3f9b76 0x2d265a580009687 0x25a5cd830001))))) (q (q (q (q (w 0x37a40004b559c16 0x2d66724800096af 0x25adce3d0001 0x38b40004b5f9be2) (w 0xb26164800096c3 0x21bdc37b0001 0x38840004b659bc2 0x2dee6fc800096d7)) (q (w 0x24dfc9bf0001 0x2294000497392e6 0x2e3e5e48000914b 0x25cbcbc10001) (w 0xad46ef4abf957e 0x25ae4b580009737 0x266a5d1ce850001 0x1ae4000499b856a))) (q (q (w 0x2ea675b80008d73 0x25d6c2b51e1d 0xad4192429b8536 0xb5616a8000864b) (w 0x25d8ce2b0001 0xad478949099212 0x2ef66e480009767 0x2523ca470001)) (q (w 0x257c00048439086 0x2a16542800092bf 0x2534ca690001 0xad442d475d8eba) (w 0x28f651e800090b7 0x238bc7170001 0x1c04000473d8e7a 0x2c4e58980008e03)))) (q (q (q (w 0x2163c2c70001 0xad442540b18162 0x15162a280009097 0x243bc8770001) (w 0xad40ac4087810e 0x24c6498800082b3 0x2545ca8b0001 0x2e9c0004b839706)) (q (w 0x83615a820c974f 0x22d0c2b50b41 0x4ac0004b37966e 0x126e24d80008257) (w 0x24fbc9f70001 0x494000436786ce 0x21364268000824b 0x2258c4b10001))) (q (q (w 0x207400049bd937a 0x2a265448000903b 0x2328c6510001 0x1adc0004137826e) (w 0x2dd65ba80008d6f 0x215ac2b50aed 0x28c400040dd81ba 0x15de27782b28003)) (q (w 0xc1c56e86ad10dd 0x1e9c0da8db509a2 0x391a518c8c309ba 0x375431b80630b96) (w 0x284418986c90d5a 0xeb41238ab106ba 0x1cd455783710762 0x1b6c0da847d0b36))))))) (q (q (q (q (q (w 0x20442ac882910de 0x13743d38db509a2 0x21ba123ca311186 0x1cd4382854302ca) (w 0x24e42cc847308fa 0x36d426886db048e 0x230c26e87a7036a 0x94437424791c6)) (q (w 0x230c26c82470c7a 0x91c180886e848f 0x91e46184dd0f4e 0x292a189c01710dd) (w 0x1e9c05d8171048e 0x6bc3e58519036a 0x150e461831311c2 0x172e46c8b5f11c5))) (q (q (w 0x150c21a814d10de 0x172c21a4543836a 0xe7e28c839e9463 0xec45588e6d06b9) (w 0x38c41b88c6b1c12 0x53447186db15de 0x150c18988111462 0xd76437843505c6)) (q (w 0x91e1ae82470d15 0x5340da8c6b11c5 0xd7646f868b086a 0x2744423882911c5) (w 0x134427287a7036a 0x91c08e86e306ba 0x172c41a435d91be 0x6d43d384131a7a)))) (q (q (q (w 0x4741ff835d137e 0x47646f82471022 0xd7629185350e5d 0x1814332843b0b71) (w 0xdc436d8b2c886b 0x12b435645438ab2 0x1b6c2a181650e5e 0x47431e88e309ea)) (q (w 0xe1c4d188d5048e 0x1eac4a587b282cb 0x211e19886a28b97 0x14fc4ac899b13d1) (w 0x26c420c83df0b62 0x3a408580030062 0x116c239842508ee 0x13b410e895b1032))) (q (q (w 0x17dc13384010da6 0x2d1c38e421d83ca 0x1a54154867a87bf 0x14fe2ff884688ef) (w 0x209a2d8ca8f16d1 0x72c165447388e6 0x209e4b9829a9033 0x3cfa31bcb030c6d)) (q (w 0x211e7a283eb0cea 0x9e60c982791429 0x31142398a870899 0x61a226c5550b32) (w 0x8ec58880a71982 0x252e2738555093a 0x7061f58cfd0381 0x18b42f08bcd01c5))))) (q (q (q (q (w 0x133c33a8671192e 0x171c60b495b87d6 0xf453b81870d9e 0xfac26784a50ce2) (w 0x1adc1c1833a8b8f 0x1ade19886a08707 0x266e24e84e916f1 0x105c42580190771)) (q (w 0x26bc67084a10e1e 0x1c3e5c087f50792 0x109a3fac555072d 0x2f724d7cc850192) (w 0x2a543ea49b1845e 0x25d45ae8c530cce 0x127408483ff004a 0x269c48049d189da))) (q (q (w 0x6447b847b108a 0x199c25e8333152a 0x25d462983cb163a 0x4243fd83ff004a) (w 0x269e4e884ed093a 0x2a544e8c66718a5 0x944d38975121e 0x13b424e810907fe)) (q (w 0x2a442394017802e 0x5a4d3c4ed1b72 0x26c430b40178202 0x6400f807d04fa) (w 0x2c1442081b9148a 0x1d2407e85930802 0x1fec2aa8f490fea 0x24c2768109020e)))) (q (w 0x332c23e8101002e 0x12744ab86670612 0x20bc59a8db880fb 0x424080847d00fa) (w 0x2914373407d89da 0x10840dc80a10cae 0x13ec5910b26 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,571997516975338937817461235764),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,68010194889106354643411127),(18,1013416031312281672),(23,8437762201608234147159511857963040),(25,8781695141206178209927),(26,8560262142083443753095),(27,8265100717856723771444),(28,113260906135695),(29,126457260597391),(32,1148550411634647175),(34,869295340913229876),(35,4949472509843348838667799039115412),(36,77380144830927622167339181),(39,1139534415212847257),(41,116558433886297),(58,900812294652559497),(59,1080969475564830864),(62,68010194889106354911912119),(67,127008962437172),(69,68010121102126211715899504),(71,39881403930750900836600231248417398917),(72,5131999341297973902823682334802054),(73,1013428127752904905),(75,77380144848943670346965168),(77,819742003801768069),(79,515045321926098099812703469702),(81,1148538315798208669),(84,9445881522747592106068),(85,9408979020801700765858),(87,631421963886624947013768462493),(88,1080950232232017972),(89,126458401456327),(91,77380661380299578292846751),(94,1139516820878950452),(97,84122639949876),(99,86321663205428),(101,117107988783156),(102,8301958157964865118341),(103,86321931657268),(105,84122639835188),(107,117108257234996),(108,86321663090740),(110,544757999005658408721193205812),(111,117107988668468),(112,5756068780064155664437),(113,71939609662750368669941926),(114,1022439175701061830),(115,1148541614736023735),(116,9445872500154771898583),(117,71335183677961896652873934),(118,9408965504507206680751),(121,711654512695975969),(130,1008922871206715417),(133,5172571587238781630184716607094918),(135,5172588922931881048809895034667170),(138,1967621538214066015756288323223577),(139,631423172849414610433667858594),(142,1013427576856043632),(143,117661971980313),(144,139654957113537),(146,7859141721853539688500),(149,959367336950964276),(150,9445872500154973249752),(152,2150128559605231334346751075393563),(153,72846304040972138896236740),(154,1148557009375387855),(155,347126400220972720893749396340695752646708),(156,5172559208745083154613084496306308),(157,66195809909387146512580765),(158,137455329755299),(161,995397782834733202),(163,9408884439714182652111),(165,604183051523804589621272600754),(166,117657945186357),(167,105565330546713),(169,1031444175261311109),(172,5111761502976050173704969630416949),(174,1085494519158989007),(175,36558191981754963662204876400348004497),(178,963876435411542112),(179,11274756136),(181,1153061707440677054),(182,68007944125088694094856325),(195,67103352950414751847989380),(198,96718677764131257143500817),(202,8191322758108935364761),(204,96717644530287598515855377),(205,106115556941876),(207,631419243840446821342454792354),(208,8302025743298309906577),(210,534852666298923245296348700805),(213,1148557009375371469),(214,711647910324084761),(223,8265145769249180598430),(224,594281042293027104911529640089),(231,95119098552372),(234,92919806599220),(235,125905424130100),(237,95118829854772),(238,9408879933364500881543),(240,125905155432500),(241,774711505958502453),(242,1148557008301646014),(243,1026915284316102788),(244,1026913085091250229),(245,1026915284114505781),(247,179225630400518),(249,117661166739545),(254,604181238061297195829993455729),(256,4612172462717045055541),(257,819750800968704134),(258,1035923583082487942),(259,1035927981531652230),(261,6004182571963509937407057484709929),(262,5111761501162993580274487555063861),(263,309519165702428380786294259737),(264,131955825238148),(267,623986464710581285568318504992),(269,972894631259168916),(270,42374274409554657715039705481042378904),(278,140200551833772),(280,9445818459157327061168),(282,1139534415213011140),(283,347126234128313063458570337420229009883270),(285,1139534415213011077),(287,102266259734690),(288,77380144830927622167199917),(289,631425591586592153365460287678),(291,123709421158593),(293,68010194893606652984156305),(297,138554371768461),(299,77380661434358720095813794),(300,631425288912419899384035377314),(302,9408924972110761762992),(303,8560329707621518287023),(306,9445881510652360188111),(308,999917878962077875),(311,1135030266232430748),(312,37783101241484723672686624),(315,4888645092304779248445423617441966),(316,309519165960538666685891289105),(318,466930249261296787130269127872279924268455322239259346834462776081977294430765192),(320,77077913200363785579372697),(322,1085469776657268881),(328,633902378175055679450502586568),(329,77078356138423477673304226),(332,16912449560),(333,1040435979809529908),(334,77380661434343326463181007),(335,9408924972109620846761),(336,30527775301255134706008105),(337,631424986791600399434116333730),(338,8855337954478413062225),(339,12282388532),(340,12550823988),(341,12013690932),(344,9408924972110560370878),(345,9408875425917187055816),(346,574473397349116154738472329269),(351,17047003220),(352,37783101282034714652876873),(353,563009333827764284),(354,103916265316404),(355,959348643239198744),(356,5131922579946860356498416959815732),(357,846777896022474804),(358,9002857885867223318580),(359,9002857885867223187508),(360,9002839868169239298100),(361,9002857882567748780084),(362,4949363559028308842917982860976180),(365,26598581893041405328302100),(366,69218862422775455957721223),(380,118209715052574),(381,101717107875892),(382,101717107744820),(386,106115288604724),(387,106115288473652),(388,1013427027905683604),(390,8117540287063730528404),(391,604172774547339542973503406132),(393,139103322161345),(394,5192928280801167069310051905978528),(395,1130507421997170850),(397,131954348261448),(398,106389641527147773028458513),(399,1153061707239088283),(402,42540427881791579919349884147113066549),(403,8043748802220925706402),(404,1148557007093506231),(407,77380144799411770624311449),(410,37783101282028116576018457),(411,77077322994646862515134621),(412,77077913330981370321977396),(413,851275997957562420),(414,96718677547953526220759057),(415,633902378470208070085325897885),(416,106115557072948),(417,7859254340435821404293),(418,564564738362135384879714967593),(420,633902378470266619079572250797),(422,103915459944500),(423,139100905906228),(424,139100905775156),(425,77380661434356521609183406),(426,864777999537676313),(427,5172608729671458909241187981582493),(428,1135012671898484789),(429,9408974489714014150812),(430,1080985420899664029),(431,76472860120873842840051777),(433,77380661366789332052598982),(435,7121289984299857125428),(436,77380144799411770892746909),(437,1148524020670759074),(438,8523265057949247488175),(439,117661972889656),(441,954848891298914397),(445,77075441242078467832651828),(446,963857191877648518),(449,42373645461717139747662525823989194804),(453,96716463925153882997776413),(455,8892371098751414640836),(456,11806208974137992618001),(457,1135023664531472473),(459,77077913344508114606137545),(461,77077544427620145720271010),(463,4612082381927397695508),(464,959372835784204340),(474,9408979012007419551796),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(491,1139543211641413805),(492,954875284611965060),(493,1026932878649892996),(494,1026937276696404100),(495,1445724207446794300),(496,1148550411634647111),(497,7969862720892540354612),(500,70125667467950870096281735),(505,8892371100950303678637),(507,864783497632882712),(508,571993587560425658023180025988),(509,7933059331129169125523),(510,1035945575865442438),(512,1966243),(513,72846340893926240267346056),(514,4706053883131780845228626164334728),(515,17047412889),(516,544758000333999643854560608308),(519,15369789654),(521,117661166673945),(527,70126220915314025458876551),(529,14610298737421724516418),(531,923326993851793540),(532,9408879910273146044591),(533,1103486374659940518),(534,932334193106534532),(535,1130533264211607716),(536,128108474319049),(537,986377388634980484),(538,77380144830940816575168676),(539,70126220901798828530000025),(547,7564052382712339865754),(550,77380661308242536896733344),(553,68009641239055924328562821),(558,76170222706938443335114793),(560,309519165702387845640869167172),(564,106389641527147773028835360),(567,4482878044082744748514611005898892),(568,65894427121817113412665477),(569,1080987620258488521),(571,9408938480159858057268),(573,4612194980714644938793),(584,4612100397977322356756),(585,72241804080033096134967464),(587,6896623450106886374054149231411285),(588,8412688192242478899252),(589,15369682996),(595,1013431426018943109),(596,117661166403609),(598,1013427027905290373),(600,348491517757945247546074372038327826169908),(602,77077913371533560258347208),(604,111225787599531549271793705),(606,990910679573102740),(608,1135030266232471759),(609,792315779695394465558586187805),(610,9261364524272049627284),(611,77380661380305078804144288),(613,1044941228771451043),(619,73752444949314405024342149),(621,46734143463449),(624,9002997515050206601364),(640,9408965510005369061569),(643,309517654397539374763851644957),(644,792319408243763261819905810473),(671,2535581005434108737879247688040477),(673,77077323008157111104757920),(674,69217939977452939333476404),(676,106389051208818866430148639),(677,106389051208812818512216095),(680,9224385467181551575197),(681,77380550627777544346738844),(683,77379554463065167451660447),(688,1080947480969543721),(691,77077913200359937154424884),(693,1148555357825917087),(694,332153976198160759237464487605085664772244),(695,5829873724570430832665),(696,8449599695888791928980),(699,77077507516136843392909465),(703,1139500325721391236),(706,633902378470253129174162784417),(707,77078356178959722744389794),(709,9408852905719489896601),(719,15436906723),(720,4706086068968265568331063597539381),(724,37783101282034714451451940),(725,100065759141941),(726,563003283292266521),(727,968358042323173508),(728,279794096136926199415379853332),(729,631419243692845806467982819368),(732,1062977070777794724),(735,1071984270166614182),(736,1044962121505898659),(737,7859258841833204129844),(739,42373828151973304354681624821922848930),(741,72543961576791229438853144),(759,5704712217),(762,9335043411426850447508),(763,1148557009174143191),(764,6510092313),(765,8449599696438547423365),(768,77078356138407532338364468),(776,132506654941347),(778,84122438516868),(779,1135039063399366828),(780,140200686117036),(781,1135039063399170220),(782,77681453790995006733983796),(785,109961364021304),(786,1035932929870848134),(789,9408979014205570556066),(792,869295345343258793),(794,1335320),(795,72544367756486159990448306),(796,15571148963),(797,7464303111441699172723523613892632),(799,1139537714687090857),(800,9445881510652964102334),(801,77078356151939224357576866),(802,534855084593248318369779728436),(805,125908377215139),(806,4612194980717128228937),(808,633902376256387097212742672436),(810,1148557009375502524),(815,8449599694788474675347),(832,16980549684),(834,16443547700),(835,16443416628),(839,7969952819276588228761),(840,1139532216055480416),(843,9003096602489420095689),(844,1144052860663316666),(847,68010268680581851062206621),(849,2535581007549728922207048773738528),(850,14020088505352013185053),(851,1040457422299537541),(852,869287647755051080),(853,636377652609994393283309281332),(854,12282175620),(858,1153060608667254972),(859,1711436584052072477),(860,7859182273494391136308),(880,69521536649080877033783430),(882,1148555359034024095),(884,68010268698602296885616785),(886,1035942826683719814),(887,633901471333153050184327233708),(888,1878034033720860692),(889,3416421),(890,3514653),(891,8302039254093500825732),(892,77379554463064067738771616),(894,77078282306397989200248994),(895,1139516820946182196),(896,8707894651364148551732),(897,3547417),(898,1139534415615672526),(899,990910679572848773),(900,70125999554385140944257157),(901,3449129),(902,3252551),(903,315820090218097157039638397360840295776309),(904,117658348617861),(905,77078356138415229255475362),(906,169882935853116),(907,9408979012556504358964),(908,1927573629621936148),(909,3547445),(913,1153061707037786271),(914,981900731069595794),(915,37783101282012172315336733),(916,963875883843559485),(917,160950945523523467222154616840),(918,77380661434357071298175190),(919,131956026753228),(920,77078356138427326098120900),(921,15385147560759407583300),(922,1080987620459790493),(924,3514709),(926,72846599206873572265992244),(928,240188176162202194881391362056),(929,14361829433),(930,77380144799410672119259281),(931,77380144799395826967511097),(933,231458271494245),(934,3481957),(936,77380144799408472895103136),(938,116558232887380),(939,3481969),(940,548888),(941,3726625148993387438105),(942,959370087072161844),(943,37783101282031965873807433),(944,1026900988382969956),(945,229256563753020),(946,1785000614852978234564148384178184),(949,187475121897532),(952,869298643609600052),(953,5608467797629438009409),(954,657604719426961424),(955,77077802650515278864507046),(957,84628054292737532555853841),(958,1139516819536814132),(960,9445881522747994726607),(963,109961364054101),(964,1139542661952815261),(969,1148550411634614491),(972,77077913371531360362569890),(975,9408979014204631015586),(976,684627416702812184),(984,8707894637619850805385),(989,4462669914206844764081978162167941),(990,1148557008301678808),(991,1031430430090666036),(994,900800198816596040),(1004,1139542661952872654),(1005,105016045478050),(1007,5172640920344384834622034013593762),(1008,711649014467035166),(1013,1013427027301343385),(1014,106115288719412),(1015,9408974489713611079710),(1017,1044962122512515238),(1018,77077913344507014758965449),(1019,1148557009375518910),(1020,139101174472756),(1021,1031445275377049801),(1023,5704785945),(1025,954843394345042004),(1026,864771401797632064),(1027,1031441426146336915),(1028,77077876410483721310404806),(1029,990910129816936500),(1030,6509895705),(1031,1139543210634780829),(1033,9334876752947507666996),(1035,7121222419309793493125),(1036,846777894947946533),(1038,1085494519158644788),(1039,1134987379439861884),(1040,9335097462319832735945),(1042,9408924968811891458255),(1043,631419242253896213419093295156),(1044,1148541615004631244),(1045,76171329606201894363226164),(1047,139647775719556),(1052,7379355228705554898969),(1054,107),(1055,100067236446375),(1057,8117540287063797563444),(1059,77077544409622790848979110),(1060,963886873389113369),(1061,702645114753835061),(1062,9298118361792853803060),(1063,1134990677303173161),(1064,5172586445541567549735895783719047),(1065,9445746396066402181280),(1066,1153061707239350462),(1067,9298113844446847803421),(1068,77077913371531361771774111),(1069,40546078795684046724134849727412863029),(1070,954846689859633225),(1071,9335137992517187469517),(1072,105559089553472),(1073,118210386141248),(1076,100065357119620),(1083,8449568153646620778548),(1084,1148557008301383839),(1088,9445746397715535339721),(1095,77077913376038257987870882),(1096,8781690634859450130598),(1100,117657543164036),(1101,126453636186244),(1102,8117535783463230349364),(1103,1008886589873487968),(1104,9408942992007232037030),(1105,626470203729587025750044909702),(1106,9408978994411810750516),(1107,4899282969),(1108,11363649245956555579433),(1109,76472860084835697019748486),(1110,604183654732187160241427783732),(1116,1013431976379195590),(1117,4612082381927867457556),(1125,4899479577),(1126,1153061707037728927),(1134,963856092365234197),(1140,77078245336349749439611014),(1141,631425892784957314253852917894),(1146,77379554476576516424859807),(1148,1103503968993730758),(1149,990898033108418612),(1150,633902378027459205012183679138),(1153,93091014645392451370721300),(1154,5608368697541545656344),(1155,77078282130749906077515828),(1156,959372834441994292),(1160,116561655111769),(1161,123159665344601),(1162,77380144655277889709908113),(1163,828757449729155124),(1164,6936804526965497307188),(1165,6383316631413488566420),(1166,3416445),(1167,4612172442925030350884),(1168,1153061708313116883),(1169,15385039454025237831721),(1170,8560329705973458854023),(1171,633901773527669425848832401556),(1172,9445881522748330311893),(1173,7969952822025367101492),(1174,9261238419633185267764),(1175,9408979022452780179644),(1176,1013430326977044532),(1177,96716463916146682937729041),(1178,9408979022454189686972),(1179,1148557007965921332),(1180,77077323035185857238147225),(1181,77077913371520365246292130),(1182,977365238222061640),(1183,9445881521099398504638),(1184,3416405),(1185,846764701413171340),(1186,73753182891143743537709225),(1187,101709120864280),(1188,106115288473640),(1189,9408979012007084335266),(1190,8523427204579471057065),(1191,1040457422434017446),(1192,1017897083501608984),(1193,279804977834402326579178184733),(1194,279804977834505925314868682781),(1196,9445881522748867313852),(1197,77077544396112542662516937),(1198,9002857885316863393844),(1199,9224471039422762508340),(1200,869296994543542434),(1201,348491517981192893463843736415967293112476),(1202,77380144799410671112683673),(1203,594283158466672309414565298359),(1204,9445881515601102069975),(1205,1139511871331786804),(1206,8449599694789079015577),(1207,77380144655278989490192553),(1208,7933005284632488460420),(1209,631407152995700067127346233396),(1210,80273342496881),(1211,5192861427203010442523198950121607),(1212,7785431311701242953865),(1213,42540427933790804778676298471060422857),(1214,77077913371531361771659426),(1215,9445881502405955821775),(1216,70126147164368727669645445),(1217,101715093651496),(1218,8560262140434176327816),(1219,77380144848956865694474416),(1220,3416373),(1221,9445872508950931939516),(1222,9445872508949925167261),(1223,123151745007640),(1224,1080981019094589574),(1225,250091696476507745731731595284),(1226,13171430182774425428041),(1227,7969952819276588228755),(1228,8781695141206178586793),(1229,1148536116775346377),(1230,1148522920622260386),(1231,19647258430257288647573536),(1232,240188176162224716727684694036),(1233,963858841211764800),(1234,72846340790327503502999688),(1235,594279229051871638306223079557),(1236,1139534415481462938),(1237,37782510914146418796437529),(1238,1148557008301629628),(1239,4462664967283202742408972254486662),(1241,139652205051993),(1242,77380661380303427321823394),(1243,8560320698775009566884),(1244,114852565058370486040698917),(1245,15099961385),(1246,8301994212603360124980),(1247,72846082535909921343668276),(1248,77075920911479125554020514),(1249,631425893596514969358139891865),(1250,8892375605649039736904),(1251,1080982118337757316),(1252,116559507628072),(1253,279804976653788186213557207060),(1254,9003029042996780089491),(1255,7969952819276588228756),(1256,9261256435681768128645),(1257,4612122903329531953181),(1258,65288783381671362859958405),(1259,1148548762098712766),(1260,8560320698775009263749),(1261,123159665344568),(1262,4612100382582213353508),(1263,4612122898381125484573),(1264,711652310518341665),(1265,1153061709319880926),(1266,131955824992388),(1267,9002857885867223064628),(1268,1139514621251829812),(1269,37782510954696409776357408),(1270,37782510945687010961489952),(1271,27808540860943397590433800),(1272,3579091735397427044381),(1273,12953575454),(1274,1040457421426327604),(1275,594276508784246998313030852660),(1276,1130524467044843668),(1277,8892371100951109099721),(1278,6509994009),(1279,8892402627247341117606),(1280,8412616123095850721344),(1281,5192923331760687188994212902412309),(1282,1080989267109322861),(1283,19647332235249631598247968),(1284,106389641527147772021833753),(1285,77077323003650213278130359),(1286,9445818464106941382829),(1287,77078319244940828349309135),(1288,1148555905367113890),(1289,37782916652445147639250976),(1290,37782916652441848634540064),(1291,11806713380046312505376),(1292,12544240884268300673097),(1293,117108525670452),(1294,58490737831276090447835880844184715296),(1295,8855464086055177527368),(1296,9003029041897000100018),(1297,4612100385330992422932),(1298,1026930678417760325),(1299,9002857885867558862900),(1300,1135012671898640540),(1301,4612122914324849532953),(1302,1040433780048076967),(1303,77380661420846272885686447),(1305,4612172457770585071636),(1306,574473094970082794893887996036),(1307,68010268667072701447536797),(1308,72845898136035275568423052),(1309,9002839868169843277876),(1310,1148524020133584948),(1311,117653449023553),(1312,900799097895395409),(1313,7969952822025031721012),(1314,5172633491494854327308035040927906),(1315,7859159753297231028276),(1316,72846304000435343800713412),(1318,2629913),(1319,9224227824150620070042),(1320,1153061709319880894),(1321,819740900598718549),(1322,9002984002601855197205),(1323,1144052850327527509),(1324,968391031027605556),(1325,9408965508355497320607),(1326,9224471039422963835027),(1327,1040437078246555688),(1328,887309742778818692),(1329,9335025395928627650713),(1330,77077323008161510090875033),(1331,37782510954694208404054045),(1332,972894630654926900),(1333,7637744768020833730696),(1334,5111771392894879038907413972549684),(1335,41875631369449486008200268956508528836),(1336,9002984003701568995476),(1337,96718677547953526690521113),(1338,9445818464106941358256),(1339,12819169447),(1340,117658684211352),(1341,77380144655275689948479540),(1342,819740904289640469),(1343,846777894210412596),(1344,631407757643117854173751951514),(1345,9408771818932743168154),(1346,8855504620655411175476),(1347,1040455223679312073),(1348,5172640920344384821100238538440756),(1349,58337423106472138188800052),(1350,8523409190731657134287),(1351,1445688469493293076),(1352,1013430327178879174),(1353,5172571580286572660623671028777012),(1354,9408965501208202059959),(1355,96716463925153882192470033),(1356,869298643609600157),(1357,9445881521098324426911),(1358,841868142865338989790854905876),(1359,37783101282014371540017193),(1360,633902378470018916152197267508),(1361,604180027954728311956192665652),(1362,1135037413527888044),(1363,1022420481855488052),(1364,77077913200372031916605492),(1365,1022418281489924148),(1366,77077913376038260135559344),(1367,77380587521266241387438240),(1369,77380144799408473029337248),(1370,544758907138869153592584994868),(1371,65289410679057909577621637),(1372,1711436585461653564),(1373,7932919675004526264372),(1374,1139516820879081524),(1375,9334881253798960111668),(1376,995412629462950021),(1377,77078356138423475189858356),(1378,1148557009375043636),(1379,77078356138419625489850420),(1380,9002880406064718970932),(1381,1031442526463664276),(1382,9408708773487305965734),(1383,72846377778403339872559238),(1384,869299743725125656),(1385,64382089098034530724585524),(1386,125355601207437),(1387,4624934140076169104380334099824692),(1388,40546078726348824873525280700976234548),(1389,1148541615004549255),(1390,65289410679057909309022260),(1391,65289853509024612403519621),(1392,4612172457770585071684),(1393,77380661366797577248817318),(1394,8449599694788474642484),(1395,8449478083852492767284),(1396,9408852906269715611783),(1397,9445881522747256512685),(1398,9445881521095975510191),(1400,42540427933790804778689814218214670496),(1401,77380144857962415681773744),(1402,8117540287063797047348),(1403,8302007727800624390277),(1404,8449437545957482864692),(1405,544758000333963606810868891700),(1406,1711436583582269469),(1407,8302030245798761529416),(1408,9003002018649833971859),(1410,131951194325124),(1411,70124486700667223738982452),(1412,139103657795777),(1413,105565330546729),(1414,954848893111279751),(1415,1335449),(1417,4868352778273971378809521342300212),(1418,1139516821281816738),(1419,7859141735599247138868),(1420,1135007172125007933),(1421,70126147096801535897665589),(1422,968391031362986036),(1423,1153061708312854707),(1424,562996687028002845),(1425,633902377437149884406499500192),(1426,1031424931324395572),(1427,7859209280796557885492),(1428,77380661380303427791585442),(1429,65289410719590305955356724),(1431,9445746397715736666272),(1432,77380661380311127124476073),(1433,633902378470167539338148495518),(1435,9002835359620735737908),(1436,959367337286344756),(1437,633902376256387104909458383001),(1438,8301958157414907936913),(1439,8117526774614707970100),(1440,348491185633614272747359012979740235178194),(1441,9002857885316863524916),(1442,66800826302577616448790664),(1443,1878069771674361916),(1444,1139511321576022068),(1445,106115287646232),(1446,9408924972110828724393),(1447,9408924972111030050985),(1448,9408970012505484394658),(1449,574473095154568256077478568134),(1450,633902378470167539337678536756),(1451,77077913330981368240701464),(1452,7121294493398116614196),(1453,69218419633342799179481140),(1454,8302007727800288780421),(1456,5608481308422950846488),(1457,1153061709319749822),(1458,58337091002022917866684440),(1459,869296994543485073),(1460,96718234826097957221507104),(1461,1031427681043161140),(1462,1080994217999442092),(1463,591805161919245383289701458056),(1464,1148557007630377119),(1465,6510018585),(1466,73752592536779443454320692),(1467,77380661434362020106969276),(1469,77380661164101506740518964),(1470,8892362086054467592393),(1471,981897982156210240),(1472,1031448024424554697),(1473,70126147015721899064049716),(1474,1148557008100139191),(1475,138552894759036),(1476,16912687228),(1477,1603350194404761668),(1478,5111761499046045117776241871945888),(1479,9408979020801700601908),(1480,4462664967283387205360403575185556),(1481,869278299288141848),(1482,9408979022453853921468),(1483,55617007907890002828402740),(1484,8523395679932775022793),(1485,626467786025566774629265080373),(1486,77077913376038258994585776),(1487,1135017065582436408),(1488,1148557009375445182),(1489,8560320698774203703348),(1490,1135025315879354492),(1491,1130504672546816052),(1492,77078356138428422992183348),(1493,77380661164111953510400169),(1494,105556941905945),(1495,141295566585920),(1496,77380587633858429014261812),(1497,702645114753810485),(1498,9408924972110828986569),(1499,9003002018100078477460),(1500,122609976393758),(1501,108312969494662),(1502,7121289979352054923316),(1503,9408924972108949561510),(1505,5111771402567281864138860839272596),(1506,1148557009375469775),(1511,9408924972660920434854),(1515,119861130412236),(1518,4219251282054889266484086431613062),(1519,77077913371529712034717864),(1520,65289853509026811628535944),(1522,9408924967160811716770),(1526,1040453574143418569),(1527,72846304000439192561197192),(1529,77380661335251488196714671),(1534,1085473625552068770),(1537,8154415732221512163463),(1538,1589839395522650204),(1539,1135007168165814357),(1547,8560262142083443769477),(1548,574473094970082798742581878982),(1552,77380661434356521609445582),(1553,7969930299079227113607),(1556,9445881521099398168751),(1560,106389051190798420002734111),(1562,1148538315999994054),(1565,1076488417469587590),(1567,119859250970779),(1569,1035950524204638342),(1572,4612194980714980483113),(1574,4612100397977322422332),(1575,231454446231620),(1576,9408924972108614082722),(1577,9003002018649834406021),(1578,1044961020786016365),(1580,118208775528488),(1581,37782510954694208404062237),(1582,65288783422205409042309253),(1583,9408978994412750373017),(1585,1148557009173881022),(1588,279807697917618074278758318112),(1590,194072191795292),(1591,7969822190145161560199),(1593,1013429776952729733),(1596,57127685391386249024733272),(1598,9003074085041173471396),(1599,633902377326298265033976938658),(1600,9445881516150320775343),(1601,77380144799411771899830473),(1602,8117540287063193264261),(1608,69520245219352135872135336),(1610,1085494518957596873),(1611,9408884439714182586569),(1612,9445881521099398504670),(1615,9445881516150522241214),(1616,69218973103236599478550661),(1617,11363577191111296720925),(1619,9408924972109151125670),(1622,8449581680390569533588),(1623,9445881514501254660255),(1624,77380587633871627314798765),(1627,169881325043748),(1628,9002984002601856114836),(1629,9408879927867479834831),(1631,77380661308242536426627217),(1632,999917878962176135),(1633,1080994217999245484),(1635,1148550411634647238),(1636,11363487114170745462804),(1637,1139528917520589001),(1638,1139528917520195737),(1639,72846340893922941463986312),(1640,6510157880),(1642,70126220906298579530875015),(1643,1130525566757953671),(1647,4899405849),(1650,77380661308244735987212496),(1652,30528513220555479965835284),(1654,2535581005434293326934769056317472),(1657,68010194893606655735627935),(1660,1148557008704381135),(1664,68010268680583500598075549),(1665,1135039063399170237),(1667,77380661380308926490812592),(1668,9408924968811555397777),(1669,1049465172316979241),(1670,77380661380308926557970608),(1671,569519521424225367597751271558),(1673,8523301086745326813319),(1675,5704851512),(1677,72846340934460285912645768),(1679,5906014249),(1681,1148557009375502556),(1683,1148557009039925461),(1685,15100215337),(1686,9445872506202152755387),(1687,5906112553),(1692,1022438075987951764),(1694,5905915929),(1695,5906014233),(1696,69822882502617717389164677),(1697,5906112537),(1699,348489191426497603892315798599155198771376),(1702,68009936535594184767242373),(1703,1139514621787897884),(1704,1148522920622260288),(1706,5906112565),(1707,981897982155882520),(1710,77380661434355418943291554),(1712,55617081717386495296446597),(1713,6789194545579406041221),(1719,544759510679549850211432243333),(1721,604184865318429938479321612437),(1724,8449599694789079015572),(1727,13577312605487772540976),(1730,1008926177124515936),(1732,348491185633614272747026863485177120096416),(1733,72240106916522971331068040),(1734,65289115463598735545761925),(1735,53331213328409),(1737,77380144799411771630887057),(1738,9408979013656820613184),(1752,77078245444448234050519202),(1753,130302598054029),(1754,117661972889689),(1755,990909029500002437),(1758,963883583378350217),(1759,1148550411634647206),(1760,73753182900152593737392292),(1761,1071984270166999175),(1763,7969822190145161552008),(1765,93091014622876103306715156),(1766,65289853400915678338285701),(1767,104465954168995),(1768,1157565308946088000),(1769,9445881521098123124919),(1773,9408979015306290380975),(1774,9003096605238333579460),(1777,58336611337101117405700117),(1779,140200685887641),(1782,119860593524918),(1789,633902378470253114877692625053),(1790,1085493417432424617),(1791,684615317376630808),(1792,981897982156013608),(1794,77078355922229801415622816),(1795,5192928280801425499380663983726754),(1799,77380661420835823968157760),(1801,9408965504507206557855),(1803,100065759207481),(1804,100065759395905),(1806,5608458752490387791896),(1807,1013398437112578076),(1810,77380661420840224095264902),(1812,109412279795844),(1815,9408965510005369086174),(1817,869299743725289634),(1825,1008889885857873961),(1826,76775645027646455489609894),(1827,68010047270111171421732997),(1831,8892375605650314879142),(1834,1013431426018943123),(1835,105565330800681),(1837,9335128966624020021405),(1839,8265145769249046364316),(1842,77077839584549018143350918),(1845,106389641527147773028409361),(1853,9408979020804116979894),(1856,4706083592785844875715963922743428),(1857,77078356138431724748464290),(1860,11274756149),(1861,9408979015304142626978),(1864,8781695141206782714022),(1867,9335065932723052347456),(1871,8264843959344669401113),(1873,819740899793084437),(1874,4868293345967529398097962876371080),(1875,11275010088),(1876,633901773896676373164203933905),(1881,702645111263600673),(1886,124809201172684),(1889,15385039451826013151252),(1891,1040457422299799716),(1895,1026935627428962436),(1896,70125999545369695016329352),(1900,1031444175731146949),(1903,75566055071188231870718099),(1908,571992680866015859921358463000),(1910,8265100695865148883040),(1912,9335137992516583030937),(1913,1139531116745236676),(1914,950363987329343654),(1919,77078356151936474907369655),(1921,864796144030818462),(1933,70125556787483128968192145),(1936,8449568167941815607444),(1946,1085487370991116421),(1948,1008889885857873985),(1951,9408852905719624179910),(1953,117657945415736),(1955,53330676359193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29140dc86e70b29 0x26413e84890916 0x6400f813f0472 0x199c25e854d0a16) (w 0x314c1e5823b0012 0x41c0038b5d1b6e 0x127404984ed0212 0x5e03e8101002e)) (q (w 0x5c58287f5105d 0x1cba00bc1010212 0x2a1c00fc08b0c7a 0x1274049807d002e) (w 0x5c5438874802f 0x22e24e809280fb 0x7a00bc01710e9 0x2c1203ec08b00fa))) (q (q (w 0x269c05384190062 0xc2400b838f07d6 0x13b403e847d0786 0x1f618d8892802f) (w 0x146c293808b003d 0x14b41934017802e 0x1b5c65f401f8a3a 0x122437185568117)) (q (w 0x6741b4409389da 0x16743428dc0827f 0x1b1c1ce86ce8477 0x36cc380808c84fb) (w 0x2aac0d381b10682 0x18c1e68bbd0056 0x23618381e11656 0x1b1a1b4c1b10acd)))) (q (q (q (w 0x133a1c7c6930abe 0x1e721cec7b1082a 0xbdc585850b81fa 0x155e66f88828a9b) (w 0x195e443888d07d6 0x155445c85ef1109 0x222432b879d112e 0x1e74416854d16e6)) (q (w 0x2a722a6c86501fa 0x3a5c7078a030c7e 0x15cc3468dd119f2 0x2e2a32bc88309ca) (w 0x155a373c88b1402 0x225c1048a5f108e 0x2d415c88268aaf 0x1f0c54e868b1572))) (q (q (w 0x1d3428c87390ed2 0x222c373875f0e9e 0x1b9e44184d91002 0x225c40082e30735) (w 0x387c62e439b90ca 0x1e744a384ef13ca 0x225c2aa897d0412 0x1a2a380c7c31002)) (q (w 0x219444a86e70736 0x13642b985550b66 0x82452f88471106 0x304380439b912e) (w 0x220c26c8657153a 0x2ec41048a5f108e 0x33e474b88011bb6 0x37443468e0f0c7e))))) (q (q (q (q (w 0x219444b85550ae6 0xbbc28545b38736 0xcfc3e180c1057a 0x168c2fe86b50646) (w 0x1cec39b871b0e9a 0x18fc4458a010b66 0x376c74b8e0f1762 0xe6c3468dd119f2)) (q (w 0x297c42388651002 0x225c10485730aaa 0x155c5d68b38867f 0x221407e82110f3a) (w 0x21942aa897d067e 0xcfe2a68801112e 0xe6e1f585e11331 0x2c8a2a6c33315f9))) (q (q (w 0x11bc0b045578aaa 0xd2636a834888df 0x15542c5843d1271 0x18142f185b48b47) (w 0x91c48945b3878a 0xa5436c8baa8c7f 0x1b9e55b86ac8caf 0x12ac288824711a9)) (q (w 0x1b6414183aa8e03 0x178c79a84208507 0x1ce60f9868a8e6f 0x197652887db0cb9) (w 0x1d261a880cf059d 0x85a3a6c2a9033d 0x5c40d383ab0646 0x31443fb85470bba)))) (q (q (q (w 0x2044158888f062a 0xc041b881650db2 0x21bc44388df11b2 0x23842d687ca842f) (w 0xc564088b151532 0x23543d3880d1069 0x21bc443811d042e 0x18a458f86308e9f)) (q (w 0x1d3c32b8b59062a 0x21bc08e837111aa 0x237c44386d91022 0x3c8208ec2170f4e) (w 0x10c4210421781a2 0x127440389790792 0x21f218ac64b09ee 0x2362318c7c10666))) (q (q (w 0x10f42a04657893a 0x1d7e22880088e9f 0x11d4228820d11b1 0x201c24f843d0e4a) (w 0xad2106c49d062a 0x83624e820d0862 0x107421f84510e49 0xf2434185e7128a)) (q (w 0x25e424f867509ee 0xad618a88070c96 0x107458d88210ebd 0x176432b475f8cea) (w 0x13dc1e4820d0ebe 0x127c325831512f2 0x1072106c2b5100e 0x10f439284510862)))))) (q (q (q (q (q (w 0x25e418a820d15ca 0xf24325849f093a 0x3352106c4f7100e 0x3ec46c42b58bb2) (w 0x201c5828057056a 0x83434184f709ae 0x15c1dc43158792 0x2362218c421082e)) (q (w 0x15c15a841d07da 0xf2427b83150bc6 0x15040368b9a8caf 0xee421983bd083a) (w 0x10c421e84890cae 0x25b426b83150bc6 0x13dc1068a43042e 0xf24341864b100e))) (q (q (w 0x3af430180ea841b 0x16b43d340eb8a82 0x2eca10bc7cb11c2 0x127c65683158032) (w 0x10f4244847501d6 0x8341e4841d082e 0x16b43d644318bc6 0x3bcc07544d7841a)) (q (w 0x2df42f183c91996 0xfac3e784d711fe 0x377446c44d78ae6 0x1a0c26b82170c06) (w 0x135e218820d0792 0x23522a0c52911a9 0x4cc46c465789ae 0x149c5c083c917ae)))) (q (q (q (w 0x168465641338cae 0x16861e480650032 0x5c32bc3eb11cd 0x4ce21884d70266) (w 0x10c6212869707f9 0x19d4250898101c1 0x1a0c09984bb097a 0x3862f1820d0792)) (q (w 0x16cc02c8ccf001d 0x19d424f8b1b0776 0x192c25d85fb1602 0x3842f183c90d06) (w 0xeec23a82dc8267 0x192c25087251636 0xfa216ec5e30792 0x226a1f4c00f08ea))) (q (q (w 0x192403782130ba6 0x105c4db85b5091a 0x3241dc83bd083a 0x1a0c32582dd195a) (w 0x14d429183e9041a 0xf242f180e10266 0x84c2d087368427 0xf2407081330a46)) (q (w 0x2e8c21640e18bc6 0x138433a872507d2 0x192c50d89cf195a 0x38453485e30d06) (w 0x122407541338792 0x10b41dd84171086 0x178c32583b9084e 0x4cc1e480e114d2))))) (q (q (q (q (w 0xfa423f80348267 0x2e8c33a892a8427 0xf24109813287d3 0x4ce2f180e107d2) (w 0x1a2c109c2f702cd 0x10cc660840e89af 0x29a432585e307d2 0xf24070884309fe)) (q (w 0x1072207c133093e 0xad22d0c3ed0062 0x168446c83ef0066 0xd420785b50c92) (w 0x29a41f481330866 0xf24341864b01c2 0x13a446c40338bc6 0x331c47140e18066))) (q (q (w 0xcc20684e901c2 0x1b6430c896e81c3 0x14dc29080ea8267 0x128424f872481d7) (w 0xfa627488d4856b 0xfa2206c0310835 0x3aa1f4c03309e6 0x1b44691865b08be)) (q (w 0xf2430181ab0e62 0x3ae01984f30bc6 0x293a16ec49f05b9 0x14145f282a306b2) (w 0x2674349852309fe 0x23645a788e28547 0xd6601984e910de 0xcc2748ec711b1)))) (q (q (q (w 0xcc27488e2881f 0x241f388d888bf 0x106c218845f0546 0x192c0f180030036) (w 0x13a42f183c90d06 0xd64207803301c2 0x78c1f988d883c7 0x238a0f1c03309d2)) (q (w 0xcc27481e301d6 0xcc274886f01c2 0xcc274886e83c7 0xd6610983f68547) (w 0xa8c0228b250d16 0x134431e820d07fe 0x78e0f18033096e 0x36c44c804111b1))) (q (q (w 0x13a4106821701fe 0x3ac15183e90066 0xfc20640eb81c2 0x85e07085e30792) (w 0xdf21f4c6d91851 0xcc274820d042e 0xcc27488e301d6 0x116c6d882be81d7)) (q (w 0xc00d841b1886 0xad416e8607192a 0x26dc2da85b30ce2 0x12ac0758d391af2) (w 0x178c1e486830c96 0x78c070803309d2 0x21c46c40e18546 0xcc27482a301c2))))))) (q (q (q (q (q (q (w 0x3864ce86c88067 0x2b2c58e80cb1609 0x337c3cb40eb8066 0x59c00b883118b2) (w 0x85e36b8c9e83c7 0xb4a0f1c1e31069 0x31643cb42a383b6 0x78c41b8ea709c6)) (q (w 0x11cc2c841e3906a 0xfce28c86b685bb 0x5821fbcd171061 0x171a206c07901b2) (w 0x2a1c2aa84ed08e6 0x106e0f189c8881f 0x159475e847f086d 0x2f7c61a8ca7176a))) (q (q (w 0x10c62ee83eb09e2 0xd8a22fc41b106d 0x1ad21b1c3270c4e 0x1b4c2fb81e51cb6) (w 0x2f7c41d44b78a62 0x141641a88450aaa 0x11dc510852d0295 0x188459982570b3e)) (q (w 0x2b0c563868116aa 0x52e2aa8bc50bee 0x20cc0b3850507ed 0x391a22fc45f03c6) (w 0x256c4f28e0100c6 0x13b422f8a8707d6 0xb7222fc8350aaa 0x13b42aa86d30f7a)))) (q (q (q (w 0x211422f883a85bb 0x20cc75384dd0f2e 0x106e20d883703c6 0xfda1afc51d06bd) (w 0x78c41981670836 0x78e296898a82cf 0x217204dc0050135 0x1e1c45743f789b2)) (q (w 0x75416543f787ee 0x183c397441b860a 0x1c1c53084bc88bf 0xd4a23bc12b01ae) (w 0x35744ce86330c5a 0x1ac45b686b286a7 0x1ed41968b688a0b 0x1ea22d0c79d0f66))) (q (q (w 0xfdc26a85e91a36 0xcc428c849109a2 0x1a0405a80270f6a 0x29fc3d282cb0f1e) (w 0x2ce40ea891913ce 0x1d0c08481010f42 0xba4153835905c6 0x25422d9c79d1c2e)) (q (w 0x1dac05a8a191556 0xc8c17982e30922 0x1eda248c2e903aa 0xb440f8842b06fe) (w 0x14643c78b610676 0x1d0c08487950922 0x75470b82a705c6 0x1e842d9868905d2))))) (q (q (q (q (w 0x1d0c08083590212 0x358a248c79d1c2e 0x27a440981f104fe 0x4043d084910f6a) (w 0xb8c3ca87430212 0x1e7470b82e906b2 0x1e82248c7ab0b66 0x2ce43d381090202)) (q (w 0xd6424887a50b67 0x12463ce8e1705d2 0x16d60fb8031044d 0x19bc32980e10f6d) (w 0x37f42dd85b90456 0x1e8439e80270032 0x75c2f280a70b6a 0x1e542488685164a))) (q (q (w 0xba41ac8e1705c6 0xb2417040278f3a 0x279c00c89e903e2 0xa9c3ca86810422) (w 0xcc434488ba8593 0x2d843a182c90f6a 0x385c174835905c6 0x2d43d280270f3a)) (q (w 0x1d4c02e863a8593 0xc8c3ed8b470442 0x350416587b50f46 0x7e410881d51026) (w 0x1eac3d987950536 0x42416487ad164a 0x9c1ac82e30e86 0x16cc3ce8e1705d2)))) (q (q (q (w 0xd643ce8e1705d2 0x1ea2164ccd1004f 0xb243d1435999a2 0x124604387aa8593) (w 0x16922d9c01914e1 0x1ea22dac71d0de6 0x5c44f080dd0a56 0x2b5413a85b5071a)) (q (w 0x257418781670396 0x1e743ca8a1b0676 0x16d634387ab004e 0x171e19881771425) (w 0xb5c1088d610979 0x247c3d381cb09ce 0x1e3c4f087a90a56 0x6043b782890b8e))) (q (q (w 0xd84013832d1426 0x2b443ce83810f22 0x7e43ca87b7133a 0x11ec2e58167077e) (w 0xdfc3d285b5065a 0x17fc2e3878f0c7a 0x1edc1c087910f56 0xd84568879d004e)) (q (w 0x129c36085908b6b 0xb7c108895b01c6 0x1ea4548855508e6 0x13441fb84d507d6) (w 0x16d425587a70d16 0x1eac2ff85c70f1e 0x2b443ce802706c2 0x18f43db83810f22)))))) (q (q (q (q (q (w 0x253c20787a88b6b 0x1e541fb84d5129a 0x18f43d3868b0956 0x59c3538210881f) (w 0x18f401383610a12 0x1426568879d010e 0x134415e8a550d41 0x1c744c4891d0d16)) (q (w 0x21c196849d0a12 0x1edc20787a50d06 0x16d4568879d004e 0x59a207c7ad0f4e) (w 0x29dc4ff450996d6 0x1caa1cdc6210736 0x7b40fc8167009a 0x133c593804683db))) (q (q (w 0xfdc3338cbb0212 0x1a2c64c892109a2 0x1ea436b87930aaa 0x21c310879519a2) (w 0x9c3d3839b0f46 0x103c3d987b715a2 0x36fc3d545b58f5a 0x60413981ed0542)) (q (w 0x1eac0e6891e83db 0x2ab433085d70bfa 0x7b43b78285091e 0x1b5c2aa897d02ce) (w 0xe6c3d18cd10f52 0x18842da832d0f4e 0x1e4420787b30f5a 0x9c3db838106f2)))) (q (q (q (w 0x2b443ce83610f2a 0x1efc5168b8283db 0x301c43642a18bb6 0xc2e18589a48737) (w 0x16d61b988570fa5 0x17422e3ca5310d9 0x3cfa2f1c5cf1cca 0x18bc1c245fb87d6)) (q (w 0x192e05a89ca8c77 0x1aba16dc0bf05b5 0x2362329c68d0da6 0x21ba344c8111d16) (w 0x19fc49787d90652 0x1a241c3811d0c7a 0x1a26176831313b6 0x24d40d5871317ad))) (q (q (w 0x14a425588110152 0x238a054c6dd0cfe 0x259234bc6dd0e5a 0x161447146a78366) (w 0x1c122c2c8d90dba 0x25945578c1908b2 0x17742c28ef1065e 0x236436e848909f2)) (q (w 0x2a4471432f8d2e 0x1d0c197836f10de 0x244c6db8ab48153 0x21ba197c4d103e6) (w 0x301418e445981ea 0xe9c0df8dd289f3 0xcbc35c892d04de 0x145c27c863f03e6))))) (q (q (q (q (w 0x34c09380bd11c2 0x204415386ad147a 0x6d43f2849b11ae 0x6c43c181a70f96) (w 0x47422c89a310de 0x1f2a05ec88711c6 0x1c0428b88c30742 0x1d9c3a58b64865f)) (q (w 0xa9c46c869d06da 0x238406985ff065e 0x21bc0b28c5f0d5a 0x235c0888811023a) (w 0x2f444383070936 0xcbe1c380bd91c6 0xeda22cc0fd10e1 0x161652c890901e2))) (q (q (w 0x18fe34086011511 0x59a34bcf350831 0x1164197422b8456 0x1b6c54986ca8d3b) (w 0x6c5d3887f0aaa 0x13bc07e812f000e 0xc1c069869d036a 0xac444d469d865e)) (q (w 0x1b8c53d85550c32 0xc1c0da80f1160a 0xb2a358c0f1105e 0x1ab443846b38336) (w 0x1a76197869d0d62 0x1fe449b84491729 0x19dc16744498d02 0x50454046b18cd2)))) (q (q (q (w 0x75e0eb81668283 0x1a7619780fb0d39 0x2ef235bc0f112e9 0x21fa35cc0cf0336) (w 0x1ce3fe807306d2 0x1f04236818f13d9 0xc8c52c877906e6 0x29fc00e805b0d72)) (q (w 0x63e26f83070036 0x63c03986b710f5 0x27ba039c0fd10d6 0x1ca0c7c86b144a) (w 0x3c4434407381f6 0x3f402b80630d6f 0x15e34e832f00e6 0xd9a031c0fd065d))) (q (q (w 0x10c443a40738682 0x1de443f84f910f6 0x21b443981b109aa 0x34c58e808d1656) (w 0x145c07880fb0b5e 0x3dc1f187c10fba 0xcbc02b806309e2 0x1844582408d8d3a)) (q (w 0x1ab443a436787f2 0x30c06985ae87f3 0x21b2218c32f01f6 0x1b2c43f44f981fa) (w 0xa430e8395174e 0x3ec322858501fa 0x13fc2758a59060e 0x12741f1812f1786)))))))) (q (q (q (q (q (q (q (w 0x13e4343880b09d6 0xf8e34d8573060e 0x21ea152ca410549 0x161607e886b08d6) (w 0x7845b28ba701d9 0xb04039887306d6 0x21ac43d886910ea 0x3f407880fb0992)) (q (w 0x379c1838111025e 0x3ec2a28a0481db 0x21ec191830701fa 0x5c42bd89ed18da) (w 0x144426a858501da 0xf843a040ed81fa 0x1de4236804d031e 0x3b42b3836902e2))) (q (q (w 0x379c07e886b10ea 0x59c1f1851109aa 0x15c0468431080e 0x21fa02bc69d065e) (w 0x30c4e3406380c6 0x3ec322408d81a6 0x30e18380d709d6 0x2d8c30c807313c9)) (q (w 0x24dc22489c31cbe 0x30c03186010daa 0x2e2434087f90efa 0x15cc197830700ae) (w 0x48c70240578d3a 0x18e2008307114a 0x1a5419080ad138d 0xdac1d489610552)))) (q (q (q (w 0x69c35c841b039e 0x100418380cf0336 0xe946c586ce8187 0xdac5d384c90ee2) (w 0x7540308d8d0836 0x3c407d8b0500e6 0x3b62008b7b060e 0x151c2b480f313d5)) (q (w 0x23604680ec831f 0x2504076c4af10d9 0x2444152857b0e7e 0x5c419189ec8583) (w 0x2b9c5028c6c8643 0x15ec16080b50642 0xb060b88911054a 0xe540e781231779))) (q (q (w 0x1b22190c08d0c32 0x1dc41d383a31b16 0x2c140ea841b174e 0x1b4190812301f6) (w 0x2340d882c101e2 0x18c5c480c306e6 0x15cc01b83070802 0x25c451a406381fa)) (q (w 0x1aa41858b5b03aa 0x3c4278806d0bd2 0xc8c0c7408d87fe 0x4cc061cbe506e6) (w 0x70c0e783690502 0x24445c78b89060e 0x15cc01b8063011a 0xc2c2ef83f88267))))) (q (q (q (q (w 0x15c19780630266 0x15435b41338d3a 0xcbc02b80fd0266 0xda414080c28267) (w 0x1c06980730836 0x2e2404689110266 0xdc1978063171e 0x101c34e857300ae)) (q (w 0x19cc1674037865e 0x2bb41d540578cce 0x1de2031c36b047e 0x1ce43887dd063a) (w 0x31bc097801b1609 0x1f340ba8784811b 0x59a061c0f30fce 0x115c04c405580aa))) (q (q (w 0x8bc1468817014a 0x1aba02dc05b0362 0x3ec2d740a59682 0x89c0b3413381e2) (w 0x13c4078836682eb 0x175c53a8d84831f 0x10f4186415d82ba 0x1b2430c860d0cc2)) (q (w 0x3ec77680470cce 0x1ea44628d85093a 0x134427284d904ca 0x31441c7815d07fe) (w 0x11e31086d9102a 0x15940a3866f0a01 0x177c21f8d850387 0x20546288b31053e)))) (q (q (q (w 0x89e31086d9071e 0xdc4337883f0ba9 0xfc4158850106ea 0x21c2132c6210aca) (w 0xa36158828186e2 0x1fb41d5836d0ee1 0xec407e81ba853f 0xc043b287a88563)) (q (w 0xd1c3e680c30562 0x35bc0dd42b18646 0xeac12a830103d2 0x1e1402682b1075e) (w 0x198421e8441090e 0x23940b381cd0c1a 0x45c0ff8890809b 0x1a5414f8e89009a))) (q (q (w 0x199c33786710ce6 0x31440ae86c910e2 0x361449d88b3008e 0x1b641c7822704ca) (w 0xa342b488150c42 0x13646a80478502 0x3920aec43d0cb5 0xc9a072cbb507d6)) (q (w 0xfb424e8ccb0122 0x7a63048d848123 0xeba0ffc28f04a9 0x2992113c6d906d6) (w 0x182c658425589de 0xa0605d88ba84cb 0x167c15a8eff047d 0x19fc3fb86090c52)))))) (q (q (q (q (q (w 0xb840f8833a851b 0xa7e17d82a71b9e 0xd3403f894308dd 0x3f446c407f8466) (w 0xcec15142b18f5a 0x41c46a42a386f6 0x199c5a142c18fce 0xdec36b81cf1536)) (q (w 0xb8448c81f1160a 0xa9c17d829f1b9e 0x1c8c004429f8702 0x157436b8217027e) (w 0x10ec59f84fa827f 0x129c597859708fa 0x18cc15143078012 0x32bc3338671060e))) (q (q (w 0x364003855d1536 0x9ac0b680768547 0x7841bd8ad9012a 0x1c16981db0036) (w 0x17c05941e181b2 0x31cc0b6824b08c6 0x9ac541807702a2 0x1aec0f0833b012a)) (q (w 0x1de003855d0cce 0x23240b384db1161 0x162434285ed16a6 0x76c0b0830f0a56) (w 0xcec22a845b0106 0x1dc2b586cf06f6 0xa8c1c380d9000e 0x4442ae813f06ae)))) (q (q (q (w 0x2c4c30b407782e2 0x13ec1e88d39089e 0x21406c80071a02 0x10ec03a802a8107) (w 0x3642f88083090a 0x17c3c14075810a 0xb1403a83c70056 0x129c0428161069a)) (q (w 0xa9c16c80770012 0xd5c06c829f10f2 0x40c07f8899027e 0x5f4160855d020e) (w 0xac40888193032e 0x1e0a015c38102e2 0x199c0b788ad02da 0x324457c8a5b04c6))) (q (q (w 0x36401582e10926 0x40c07f829f1132 0xa9c2ae8381020e 0x64c0cb817d0582) (w 0x5f43f481710562 0xac40c487cf0562 0x1e9c0c487ca8057 0x3744fc8e1280eb)) (q (w 0x17c45888490a56 0xe0c639808f02da 0x64c3c1813700f2 0x59c03a80b10f4e) (w 0x216414d8401160a 0xe04081810701fe 0x5c41c380f50aba 0x5f43f240758056))))) (q (q (q (q (w 0xc7a03bc7a700ea 0x55c11f857d0b12 0x245c046802115ae 0x10a45828b970676) (w 0x1dc17e80f9019e 0x21c0b882a70802 0x8cc07040218056 0x2b540ab8057187e)) (q (w 0x33c2148b970676 0x21c15382fd161e 0x2242418a3880ef 0x30fc56d84470a5e) (w 0x26741bc86c7069a 0xfc2ea8ae30cde 0x1dc53c810d007a 0x8431087930dae))) (q (q (w 0x8603a802b02e2 0x7247148b07166d 0x2d345df85df0cd2 0x165203bc1f905f6) (w 0x77436286c10e6a 0x344c553896709f6 0x2c406781cf1c52 0x267419d8ad301b2)) (q (w 0x10a403b840112e6 0xa9c01082fb0536 0x86015808702e2 0x267419d891b0595) (w 0xb2a03bc2d706fe 0x10a419d894315aa 0x29c4138087054e 0x156436740838022)))) (q (q (q (w 0x56c3338e550c5a 0x1a7c009408595b2 0x1b5c2f9841107ce 0x1b3434986fd0b9e) (w 0x22600886cf13ae 0x2cf41aa8e1d0f21 0x2242a785590026 0x2141a6833b0c5e)) (q (w 0x209c03b808305b2 0x4405380ef015a 0x5c41c382a70042 0x8603a802b010e) (w 0x1de0c481770f21 0x20e03b856f0f1d 0x1f9401081770f95 0x1634752402180ea))) (q (q (w 0xcec36b8ad714fe 0x21c153842918fe 0x1b3a042c079104e 0x129c0a1862d0d2a) (w 0x22603c840d02ae 0x1bf436b83f10e5d 0x18bc36786cd0d26 0x21416c80890676)) (q (w 0x114c0f6807f010b 0x1e844828b610ede 0xe1c0be81810c6a 0x15542b9802b02e2) (w 0x20c03b81090202 0x1de03a802101fa 0x114c03f899d0109 0x1f5c3f081ad01b2))))))) (q (q (q (q (q (q (w 0x42404180770f22 0x8407e85550202 0xac0b8838700ea 0x1f9c0be87a88043) (w 0x1d607e810713c2 0x8403a819711a9 0x1de01080750f4e 0x55c12183790285)) (q (w 0x2b5c2608ad5037e 0xcec5698b9700ae 0x2d240678429104e 0x3d417e8b0f01de) (w 0x5c41c382a700ee 0x8403a802b010e 0x6440c287b88057 0x263c0bb87cc80eb))) (q (q (w 0x8408880f500ea 0x3a7c3d440758056 0x8401580751d66 0xdba015c8e30043) (w 0x3f401540758e86 0x1dc01087b680ef 0x843f8407782fa 0x41c015402180ee)) (q (w 0x93c51340218042 0x23c400b88c08057 0x44427189b309ca 0x157c40681e880ef) (w 0x1b445d0895903ca 0x1a045628135045a 0x21636e81e280ff 0x3862044c68d16ed)))) (q (q (q (w 0x73c11d408d89be 0x21cc2fe88750542 0x83c63685ab0426 0x134c3fe8a090d16) (w 0x444046886510da 0x135a047c69b0736 0x2561ff819b0002 0x1a2a056c5c50d9d)) (q (w 0x21cc04a80b38b56 0x219443684d30c9a 0x62c3e08111011a 0x4512408f811e) (w 0x1a2c2d58213022a 0x2dc474587dd02fe 0x21d4047887d10fe 0xffc3fe808d10ca))) (q (q (w 0x21b443784d308d6 0x232c43240018222 0x44426980b311f6 0x21b4000850d0a22) (w 0x14e42928dec8003 0x2c14308889a811b 0x132c402408f876e 0x256171821305ea)) (q (w 0x7145828dbf1135 0x164206ec82f076e 0x139c58286e30dee 0x1b5c67240ff8a4e) (w 0x18d446588008207 0xf6c3e283b701fe 0x23c06e8ecf07ba 0x254345408f9132))))) (q (q (q (q (w 0x23c44f84e3076e 0x2542ef84d6812b 0x23c44f84e3160a 0x2b3434c813c811f) (w 0xbbc3fe86871056 0x8f40e281c705c6 0x23c44d4095893a 0x207a047c3b70c6a)) (q (w 0xa3443440dd8afe 0x2ac528865512b2 0x10b4346826506d6 0x2c1436f867f01ba) (w 0x1dca07fc82f103e 0x201411a889f0c2a 0x226440f808f01fe 0xbbc2f7880281ff))) (q (q (w 0x17a40b340ff81fe 0x3fc30a8d56822b 0x37421684270866 0x4de244847281ff) (w 0x2e4a06ec01101b9 0x1554414413d806e 0x50e6f18036827f 0x11c209dc23d0275)) (q (w 0x1b8c3a3415181b6 0x496094812482af 0x2dd2094c4f30df1 0x15944ad415b8d0e) (w 0x5b6276844c82c3 0x168a0b7c6810e91 0xdd4141418189de 0x65e1ba83e88327)))) (q (q (q (w 0x1b820d6c03716ad 0x1a342c341bf802e 0x7261538a8a838f 0x23f20edc4f113ed) (w 0x13d445141e18dae 0x7a61748cc883c7 0x16a0e0c4f10381 0x134c4aa405b8006)) (q (w 0x84e19682d4841f 0x18fa119c32d0de1 0xdac42a42358dfe 0x1600287ba8477) (w 0x25ea11ec4ed12ed 0x1b4432e424b8cfe 0x99617285b084c7 0x2920a5c6d30295))) (q (q (w 0x71425840a58cfe 0x9ae00b856c838b 0x9e2141c4f30e1d 0xb94017427985ce) (w 0x28ec18b8056805f 0x59a146c6730cce 0xa240b34287850e 0xa2e14581668513)) (q (w 0x59a0e8c1d102cd 0x9ec0b341cf839e 0xa5614a816684f7 0x59a14dc5e502cd) (w 0x179c0b3429f8bb6 0xa8e2ef81668543 0x59a158c5e102cd 0xc140b342c185fe)))))) (q (q (q (q (q (w 0xa5e14b8166858b 0x59a13fc27f02cd 0x1ac0b3406780ce 0x1b6036816680d7) (w 0x59a030c06102cd 0x1440b3405d80ba 0x16602c816680a3 0x59a0eac1d502cd)) (q (w 0xbec0b342d58606 0x87e10f816685cb 0x59a10cc21902cd 0x7d40b341f183e2) (w 0x7ee0fd816683eb 0x59a0fcc1f902cd 0x7640b341d383a6 0x196032816683b3))) (q (q (w 0x59a10ac21502cd 0x88c0b341f783ee 0x88611081668447 0x59a114c22902cd) (w 0x8241014167844a 0x81610482048407 0x17b20f3c20903cd 0x82403742258412)) (q (w 0x21a438b882e80df 0x3fc06e83bb077a 0x143c2a440ff903e 0x1a140eb85ba8413) (w 0xbee14a822885cf 0x107217fc1f90ba1 0x21a2181c4f100da 0xbd41778805008a)))) (q (q (q (w 0x45420e430592ea 0x2c7c170430780da 0xc3e4a48b3a8617 0x291a130c2610405) (w 0x169a18bc2a705fa 0xc7626a83c1132a 0x1a2a18fc29b05cd 0x1e8426e832185d6)) (q (w 0xa8c5e7432f8c2a 0x20bc434889b03f2 0xcbc1a3c3bd160a 0x18e41dc85cc865f) (w 0x20bc1de8b050c42 0x1e8400b8838869b 0xcbe19788030c2a 0x1e8419784e3113d))) (q (q (w 0xbbc345832f8c2a 0xd321aac6150f42 0x22e21a6cb050546 0x5c24e8555046e) (w 0xd5444c423789ce 0xd5e16083b086ab 0x1f121b3c6830b79 0x13742728803002e)) (q (w 0x26fa1b4c6150f42 0x140c04a81870b02 0x1274273867b0976 0xef40478b050d0e) (w 0xbd440280ff0d36 0x18543d08869054e 0x1c0c08d409586aa 0x2ec28c84b30e76))))) (q (q (q (q (w 0x6bc3ba80150096 0xbd440280ff036e 0xc1404a88030782 0x1a2c17b831f0ec2) (w 0xd5430a87a106d2 0x12e582808f077a 0x12c0ab8371105d 0x1a2c17a8869100a)) (q (w 0xda430a87a1160a 0x1dd40cd89148097 0x2c140b9817b002a 0x561aa86150f42) (w 0x543f0810710d1 0x5658286e30096 0x541aa87ed10d1 0x20140108868802b))) (q (q (w 0x560258355002a 0x227c30a8b730f41 0xbdc1a3404b802a 0x12e02586150f42) (w 0x17041dc408f9132 0xa8c02583bd05fe 0x4040254095960a 0xbea05dc01b0097)) (q (w 0xa5c0de40ff8582 0x346c0978ac101ea 0xb5427b8db70452 0x5d208dc0ff0796) (w 0x23820abc2d500da 0x7440ba417b974a 0x61e032822d05ae 0x3f41c98d430f69)))) (q (q (q (w 0x74471942d791c2 0xbee160817505c2 0x19417d82d71129 0xfac2e8867702f6) (w 0xa8a0bdc8e11046 0x19bc2e685d50406 0xeaa101cc990c42 0x9fc11f42d7858a)) (q (w 0x119c2a5427f8516 0xc7e3688dfa860b 0xd1e0fc82c11599 0xda63668b510d95) (w 0x35321b5ca1b0d65 0x3e4047436f80c2 0xc404743739b8e 0x324047437586e6))) (q (q (w 0xdee0e882208193 0xe0e28d85271aad 0x21ba1cac51b0e5d 0xe8e174888702ca) (w 0x12f21d2c8611105 0x32627481090192 0x3214560899b11e1 0x18f41088870874f)) (q (w 0x139445983a7075f 0x138c26e88c511aa 0x29c25e43a789a2 0x1946c2889f09fe) (w 0x107423f847500b2 0x30d46c243b7882e 0xf0c478899b0773 0x13fc25e43bd87d6))))))))) (q (q (q (q (q (q (q (q (w 0xc40378d850032 0xedc23f8475091a 0xfac1de8417083a 0x239c24e85dd1732) (w 0x231408884d111aa 0x138c27288b309ba 0xd5e1b8835680df 0xede58e8a69113d)) (q (w 0x36121decac11909 0x1a1c50d89cf09c2 0xe9c03788ec8783 0x30d42918138874f) (w 0xe3a09cc99b077a 0x23521e3c6590c9e 0xe9c3d483d188b2 0x14d41e784bc874f))) (q (q (w 0x24bc14e869087bb 0x23bc444867f1ba2 0x127419183330656 0x28a410282e087c3) (w 0xa9c18b80f914da 0x1a1c06b803705fa 0xf9e21e86b487c7 0x4c60bb81310291)) (q (w 0x5261f781fb0ba5 0x276214bc2970455 0x76614f859d03b2 0xfa615883eb0809) (w 0x205443883f991ce 0x1d3c20c44059166 0x332c1e188430823 0x266c24e8c351b0a)))) (q (q (q (w 0xfac2cf89cc8837 0x3ac34882ab1786 0xfb42048971164e 0x2054343892b0836) (w 0x239a1f6c99b093a 0x106e476804d809a 0x266c1e1840b0771 0x1941d7841a8773)) (q (w 0x134427288b3080a 0xebe44483d10f52 0x32b44c48dcb11c9 0x84408c80190df6) (w 0x21c408387e702e6 0x2e41758043093a 0x222420d863d07c2 0xbae01883b682e7))) (q (q (w 0x23920b9c3b902e6 0x10f447687fb08f6 0x2f8466588ef08fe 0xf8432b8c351b0a) (w 0x1f344cd817307da 0xf8627288b282e7 0xe9c26883af02e6 0x1ea20b9c3d10f52)) (q (w 0x1ea21d7c3d107c2 0xfe2037c3d100de 0x17fc13c878500d6 0x1c540f443e1902a) (w 0xf8447287fb0a1a 0x1344438806f11da 0xf443d480b9075e 0xe9c3e681730656))))) (q (q (q (q (w 0x17d46298bb280df 0x1bc477867f0d22 0x12741e883a709a2 0xeda037c3af1336) (w 0x1bc1f680590772 0x1be1d783a709a2 0x7a61f683b905d5 0x240c47283151595)) (q (w 0x10c08c86fb1312 0x1ea405c82f10312 0x23b2021c7cd03d2 0x239a08cc03304ca) (w 0x2da4476848d17de 0x9941c8878484cb 0x239448189890e3a 0x2e419580430232))) (q (q (w 0xebc03782f103d2 0x1f3426881730312 0x23541e887a9074e 0x10e1e887a9020a) (w 0x23c2037c3d514e1 0xc09940b98086 0x8fc15682fa820b 0x5d4143827b03d6)) (q (w 0x46615881f90452 0xb2a0b9cdcd06e5 0x16ca069c0d303aa 0x75c1684189803a) (w 0x1a1c4c184990556 0x7e4151822883d7 0x16e03d805a84cb 0x23c143806106f5)))) (q (q (q (w 0x19dc33c82af022e 0xd1c07c81f90cda 0xac447442eb9292 0x19cc33b819f0b9e) (w 0x7e411782390c5e 0xdc4175834701f2 0x7e414f87f2833f 0xa9c1098b688473)) (q (w 0x88a175c02105fa 0xa5a17dc2e10fb6 0x11c473429780ba 0x11e47688f11112) (w 0x182432d826307cd 0x3264310855f1b0a 0xc563c0868d102a 0x71c044855f1b09))) (q (q (w 0x205474587810cfa 0x1ea40a18c5e86e7 0x2314176875b19d2 0x224336867f068e) (w 0x2e142af8d850892 0x239440a8e8b0f02 0x25a0a1c8d506e6 0x714170409788a2)) (q (w 0xdc43f682a7147a 0x270401e820486e7 0x64c14a8bfd051e 0x7221bdc3710756) (w 0x7261a0877103e2 0x20544738ba910e1 0x10f451743a791de 0x182404486af13d2)))))) (q (q (q (q (q (w 0x239a1d7c6810d1a 0x1a3446a855f1932 0x239467488b2876f 0x239c18a85d70bba) (w 0x6ac46282f30182 0x235409a83b71b0a 0x1f3418f8870862b 0xe9c1db8d85062a)) (q (w 0x235409a8889102a 0x18a41c7431591de 0x4d41d789e916fe 0x326444643a78156) (w 0x2ac1dbc68d0abe 0x377444643b98caa 0x180c1dc8b7f0886 0x2ac09a8d230cfa))) (q (q (w 0x3406e43b98caa 0x18240ae40dd800e 0x1884151838f16fe 0x1ad20aec135111a) (w 0xe3c5bf860904c6 0x223409a86210546 0x264a0aec0dd02ba 0x135417680c10a26)) (q (w 0x263418f8d4e87a3 0xebc44283d10f86 0x5741db8b7f0356 0x3741dc81351116) (w 0xc7e160837a82bb 0x1b14148819509f9 0x89a0cac3ab0766 0x87c0ff80a10376)))) (q (q (q (w 0x30ec0ca89490432 0x19843328621022a 0x19ac21e844b052a 0x2ac4078b950d6a) (w 0x65c04c86090356 0x18620cac1350d1a 0x181c7404197839e 0x3c2af8be50062)) (q (w 0x191c005800312e2 0x7dc07f40038c92 0x522005c059022a 0x198a0a4c1150c42) (w 0x88a0ffc62712fe 0x73c1664219839e 0x2f9414886730682 0x2aa4313856504fa))) (q (q (w 0x7c41854227858a 0x65c165427d8c52 0x393a185c2c505ae 0x24a21bdc2a303ea) (w 0x71c3ec855f08be 0x132405243b78c56 0x1a341948b850fb2 0x1f7a194c3b7093a)) (q (w 0x14121f0c67f0f02 0xc461c28f030622 0x3ec4bc8ca1011d 0x4c00a43e7894a) (w 0x14b428e8009001e 0x2ccc21f8d2c87db 0x3f407485910012 0x13bc02789e501ee))))) (q (q (q (q (w 0x15543c083ed03ca 0x3f41f38310809f 0x25fc133868d04aa 0x23e42fb83ed053a) (w 0x7c27681690aaa 0x79434d80dd05ba 0x120c5bf40e982da 0x181c145866484cf)) (q (w 0x2094133429d8536 0x40e27785770206 0x99e14d81d70b71 0xc462aa8ae91a1d) (w 0x96c1ea8aa5012d 0x23c781838514e2 0x2ba407880fd0246 0x85c0b48825093a))) (q (q (w 0x1b1c34a84e70aae 0x96e2aa88b908b6 0x99e76c860504cd 0x2ab412cca0d04b1) (w 0x6403843858c42 0x25a40c0872e80e3 0x6de0db865087cf 0x5ac11d837700b5)) (q (w 0x6044f2872f092a 0x155420082550b16 0x77c1e9842e80b7 0x9541f341df8c26) (w 0x1b3422d83108477 0x155424e84e71172 0xdbc077837487a7 0xdbe16084f5036a)))) (q (q (q (w 0x150c1ba84ad0e5d 0x13d418081b501de 0x6d41d9437581ce 0x32e41ca43e79292) (w 0x1cba1cacb27097e 0x86a0b5c64102d6 0x4341d8884b0b06 0x1b943658a95050e)) (q (w 0x19cc15782ad047e 0xb041a38bf3015e 0xdc40b583750802 0x2a544e88210821b) (w 0xd5210dc49d09ce 0xdd60048013001e 0x6060c082550aee 0x85c365869306e9))) (q (q (w 0x153c2cb42558aaa 0x2404743758a36 0x11e4004c013001e 0xa545ce8a75001f) (w 0x4e31087930546 0x1884101803d0ba9 0xf62aa8c990cde 0x80e241860d0cc1)) (q (w 0xf601e83f10012 0xfc6003800d06a9 0x342c0ef810906a9 0xfc40f0860d04ee) (w 0x155454a8c810202 0xdc410b80090906 0x441f840e781ce 0x214c3a8800883bf))))))) (q (q (q (q (q (q (w 0x88213bc4e71566 0x156c00443f18062 0x146c09b43f991ea 0x156400444058b2a) (w 0x13cc20285988817 0x106e094813f080b 0x1b341f586730c6d 0xdc450582c1152a)) (q (w 0xe64111441d8aaa 0x93c0018255040e 0x1e642aa8be50092 0x18a4683898703be) (w 0x45424482950cc6 0x1b2c1cc8a3a8007 0x2ba466b866b0cf2 0x5b42768555047a))) (q (q (w 0x15403083548093 0x924127822a80ab 0x29ac01c809c847b 0xa241158229049a) (w 0x2444021403980ce 0x9260e78a26813b 0x1e6a126c1d505a1 0x21c4435887b0002)) (q (w 0x9561778026849f 0xd3c12442898d16 0x21d2124c68105ca 0xbd4013439981fa) (w 0x1d4a216c68b084f 0xefc399442f8ec6 0x10ce04e868a8863 0x5221dcd3f0f69)))) (q (q (q (w 0x6a407d812f00c2 0x10fe4c184ef019e 0x1364220c3990859 0x232445b888d11b2) (w 0x112e6da8d54888f 0x1e3a226c85f0011 0xd843c884b70716 0x1ed40f288790c16)) (q (w 0x1ad2227c1df03c2 0x1b5c09a860b07da 0x8fc18c89a888a3 0x21422886290012) (w 0x2160f285f7026a 0x37443e8e7b0295 0x2423c8d0c8297 0x1b5c14d81d7086a))) (q (q (w 0x1a4c251855083cb 0x1c00680148633 0x109c66f40158022 0x95e1f68256884f) (w 0xeb614386190759 0x2524187834b034e 0x3041cf434b8daa 0x2c41438140873f)) (q (w 0x7c42f582cb0456 0x142408081d514fe 0xa9c0e48211159a 0x50608482c10802) (w 0x50421acd3f0f59 0x274223824f020e 0xace1cc84fd0566 0x1e6c228c0ab063d))))) (q (q (q (q (w 0x114e06e86d90f6a 0x1b6447f845110e9 0x9f454c445181ba 0x1e6c3c78371063e) (w 0x115e36c8387128e 0xc7c17783231355 0x1b640ef88750f5a 0x21d40e4837288bf)) (q (w 0x114436c845f1036 0x239c22382b30732 0xdce58488fe8567 0x21d43e782c1015d) (w 0x2be00a8373073e 0x6bc0cd83ad0765 0x5021b9c2c50db6 0x2bc43a8969020e))) (q (q (w 0x1b6c11d83f70db6 0x115a057c4470566 0x2120a0c453073e 0x50211dc0150156) (w 0x136405780151a7e 0x60622382b30302 0x2c3431280710441 0x73c0db83ab0616)) (q (w 0xb1419c83730682 0x111c14a86db006e 0x604012886a80e3 0x2bc31e8be500e2) (w 0x111c1598555002a 0x284430f86ce80e3 0x9b4143827b1afe 0x72418f40af8752)))) (q (q (q (w 0x1c446441818db2 0x6de0d389d480e3 0x30c2038c07111b1 0x2ebc0ae42b388ce) (w 0x10a0aec63d112a 0x1b4c074430b89aa 0xece09a83ec81d3 0x1374223c3990f59)) (q (w 0x279c0f889e888a3 0x924116821105c2 0x92634082a705ca 0x21ea140c3310501) (w 0x37606e890b0492 0x1c407482490439 0x1a943e040e9802a 0x3f43d6421d9632))) (q (q (w 0x2c6445d87c08663 0x1374140445394fa 0xcee19d82d28503 0x111a0d0c50d0341) (w 0x2222fc88d0ffe 0x54297851f06c6 0x155436b8c8309da 0xd8e0a7868a802b)) (q (w 0xf1420a823d0c35 0x75c15082e70b6e 0x117c46c42a18d0a 0x1c006808e85cf) (w 0x14c21640078022 0x3c430a400d910a 0xb7c3ed82208023 0xb9e17388c885bf)))))) (q (q (q (q (q (w 0x16ac20ac30b0d15 0x3f4185843488bf 0xf9420e446390ea 0x1c423186db1416) (w 0x118e46c887505ce 0x23cc233c5ff1465 0x239c05a85b511fe 0x14240ea82cb01b2)) (q (w 0x21d40e482490422 0xffc18d84010616 0xb9c23182c500e2 0x154c20e88748803) (w 0x100436d837301d2 0x2364173846300e2 0xe742dc40e99192 0x2f940e986070456))) (q (q (w 0x8c4004855f0946 0x1b6408a82951a0e 0x88c02c82068463 0xa5408a81930456) (w 0x1c8c12080088327 0x1b646838377016e 0x77c07e8140816f 0x2eec09383068283)) (q (w 0x45403680ef0456 0x1b641b883b10016 0x472093c2c1052a 0xc2c31e83870282) (w 0x506173887501d2 0x1ac05082530cc9 0x8c404c81bb091a 0x45414a8d07016e)))) (q (q (q (w 0x50408888d90db2 0x9f41d880ab1532 0xdc4160800b063e 0x1b6414a807110ea) (w 0x2660ef82e701d2 0x91c012800302d9 0x18f403883ff0132 0xe17380e90db2)) (q (w 0xff4093409990da 0x1f242d687a501fa 0x9f44628a9911a2 0x2c012831f0156) (w 0xc04c83710582 0x341c31e83ff03be 0x1b640388115052a 0x64a001c2e701d2))) (q (q (w 0x1b6414a82d7032e 0xffc31e8045058a 0x12342b181ba8017 0x29d43318af30012) (w 0xd6c3148c810dde 0x1b646838aa90ee2 0xd040cd87f9006e 0x45414a82c50016)) (q (w 0x1c417380e90006 0x35544324003800e 0xba4219400b813a 0x10ca005c00b0a16) (w 0x221a005c00b05de 0x2e04e800b1aaa 0x21aa027c6d3009d 0x1c64328d5509b2))))) (q (q (q (q (w 0x1c407e83f71aa9 0x2e001800b067e 0x2c4438a3f1161 0x5844c2872e8017) (w 0xac403684f1186a 0xc2c6aa407187d6 0x2c03882888133 0x43a04ec30b0006)) (q (w 0x55c1148245045a 0x7e4158806d05aa 0x27404c88868157 0x129420f83ba813b) (w 0x2a1c1f585fb0e12 0x2ac43740b789da 0xc00582b1016e 0xba47a1809d000e))) (q (q (w 0xc00582b1016e 0x2dc443809d000e 0x1c00582b1013a 0xe6c626400b8006) (w 0x27634d8871144a 0x1b44741826312b1 0x3f412a40e98c42 0x2643458865021f)) (q (w 0x30d479a40998616 0x1b42788437031e 0x18844ff81490546 0x9fc132412787d6) (w 0xb84077837900aa 0xa8c0fc85bf05aa 0x26422541418c42 0x7e445080e88293)))) (q (q (q (w 0x1c470886f0546 0x2ac3d341578006 0x55c46a8a2b10de 0x2c00180070292) (w 0x26604c88870132 0xe140a384830011 0x1b5c2aa8c990cde 0xa2c10141498f26)) (q (w 0x19bc36380e1027e 0xa8c31081f90b9e 0x52443780e18dae 0x2c151809902af) (w 0x2682005c0070006 0x1f042e387dd02f2 0x11ac1a58b711d46 0x21ac512879b10fa))) (q (q (w 0x4005800710f6 0x18a000c87b10d6 0x18e36a8e8b0692 0x187c136817918d1) (w 0xeac3e085c70fba 0x2dc43cf8e8b18c6 0x11ac4a486d50696 0x21ac127887d0002)) (q (w 0x2c001800710f6 0x18c21d40018616 0x3f42158673055a 0xdc416081f9068e) (w 0x2c00180070002 0x1b540a140018616 0x4459887111de 0x16a2000c00b0006)))))))) (q (q (q (q (q (q (w 0x21cc04e8d17056e 0x3b2031c86b10f6 0x1d4c21789410572 0x1c35f86c1015e) (w 0x2641d6830e8133 0xc003862f1532 0x1b3a04cc1a71292 0xea41438a11099a)) (q (w 0x10c462a40af9292 0xe4039873f18da 0xc2c30c837703a6 0xa7c0d389490a22) (w 0x2a6405740398006 0x69c2e785cd03ea 0x1cc04c868a80e7 0x18c2ce829f0072))) (q (q (w 0x21ac127839f0f82 0x2c001800710f6 0xe600085110616 0x1e8c3d9864d0f55) (w 0x1ce14f89fd00c7 0x45c14381d10445 0xd3403985bf0c5e 0x3f42158ef50cee)) (q (w 0x7e41a381090202 0x1c01c83710582 0x6000800b0006 0x1ea401cc2ef19bd) (w 0x4459887101fa 0x157c3c4853c8003 0x19f40e386430112 0x1b543c080071d16)))) (q (q (q (w 0xd1c33b82fe80e7 0x224038845e8113 0x2c00082b107d6 0x67c43740018006) (w 0x40058003000e 0x53468b88b08133 0x1941438228815f 0xfbc317834d022e)) (q (w 0x3bd433b82af0b7e 0x7e41a380890856 0xac443783710582 0x2c0018007015e) (w 0x22000c0010132 0x188436c838f0386 0x18f41c3811c8113 0x188436c8a750112))) (q (q (w 0xc00082950546 0x1c402d40018016 0x2a5204cc6db0026 0x1e6a057c3470ce6) (w 0x26405785ab0bde 0xc0058001048e 0x2e15880b68003 0x73c10a88510699)) (q (w 0x2afc06986b10552 0xd44067816f12d6 0x83c3e040ed9306 0xc14f887301da) (w 0x924435887110ca 0x370a076c001000e 0x73c1a6823f0c5e 0x2afc06986b10552))))) (q (q (q (q (w 0xd44067816f12d6 0x75c24b40d39306 0x1cfc43989410b3a 0x171c0c8857b041e) (w 0x11ac07680d30f82 0x924432887110d6 0xc0038b890d02 0x34e00080dd0616)) (q (w 0xa6444a85f911dd 0x34c127824901bb 0x2192069c001000e 0x1c12480ed885a) (w 0x34c03880010616 0x7e40bd41438006 0x34c158814310fa 0xe6c57040d38006))) (q (q (w 0x1a6c4388a05144a 0x111468182ca8287 0x1a142db85bb1ae6 0x50c2ce829f03ae) (w 0x50e34d898301fa 0x536441864d1115 0xa043e6416f885a 0xa043e8417b9112)) (q (w 0x245c0bd816f1126 0xb841a6899d03da 0x7e404381010212 0x50c12782a705ca) (w 0xc2c0008003000e 0x61c1a640d381a6 0x7e4080810905c2 0x1c407682a705ca)))) (q (q (q (w 0x400180d30562 0xe3c00440d38616 0x50e09a86d1075e 0x35cc11f82a905a1) (w 0x20740eb868506f6 0x5be15180070b3a 0x2c6418e80cf1031 0x5bc04e88730646)) (q (w 0x2194438886b0736 0xc2c4c1812701fa 0x1c310814301ba 0x276001800101a6) (w 0x19a40ea82fb144d 0x40408485cf069a 0x3b415382e503f2 0x34c31082a3013a))) (q (q (w 0xc2c0008003000e 0x164032834c813b 0xb2c02c837c819f 0xe040e782fb02ea) (w 0x7e405582e1133a 0x21bc15882a705ca 0x4001800700ea 0x274443809d00eb)) (q (w 0x34e1538346813b 0x35cc2228a850595 0x75c34285b70b76 0x376162859d053e) (w 0x2740698037049d 0x21f20a1c0030002 0x27400180d300e6 0x29c47540738002)))))) (q (q (q (q (w 0x1e040048c030abe 0x1fe434082351b12 0x23ec36a868d0892 0xb14039803710fa) (w 0x274001800101a6 0x325c222880880e7 0x1a142db85bb0542 0xfac158859d03ae)) (q (w 0x1ac1df8a1c814f 0x1de45708a330226 0x28146368e6b0d16 0x1a6c05385110f36) (w 0xac41f5831b00e6 0xdc185814307fe 0x404e80d3058a 0x29d404440738006))) (q (q (w 0xa5436c86210546 0x22403988708113 0xc000809d01a6 0x274069886e80e7) (w 0x1ce03980030002 0x2762aa86d304ad 0x22fc5c484270531 0x33e412b40a7912a)) (q (w 0x44e2aa86d30d02 0x1cc089800b014d 0x29e00380030002 0x260c22983190135) (w 0x7426c8153047a 0x2194222861b07b2 0x16dc2dd89f5028e 0x21c14f81d70d0a)))) (q (q (q (w 0x1cc089800b0b3a 0x29c00380030002 0x10b4078843e8287 0x21cc6278767043a) (w 0x51e4328a25140a 0xb840f68d43067d 0xa9c17281f901fa 0x51e0058113028e)) (q (w 0x13640a9c0fd10d5 0x40a181470f0e 0x1c00180730016 0x1d444340a7814e) (w 0xa8c0ab4075814e 0x1cc001800700ea 0x1f0419a887280eb 0x21f443d879b10d6))) (w 0x4c005811301ba 0x34c36d8373048e 0x40398075006e 0xc003000e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140201960316968),(1,140203169316904),(2,544759511011577729990475849861),(3,163),(4,14631420108),(5,77077544409622790848921640),(6,954868684320153684),(7,1085491219885859020),(8,118207768739972),(10,9408924968811555791005),(11,123709488275657),(15,76472860120872193237770402),(16,100609676443681),(18,1013416031312281672),(19,105563317280792),(21,73753219599961215282290740),(23,1030000268751005144916731174944),(25,132506520821961),(26,8560262142083443753095),(27,12953264180),(28,4899381273),(29,126457260597391),(30,2854842513474000277851872620734457832185118893),(32,1148550411634647175),(33,140202765713497),(34,869295340913229876),(35,1008924521547956288),(36,42540468444134907033371942057818513460),(37,118209782005892),(38,1148550411164590176),(39,77078356133924826183819417),(40,79723788034088),(41,116558433886297),(42,689131016530862120),(43,1130506872912248884),(44,110510113611816),(45,633902377990565716865905598617),(46,79723788017704),(48,84121834528808),(49,594280135008082811167705833496),(50,110510113595432),(51,84122371432488),(53,110510650499112),(54,110511187370024),(55,73752924578173869939130501),(56,77077876478037715384999976),(59,139652405862425),(62,131948912115776),(63,5172640919436767939036089667624985),(65,711654513232584737),(66,77078356138425126604996770),(67,127008962437172),(68,9408924972110090608680),(69,77077913344504815265505425),(70,1139532215585521821),(71,9798992004),(72,626464763231352861892042875042),(73,8892344071655152689311),(74,69822845604613323811225640),(75,9445818463005751959728),(76,77077544409622790311977000),(77,100066162573445),(78,77078356151935925487255714),(79,515045321926098099812703469702),(81,1148538315798208669),(82,5192923331761425220960975106777298),(84,9335137992516650082369),(85,77077544301518804988665896),(86,77078245421935186333458622),(87,77077544409622790312222760),(88,1080950232232017972),(89,100065759395893),(91,77077581330138034530230434),(92,15033172057),(93,968374536272683142),(94,117658012352564),(97,1008893188419747873),(99,86321663205428),(100,544758604907589913963547304068),(101,117107988783156),(102,8301958157964865118341),(103,1040442024640192552),(105,9408879915220947337256),(107,117108257234996),(108,86321663090740),(111,117107988668468),(112,77077913371531359154356264),(113,71939609662750368669941926),(114,77077913371529712101941449),(115,2854842513473838003716739957215601086857388073),(116,631425893596731168533163466914),(117,8449577176790337634356),(118,105565331325016),(121,711654512695975969),(127,72846340790326953545629736),(129,42374030995879101767545046994806579264),(130,14429659271),(133,5172571587238781630184716607094918),(134,42540468473847281733939415269549449256),(135,968379485282312245),(137,77078356093389130331078708),(138,132506789158952),(139,631423172849414610433667858594),(140,38386083265389311663699432132508557352),(141,2687555613854316781308095697639424737837883432),(142,140202094755904),(143,117661971980313),(144,139654957113537),(146,959350842464444468),(147,77077913371525862804103208),(148,9445746392767196111008),(149,959367336950964276),(150,9445872500154973249752),(152,25942836127355921462632722268036149248402267545620),(153,14429659268),(154,1148557009375387855),(155,123709689569481),(156,631415616694129672019758039197),(157,8080543201829485658269),(158,106111194005528),(159,140202833862860),(160,631422266339395731462660988968),(164,77077913376038260135616674),(165,631422266118178934260843380788),(166,564561111289226873199542313024),(167,105565330546713),(168,8043753310768690602117),(169,118210923012168),(172,5111761502976050173704969630416949),(173,8117540287063797243956),(174,77077913299455619214614592),(175,36558191981754963662204876400348004497),(176,9408879927867479810249),(178,963876435411542112),(179,8560081975006121230376),(181,77380661375804778315612350),(182,9445881507353758081184),(185,65289853400928323191906440),(186,8560118003803140194344),(192,631422266302547290856991653928),(196,9002984003701568512133),(198,96718677764131257143500817),(199,69823399088004176815374468),(202,2854842515467903101423874040842643738259931176),(204,96717644530287598515855377),(205,106115556941876),(207,631419243397702443925350064168),(208,8302003217600772972637),(210,534852666298923245296348700805),(213,1148557009375371469),(214,9408924967160810733592),(219,65289115531151080688779397),(223,8486515704233505497222),(224,72544072541028086879649945),(226,42540468476311675725839156742959710260),(227,9408979014206577189026),(228,7121294493397645951016),(231,95118829191208),(232,95118829854760),(234,90718635196456),(235,125905154768936),(236,1040457422299242536),(237,72543482182154136499462196),(238,9408879933364500881543),(240,77077913344504263832076450),(241,76473413541208803838730374),(242,631422266265797937140041416744),(243,1026915284114505769),(244,5172569111358703126988606445191220),(245,534854479650565519360508985384),(246,860288144343277592),(247,179225630400518),(248,100617059360808),(249,117661166739545),(251,100616522227752),(252,127005875298344),(253,127004801294376),(254,604181238061297195829993455729),(255,633902378027490730761478856880),(256,4612172462717045055541),(258,1035923583015108649),(260,106390084249004992301891615),(261,6004182571963509937407057484709929),(262,125908377215129),(264,131955825238148),(265,604170356326697856801511579709),(267,1148550411231813822),(268,70124486732196270561460264),(269,631421963886746561248151216311),(271,128105520898088),(272,6789194543930004275240),(273,8560118009300832780328),(274,1080992019110461481),(275,2854842513473837981433819508364703864617074728),(276,8560118009300832550952),(278,140200551833772),(281,15385147543165073793044),(283,5172583969359257645680422563233926),(284,1040457421293019176),(285,9408979020803848462529),(289,631425591586592153365460287678),(291,123709421158593),(292,631425893449040095410508955688),(293,5192923331761425207447977000059081),(294,73751264200033611230380072),(298,105563317280821),(300,42540468501084985392467753092034994338),(301,348491517981178038485419254274644021608601),(302,9408924972110761762992),(303,8560329707621518287023),(304,860287595594170409),(307,596756317982466026143079628840),(308,999917878962077875),(309,40546139672627045805354551709605183636),(311,1135030266232430748),(312,37783101241484723672686624),(315,9445818456958974992544),(316,37783101313542317509124113),(317,106114751782952),(318,633902378027301561982795505704),(319,1085469776657268776),(321,38552257106701313004455704974171766837),(322,1085469776657268881),(323,106114751766568),(324,105563317534773),(326,9261094283002015547444),(328,633902378175055679450502586568),(329,77078356138423477673304226),(330,132504104607784),(331,72846340749784110129520680),(332,16912449560),(333,132506789388328),(334,9445818459157528158248),(335,128108608659496),(337,132506789404712),(338,1080973871396167761),(339,12282388532),(340,12550823988),(341,12013690932),(344,128108608430120),(345,106389641527145573401231391),(346,117112150016204),(351,17047003220),(352,106115288719400),(353,563009333827764284),(354,106115287646248),(355,959348643239198744),(356,900825488791707672),(357,846777896022474804),(358,9002857885867223318580),(359,9002857885867223187508),(360,9002839868169239298100),(361,9002857882567748780084),(362,101717107744808),(365,26599504248261139992150041),(366,77078356133921527313391817),(367,472950223541218124267720343592),(370,101717106917416),(373,435601974824732478070621283030394632306729),(380,118209715052574),(382,101717107744820),(385,70125630542932577147363368),(386,106389641527147772424486943),(388,1013427027905683604),(389,140202765656149),(390,8117540287063730528404),(392,631418941572179510276503748808),(393,139103322161345),(394,633902378027454688764212543529),(395,959370087005102132),(397,131954348261448),(400,48382068727833),(402,42540427881791579919349884147113066549),(403,8043748802220925706402),(404,5192928284428276668642401594040482),(407,7932757550916841447477),(408,126458267099160),(411,77077322994646862515134621),(412,77077913330981370321977396),(413,604168542790444042209838923828),(414,96718677547953526220759057),(415,1040455223410688064),(417,7859254340435821404293),(418,564564738362135384879714967593),(419,9408879915220948369448),(423,139100905906228),(425,633902378470248612377576964258),(426,80273342496821),(427,77380661164109204261437480),(428,1008889884314107928),(430,1080985420899664029),(431,9335065932723051700289),(433,105565330800665),(435,8707894651364685938852),(436,77380661335267431517880482),(437,7859182271294428389428),(438,8523265057949247488175),(439,8301994206005082398760),(442,77380661308244186030014624),(449,8302030245798761136152),(453,96716463925153882997776413),(456,11806208974137992618001),(457,1135023664531472473),(458,332155471518786503118086315572999228538932),(459,77077913344508114606137545),(460,15436800153),(464,959372835784204340),(465,963854439339728949),(466,109964048408640),(467,5192928284428313562117352792260660),(473,9408979020803848511703),(474,9408979012007419551796),(475,5192928284428276731693897231114402),(476,633902378470253128073979641920),(477,950348591616016516),(478,7969952819826344042629),(480,554662427453350380565204566068),(483,9408924965513020973233),(488,3726679198785985650717),(489,633902377621630835392587038910),(491,1139543211641413805),(493,1026932878649892996),(494,8449581680390233628820),(495,1445724207446794300),(496,5192928284428276740701096485855394),(497,623991300893596719630957051945),(499,77379554359467530467352616),(500,4685771473528129174796431166341160),(502,1139534415615680718),(504,6789194543930004267048),(505,1711436583582310429),(507,116561655562329),(508,633893310419688775145080750239),(509,7933059331129169125523),(510,1035945575865442438),(513,72846340893926240267346056),(514,9445746397715535306912),(515,17047412889),(516,544758000333999643854560608308),(517,1148541615004664012),(518,66497856775238581174181940),(519,7047480478460130762776),(520,41875225674211459761850737610986848392),(521,117661166673945),(522,140202765623352),(525,9445881507353623863456),(529,14610298737421724516418),(532,9408879910273146044591),(533,1103486374659940518),(538,126454038462517),(539,70126220901798828530000025),(544,1035946124680822849),(547,15436800024),(548,1148557006959288372),(550,76473450434700799884591310),(551,3568466359826716507429390720125462057767575576),(552,126458266329173),(555,5172611205550467312119385090654232),(556,123159731970144),(558,76170222706938443335114793),(560,309519165702387845640869167172),(563,37783101282031965873807380),(564,106389641527147773028835360),(571,66498890031611783951884340),(573,4612194980714644938793),(584,8523220004355216670744),(589,15369682996),(596,117661166403609),(598,1013427027905290373),(602,77077913371533560258347208),(604,111225787599531549271793705),(606,990910679573102740),(608,1135030266232471759),(609,792315779695394465558586187805),(610,9261364524272049627284),(611,77380661380305078804144288),(624,9002997515050206601364),(636,118211728318548),(642,633901773896676373164203671724),(643,309517654397539374763851644957),(671,2535581005434108737879247688040477),(672,1139532216122646624),(678,1711436583582212125),(680,9224385467181551575197),(681,77380550627777544346738844),(688,1080947480969543721),(696,8449599695888791928980),(719,15436906723),(720,53174231592886008041485580397149683736),(725,100065759141941),(726,563003283292266521),(732,1062977070777794724),(737,7859258841833204129844),(741,72543961576791229438853144),(753,631419546256495281921452195974),(759,5704712217),(763,1148557009174143191),(765,9408879932815282159817),(778,84122438516868),(780,140200686117036),(785,109961364021304),(792,1135007172124975157),(797,631421661876526472489854222494),(800,9445881510652964102334),(805,368940287587982505048138915872),(809,9408979022453854183644),(815,8449599694788474675347),(832,16980549684),(835,16443416628),(836,9408979005958292676649),(839,7969952819276588228761),(843,596752993362621062023832731781),(847,68010268680581851062206621),(849,2535581007549728922207048773738528),(851,77380144799410671112626321),(853,636377652609994393283309281332),(854,12282175620),(856,1022420481855356980),(883,65289410679070554162700441),(884,68010268698602296885616785),(886,1035942826683719814),(888,1878034033720860692),(889,3416421),(890,3514653),(901,3449129),(902,3252551),(904,117658348617861),(908,1927573629621936148),(909,3547445),(915,37783101282012172315336733),(916,963875883843559485),(919,131956026753228),(922,1080987620459790493),(924,117661166739512),(930,77380144799410672119259281),(934,5172586445540940328912192267370548),(935,9298167940976811319452),(936,77380144799408472895103136),(938,116558232887380),(939,3481969),(940,548888),(942,959370087072161844),(945,229256563753020),(952,869298643609600052),(955,77077802650515278864507046),(957,84628054292737532555853841),(969,1148550411634614491),(972,77077913371531360362569890),(990,1148557008301678808),(1004,1139542661952872654),(1013,1013427027301343385),(1014,106115288719412),(1015,9408974489713611079710),(1017,1044962122512515238),(1029,990910129816936500),(1030,6509895705),(1031,1139543210634780829),(1042,9408924968811891458255),(1054,107),(1057,8117540287063797563444),(1062,9298118361792853803060),(1063,1134990677303173161),(1069,40546078795684046724134849727412863029),(1073,118210386141248),(1083,8449568153646620778548),(1084,1148557008301383839),(1088,9445746397715535339721),(1095,77077913376038257987870882),(1102,8117535783463230349364),(1107,4899282969),(1108,11363649245956555579433),(1109,76472860084835697019748486),(1116,1013431976379195590),(1126,1153061707037728927),(1134,963856092365234197),(1148,1103503968993730758),(1154,5608368697541545656344),(1155,77078282130749906077515828),(1160,116561655111769),(1161,123159665344601),(1166,3416445),(1169,15385039454025237831721),(1170,8560329705973458854023),(1171,633901773527669425848832401556),(1174,9261238419633185267764),(1176,1013430326977044532),(1177,96716463916146682937729041),(1181,77077913371520365246292130),(1182,977365238222061640),(1183,9445881521099398504638),(1188,106115288473640),(1189,9408979012007084335266),(1191,1040457422434017446),(1192,1017897083501608984),(1193,279804977834402326579178184733),(1196,9445881522748867313852),(1199,9224471039422762508340),(1201,348491517981192893463843736415967293112476),(1208,7933005284632488460420),(1217,101715093651496),(1220,3416373),(1224,1080981019094589574),(1227,7969952819276588228755),(1229,1148536116775346377),(1230,1148522920622260386),(1231,19647258430257288647573536),(1238,1148557008301629628),(1239,4462664967283202742408972254486662),(1241,139652205051993),(1242,77380661380303427321823394),(1244,114852565058370486040698917),(1245,15099961385),(1246,8301994212603360124980),(1250,8892375605649039736904),(1253,279804976653788186213557207060),(1254,9003029042996780089491),(1255,7969952819276588228756),(1257,4612122903329531953181),(1259,1148548762098712766),(1262,4612100382582213353508),(1263,4612122898381125484573),(1265,1153061709319880926),(1266,131955824992388),(1267,9002857885867223064628),(1268,1139514621251829812),(1272,3579091735397427044381),(1273,12953575454),(1277,8892371100951109099721),(1279,8892402627247341117606),(1282,1080989267109322861),(1283,19647332235249631598247968),(1284,106389641527147772021833753),(1285,77077323003650213278130359),(1286,9445818464106941382829),(1287,77078319244940828349309135),(1290,37782916652441848634540064),(1291,11806713380046312505376),(1293,117108525670452),(1295,8855464086055177527368),(1297,4612100385330992422932),(1299,9002857885867558862900),(1303,77380661420846272885686447),(1307,68010268667072701447536797),(1309,9002839868169843277876),(1310,1148524020133584948),(1316,72846304000435343800713412),(1318,2629913),(1323,1144052850327527509),(1324,968391031027605556),(1326,9224471039422963835027),(1329,9335025395928627650713),(1331,37782510954694208404054045),(1332,972894630654926900),(1335,41875631369449486008200268956508528836),(1336,9002984003701568995476),(1337,96718677547953526690521113),(1343,846777894210412596),(1347,1040455223679312073),(1350,8523409190731657134287),(1351,1445688469493293076),(1354,9408965501208202059959),(1355,96716463925153882192470033),(1356,869298643609600157),(1359,37783101282014371540017193),(1360,633902378470018916152197267508),(1361,604180027954728311956192665652),(1362,1135037413527888044),(1364,77077913200372031916605492),(1367,77380587521266241387438240),(1373,7932919675004526264372),(1374,1139516820879081524),(1377,77078356138423475189858356),(1380,9002880406064718970932),(1382,9408708773487305965734),(1383,72846377778403339872559238),(1385,64382089098034530724585524),(1390,65289410679057909309022260),(1391,65289853509024612403519621),(1392,4612172457770585071684),(1396,9408852906269715611783),(1397,9445881522747256512685),(1400,42540427933790804778689814218214670496),(1402,8117540287063797047348),(1403,8302007727800624390277),(1405,544758000333963606810868891700),(1407,8302030245798761529416),(1410,131951194325124),(1413,105565330546729),(1419,7859141735599247138868),(1420,1135007172125007933),(1422,968391031362986036),(1424,562996687028002845),(1427,7859209280796557885492),(1428,77380661380303427791585442),(1442,66800826302577616448790664),(1443,1878069771674361916),(1445,106115287646232),(1459,869296994543485073),(1460,96718234826097957221507104),(1463,591805161919245383289701458056),(1475,138552894759036),(1476,16912687228),(1478,5111761499046045117776241871945888),(1480,4462664967283387205360403575185556),(1484,8523395679932775022793),(1487,1135017065582436408),(1488,1148557009375445182),(1490,1135025315879354492),(1495,141295566585920),(1499,9003002018100078477460),(1500,122609976393758),(1501,108312969494662),(1505,5111771402567281864138860839272596),(1506,1148557009375469775),(1515,119861130412236),(1518,4219251282054889266484086431613062),(1522,9408924967160811716770),(1526,1040453574143418569),(1538,1589839395522650204),(1547,8560262142083443769477),(1548,574473094970082798742581878982),(1552,77380661434356521609445582),(1553,7969930299079227113607),(1562,1148538315999994054),(1572,4612194980714980483113),(1576,9408924972108614082722),(1577,9003002018649834406021),(1581,37782510954694208404062237),(1590,194072191795292),(1596,57127685391386249024733272),(1598,9003074085041173471396),(1599,633902377326298265033976938658),(1601,77380144799411771899830473),(1611,9408884439714182586569),(1612,9445881521099398504670),(1616,69218973103236599478550661),(1617,11363577191111296720925),(1627,169881325043748),(1628,9002984002601856114836),(1629,9408879927867479834831),(1632,999917878962176135),(1633,1080994217999245484),(1637,1139528917520589001),(1638,1139528917520195737),(1640,6510157880),(1643,1130525566757953671),(1647,4899405849),(1654,2535581005434293326934769056317472),(1657,68010194893606655735627935),(1660,1148557008704381135),(1668,9408924968811555397777),(1675,5704851512),(1679,5906014249),(1681,1148557009375502556),(1683,1148557009039925461),(1685,15100215337),(1687,5906112553),(1694,5905915929),(1695,5906014233),(1697,5906112537),(1699,348489191426497603892315798599155198771376),(1704,1148522920622260288),(1706,5906112565),(1710,77380661434355418943291554),(1735,53331213328409),(1737,77380144799411771630887057),(1738,9408979013656820613184),(1754,117661972889689),(1755,990909029500002437),(1758,963883583378350217),(1759,1148550411634647206),(1791,684615317376630808),(1795,5192928280801425499380663983726754),(1810,77380661420840224095264902),(1815,9408965510005369086174),(1825,1008889885857873961),(1826,76775645027646455489609894),(1827,68010047270111171421732997),(1835,105565330800681),(1864,8781695141206782714022),(1876,633901773896676373164203933905),(1889,15385039451826013151252),(1891,1040457422299799716),(1896,70125999545369695016329352),(1900,1031444175731146949),(1903,75566055071188231870718099),(1908,571992680866015859921358463000),(1921,864796144030818462),(1933,70125556787483128968192145),(1946,1085487370991116421),(1948,1008889885857873985),(1953,117657945415736),(1955,53330676359193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755658 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc02980711221 0x1ce6a187a48027 0xc66888af00e2 0xba446280130002) (w 0x44618001110a 0x29e07e819e80eb 0x4001800710da 0x34fc3d2407580ea)) (q (w 0x1d603a800101bb 0x231403a80131225 0x355444240138002 0xc009808900eb) (w 0x50e00088c30002 0x244c02981271221 0xc46280130286 0xfc2f140138002))) (q (q (w 0x7e42ce829f0fe6 0x1c0538074807f 0x406e80030002 0xfda03ac00110da) (w 0x1c00580dd81fa 0x2ac3d2400b8006 0x1c005811f1b6a 0x21b4005c0010006)) (q (w 0x4e00080750026 0x21b400080fd0019 0x3600088c5070e 0x3444280d310d9) (w 0x3600080130006 0x3600680011185 0x221446180fd00e5 0x4c00180d30016)))) (q (q (q (w 0x4436800d0002 0x267413f82188003 0xb940fc82e106f2 0x2001c2a3054e) (w 0x1a24443400b9a3e 0xf9422a8c18801b 0x30844f18225084a 0x4e36a8007038e)) (q (w 0x1ce46c84510015 0x16a03ac30b0015 0x16e36d81b502da 0x21ac055c5d9016d) (w 0x347c26c80fd10e6 0x45c380071892 0x3f417c40d390c6 0x13c02d80d2823f))) (q (q (w 0x188a027c07500e6 0xbb467c83ed05ba 0x13c000807500e6 0x49e1c9868a81a7) (w 0x13c00082ed01a6 0xfdc05587aa81a7 0x3124345800709ba 0x403a807305da)) (q (w 0x282a069c0d3009e 0xfdc3cd879d07d6 0x1d4039800b09ba 0x21ea027c0d3009e) (w 0x1eca069c04f01fa 0xbb402780d30bde 0x183c329404f8002 0x30476140d38cfa))))) (q (q (q (q (w 0x6a446b87cb005e 0x2f5c2cd80d302e2 0x13446da87bd026e 0x1b4c46d82ed1a3e) (w 0x4123888706be 0x20404f402f99f2 0xd52040c069027e 0xf141e6813f1dbe)) (q (w 0x5642db85b90cce 0x2d40e581a90e6a 0x328c15e82bb0f96 0x221c470832d05da) (w 0x235c2ce85d9192e 0x1d4123802f08ba 0x306039804f0002 0x143424580810dd1))) (q (q (w 0x1a840b887830f96 0x1db45b489330a9a 0x3044c4871b0e3a 0x221c470832d05da) (w 0x176464b84d102c6 0x235c2ce800b1b6a 0x1d4123802f08ba 0x2494039804f0002)) (q (w 0x16740058db50bb2 0x91c017845d11ae 0x1cc027800100ea 0x1ce07a87e4805f) (w 0x13c437804f005e 0x13c00082ed1e86 0x2c2a017c04f11be 0xbc01b800101fa)))) (q (q (q (w 0x2027c30b0d16 0x30618580819a5e 0xbc0608d3d1bfd 0x50e027830b0002) (w 0x30401780371119 0x1a2c17b87ac828f 0x51e00081470616 0x55e6978d3d0f39)) (q (w 0x2dbc36741598616 0x15ec33383bf08ca 0x30144f38a7f15c2 0x1eac3b883eb0bfe) (w 0xdc4170836d00c6 0x2d2c15380870422 0x144418580070f36 0x50c0a3804f02b2))) (q (q (w 0x469e8001005e 0x10f404f40638616 0x1e409d84c10a76 0x1e3c3b78b67081a) (w 0x5e40c183a914fe 0xdc41b687910ee2 0xa9c0838a3d0422 0xbcc17b879b0f3a)) (q (w 0x5c4000800705c6 0x18c02780798d16 0x50c34d830b005e 0x21c585404f828e) (w 0x34bc602888b0d16 0x532031c5110aea 0xbcc58581db010e 0x5c4345803705c6)))))) (q (q (q (q (q (w 0x151c185803700c6 0xbdc248879a80c7 0x15d204fcc050d16 0x151c031809f00f2) (w 0xbc2888147009e 0x50c34d830b0002 0x90c31d86c6809f 0x2222031c6730552)) (q (w 0x390c18580371a5e 0x4017830b009e 0x2e240898874809f 0x130c3e0407981fa) (w 0x34ac000409f9632 0x220a1c04f0277 0x13644358a8702c2 0x58c07e80cd0286))) (q (q (w 0x13c277839913ca 0x1c7448e83f2819b 0x33434d87c1013e 0x3f401b886500f2) (w 0xbc02780011376 0x1e607e82f9000e 0x13c00089bb0c46 0x34ac26e87ac813f)) (q (w 0x33603c804f0002 0x1cba0a1c61906d1 0x13b434f8a8702c2 0x13c2aa80cd013e) (w 0x24743508126828f 0xb4c1918b690e3a 0xc41dd801b0032 0x20c28684430832)))) (q (q (q (w 0x4dc004833f0b26 0x1b6c13488f9094a 0xfac2fd8a8702c2 0x44c04f84ed02da) (w 0x1c0b18147019a 0x155400089bb005e 0x1e6a066c079009e 0x26ec2f78791020e)) (q (w 0x33403c804f0002 0x18bc00d833a819b 0x19c400486cf1c8e 0x17ec543816111f2) (w 0x2c458287ad07d6 0xa9c08481ed0202 0x1c0a289050f36 0x1e42aa8573005e))) (q (q (w 0x2c6027809f09da 0x14fa0a3c0790f59 0x21c3da87ab0a32 0x1c3cd81470226) (w 0x402789bb005e 0x2c43c780cd02e2 0x26ec2f780790f3a 0x122058c04f0002)) (q (w 0x812024c10b0bb2 0x1fb45668c7f045e 0x258c43a867319ae 0x155400080070026) (w 0x122009c6db09da 0xfac05b81431416 0x4c36d84ed0aaa 0x27c05881af0346))))) (q (q (q (q (w 0x1c0278079019a 0xbcc20a4013805e 0x12600080131126 0xc2c02480370ac1) (w 0x126009802f0002 0x3f43d984dd0275 0x4c43d80130092 0x2f469e87a68027)) (q (w 0xc2c0178d2f0616 0x1b9a024c0010026 0x1412027c2fd0352 0x1a0455089590056) (w 0x1a8a015c6d30d1a 0x238439485ff0a32 0x235c02787cb0056 0x36d43d382fd0936))) (q (q (w 0x8409d84d109ba 0x26ec017800710de 0x40248247110e 0x4fc2cc402b8026) (w 0x1b4c3de8aaf026e 0x4c01588de805f 0xae07e80528027 0x4c462886d0102)) (q (w 0x468f80368093 0x1e628a8468809f 0x4c0278d3d0f49 0x124442802b0002) (w 0xae009886d118a 0x4c27c40498276 0x89402f8ca0809f 0x7c60b8cf90372)))) (q (q (q (w 0xb7409b83ed0a62 0x2c1443c87bd005e 0x232200fc1010212 0x233c62488c70156) (w 0x13c1fb801f11a2 0xac02484d1070e 0x4c003800110da 0x1c843ab84b8813f)) (q (w 0xc8c0718b690c3e 0x6c16882d305b2 0x19ac0048e470eaa 0x5841f58a87118e) (w 0x8446480871732 0x7c468809f054e 0x13c1fb8109160a 0x26ec4678007070e))) (q (q (w 0x12426881010002 0x4c436802b0aaa 0xfdc5cc88c88037 0x221454a80fd0ce2) (w 0x155402484d10036 0x6e009886d0056 0x4e00d80131185 0x6e31e815d0239)) (q (w 0x203400fc0fd1bfd 0x4009863d023a 0x23bc1d3807e8043 0x1c55d801f0042) (w 0x18f45d7811d0002 0x8603a801f8026 0xdc3cd402b8182 0x31e2027cb0b0093))))))) (q (q (q (q (q (q (w 0xce455481c50a8e 0x3f4084879d0db2 0xbdc02782a705c2 0x4c000800705c6) (w 0x2c288807f8d16 0xd8403a807e813f 0xac28880c10616 0x304009863d023a)) (q (w 0xac02688888057 0x4ec015c0130182 0x18842288d2a80eb 0x436b85550d9a) (w 0xd84009802b00ff 0x9742ee82588157 0x122436b8621127e 0x2de6da88d90163))) (q (q (w 0xd8400380ab00ea 0x39a015c02b0026 0x9419c828f07fe 0x4003887d112a) (w 0x155400986d70c7a 0x1b5c2aa8b28804b 0x1c05b868a80eb 0x2ae00089bb0026)) (q (w 0x84185809f1111 0x27c02640b78182 0x841858013016e 0x1fbc43e40218182) (w 0x1f0404683d6813f 0x6c1e8837117ca 0x1c09a83b91b2a 0x4c31e8baf0002)))) (q (q (q (w 0xdc444a408d803e 0x6c00940b790fa 0x203c4f887c08037 0x2400d837113e6) (w 0x7c04685470abe 0x6e00980b7026a 0x6c43883710629 0x18f400080c1175e)) (q (w 0x7b200dc0210026 0xbdc027801f81fa 0x6c005868b0002 0x982005c0210616) (w 0x47200dcdbf0082 0x18f4000800b1a5e 0x23fa005c30b0026 0x1b5c5d086cd0c42))) (q (q (w 0x113a010c5550026 0x2a5c0be878b1a12 0xc8c042887d013e 0x1064dd838d0712) (w 0x1b5c5e2812d0899 0x543e9404f8aaa 0x1364651804f117e 0x1c744c4868b09a2)) (q (w 0x4c00380210082 0x400589bb0056 0x3f456181268043 0x1c2aa80210296) (w 0x400589bb0026 0x2a47a14021870e 0x4c010802b91c2 0x86000800b1376))))) (q (q (q (q (w 0x1b5c3668621088d 0x39443540418aaa 0x10400f808d90ea 0x1a2c26884dd09b2) (w 0x26ec01080130aaa 0x283200fc0010016 0x267424486210bba 0x1a2c0558db511b2)) (q (w 0x1b5c003801f10de 0x400589bb0026 0x1b343108024803f 0x1b5c0038ba100ea) (w 0xe9a010c5550026 0x348c6418103068a 0x8ec1d980851932 0x155436b80070d1a))) (q (q (w 0x9405b8020804b 0x2a010c0010026 0x1fc08e40258276 0x2c009863d003e) (w 0x21d41b8888c80eb 0xdc4072888280ff 0x134426c808d00fe 0x4742aa8075004a)) (q (w 0x2c009863d003e 0x10dc23f8008803f 0xcb44ee4075986a 0x134402788fe810b) (w 0x2c4dd80130d16 0x3f4427404f8002 0x9742fb88bf10fa 0x2c136804f0c42)))) (q (q (q (w 0xac00f80010026 0x2c00089bb0026 0x18f4010811c8057 0x86015800b0026) (w 0x1b5c31087930079 0x34243cd402b845e 0x34243bf403d8ef2 0x2f72027c01307ee)) (q (w 0x1dbc083807b00be 0x8bc2a9808f01fa 0x40400a84890212 0x136401e804f03c2) (w 0x9b4003802509ba 0x8434d80130dae 0x2c00f800104e6 0x364c5a2813e802b))) (q (q (w 0x1e9c03486a70366 0x9b426884dd1b6a 0x543c1848f0dae 0x2c00f800104e6) (w 0x10200ac0250026 0x18f400a811d00fe 0x9426e800b0026 0xdc40158be48043)) (q (w 0x1b5c2aa86210d9a 0x9468b8882804b 0x7c136800704ba 0x5408e80011376) (w 0x8400580130c7a 0x1d200ac8c90017 0x5842ee89ff07d6 0x134402989111226)))))) (q (q (q (q (q (w 0x231400a86210102 0x37200fc00b0026 0x4c268855501ca 0x177470380b08043) (w 0x18840108db50912 0x7c36b8007002a 0x2c43680810026 0xbdc01b87a4803f)) (q (w 0x7c442868b05da 0x14a000c00b0002 0x448988c509f2 0x946da40218016) (w 0x8400a879918a2 0x2c00f88850002 0x2192000c0070026 0x174582400b85d2))) (q (q (w 0x1104446401580a2 0xa4c2908008803f 0x932010c1ab026a 0x9610882a705ca) (w 0xa9c0e489e70421 0xf669f84468057 0x13e43885ad0f81 0xaa028c6190d9d)) (q (w 0x21d4015c007058a 0x7c01e80010d0e 0xcc427288b6807b 0x111a029c03d10ea) (w 0x14c00b80b909c6 0x314a01ec03d0002 0x13ac4f28cbb0fb2 0x1e8a029c67f093a)))) (q (q (q (w 0x334202fc4df09c6 0x21ac432807585d2 0x2fb4040c87100ff 0x21aa046c001007a) (w 0xf8204fc0b909be 0x141a055c0070daa 0x21f450287c10c62 0x7640558bed054a)) (q (w 0x4bc0d88171036e 0x279406a894900c2 0x116400084eb007a 0x2fb404f80b3011a) (w 0x2e2046c001007a 0x804439409f89c6 0xefc43e8865140a 0x764397851b097a))) (q (q (w 0x78c4f284ad01aa 0x139c5468ae90132 0x4046803d093a 0x1c33f809c811b) (w 0x21ac66f879a8133 0x16ac000803d17da 0x1d43ce408d811a 0xf45f687a90f46)) (q (w 0x276000808d01fa 0x274059c09f0d15 0x27604680fd04aa 0x1ecc3da8ced0f55) (w 0xc8c69f87a90f46 0xd740dd80c3171a 0x742688bb70a1a 0x88400a80190312))))) (q (q (q (q (w 0x18bc08b828703a2 0x10ac33b81d90c5a 0x8440808777020e 0xdc416080ab068e) (w 0x7e45f6849d013a 0x404680fd007a 0x1c7450b4015800e 0x8cc0418167003b)) (q (w 0x12f405a80db0032 0x172c36783bf0b8a 0x103c629832d0cce 0x7e43d983830f6a) (w 0x20e0008af703b2 0x3f400a80af0511 0x59a04ec03d011a 0xe2c1368361015a))) (q (q (w 0x8cc3e3871d14e6 0x12f405a80db0032 0x314c1618667077e 0x1f8c50f88b5065a) (w 0x27427288bf15fe 0x2640ec8af70106 0x41c108833f04aa 0x139c45c80af151a)) (q (w 0x7e45f6849d002a 0x404680fd007a 0x18c0ea8b16802b 0x1bac07b898313ca) (w 0xb243d4401980a6 0x5401e8bed0032 0x6600a80490002 0x14e00c809f06c5)))) (q (q (q (w 0x75c1df846110e5 0x1c341b5889d03de 0x143428b84230f82 0x8241598a0900f2) (w 0x11ac41e82c510ce 0x1ac43a6406382fe 0x66c50d81cf059e 0x1c162868706d6)) (q (w 0xa7c0eb8c7c80f3 0x301463688730bfa 0x1e43e085170107 0xb40fd83f500c6) (w 0x15ea016c0010d0e 0x2bec3e040638106 0xb4031850d0a2e 0x21f43ee846b02fe))) (q (q (w 0x1a1c24e886b10e2 0xb61628001013e 0x1ac40fd83f50e99 0xd7457d81cf059e) (w 0x12741b5819b1436 0x1e600382c50d0e 0x73c02b862d00a1 0xdac0cd8a1b00f2)) (q (w 0x54162803d0002 0x145c0c5806280a3 0x1a1c235887d0f82 0xf402880ab002a) (w 0x45f6886b0002 0x6404f8871007a 0x9200cc87b00a6 0x424080809501be)))))))) (q (q (q (q (q (q (q (w 0x2a341ca40258d0e 0x12742738ae91172 0x9400c80070d0e 0x401e8bed002a) (w 0x25c44cb8326802b 0x266c27483bd0272 0x13c3cd4019800e 0x54044807e807b)) (q (w 0x21d4438800117da 0x14602f868a809f 0xaac029c9cd1785 0x25c459380190812) (w 0x2c7466084cf0b3e 0x8424e84e90066 0x4ba02bc0070d0e 0x13840308297037a))) (q (q (w 0x7ac00486151776 0x35c4c18cbb1972 0x127427580fb14b2 0x18604482a30d0e) (w 0x18402f808901d9 0x21d45f68015009e 0x3b2027c8710002 0x45f680f700be)) (q (w 0x5443a8089009e 0x10c79c804680c3 0x18f402780f700c2 0x17c21a4047802a) (w 0x13e473804701fa 0x1866aa84e30661 0x1f0a031c6d906ad 0x3f4030879d0b5a)))) (q (q (q (w 0x6ec47f806311ce 0x10842468f35078e 0xd5400c83cb00ca 0x41c66084cf0202) (w 0x1274027811509d2 0x407e80150042 0x23ba027c007008e 0x7b2030c255173e)) (q (w 0x173c4eb80610166 0x2245f681f904aa 0x8402786210546 0x11c00080fd002a) (w 0x7545d2404f800e 0xa9c343884d05a2 0x932030c10905ca 0x424080808f01be))) (q (q (w 0x13c34382a705ca 0x216a023c001008e 0x94478183e70136 0x7fc04b829b154a) (w 0x1b1c295869504fe 0xf4c313882502d2 0x8424e83110522 0x9dc45c84e7002e)) (q (w 0x522027c0070dae 0x28203cc0070546 0x6e442d807b00ba 0xdc407e827f053a) (w 0x13c1bc899d0702 0x1b5c1e9829104ee 0x22e457486ed0076 0x1e418888250a56))))) (q (q (q (q (w 0x1c2738017093a 0xf6c01180a0809f 0x6e40f281ff043e 0x96c13f890714e2) (w 0x89c0b48695164e 0x2094363852b009e 0xec37684250c4e 0xc440df829107a6)) (q (w 0x2ba445c827700f2 0x11c36b801709ce 0x424e80150042 0x1a0c0374015800e) (w 0xbb4668886a8047 0x443a8bed002a 0xbb4028403b90e2 0x11e01d80fd002a))) (q (q (w 0x1eb4027c09f1a79 0x3f400a804717da 0x5201dc03b0002 0xee01d80431a3e) (w 0x21ac26f8e570029 0x5407e8156808f 0x14602380fd00be 0x14400a880d0279)) (q (w 0x24443e40518076 0x2c7426780570422 0x127402884e917da 0x146003803b0002) (w 0x34f401d8049008d 0x11c01b805f002a 0x34f400a40478076 0xaac2cf805280af)))) (q (q (q (w 0x3ac00c8b270812 0x2c7466084cf12e2 0x1a1c24e84e917da 0x3f41644053800e) (w 0xec34d8053008e 0x15ea02ec0510002 0x145c0bc87ab180a 0x1e3c3c8887708d6)) (q (w 0xe8408382110f66 0xa9c02e81ad0fda 0x14c02380fd00be 0x401d80510d36) (w 0x3f402f805680bb 0x1a6c029804700ba 0x15e01d800100a2 0x17c00a8d3d0f45))) (q (q (w 0x14c023805701fa 0xec00080510d36 0x390a023c8710077 0x10c00a804701fa) (w 0x840f1403b8076 0x1274574887d0f36 0xea010c00709ce 0x2023c0151a56)) (q (w 0xe92010c03b0042 0x1e4c43d805b1892 0x21d44398a8d0012 0xd5425680d50046) (w 0x2ba400b879b01e2 0x401d84e7093a 0x229c00a8021008e 0x2a3443a4021802a)))))) (q (q (q (q (q (w 0x12fc65c851b0012 0x2ba40108687164e 0xec45c84e7093a 0x252a010c0070002) (w 0x844354047800e 0x86000803b002e 0x1464dd8cdf0f69 0x1e743418c490f55)) (q (w 0x1ecc1c1821b18a6 0x3f42238041151a 0x12745748101011e 0x7b401d801509ce) (w 0x106000802101fa 0x2bd4011826b0f59 0x22e40208687164e 0x84080808f01fa))) (q (q (w 0xec273849d15d2 0x14445380070002 0x8407e8047002a 0x22f2020c03b0002) (w 0x1a0c45a8a9f1c5e 0x2a3457f8c530cce 0x22fc27389bb093a 0xcb445b8017008e)) (q (w 0x2ba4080808f002a 0x22fc01084e7093a 0xec00b80470082 0x2bfc62940158002) (w 0xdc411b86410cce 0x23c00b86db152a 0x139c24e8ae90202 0x8c13588b680a3)))) (q (q (q (w 0x543438b2715ea 0x23c02080511106 0x22e401080fd0202 0xec00b84e715d2) (w 0x560038001093a 0x1f64010c3b70149 0x41436a81950d1a 0xba4275886510fa)) (q (w 0x1554000849d0b56 0x15942af80090ad2 0x21c2011c007002a 0xee00a855519a2) (w 0x6ac29986d50041 0x86003849d0d1a 0xca2011c0230075 0x6ac08780070daa))) (q (q (w 0x15942af80090002 0x3f43da4041802a 0x842020c2ef0082 0x6ac29984c918a6) (w 0x24000849d0cfe 0x14600a85650abe 0x542aa8cd111dd 0x8e011804100a2)) (q (w 0x9a020ced90ae1 0x15540594051829e 0x1441ac801500a7 0x155422485331016) (w 0x542b2855f0012 0x15e011887d0002 0x2400081ab0491 0x1c00a85650abe))))) (q (q (q (q (w 0x4011805700c2 0x54407883548047 0x15942a38c5b0f82 0x542aa88710abe) (w 0x4ca02bc00109d6 0x15c0bc87c102a2 0x1e6c26f84eb020a 0x155400088711772)) (q (w 0x8c00a855f0aca 0x13ac0a8801080af 0x15c177803a8023 0x542aa804c80af) (w 0x24744dc85a4809b 0x137c2bc873f0de6 0x1dba02dc5ff08d6 0x1e440b8818302be))) (q (q (w 0x17402d8cd080bb 0xd744c880410f56 0x157c00485690a8e 0x1ecc08480150aca) (w 0x402b802301fa 0x16c533878e80b7 0x151c26f80fd0f22 0x15c01180150ad2)) (q (w 0x16c07e87a880b7 0x16e02b80150aaa 0x155402d809f1a7d 0x35543ce405b802a) (w 0x363c26f805701fa 0x10c6aa888880bb 0x17600a855500ba 0xe40038c5b08ad)))) (q (q (q (w 0x18c026817109be 0x17414a808901fa 0x542a3805700b6 0x35c65c404d8046) (w 0x15e343849d09d6 0x7c01280510075 0x24026805707fe 0x400a85650abe)) (q (w 0x15c076401f89be 0x157c004804d09be 0x9600080150aca 0x40414680df011d) (w 0x257c36186bd04fa 0xb9408480030b3e 0x127400f8267004a 0x542b2855f0012))) (q (q (w 0x1c000804d0d0e 0x10c79c88888007 0x13402b85550006 0x542b2855f0012) (w 0xac02440038002 0xc000804d0d0e 0x21ec0168874803f 0xffc00a85690aaa)) (q (w 0x1a1c01580230d36 0x7c0018001009a 0x2240c08874803f 0x1c0268003003e) (w 0x7e26f8d1f0007 0x15c453802706b1 0x242aa8001003e 0xc00a85650abe))))))) (q (q (q (q (q (q (w 0x13241638cb88047 0x157c004849d147a 0x8c3cd86870aca 0x157c004801f00ae) (w 0x34f400080150aca 0x2a6200fc4df0006 0x2e442228667145e 0x3440d384bd1972)) (q (w 0x34418680070db2 0x347c02b40238a6a 0x157c00480010f52 0x7c02180030aca) (w 0xc69e80150aaa 0x542aa801f0086 0x95407e800a8007 0x1ed466587a28017))) (q (q (w 0x96005868a803f 0x9e666868f117d 0x2e1a016c00302a5 0x7c016803b9996) (w 0x15942af80090002 0x802024c003002a 0x220c45a8a1f077e 0x3443478041097a)) (q (w 0x157c00485350006 0x10600080150aca 0x273c4d781090f35 0x429a80410f46) (w 0x542b2855f0012 0xcba020c0070006 0x406280d501f6 0xb40388398809b)))) (q (q (q (w 0x1bd4182813080a3 0x1bc438c83650e7e 0x16e28b832d13a6 0x2d465c866912a1) (w 0x1e3c28b827100b6 0x1443d987af0f3a 0x9426880490082 0x2421c8001093a)) (q (w 0xc00a85650abe 0x2ee2005c00b0eb2 0x15a4005879101fa 0x1b4201400b802a) (w 0xc45b4025822a 0x1240a080808093 0x9400380150aaa 0x15942af800909d6))) (q (q (w 0x1eb2024c001002a 0xf0c23f841707d6 0x1243d1811509d2 0x157c00480010016) (w 0x2e00180150aca 0x1266db84cd0821 0x22fc1e1806d0266 0x7c27580270042)) (q (w 0x157c00485550002 0x14600180150aca 0x1b4078804906a9 0x414008802d0786) (w 0x242aa800109d6 0x1a6c00a85650abe 0x1941f487ac8023 0x3243cd40498422))))) (q (q (q (q (w 0xf0c274853502a2 0x2c02880110f46 0x15942af80090006 0xf202dc001002a) (w 0x13a42aa805b0092 0x2c02880110f46 0x1c00080150006 0x13ac01281528023)) (q (w 0x15942af80090002 0x1e6a012c003002a 0x1ac00c81bb00c6 0xf0c23f8403082e) (w 0x943d1811509d2 0x40058011052a 0x157c00485690aaa 0x2e00180150aca))) (q (q (w 0x2d44e583cf1169 0xcac65c88bd0976 0x1f1c33f81ab0a66 0x9c01d8883117e) (w 0x15942af8009093a 0x42758003002a 0x73465b88a88023 0x12f445a83bf004b)) (q (w 0xbb429a80d107ba 0x7344ef4027865a 0x13465c8683116a 0x9c01dc7c718b6) (w 0x157c0048547093a 0xbb400180150aca 0xc441800109d6 0xd0c1aa40118022)))) (q (q (q (w 0xf0c07d80f10382 0x240088399004f 0x400a85650abe 0x1261f58a48807b) (w 0xf0c01e847f0732 0x157c00484eb0022 0x4600080150aca 0x1e3c38e85170ec5)) (q (w 0x13a417680410b42 0x1e7419687a31996 0xc0058011003e 0x542b2855f0012) (w 0x1243d6403d8002 0x1e8c1e184e908fe 0x15942af80090006 0x4401e8001002a))) (q (q (w 0x9c47f40118016 0x13ac0108003117e 0x15942af80090022 0x23fa01ec001002a) (w 0xc45f803d1276 0x2400884eb0042 0x400a85650abe 0x11ec4794021800e)) (q (w 0x15942af8009004e 0xf6000820d002a 0x9c01e83330f9d 0xc18d802d0d1e) (w 0x15942af800909d6 0xea013c001002a 0x242a3849d0046 0xc00a85650abe)))))) (q (q (q (q (q (w 0x9c00084eb05da 0x8c49d83988047 0x440058021004e 0x542b2855f0012) (w 0xef43c74021800e 0x1e6c774821113be 0x7c00582ed0f5a 0x542b2855f0012)) (q (w 0xc01087a309d2 0x24ec3d6400b8002 0x843d180110016 0x15942af80090006) (w 0x1062005c007002a 0x3cc0348481099a 0x13ac01683c30d1e 0x157c00485690002))) (q (q (w 0xd52008c0150aca 0xfec0a884190062 0x1dbc3c784810032 0x60c0bc84e90786) (w 0x2c00887910f46 0x157c00485690002 0x2e00180150aca 0xb1c4b8874f1845)) (q (w 0x32e453488431436 0x13a458e8ccb0786 0x2c34380570f46 0x242aa8001093a) (w 0xc00a85650abe 0xbbc029400b800e 0x2ca008c0150016 0x1554441801985ea)))) (q (q (q (w 0x7e00a80030016 0x1a1c00f802b10d5 0x8600180010022 0x18f400f804510d5) (w 0x7e00180110042 0x2c00f82f700a5 0x308c047400b802a 0x29a450d874f12e2)) (q (w 0x332c1e18cb91086 0x1a1c00584e9163a 0x1554000849d0022 0x542b2855f0012) (w 0x155422c400b800e 0x1ea2008c00b002a 0x2c02180111a7e 0x7a2008c0150aaa))) (q (q (w 0x22cc27480110782 0x15542b280030016 0x2404001c001002a 0x1dec52683908017) (w 0x5652b88d28023 0x27a200fc0070ee1 0x1c4554021800e 0x9e0038ad28047)) (q (w 0x223a015c0071ab9 0x1c4da402d800e 0xf600382848077 0xd4a020c0070505) (w 0x1c23b4043800e 0x1260038140808b 0xb7a026c00701d1 0x1c08c4051800e))))) (q (q (q (q (w 0x15e00381c880a7 0x29a02dc00701c1 0x1c058405d800e 0x17e2938008800f) (w 0x1861df806b1da1 0x14a031c6670989 0xabc029c2c1019e 0x4dc19b4069868e)) (q (w 0x7e414f85ce80d7 0x2b3c78d406f8b3a 0x36dc1e58adf04de 0x106a038c48d09ee) (w 0x18b474840798db6 0x6cc033817280f7 0x19402c808e80cf 0x189c506822c80b3))) (q (q (w 0x1ef40044065842e 0xff203fc1ab178a 0x2e2040c417006a 0xc4c443408389be) (w 0x2360f882e08113 0x432044c08911c1 0xc3d340918db6 0xe601c80958f6e)) (q (w 0x238a04bc0030f6d 0xc43f4099823a 0x42405d409b90de 0xa5416080ff0446) (w 0x236204ec1f90546 0x2382050c9010006 0x1fc2052c90f0006 0x221a053c7e50006)))) (q (q (q (w 0x238a055c8970006 0xb6151802d013a 0x27646a800311e1 0x6a007c483001d) (w 0x175c23c864100ca 0x235200dc6d7096a 0x40402940658112 0xc09088f080a7)) (q (w 0x235a056c0a500ca 0x23a057c8f70006 0x2322058c1d90cbe 0x2ce45b88d9002e) (w 0x22fc1c9801711c1 0x1de03b88e2816f 0x128466180590841 0x2bac19281370562))) (q (q (w 0x33e420985410496 0x1a3469386d30f7a 0x2dc03b80030026 0x138c26e80b90166) (w 0xe431e8d3f09a2 0x237c001890c8027 0x22f400b88ce80b3 0xc02d886e816f)) (q (w 0x2e4059807700b2 0x4c69f84e309ba 0x249405840138072 0x325c1ae40b18b3a) (w 0xac4019859d0162 0x1ae051806a8163 0x28e00180771a7d 0x132059c1cb1d8d))))))))) (q (q (q (q (q (q (q (w 0x192c493404d8bba 0x5c446f8323015e 0x1b4c67c89ad064a 0x2e43de802f00fe) (w 0x3469f84d109c6 0x22c400988e30002 0x4e01c80a311b2 0x2382017c5d90081)) (q (w 0x238a009c0a30026 0x2b405540418002 0x23c400b88d280ff 0xfe2051c0031182) (w 0x2b627984050252 0x2e645880031181 0x2ee3ea80030f95 0x14e0fc894f00a5))) (q (q (w 0x238c00080b100d1 0x284055809b00a6 0x16b405d80390172 0x1a62718d550026) (w 0x2b205ec00111a5 0x235447186db0346 0x2b605c80a3017a 0x18c15a85510011)) (q (w 0x14ac279830919e6 0x2ac05680a680c7 0x91c04888e28183 0x2e431e809b00a6) (w 0x14e034809d0072 0x5c27683eb1a8d 0xa544fd84890dc6 0xac4029807d0132)))) (q (q (q (w 0x27405580390172 0x18a029c0a100d2 0xd840034063833a 0x237403187e480fb) (w 0x17a031c0b5002e 0xcc1cb8a0f0a36 0x1843c1405f822a 0xcb42ff82790586)) (q (w 0x29ba030c4f3002e 0x167401783c90d06 0x1a6c1588061015e 0x5c46f80530026) (w 0xe405c8069013a 0xf0c09f409191b2 0x283c02f805b0102 0x5c08a84890066))) (q (q (w 0x26c048805f89e6 0x4c34d801711c6 0x1a404e80390172 0x2c844694081828a) (w 0x14c00980810002 0x2c403080ae8103 0x26c02f88df0562 0x236400b869b11c6)) (q (w 0x5f416d405f802e 0x238c04d81070fe2 0x17c00089b311a6 0x2e404e80810176) (w 0xe40348053065a 0x22029c01305de 0x23341c08881042e 0x2f402fc6d70aba))))) (q (q (q (q (w 0x1e0a030c4dd00ee 0x5c27988e30116 0x68451140698912 0x1a400088e30f1a) (w 0x4619682ef0022 0x2e405f80630179 0x28c43740638072 0x15cc05c84dd00c2)) (q (w 0x24c04c4061814e 0x18c03080110156 0x2e40298013014e 0x281a008c0590072) (w 0x2bc0e688d900fa 0x474019832d02fa 0x137403b80a3017a 0x1642b980b905de))) (q (q (w 0x14c00980111a7e 0x2a3c53940118072 0x1ac19682750f96 0x1dc06080a3017a) (w 0x15cc05c82ef09ba 0xbbc031868b014e 0x14c00880390026 0x2364059899e8067)) (q (w 0x5f413a8c49015e 0xba030c2ef065a 0x2bc46c816b0a4e 0x6bc1b887cb0e4e) (w 0x2ac03c86db0136 0x1dc05180bd00c2 0x14c00982ef09ba 0x18f42b980390172)))) (q (q (q (w 0xbbc34580330022 0x4404f83208023 0xcb45a3401180a6 0x1e9c00880968027) (w 0x271408d40118022 0x5cc46f86ad0246 0xb541ff806d01fa 0x2a4032402f83f2)) (q (w 0x238a019c8d511c2 0x21bc46f88d900b6 0x101c008403991aa 0xe601c80538006) (w 0x19c3e5818d0f05 0xefc43787eb05aa 0x4c196871d0586 0x16e00884f50bfe))) (q (q (w 0x150433f812315e1 0x2384369868d124e 0x235c1d1863d00b6 0x2354471800109ea) (w 0xdbc437405b8022 0x238c000805b110e 0xe601c801111aa 0xe202dc0fd0021)) (q (w 0xfc437403980a6 0x23644718001041a 0xe602980390022 0xafc077805502e9) (w 0x4416a81f90092 0x97c11440498546 0x8e4722845b1b7a 0xa7c16a81f900de)))))) (q (q (q (q (q (w 0x21ba01fc03f0b3a 0x7202ac11f00e6 0x7e401782290026 0x614057809b05aa) (w 0x1b4174832d00aa 0x4e00884f70562 0x3ec18183cb031d 0x76158806d07d6)) (q (w 0x1ec35687d91b6d 0x23840fc804911c6 0xac4009801d10de 0x2e2009c4ab0022) (w 0xfa009c01300ea 0x4404d804901fa 0xe40088013041a 0x16c47140138956))) (q (q (w 0x4404d80ab00ba 0x101c02080138026 0x4e00880130002 0x4c005401d91b2) (w 0x14c3f2400b803a 0x4401988de8027 0x14c437401d80a6 0x19fc02688d8805f)) (q (w 0x237c471873900a6 0x2384017800b05da 0xe602988d51186 0xad401fc1dd11b1) (w 0x298c34781fd0cea 0x19fc02984d103e6 0x1f2c34585370022 0x238c46a802f05da)))) (q (q (q (w 0x2c02988e11186 0x83446b40498072 0x124697895303e6 0x235401c88e3001a) (w 0x238400582ed0022 0x1ab2006c0531186 0x3443f584e1000a 0x13d433f802f0352)) (q (w 0x230c47085290022 0x235a002c00d00a6 0x5dc069899f039a 0x944009804317ae) (w 0x21e43698d270f7a 0x1f2c19588e3135a 0x740198275000a 0x15cc27a80890a52))) (q (q (w 0xbb400888c3001a 0x14c470802f0016 0x142558040800b 0x82c46b400580a6) (w 0x262438588a90c42 0x1c7c47188d903e6 0x9cc0cc868b0e3a 0xcb4029800b05da)) (q (w 0x6941de400d800a 0x1ce427b86ad0796 0xbb4008800d0f06 0x237c3e5802f0016) (w 0x36029804100a6 0x69c18084f70dcd 0x14c00680988027 0x1ce2006c05311aa))))) (q (q (q (q (w 0x312400ec8d7041a 0x2354002800b05da 0x36006801100a6 0x3444380130e71) (w 0x1f2c017800b05da 0x104008805311aa 0xf54356400d80a6 0x2c17680248027)) (q (w 0x4c46b4025865a 0x143f583bf004a 0x15cc0b288870f96 0x14c008802f001a) (w 0x2a006c0530082 0x73404240259a3e 0x940f9820d11ae 0x2c17680110a2e))) (q (q (w 0x96006800500a6 0x2c471801b11b1 0x9446a820d00a6 0x6e02988df0022) (w 0xcf428687450f05 0x238c38e80850dae 0x6c46b81cd1246 0xccc00582ed11be)) (q (w 0x235427a8005001a 0x6e0088053004a 0x72c2fe801306cd 0x2c176899f142a) (w 0x5dc03940138022 0x235c46c859d0026 0xe1c00d845d04ea 0xbc029800b0022)))) (q (q (q (w 0x1400683330d36 0x6e02980988027 0x59400d8a9f0039 0xbb40088013110e) (w 0xccc01780530016 0x14c0208005001a 0x1d441ba8008800b 0xb42005c6d7098e)) (q (w 0x237a006c2ab0196 0x140064011816e 0x4e13a8a72801b 0x26c00280870141) (w 0x14295815a8037 0x9600282cc803b 0x1fb2017c00505a1 0x141654033800a))) (q (q (w 0x10e0028a1a8073 0x37a024c0050195 0x14343404d800a 0x15600282a680a7) (w 0xd3a02dc0051259 0x141da405d800a 0x18e0028a2680c3 0x28ea00fc005003d)) (q (w 0x140104065800a 0x19e0028aa28043 0x2af2034c005120d 0x14564406b800a) (w 0x9e002802680db 0x1aaa037c00515b9 0x142e14073800a 0x1e6002875c80eb))))))) (q (q (q (q (q (q (w 0x4aa03dc0051479 0x14092407d800a 0x21600289bc8103 0x31a043c0051261) (w 0x1417e4089800a 0x24600280d68117 0xda049c00501b1 0x141624037800a)) (q (w 0x27e00281d4812f 0xb92022c0050089 0x140e740a1800a 0x2a60028316814f) (w 0xf8a058c00505d5 0x1402b40b3800a 0x15e049808e800b 0x23a049c0010f6d))) (q (q (w 0xba024c049009a 0x2de029804d013e 0x23c026809f0071 0x42404f804a809b) (w 0x13603c804c8097 0x79a02bc08900ad 0x124011407980ca 0x6c03c802e8047)) (q (w 0x136002804c80f3 0x28402a80b70d59 0x22407e80408113 0x1a452e4089812a) (w 0xdfc0464069811e 0x1a2046c0a100aa 0x18a034c0530092 0xc411680a700a2)))) (q (q (q (w 0x9c03481f705c2 0x28402a8053016e 0xc4374027811a 0x2404013800080c7) (w 0x1a2a034c01b0b3e 0x26c04482f500ee 0x144018804880ef 0x14c0538025005e)) (q (w 0xb8403b8001045a 0x1541c3806903f2 0x142034c09b0142 0x34012808f0062) (w 0x96050805500a6 0x7c0fb827b07e1 0x2dc036800d011e 0x25c05e82bf00a6))) (q (q (w 0x21fc02a8069112e 0x7e05a8466801b 0x1ac01c890f002a 0x23dc020804b000a) (w 0x1374255887f012e 0x225c01b87b7001a 0x240200ac01b00d2 0x54016c90d005a)) (q (w 0x5643f8069112e 0x14025801f0071 0x1f540168519012e 0x12c002803900ae) (w 0x54020807f0212 0x21fc00684ab09ba 0x23dc01b80970f6e 0x1600d8069112e))))) (q (q (q (q (w 0x29c012400d80c6 0x1a40fc82e11aa2 0x560508055016e 0x167c013807b0099) (w 0x2f400680a1002a 0x2006c01b000a 0x16002800d0956 0x234c15f807d10fd)) (q (w 0x1cc712400d8f6e 0x6f421085c900e2 0x127c0aa8f350d2e 0x1d40378db700b6) (w 0x237c45882e109ee 0x3e407e8081045a 0x1f403c80650052 0x24404580f50152))) (q (q (w 0x1402a8053006e 0x3404d80bd012a 0x5c03e886e801b 0x343db88c1057e) (w 0x4dc2058a36802b 0x7e0d48087010a 0x7c45e800f0015 0x5200fc0870352)) (q (w 0x163c320402580c6 0x2bdc033822d0166 0x11403c80650a82 0x9402a808b00fa) (w 0x7c04880530006 0x3400a8573127a 0x5c3d34015800a 0x2f400680150f46)))) (q (q (q (w 0x344068004801b 0x7e00b88e2802b 0x9600a88f11182 0x21ba00ac0150139) (w 0xa600a8027802e 0x7418488250569 0xb627980430a56 0x1c12e83790079)) (q (w 0xe1c08881b911b2 0x1b5c20d8017001a 0x54014805f005a 0x26400a8011004a) (w 0x12a2003c015002e 0x544dd80070006 0x2f4002800d004a 0x1f47a387b6800f))) (q (q (w 0x424471400d800a 0x225c019802f0092 0x23c443f8055001a 0x34ba006c053057e) (w 0x4600280070106 0x26200ac8a70009 0x36008800d0006 0x1ec388804900f1)) (q (w 0x3600680bc8023 0x234c15f807d0f6d 0xec2c0800a804b 0x22c032800f008a) (w 0x154048808709ea 0x2f404a80530dae 0x2e006809b004a 0x3e04a80370155)))))) (q (q (q (q (w 0x1c00289bb19bd 0x1e02c800d0016 0x22c05484290041 0x15414c88d9012a) (w 0x84c1ef40038006 0x25405780b10116 0xbcc02a8053000e 0x94001801b000a)) (q (w 0xd2001c0bd0136 0x1a340308ea91986 0x1b4c2948d270046 0x2e00d84f300a6) (w 0x292006c0190005 0x21aa00cc8e3135a 0x18bc0154023804e 0x2c02e8021044a))) (q (q (w 0x238c05280190da6 0x18f400d8005002e 0x2e00680070046 0x230445f80471161) (w 0x32005c00d0016 0xfc0044019804e 0x13844e781fd0cea 0x14c021852b003a)) (q (w 0x4a004c01709e6 0x243e5872907be 0x5c178838711ae 0xc00d8005003e) (w 0x64003800b001a 0xa003c0bd0172 0x3c001c007002a 0x26002804f000f)))) (q (q (w 0x2b447180330021 0x2f402980030156 0x26c02a80070222 0x1400485730146) (w 0x244dd800719be 0x102001c4ab000a 0x1a2a003c003080e 0x225c17980071366)) (q (w 0xc0008003000a 0xc0498007806e 0x244d98d3c8013 0x40038003000a) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R Z1839 u52 52),Z2768⟩,⟨⟨Z288,Z4066,Z288,Z288⟩,Z1216,Z2050,(R u121 Z2979 121)⟩,⟨⟨(R u75 Z554 75),(R (R Z4153 u51 51) u63 63),(R u75 Z554 75),(R u75 Z554 75)⟩,Z1426,(R u101 Z2307 101),Z3437⟩,⟨Z785,Z1598,Z2465,Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,Z1870,Z2837⟩,⟨⟨Z402,Z4086,Z402,Z402⟩,Z1232,(R u121 Z2100 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z591,Z1496,Z2361,Z3617⟩,⟨Z812,Z1644,Z2541,Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u101 Z1935 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z478,(R Z4113 u63 63),Z478,Z478⟩,(R Z1314 u58 58),Z2167,Z3246⟩,⟨(R Z666 u69 69),Z1537,Z2379,Z3760⟩,⟨(R u21 (R u1 Z842 1) 21),Z1726,Z2621,(R Z3945 u27 27)⟩⟩,⟨⟨⟨Z181,Z4048,Z181,Z181⟩,(R u85 Z1166 85),(R u101 Z2000 101),Z2909⟩,⟨⟨Z506,(R Z4131 u43 43),Z506,Z506⟩,(R Z1389 u123 123),Z2241,Z3306⟩,⟨Z723,Z1553,Z2421,Z3868⟩,⟨Z929,Z1765,Z2683,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,Z1846,Z2793⟩,⟨⟨Z293,Z4070,Z293,Z293⟩,Z1220,Z2054,(R u60 (R u59 Z3062 59) 60)⟩,⟨⟨(R u75 Z558 75),(R Z4161 u63 63),(R u75 Z558 75),(R u75 Z558 75)⟩,Z1434,(R u101 Z2320 101),Z3509⟩,⟨Z789,(R Z1628 u64 64),Z2473,Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1040,(R u101 Z1891 101),Z2841⟩,⟨⟨(R u65 Z437 65),Z4096,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1268 121),Z2112,Z3193⟩,⟨(R u75 Z599 75),Z1511,Z2367,Z3653⟩,⟨Z816,Z1653,(R (R Z2567 u52 52) u58 58),Z3931⟩⟩,⟨⟨⟨Z158,Z4035,Z158,Z158⟩,(R u85 Z1106 85),(R u101 Z1939 101),Z2888⟩,⟨⟨Z492,(R Z4117 u51 51),Z492,Z492⟩,Z1331,(R u75 Z2203 75),(R Z3259 u123 123)⟩,⟨Z694,Z1541,Z2386,Z3776⟩,⟨(R u85 (R u65 Z875 65) 85),Z1752,Z2630,Z3950⟩⟩,⟨⟨⟨Z185,(R Z4052 u27 27),Z185,Z185⟩,(R u85 Z1171 85),Z2025,(R u121 Z2932 121)⟩,⟨⟨Z510,Z4135,Z510,Z510⟩,(R u60 Z1407 60),Z2251,(R Z3313 u124 124)⟩,⟨(R u75 Z756 75),Z1582,Z2427,Z3877⟩,⟨Z933,Z1798,Z2692,(R Z3974 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3998 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,Z1852,Z2797⟩,⟨⟨Z335,Z4074,Z335,Z335⟩,Z1224,Z2058,(R u121 Z3138 121)⟩,⟨Z565,(R u85 Z1475 85),Z2341,Z3524⟩,⟨Z793,Z1633,Z2482,Z3919⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4022,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1061 85),(R u101 Z1896 101),Z2851⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z4104 u43 43),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u121 Z1280 121),(R (R Z2141 u41 41) u58 58),Z3206⟩,⟨Z621,Z1516,Z2371,Z3668⟩,⟨Z820,Z1657,Z2579,Z3935⟩⟩,⟨⟨⟨Z173,Z4039,Z173,Z173⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z2897⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,Z1338,Z2223,Z3292⟩,⟨Z707,Z1545,Z2412,Z3783⟩,⟨Z921,Z1756,(R Z2644 u123 123),Z3957⟩⟩,⟨⟨⟨Z189,(R Z4056 u27 27),Z189,Z189⟩,Z1197,Z2031,(R u121 Z2940 121)⟩,⟨⟨(R u75 Z542 75),(R Z4140 u63 63),(R u75 Z542 75),(R u75 Z542 75)⟩,Z1411,Z2258,Z3331⟩,⟨Z777,Z1586,Z2434,Z3896⟩,⟨Z967,Z1808,(R Z2698 u124 124),(R Z3980 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4003 u51 51),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1030,Z1866,Z2802⟩,⟨⟨(R Z352 u69 69),Z4080,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1228,Z2062,Z3155⟩,⟨(R Z586 u11 11),(R u85 Z1487 85),Z2348,Z3569⟩,⟨Z797,Z1638,Z2486,Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),Z1905,Z2856⟩,⟨⟨Z471,Z4108,Z471,Z471⟩,Z1300,Z2161,Z3210⟩,⟨Z651,Z1530,Z2375,Z3713⟩,⟨Z824,(R u101 (R u65 Z1698 65) 101),Z2590,Z3940⟩⟩,⟨⟨⟨Z177,(R Z4043 u51 51),Z177,Z177⟩,(R u85 Z1156 85),(R u101 Z1995 101),Z2905⟩,⟨⟨Z502,(R (R Z4126 u43 43) u51 51),Z502,Z502⟩,(R u75 Z1375 75),(R u60 Z2237 60),Z3299⟩,⟨Z719,Z1549,Z2416,Z3830⟩,⟨Z925,Z1760,Z2676,Z3963⟩⟩,⟨⟨⟨Z284,(R Z4060 u27 27),Z284,Z284⟩,Z1202,Z2045,(R u121 Z2944 121)⟩,⟨⟨(R u75 Z546 75),(R Z4148 u51 51),(R u75 Z546 75),(R u75 Z546 75)⟩,Z1421,Z2267,Z3395⟩,⟨Z781,Z1592,(R Z2460 u64 64),(R Z3902 u27 27)⟩,⟨Z971,Z1814,(R u101 (R u85 Z2745 85) 101),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,(R Z1843 u52 52),Z2790⟩,⟨⟨Z290,Z4067,Z290,Z290⟩,Z1217,Z2051,(R u121 Z2980 121)⟩,⟨⟨(R u75 Z555 75),Z4155,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1428,(R u101 Z2310 101),Z3439⟩,⟨Z786,Z1599,Z2468,(R Z3908 u43 43)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,(R u37 (R Z1888 u5 5) 37),Z2838⟩,⟨⟨Z404,Z4088,Z404,Z404⟩,Z1233,(R u121 Z2102 121),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u75 Z592 75),Z1500,Z2362,Z3619⟩,⟨Z813,Z1646,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3928⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1936 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z488,(R Z4114 u43 43),Z488,Z488⟩,Z1319,Z2168,Z3253⟩,⟨(R Z670 u69 69),Z1538,Z2380,Z3761⟩,⟨(R u85 (R u65 Z862 65) 85),Z1749,Z2624,Z3946⟩⟩,⟨⟨⟨Z182,(R Z4049 u63 63),Z182,Z182⟩,(R u85 Z1167 85),Z2009,Z2910⟩,⟨⟨Z507,(R (R Z4132 u43 43) u63 63),Z507,Z507⟩,Z1394,(R u60 Z2242 60),Z3310⟩,⟨Z724,Z1556,Z2424,Z3874⟩,⟨Z930,(R (R Z1791 u43 43) u51 51),Z2685,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1011 u52 52),Z1848,Z2794⟩,⟨⟨(R Z296 u69 69),Z4071,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,Z2055,(R (R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u75 Z559 75),Z4163,(R u75 Z559 75),(R u75 Z559 75)⟩,Z1437,Z2325,Z3510⟩,⟨Z790,(R Z1629 u64 64),Z2474,Z3916⟩⟩,⟨⟨⟨Z87,(R Z4018 u27 27),Z87,Z87⟩,Z1041,(R u101 Z1892 101),Z2842⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),Z2117,Z3200⟩,⟨(R u75 Z600 75),Z1512,Z2368,Z3654⟩,⟨Z817,Z1654,Z2568,Z3932⟩⟩,⟨⟨⟨Z159,Z4036,Z159,Z159⟩,(R u85 Z1107 85),(R u101 Z1940 101),Z2889⟩,⟨⟨Z495,Z4118,Z495,Z495⟩,Z1335,(R u75 Z2205 75),(R Z3260 u123 123)⟩,⟨Z698,Z1542,Z2391,Z3778⟩,⟨Z883,Z1753,Z2639,(R Z3951 u43 43)⟩⟩,⟨⟨⟨Z186,(R Z4053 u27 27),Z186,Z186⟩,Z1180,Z2028,(R u121 Z2933 121)⟩,⟨⟨Z511,Z4136,Z511,Z511⟩,Z1408,Z2253,(R Z3316 u124 124)⟩,⟨(R u75 Z757 75),Z1583,Z2428,Z3878⟩,⟨Z934,Z1799,(R Z2694 u124 124),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,Z1854,Z2798⟩,⟨⟨Z336,Z4075,Z336,Z336⟩,Z1225,Z2059,(R u121 Z3143 121)⟩,⟨Z577,(R u85 Z1478 85),Z2342,Z3564⟩,⟨Z794,Z1634,Z2483,Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u101 Z1898 101),Z2852⟩,⟨⟨(R u65 Z449 65),Z4105,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1282,(R Z2143 u58 58),Z3207⟩,⟨Z622,Z1519,Z2372,Z3708⟩,⟨Z821,Z1658,Z2583,Z3936⟩⟩,⟨⟨⟨Z174,(R Z4040 u43 43),Z174,Z174⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z2900⟩,⟨⟨Z499,(R Z4123 u63 63),Z499,Z499⟩,Z1339,Z2234,Z3293⟩,⟨Z710,Z1546,Z2413,Z3827⟩,⟨Z922,Z1757,(R Z2645 u123 123),Z3959⟩⟩,⟨⟨⟨Z190,(R Z4057 u27 27),Z190,Z190⟩,Z1199,Z2042,(R u121 Z2941 121)⟩,⟨⟨(R u75 Z543 75),(R Z4141 u51 51),(R u75 Z543 75),(R u75 Z543 75)⟩,(R u60 Z1412 60),Z2260,Z3333⟩,⟨Z778,Z1587,Z2435,Z3897⟩,⟨Z968,Z1810,(R Z2699 u124 124),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4004 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1033,Z1867,Z2803⟩,⟨⟨Z379,Z4082,Z379,Z379⟩,Z1229,Z2063,Z3158⟩,⟨(R Z587 u11 11),(R u85 Z1488 85),Z2356,Z3570⟩,⟨Z805,Z1640,Z2487,(R Z3924 u27 27)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4027 u51 51),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),(R u101 Z1932 101),Z2858⟩,⟨⟨Z472,Z4109,Z472,Z472⟩,(R (R Z1310 u25 25) u58 58),Z2164,Z3239⟩,⟨Z654,Z1532,Z2376,Z3715⟩,⟨Z825,(R u101 (R u65 Z1703 65) 101),Z2591,Z3942⟩⟩,⟨⟨⟨Z178,Z4044,Z178,Z178⟩,(R u85 Z1157 85),(R u101 Z1996 101),Z2906⟩,⟨⟨Z503,(R Z4127 u43 43),Z503,Z503⟩,(R u75 Z1379 75),Z2238,Z3300⟩,⟨Z720,Z1550,Z2417,Z3832⟩,⟨Z926,Z1761,Z2677,Z3964⟩⟩,⟨⟨⟨Z285,(R Z4061 u27 27),Z285,Z285⟩,Z1213,Z2046,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u75 Z547 75),(R Z4149 u51 51),(R u75 Z547 75),(R u75 Z547 75)⟩,Z1422,(R Z2273 u124 124),Z3433⟩,⟨Z782,Z1595,(R Z2461 u64 64),Z3903⟩,⟨Z972,Z1815,(R u101 (R u85 Z2746 85) 101),(R Z3985 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,(R Z1844 u52 52),Z2791⟩,⟨⟨Z291,Z4068,Z291,Z291⟩,Z1218,Z2052,(R u121 Z2981 121)⟩,⟨⟨(R u75 Z556 75),Z4159,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1431,(R u101 Z2311 101),Z3456⟩,⟨Z787,Z1600,Z2470,Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4015 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,(R u101 Z1889 101),Z2839⟩,⟨⟨Z405,(R Z4090 u51 51),Z405,Z405⟩,Z1234,(R u121 Z2106 121),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u75 Z596 75),Z1501,Z2365,Z3620⟩,⟨Z814,Z1647,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3929⟩⟩,⟨⟨⟨Z149,(R Z4033 u63 63),Z149,Z149⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z489,Z4115,Z489,Z489⟩,Z1325,Z2169,Z3257⟩,⟨Z671,Z1539,Z2381,Z3763⟩,⟨(R u85 (R u65 Z868 65) 85),Z1750,Z2626,Z3948⟩⟩,⟨⟨⟨Z183,(R Z4050 u27 27),Z183,Z183⟩,(R u85 Z1168 85),Z2011,Z2911⟩,⟨⟨Z508,Z4133,Z508,Z508⟩,Z1405,(R u60 Z2243 60),(R Z3311 u124 124)⟩,⟨(R u75 Z751 75),Z1561,Z2425,Z3875⟩,⟨Z931,Z1796,Z2686,(R Z3971 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1014 u52 52),Z1849,Z2795⟩,⟨⟨(R Z297 u69 69),(R Z4072 u51 51),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1222,Z2056,(R u121 Z3132 121)⟩,⟨⟨(R u75 Z560 75),(R Z4164 u63 63),(R u75 Z560 75),(R u75 Z560 75)⟩,(R Z1442 u124 124),Z2329,Z3519⟩,⟨Z791,(R Z1631 u64 64),Z2475,(R Z3917 u63 63)⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z2849⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z4102 u63 63),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u121 Z1274 121),(R (R Z2138 u41 41) u58 58),Z3201⟩,⟨Z608,Z1513,Z2369,Z3656⟩,⟨Z818,Z1655,Z2573,(R Z3933 u51 51)⟩⟩,⟨⟨⟨Z160,Z4037,Z160,Z160⟩,(R u85 Z1108 85),(R u101 Z1941 101),Z2892⟩,⟨⟨Z496,Z4119,Z496,Z496⟩,Z1336,(R u75 Z2214 75),(R Z3262 u123 123)⟩,⟨Z700,Z1543,Z2409,Z3780⟩,⟨Z898,Z1754,(R Z2641 u123 123),Z3952⟩⟩,⟨⟨⟨Z187,(R Z4054 u27 27),Z187,Z187⟩,Z1182,Z2029,(R u121 Z2934 121)⟩,⟨⟨(R u75 Z539 75),Z4137,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u60 Z1409 60),Z2254,Z3321⟩,⟨(R u75 Z761 75),Z1584,Z2430,Z3879⟩,⟨Z936,Z1800,(R Z2695 u124 124),Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,Z1859,Z2799⟩,⟨⟨Z346,Z4077,Z346,Z346⟩,Z1226,Z2060,(R u121 Z3144 121)⟩,⟨Z579,(R u85 Z1481 85),Z2343,Z3566⟩,⟨Z795,Z1635,Z2484,Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u43 43),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u101 Z1901 101),Z2853⟩,⟨⟨Z459,Z4106,Z459,Z459⟩,Z1288,Z2154,Z3208⟩,⟨Z647,Z1527,Z2373,Z3710⟩,⟨Z822,(R u37 (R u1 Z1672 1) 37),Z2588,Z3938⟩⟩,⟨⟨⟨Z175,Z4041,Z175,Z175⟩,Z1128,(R u101 Z1987 101),Z2901⟩,⟨⟨Z500,(R Z4124 u43 43),Z500,Z500⟩,Z1340,(R u60 Z2235 60),Z3294⟩,⟨Z713,Z1547,Z2414,Z3828⟩,⟨Z923,Z1758,(R Z2646 u123 123),(R Z3960 u63 63)⟩⟩,⟨⟨⟨Z192,(R (R Z4058 u27 27) u51 51),Z192,Z192⟩,Z1200,Z2043,(R u121 Z2942 121)⟩,⟨⟨(R u75 Z544 75),Z4143,(R u75 Z544 75),(R u75 Z544 75)⟩,(R u60 Z1413 60),Z2262,Z3337⟩,⟨Z779,Z1588,(R Z2458 u64 64),Z3899⟩,⟨Z969,Z1811,(R u101 (R u85 Z2736 85) 101),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1034,Z1868,Z2804⟩,⟨⟨Z400,(R Z4083 u43 43),Z400,Z400⟩,Z1230,(R u121 Z2093 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z588 u11 11),(R u85 Z1490 85),Z2358,Z3615⟩,⟨Z807,Z1642,(R u121 Z2516 121),Z3925⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4028,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1069 85),(R u101 Z1933 101),Z2859⟩,⟨⟨Z474,Z4110,Z474,Z474⟩,(R (R Z1311 u25 25) u58 58),Z2165,Z3240⟩,⟨Z660,Z1533,Z2377,Z3756⟩,⟨Z827,(R u101 (R u65 Z1704 65) 101),Z2592,Z3943⟩⟩,⟨⟨⟨Z179,Z4045,Z179,Z179⟩,(R u85 Z1158 85),(R u101 Z1997 101),Z2907⟩,⟨⟨Z504,(R Z4128 u43 43),Z504,Z504⟩,(R u75 Z1381 75),(R u60 Z2239 60),Z3304⟩,⟨Z721,Z1551,Z2418,Z3854⟩,⟨Z927,Z1762,Z2679,(R Z3965 u27 27)⟩⟩,⟨⟨⟨Z286,(R Z4063 u27 27),Z286,Z286⟩,Z1214,Z2048,(R u121 Z2977 121)⟩,⟨⟨(R u75 Z548 75),(R Z4150 u51 51),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1423,(R Z2275 u124 124),Z3434⟩,⟨Z783,Z1596,Z2462,Z3905⟩,⟨Z979,Z1817,Z2753,(R Z3986 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,Z988,Z1845,Z2792⟩,⟨⟨Z292,(R Z4069 u43 43),Z292,Z292⟩,Z1219,Z2053,(R u121 Z2982 121)⟩,⟨⟨(R u75 Z557 75),(R Z4160 u63 63),(R u75 Z557 75),(R u75 Z557 75)⟩,Z1432,(R u101 Z2316 101),Z3500⟩,⟨Z788,Z1606,Z2472,(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4016 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1039,(R u101 Z1890 101),Z2840⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4094,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u121 Z1265 121),(R u121 Z2109 121),Z3192⟩,⟨(R u75 Z598 75),Z1504,Z2366,Z3645⟩,⟨Z815,Z1648,(R (R (R Z2565 u49 49) u52 52) u58 58),(R Z3930 u43 43)⟩⟩,⟨⟨⟨Z155,(R Z4034 u27 27),Z155,Z155⟩,(R u85 Z1104 85),(R u101 Z1938 101),Z2886⟩,⟨⟨Z491,Z4116,Z491,Z491⟩,Z1326,Z2201,(R Z3258 u123 123)⟩,⟨Z691,Z1540,Z2382,Z3764⟩,⟨(R u85 (R u65 Z873 65) 85),Z1751,Z2627,Z3949⟩⟩,⟨⟨⟨Z184,(R Z4051 u27 27),Z184,Z184⟩,(R u85 Z1170 85),Z2019,(R u121 Z2931 121)⟩,⟨⟨Z509,(R Z4134 u51 51),Z509,Z509⟩,Z1406,Z2250,(R Z3312 u124 124)⟩,⟨Z754,Z1580,Z2426,Z3876⟩,⟨Z932,Z1797,Z2689,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3997 u43 43),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1015 u52 52),Z1851,Z2796⟩,⟨⟨Z334,Z4073,Z334,Z334⟩,Z1223,Z2057,(R u121 Z3137 121)⟩,⟨⟨(R u75 Z564 75),(R Z4167 u63 63),(R u75 Z564 75),(R u75 Z564 75)⟩,(R Z1445 u124 124),Z2332,Z3521⟩,⟨Z792,(R Z1632 u64 64),Z2477,Z3918⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4021,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u101 Z1895 101),Z2850⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4103,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u121 Z1277 121),(R (R Z2140 u41 41) u58 58),Z3205⟩,⟨Z617,Z1515,Z2370,Z3665⟩,⟨Z819,Z1656,Z2574,Z3934⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,(R u85 Z1109 85),Z1957,Z2895⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,Z1337,(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨Z703,Z1544,Z2411,Z3782⟩,⟨Z920,Z1755,(R Z2642 u123 123),(R Z3954 u51 51)⟩⟩,⟨⟨⟨Z188,(R (R Z4055 u27 27) u43 43),Z188,Z188⟩,Z1187,Z2030,(R u121 Z2939 121)⟩,⟨⟨(R u75 Z541 75),Z4139,(R u75 Z541 75),(R u75 Z541 75)⟩,(R u60 Z1410 60),Z2256,Z3322⟩,⟨Z774,Z1585,Z2432,Z3895⟩,⟨(R (R Z962 u27 27) u51 51),Z1801,(R Z2697 u124 124),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1028,Z1865,Z2801⟩,⟨⟨(R Z348 u69 69),(R Z4078 u63 63),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1227,Z2061,(R u121 Z3150 121)⟩,⟨Z582,(R u85 Z1482 85),Z2345,Z3568⟩,⟨Z796,Z1636,Z2485,Z3922⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4025,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),Z2855⟩,⟨⟨Z463,(R Z4107 u51 51),Z463,Z463⟩,Z1299,Z2156,Z3209⟩,⟨Z648,Z1529,Z2374,Z3712⟩,⟨Z823,(R u101 (R u65 Z1692 65) 101),Z2589,(R Z3939 u63 63)⟩⟩,⟨⟨⟨Z176,Z4042,Z176,Z176⟩,(R u21 Z1140 21),(R u101 Z1988 101),Z2903⟩,⟨⟨Z501,(R Z4125 u43 43),Z501,Z501⟩,(R u75 Z1373 75),Z2236,Z3298⟩,⟨Z718,Z1548,Z2415,Z3829⟩,⟨Z924,Z1759,Z2674,Z3962⟩⟩,⟨⟨⟨Z193,(R Z4059 u27 27),Z193,Z193⟩,Z1201,Z2044,(R u121 Z2943 121)⟩,⟨⟨(R u75 Z545 75),(R Z4147 u63 63),(R u75 Z545 75),(R u75 Z545 75)⟩,(R u60 Z1414 60),Z2264,Z3339⟩,⟨Z780,Z1589,(R Z2459 u64 64),Z3901⟩,⟨Z970,Z1813,(R u101 (R u85 Z2742 85) 101),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1035,Z1869,Z2806⟩,⟨⟨Z401,(R Z4084 u43 43),Z401,Z401⟩,Z1231,(R u121 Z2096 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z590 u11 11),(R u85 Z1493 85),Z2359,Z3616⟩,⟨Z809,Z1643,Z2537,Z3926⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4029,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z475,Z4112,Z475,Z475⟩,(R (R Z1312 u25 25) u58 58),Z2166,Z3245⟩,⟨(R Z665 u69 69),Z1536,Z2378,Z3759⟩,⟨Z830,Z1712,Z2593,Z3944⟩⟩,⟨⟨⟨Z180,Z4046,Z180,Z180⟩,(R u85 Z1159 85),(R u101 Z1998 101),Z2908⟩,⟨⟨Z505,(R Z4129 u43 43),Z505,Z505⟩,(R u75 Z1384 75),(R u60 Z2240 60),Z3305⟩,⟨Z722,Z1552,Z2420,Z3861⟩,⟨Z928,Z1763,Z2680,Z3966⟩⟩,⟨⟨⟨Z287,(R (R Z4064 u27 27) u63 63),Z287,Z287⟩,Z1215,Z2049,(R u121 Z2978 121)⟩,⟨⟨(R u75 Z550 75),(R Z4152 u51 51),(R u75 Z550 75),(R u75 Z550 75)⟩,Z1425,(R u101 Z2304 101),Z3436⟩,⟨Z784,Z1597,Z2463,Z3906⟩,⟨Z980,Z1818,Z2764,Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
