import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2530986 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342749209) (lf 1015908) (lf 35736342749209) (lf 35736342749209)) (lf 140200551768223) (lf 1585320401457348688)) (node (node (lf 110510650499207) (lf 109961363914776) (lf 110510650499207) (lf 110510650499207)) (lf 127005875314855) (lf 12101424440460528091144) (lf 68727060930661)) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 62127843434569) (lf 69826438225983)) (node (node (lf 7969714099905612644488) (lf 117660629778496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 1008925627905540248) (lf 3522857))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 88521357631633) (lf 16107110512) (lf 88521357631633) (lf 88521357631633)) (lf 141300197695649) (lf 59930430971941)) (node (node (lf 7379454317793767399558) (lf 105563585773596) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 101716705222823) (lf 12175328519692063703106) (lf 110621361574202983892762670)) (node (node (lf 10537312389) (lf 11274715176) (lf 10537312389) (lf 10537312389)) (lf 1450033) (lf 123709085573265) (lf 141304291655872)) (node (node (lf 120407194820755) (lf 819267) (lf 120407194820755) (lf 120407194820755)) (lf 12685107355) (lf 15101305051) (lf 3522871))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (lf 123705863905425) (lf 11953940561512599404548) (lf 1908841)) (node (node (lf 112711552966797) (lf 100066161770526) (lf 112711552966797) (lf 112711552966797)) (lf 1433773) (lf 6241755205) (lf 13577312605488510795824)) (node (node (lf 118207768879251) (lf 12214255668) (lf 118207768879251) (lf 118207768879251)) (lf 91882494582086001678942224) (lf 8855446076609772716176) (lf 3178761)) (node (node (lf 8117288054694580748428) (lf 117661166649416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557073053) (lf 53332689936415) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 126453501706256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 55528894341157) (lf 113812943986823) (lf 66528037642281)) (node (node (lf 82209907356971112272592904) (lf 11275624488) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4094009357) (lf 6375989319) (lf 991319)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (lf 132503030800529) (lf 122609976533143) (lf 3277083)) (node (node (lf 122606352326811) (lf 14362280022) (lf 122606352326811) (lf 122606352326811)) (lf 96114251522628260181950494) (lf 140202833862863) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (node (lf 53330676293663) (lf 131956831289446) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779502624) (lf 1585320401457250336)) (node (node (lf 84122371432581) (lf 126454038577176) (lf 84122371432581) (lf 84122371432581)) (lf 6715398561535624495238) (lf 114912455614661) (lf 68726792429645)) (node (node (lf 15944596496389) (lf 15436374118) (lf 15944596496389) (lf 15944596496389)) (lf 7449468943) (lf 62127843418185) (lf 140203773386943)) (node (node (lf 7969822190145161560200) (lf 12885778496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552431766) (lf 14832853147) (lf 3260715))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910169) (lf 17046683768) (lf 106113677910169) (lf 106113677910169)) (lf 9445602264933595480224) (lf 1603338648727093284)) (node (node (lf 42333143965709) (lf 117658213859356) (lf 42333143965709) (lf 42333143965709)) (lf 128105521225897) (lf 1925325) (lf 140203907735759)) (node (node (lf 30238247673875) (lf 13087604776) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622097) (lf 114912724066449) (lf 3195139)) (node (node (lf 981886983818403986) (lf 876611) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 15101304989) (lf 3375425))) (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 8264866511433774596240) (lf 13758931077) (lf 57731273498665)) (node (node (lf 43432789794823) (lf 109961766567966) (lf 43432789794823) (lf 43432789794823)) (lf 1433763) (lf 14027432133) (lf 141303419363537)) (node (node (lf 100615582834823) (lf 13422362676) (lf 100615582834823) (lf 100615582834823)) (lf 132503030849705) (lf 14564237461) (lf 3457297)) (node (node (lf 8117414157133615890572) (lf 13422649416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105565801250972) (lf 69825364451359) (lf 3490121))) (node (node (node (lf 40133852209159) (lf 9664692240) (lf 40133852209159) (lf 40133852209159)) (lf 95119098552453) (lf 127008023109831) (lf 132506789404841)) (node (node (lf 6493974569610265067656) (lf 12215148598) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 14027448519) (lf 1040439)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8855234388183685070992) (lf 999917878962077846) (lf 3408159)) (node (node (lf 122606218076303) (lf 126458870415456) (lf 122606218076303) (lf 122606218076303)) (lf 106115691372719) (lf 122610245099679) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 35736342732817) (lf 16107044971) (lf 35736342732817) (lf 35736342732817)) (lf 1441187619047604256) (lf 141302345474209)) (node (node (lf 110511187370117) (lf 10201563160) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 7969930299079227113608) (lf 131957302050988)) (node (node (lf 10182728842672787832836) (lf 16107044899) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040468655) (lf 53331750363153) (lf 1153061708313116862)) (node (node (lf 10404369013426366930962) (lf 12885917760) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101717107875993) (lf 68725987057755) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (lf 123708011454623) (lf 565315) (lf 131407277777063)) (node (node (lf 95117487743109) (lf 15771861020) (lf 95117487743109) (lf 95117487743109)) (lf 8560081976655523119240) (lf 1794243) (lf 8855513644349823500462)) (node (node (lf 47830836387863) (lf 11275108392) (lf 47830836387863) (lf 47830836387863)) (lf 62125695672361) (lf 132506252353737) (lf 3293443)) (node (node (lf 33537050976269) (lf 16107044931) (lf 33537050976269) (lf 33537050976269)) (lf 35738221977629) (lf 1826911) (lf 3506497))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 303139) (lf 56630151028807) (lf 57731273269289)) (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 1925307) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 118208171532435) (lf 15435874356) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766697) (lf 120960776175764) (lf 3277079)) (node (node (lf 52231030431767) (lf 13422788680) (lf 52231030431767) (lf 52231030431767)) (lf 69823350956091) (lf 69825364353055) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 10200834072) (lf 40133852209157) (lf 40133852209157)) (lf 94569074278532) (lf 8486430125394151096454) (lf 128108541313192)) (node (node (lf 7674638256168252850312) (lf 1597475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 14966972615) (lf 25233924200)) (node (node (lf 1261025489527685128) (lf 15772074038) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 169328817643540) (lf 14564384921) (lf 3309861)) (node (node (lf 8191210140627843104910) (lf 15033368672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200686117039) (lf 140202699579551) (lf 3473761)))) (node (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 53328528744465) (lf 1015915) (lf 53328528744465) (lf 53328528744465)) (lf 141300197744801) (lf 9445746397716005126304)) (node (node (lf 110512261177481) (lf 10940022812) (lf 110512261177481) (lf 110512261177481)) (lf 10920940892388331929608) (lf 8560262142083443753096) (lf 62129856897103)) (node (node (lf 10537312403) (lf 1015843) (lf 10537312403) (lf 10537312403)) (lf 12819226767) (lf 123709085573321) (lf 141304358772929)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 101717040758936) (lf 68725987057693) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (lf 106113677893777) (lf 1613893) (lf 130857454854310)) (node (node (lf 112711552868493) (lf 139648446742556) (lf 112711552868493) (lf 112711552868493)) (lf 385069) (lf 5436448837) (lf 62129722499121)) (node (node (lf 47830836371463) (lf 131952670539816) (lf 47830836371463) (lf 47830836371463)) (lf 62126769446953) (lf 8855446076609906966728) (lf 3457285)) (node (node (lf 103914654638235) (lf 1015875) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311901) (lf 53332690001999) (lf 3227973))) (node (node (node (lf 13355835527) (lf 109960827043856) (lf 13355835527) (lf 13355835527)) (lf 1351717) (lf 98531217785703672605851654) (lf 66527500738633)) (node (node (lf 1187857) (lf 10604183582) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 118209782210711) (lf 983092) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607917) (lf 1540282755446259734) (lf 3473689)) (node (node (lf 86441664369572614550798350) (lf 126458199326806) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356146207) (lf 123710025195679) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 100065759117336) (lf 40134926082057) (lf 40134926082057)) (lf 88859811120685952352403462) (lf 44535120453641) (lf 909419)) (node (node (lf 1812111379) (lf 13423108168) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 16040714383) (lf 208915598639164)) (node (node (lf 101715631349909) (lf 139650191573046) (lf 101715631349909) (lf 101715631349909)) (lf 1499191) (lf 15101272265) (lf 3408169)) (node (node (lf 18144022470673) (lf 876644) (lf 18144022470673) (lf 18144022470673)) (lf 140200551866527) (lf 1843297) (lf 3391845))))) (node (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 53328528793625) (lf 17046683748) (lf 53328528793625) (lf 53328528793625)) (lf 7084410014100092207262) (lf 12986944728738600452128)) (node (node (lf 92919001325703) (lf 117657945423896) (lf 92919001325703) (lf 92919001325703)) (lf 127004935774343) (lf 12101532526851584983048) (lf 62129722662957)) (node (node (lf 15944596496403) (lf 819235) (lf 15944596496403) (lf 15944596496403)) (lf 3154436111) (lf 62128917192783) (lf 1720444884026638398)) (node (node (lf 7969822190145161576596) (lf 123158187999296) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954168998) (lf 6376104027) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910173) (lf 16107143280) (lf 106113677910173) (lf 106113677910173)) (lf 7121298999747529801888) (lf 59930162274341)) (node (node (lf 7379454317793767399556) (lf 10469531676) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 128104984289447) (lf 1695949) (lf 140203907735783)) (node (node (lf 702645114753925252) (lf 100066832859176) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416622121) (lf 132505178595473) (lf 141303352131776)) (node (node (lf 120409073901723) (lf 1597540) (lf 120409073901723) (lf 120409073901723)) (lf 12819325083) (lf 123709890977949) (lf 3211583))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 123708011454617) (lf 13758963909) (lf 62129454243941)) (node (node (lf 918828892453707908) (lf 105563719991326) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417379) (lf 7315497029) (lf 13577312605488242360368)) (node (node (lf 87421443301511) (lf 12885426228) (lf 87421443301511) (lf 87421443301511)) (lf 91882494649641645491191824) (lf 14832836805) (lf 3244301)) (node (node (lf 8117414157133615939732) (lf 123158724870216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105565801365676) (lf 69825498701855) (lf 3408201))) (node (node (node (lf 1122313) (lf 15771762704) (lf 1122313) (lf 1122313)) (lf 55528894275589) (lf 127008023060679) (lf 62129453998121)) (node (node (lf 82209907429036952849072136) (lf 426019) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315365933) (lf 7449731143) (lf 991287)) (node (node (lf 18143619768341) (lf 13087719478) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607889) (lf 122060287959238) (lf 3490077)) (node (node (lf 122608365609119) (lf 14362312790) (lf 122608365609119) (lf 122608365609119)) (lf 106115691405495) (lf 123710025097375) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (node (lf 18143888220177) (lf 15436021862) (lf 18143888220177) (lf 18143888220177)) (lf 1441187619047702576) (lf 1585320401323032608)) (node (node (lf 92918464454789) (lf 15771828248) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707362447522) (lf 110514274869385) (lf 68726792429613)) (node (node (lf 29139004497941) (lf 1925155) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 62128917192781) (lf 140754603065566)) (node (node (lf 1269787) (lf 15772155968) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 14967070875) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954585) (lf 17046683772) (lf 123705863954585) (lf 123705863954585)) (lf 9445602264933327044768) (lf 13134568226422339960868)) (node (node (lf 9887797121270329483268) (lf 123155772080156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128105521160329) (lf 1695939) (lf 140203907735727)) (node (node (lf 47830433718291) (lf 109962437656616) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446959) (lf 132506252353741) (lf 3227907)) (node (node (lf 981886983952621714) (lf 1925187) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311931) (lf 123709890863261) (lf 3408193))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (lf 8265006124671624773776) (lf 918844288368394372) (lf 66528037642343)) (node (node (lf 9961593105863934074886) (lf 117658348077086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532079) (lf 14832771277) (lf 141303419363505)) (node (node (lf 118207768879239) (lf 14362001460) (lf 118207768879239) (lf 118207768879239)) (lf 106114751783057) (lf 1777813) (lf 3522833)) (node (node (lf 1302559) (lf 15772221512) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 69825364418639) (lf 3539273))) (node (node (node (lf 40134925950983) (lf 139647641436176) (lf 40134925950983) (lf 40134925950983)) (lf 94569275629730) (lf 118211393151111) (lf 128108608430249)) (node (node (lf 7674566190327676371080) (lf 12885426211) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906250925) (lf 14966989007) (lf 843863)) (node (node (lf 10330320810210796666888) (lf 12214632502) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538661720085) (lf 122060220711062) (lf 3522847)) (node (node (lf 122606218043535) (lf 15033262176) (lf 122606218043535) (lf 122606218043535)) (lf 106115691372703) (lf 140202699612319) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 16108052592) (lf 53328528777233) (lf 53328528777233)) (lf 1441187618913386528) (lf 9445746397716005191888)) (node (node (lf 110512261111941) (lf 139648178307096) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663433) (lf 8560226109437932765320) (lf 1080994218401956012)) (node (node (lf 10182836931262867980292) (lf 16107462768) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226791) (lf 62127843385361) (lf 140203706269886)) (node (node (lf 87421711769747) (lf 139650862661696) (lf 87421711769747) (lf 87421711769747)) (lf 106115288604825) (lf 53332555816989) (lf 3326257))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 88521223381137) (lf 581699) (lf 128108608413863)) (node (node (lf 112709673787525) (lf 131951865233436) (lf 112709673787525) (lf 112709673787525)) (lf 8560118005452542083208) (lf 1925339) (lf 9372022478413690945710)) (node (node (lf 30238247673863) (lf 126455112319016) (lf 30238247673863) (lf 30238247673863)) (lf 35737416605713) (lf 123709085524113) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 16107724912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 53332690034775) (lf 3522881))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 319523) (lf 56630687899719) (lf 66528037642341)) (node (node (lf 113810124972175) (lf 10604077086) (lf 113810124972175) (lf 113810124972175)) (lf 1053944579064430754) (lf 13758931085) (lf 9445818464107210014896)) (node (node (lf 118209782145171) (lf 876596) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 1761367) (lf 3375385)) (node (node (lf 86440483642843358226989070) (lf 139651399532616) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738356211759) (lf 105785658223678075989245982) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 10939990040) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 8486466154191170060422) (lf 131957033337000)) (node (node (lf 7674638256168252833928) (lf 1335363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 16040714439) (lf 68726792364093)) (node (node (lf 1261025489527668744) (lf 131953610063926) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 169328347742228) (lf 123709622509769) (lf 3211559)) (node (node (lf 8191210140627843072142) (lf 15033401440) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200686117023) (lf 140202699514015) (lf 3490145)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293657) (lf 1925244) (lf 53330676293657) (lf 53330676293657)) (lf 106115557171377) (lf 9445746397715736690848)) (node (node (lf 110512261243017) (lf 92369446043676) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331913224) (lf 647245) (lf 62129856897071)) (node (node (lf 86321931657349) (lf 1335420) (lf 86321931657349) (lf 86321931657349)) (lf 16040583343) (lf 132505178595529) (lf 141303419248833)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 105565532782744) (lf 68725718491165) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 123705863938193) (lf 55530505183301) (lf 127558852591782)) (node (node (lf 95118293049477) (lf 10940039198) (lf 95118293049477) (lf 95118293049477)) (lf 483373) (lf 6241787981) (lf 62129454063665)) (node (node (lf 84023517546408279781031942) (lf 11275272232) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62125695639569) (lf 8265082710607389065360) (lf 3514795)) (node (node (lf 103914386186381) (lf 1597564) (lf 103914386186381) (lf 103914386186381)) (lf 68723570810925) (lf 69825498701911) (lf 3293509))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 29140078370853) (lf 98531217821735768159698950) (lf 66527500738601)) (node (node (lf 44533509398541) (lf 10604216350) (lf 44533509398541) (lf 44533509398541)) (lf 7315267629) (lf 5436465223) (lf 9445818463007429755056)) (node (node (lf 118209782145159) (lf 1015860) (lf 118209782145159) (lf 118209782145159)) (lf 132503030833297) (lf 122610110881991) (lf 3490073)) (node (node (lf 86441664369572614550765582) (lf 14362173526) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823350956079) (lf 123710025162959) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 105563317338136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100617059377319) (lf 44535120437257) (lf 1941739)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 8781650092566125265038) (lf 1711436585126035516)) (node (node (lf 119307280490633) (lf 12885450816) (lf 119307280490633) (lf 119307280490633)) (lf 1396149973036613654) (lf 15101272217) (lf 3424553)) (node (node (lf 35736342749213) (lf 1925220) (lf 35736342749213) (lf 35736342749213)) (lf 105015642808479) (lf 53332690051153) (lf 3424613))))) (node (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 35736342749201) (lf 15435915366) (lf 35736342749201) (lf 35736342749201)) (lf 9371810785588751483038) (lf 1585320401457348640)) (node (node (lf 110511187370119) (lf 123155503644696) (lf 110511187370119) (lf 110511187370119)) (lf 127005875364007) (lf 12101532530700077023240) (lf 68727060930637)) (node (node (lf 29138736029715) (lf 1335396) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 53331750412305) (lf 141304358887647)) (node (node (lf 7969822186296669536392) (lf 12885721152) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954168982) (lf 1558297154291458074) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (lf 9445602264933595545776) (lf 1603340847951945796)) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (lf 101716168319113) (lf 1679555) (lf 132507192058063)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (lf 26941189333009) (lf 123709085556937) (lf 3162371)) (node (node (lf 837756402579759250) (lf 15435874371) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 14832853149) (lf 3277119))) (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (lf 123708011454609) (lf 112713432342661) (lf 66527500755045)) (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (lf 1532077) (lf 7315628109) (lf 13577312604388730732592)) (node (node (lf 100615985504407) (lf 548916) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 1810649) (lf 3326221)) (node (node (lf 8117414157133615939724) (lf 13422592072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105565801365660) (lf 69825364451415) (lf 3424585))) (node (node (node (lf 13745036271623) (lf 131951059927056) (lf 13745036271623) (lf 13745036271623)) (lf 88253503491431971867082756) (lf 118210990497927) (lf 66527500509225)) (node (node (lf 82209907429036952849055752) (lf 1335348) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686309) (lf 7449862223) (lf 1040487)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (lf 7084346957107568115856) (lf 122060287959190) (lf 3522845)) (node (node (lf 87421577519247) (lf 139652339056726) (lf 87421577519247) (lf 87421577519247)) (lf 106115691405471) (lf 140202833862815) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 15436054630) (lf 35736342732825) (lf 35736342732825)) (lf 1441187619047702560) (lf 123710025113761)) (node (node (lf 110510650499205) (lf 131951596797976) (lf 110510650499205) (lf 110510650499205)) (lf 8486285992611741450374) (lf 114912455598217) (lf 110016382146554406048989228)) (node (node (lf 29138736029701) (lf 1335403) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 53331750395921) (lf 140754603065534)) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719529) (lf 122060556427418) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 106113677910161) (lf 9445602263833815416992) (lf 1892455)) (node (node (lf 9887797121271134789636) (lf 10469802012) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 6789194545579406164104) (lf 1794255) (lf 140203773452495)) (node (node (lf 17044108140551) (lf 117659019165736) (lf 17044108140551) (lf 17044108140551)) (lf 35737416605737) (lf 123709085556881) (lf 3252619)) (node (node (lf 1286173) (lf 1597547) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 14832738461) (lf 3440961))) (node (node (node (lf 9597689991) (lf 92368640737296) (lf 9597689991) (lf 9597689991)) (lf 8265006124671624741008) (lf 1630279) (lf 66527500755017)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 1925295) (lf 15906513101) (lf 141303419347177)) (node (node (lf 118209782161559) (lf 15033172020) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607919) (lf 1810629) (lf 3178773)) (node (node (lf 17044242358287) (lf 131954818023496) (lf 17044242358287) (lf 17044242358287)) (lf 35738356244535) (lf 52232641437727) (lf 3162443))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 774711505958748292) (lf 127008023044231) (lf 132506789159081)) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992677) (lf 16040730831) (lf 843831)) (node (node (lf 1261025489527685140) (lf 126456051843126) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136010772) (lf 15101272279) (lf 3178789)) (node (node (lf 7010483411371519295630) (lf 15772418144) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200686117047) (lf 140202699579599) (lf 3408225)))) (node (node (node (node (lf 873787397950718084) (lf 3457393) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53330676293661) (lf 983147) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744829) (lf 8302034753247350751392)) (node (node (lf 92919001391241) (lf 86871887822876) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331929636) (lf 8560262138234951729288) (lf 130307833036972)) (node (node (lf 86321931657363) (lf 983075) (lf 86321931657363) (lf 86321931657363)) (lf 11745419407) (lf 62128917192721) (lf 141304358904033)) (node (node (lf 102815008792731) (lf 13422362691) (lf 102815008792731) (lf 102815008792731)) (lf 105565532897448) (lf 68725718605853) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 106113677893785) (lf 1614019) (lf 131407143297191)) (node (node (lf 95118293082253) (lf 10469965852) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123400) (lf 1053962173398220994) (lf 1974385)) (node (node (lf 47830433718279) (lf 11275165736) (lf 47830433718279) (lf 47830433718279)) (lf 62126769446957) (lf 132505178546321) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 983107) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221912093) (lf 69825498701915) (lf 3547567))) (node (node (node (lf 10134610055) (lf 9664225296) (lf 10134610055) (lf 10134610055)) (lf 1351843) (lf 47833655336967) (lf 62129454227529)) (node (node (lf 96217938911367) (lf 15771877406) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 15906480269) (lf 8892402629997261095088)) (node (node (lf 100615985488007) (lf 1925172) (lf 100615985488007) (lf 100615985488007)) (lf 132503030833321) (lf 52232641372183) (lf 3408153)) (node (node (lf 86441664234464075638292494) (lf 123159664394326) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35738356211743) (lf 123710025195735) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 92369177608216) (lf 40133852274697) (lf 40133852274697)) (lf 30239724216359) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 1204243) (lf 1597603) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 13893165199) (lf 208915598770268)) (node (node (lf 88520954929301) (lf 12214796342) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136010772) (lf 123709622509721) (lf 3227943)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 9371954918371161129118) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293649) (lf 17046683755) (lf 53330676293649) (lf 53330676293649)) (lf 141300197728441) (lf 9445746396616225063072)) (node (node (lf 7379454313395251101828) (lf 10469408796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716168335525) (lf 745549) (lf 69826572574799)) (node (node (lf 10537345173) (lf 17046683683) (lf 10537345173) (lf 10537345173)) (lf 16040452239) (lf 114912858284177) (lf 141304291786976)) (node (node (lf 120409073885339) (lf 15033172035) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 12839366271999406604316) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454621) (lf 55530236715013) (lf 1071984270166769830)) (node (node (lf 112710479093893) (lf 92369580261406) (lf 112710479093893) (lf 112710479093893)) (lf 876591) (lf 7315529805) (lf 13577312605488510992464)) (node (node (lf 87421443301523) (lf 11275305000) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446929) (lf 8855378520966094717072) (lf 3547567)) (node (node (lf 121508719730843) (lf 17046683715) (lf 121508719730843) (lf 121508719730843)) (lf 68723570810909) (lf 53332690001951) (lf 3342661))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (lf 29139809902597) (lf 118211393167559) (lf 57731139051561)) (node (node (lf 44532435656713) (lf 139648580960286) (lf 44532435656713) (lf 44532435656713)) (lf 4094009381) (lf 6376005711) (lf 1040505)) (node (node (lf 6715326495144419672198) (lf 17046683700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751733905) (lf 122610110881943) (lf 3522841)) (node (node (lf 88521357615255) (lf 15772336214) (lf 88521357615255) (lf 88521357615255)) (lf 69823350956063) (lf 140202833862871) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 10201096216) (lf 84122371432583) (lf 84122371432583)) (lf 127005338443943) (lf 57729796874249) (lf 1958123)) (node (node (lf 10403111059) (lf 14362632278) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 1712209) (lf 1711436585126035516)) (node (node (lf 119309428007061) (lf 13087801408) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 14564270233) (lf 3457321)) (node (node (lf 53328528793629) (lf 16107044964) (lf 53328528793629) (lf 53328528793629)) (lf 140200551833775) (lf 53332690051105) (lf 3457381))))) (node (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (node (lf 53328528793617) (lf 15772467302) (lf 53328528793617) (lf 53328528793617)) (lf 1581121) (lf 12986944728738600452128)) (node (node (lf 110512261111943) (lf 10201366552) (lf 110512261111943) (lf 110512261111943)) (lf 127005875298439) (lf 12101532530700077006856) (lf 68727060930605)) (node (node (lf 29139004465171) (lf 15435874339) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 53331750395977) (lf 141304358756543)) (node (node (lf 7969822190145161576584) (lf 126456722931776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167352037526) (lf 14967087323) (lf 3244331))) (node (node (node (lf 78582687194285503361908741) (lf 3506553) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88521357598865) (lf 1015928) (lf 88521357598865) (lf 88521357598865)) (lf 9445602264933595545760) (lf 1603340847951945764)) (node (node (lf 15944059559941) (lf 109961632350236) (lf 15944059559941) (lf 15944059559941)) (lf 128105521160357) (lf 1794253) (lf 132507192058031)) (node (node (lf 17044108140563) (lf 11274838056) (lf 17044108140563) (lf 17044108140563)) (lf 62125695688745) (lf 132505178579145) (lf 3187075)) (node (node (lf 981886983952629915) (lf 15436636262) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 15101305037) (lf 3350935))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (lf 7084274890716363292816) (lf 13490495621) (lf 57731273498697)) (node (node (lf 25840603766799) (lf 13087522846) (lf 25840603766799) (lf 25840603766799)) (lf 1925293) (lf 7315496973) (lf 141303419363565)) (node (node (lf 118208171548823) (lf 1597492) (lf 118208171548823) (lf 118208171548823)) (lf 97318524493969) (lf 1777861) (lf 3162383)) (node (node (lf 8117414155484147122316) (lf 126457259802696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916332482716) (lf 52232909938719) (lf 3457353))) (node (node (node (lf 22541666164743) (lf 9664659472) (lf 22541666164743) (lf 22541666164743)) (lf 88255274378863047984037892) (lf 127007083520135) (lf 132506789404873)) (node (node (lf 97316511015053) (lf 12214255651) (lf 97316511015053) (lf 97316511015053)) (lf 12685025453) (lf 7449731087) (lf 1040471)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 8855301943827497320616) (lf 118761685827734) (lf 3359007)) (node (node (lf 105014032031887) (lf 15033204832) (lf 105014032031887) (lf 105014032031887)) (lf 140200686117051) (lf 140202699612375) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 139653412798566) (lf 53328528777241) (lf 53328528777241)) (lf 11806208975238779502624) (lf 123709890961617)) (node (node (lf 92919001325701) (lf 10201530392) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 132507057627309)) (node (node (lf 29139004465157) (lf 1925283) (lf 29139004465157) (lf 29139004465157)) (lf 11879702671) (lf 62128917192777) (lf 140754602934462)) (node (node (lf 50029859676187) (lf 12885884992) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719513) (lf 1810525) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (lf 123705863954577) (lf 1597507) (lf 131407277777095)) (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123428) (lf 1925327) (lf 140203773452463)) (node (node (lf 30238650343447) (lf 123156577386536) (lf 30238650343447) (lf 30238650343447)) (lf 26941055115281) (lf 132505178579089) (lf 3260675)) (node (node (lf 51129237069845) (lf 1925315) (lf 51129237069845) (lf 51129237069845)) (lf 35738221977645) (lf 1008927827197264028) (lf 3473729))) (node (node (node (lf 10134560903) (lf 9664102416) (lf 10134560903) (lf 10134560903)) (lf 1335331) (lf 47834058006599) (lf 66527500754985)) (node (node (lf 113809185431687) (lf 10604019742) (lf 113809185431687) (lf 113809185431687)) (lf 1532067) (lf 14027432077) (lf 141303419314353)) (node (node (lf 100615985488019) (lf 819252) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849681) (lf 14832672917) (lf 3277077)) (node (node (lf 34636696838159) (lf 13422755912) (lf 34636696838159) (lf 34636696838159)) (lf 35738356244511) (lf 69825364418591) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 86871619387416) (lf 22541666164741) (lf 22541666164741)) (lf 92370051022980) (lf 7896134315035445444742) (lf 131957033582760)) (node (node (lf 7674638256168252850316) (lf 548899) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 14027448463) (lf 712759)) (node (node (lf 1261021641035644936) (lf 12214689846) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 169328817643556) (lf 14564384969) (lf 3227941)) (node (node (lf 8191210140627843104918) (lf 131956428636256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691307167) (lf 122609976598687) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 35736342700049) (lf 1925240) (lf 35736342700049) (lf 35736342700049)) (lf 141300197744825) (lf 9445746397716005191840)) (node (node (lf 110511187435657) (lf 10469269532) (lf 110511187435657) (lf 110511187435657)) (lf 10920940888539839889416) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 10268876947) (lf 1335416) (lf 10268876947) (lf 10268876947)) (lf 16040452263) (lf 101553901283135817486237712) (lf 141304358904001)) (node (node (lf 120407194837147) (lf 13423370312) (lf 120407194837147) (lf 120407194837147)) (lf 105565532897432) (lf 68725987057741) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (lf 123705863938201) (lf 1630403) (lf 130857454854342)) (node (node (lf 112710479126669) (lf 10469998620) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034107016) (lf 1679437) (lf 62129722695729)) (node (node (lf 47832447000599) (lf 15771959336) (lf 47832447000599) (lf 47832447000599)) (lf 35737416572945) (lf 132506252353681) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 1597560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311917) (lf 53332690034719) (lf 3178821))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (lf 1368227) (lf 56629748359175) (lf 62129454227497)) (node (node (lf 927837191354310790) (lf 131951999451166) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288703013) (lf 8707854109071898083468) (lf 9445818464107209818288)) (node (node (lf 118208171532423) (lf 16107044916) (lf 118208171532423) (lf 118208171532423)) (lf 106114751766673) (lf 5839052823) (lf 3424537)) (node (node (lf 86441664369572614550798358) (lf 14362116182) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956087) (lf 140202833862875) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 10200973336) (lf 40134926016521) (lf 40134926016521)) (lf 30239321546759) (lf 1646665) (lf 893035)) (node (node (lf 1543675923) (lf 13422362659) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 14966972559) (lf 208915598770236)) (node (node (lf 84122774184073) (lf 12214829110) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674136010772) (lf 119311441666201) (lf 3326247)) (node (node (lf 18144022470681) (lf 15435874404) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866551) (lf 9371950412022486253726) (lf 3539297)))) (node (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 88521357631641) (lf 17047576702) (lf 88521357631641) (lf 88521357631641)) (lf 141300197695665) (lf 59930430971973)) (node (node (lf 7379454317793297612932) (lf 100066027552796) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 92919941079177) (lf 745551) (lf 69826572574767)) (node (node (lf 10268876933) (lf 17046986878) (lf 10268876933) (lf 10268876933)) (lf 8781505959783715618958) (lf 132506252353743) (lf 141304291786944)) (node (node (lf 102815008776339) (lf 15033983072) (lf 102815008776339) (lf 102815008776339)) (lf 4228358203) (lf 12839492372788972978204) (lf 3359031))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 106113677861009) (lf 11953832472922519257092) (lf 130857387475110)) (node (node (lf 112711552835717) (lf 10603626526) (lf 112711552835717) (lf 112711552835717)) (lf 10994736881380318609442) (lf 5436448781) (lf 13577312605488510992432)) (node (node (lf 100615582834835) (lf 139649252048936) (lf 100615582834835) (lf 100615582834835)) (lf 91880723694654925561987088) (lf 8855446076609906933904) (lf 3383707)) (node (node (lf 6936696433977169445004) (lf 17047249022) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187741) (lf 69825498701903) (lf 3227975))) (node (node (node (lf 13356032135) (lf 9664495632) (lf 13356032135) (lf 13356032135)) (lf 55528894308389) (lf 127007486189767) (lf 66528037642313)) (node (node (lf 44533509398537) (lf 11274616867) (lf 44533509398537) (lf 44533509398537)) (lf 7315234853) (lf 7449747535) (lf 991335)) (node (node (lf 7896026205551422750854) (lf 105565330604086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132504104607913) (lf 119311441649815) (lf 3244315)) (node (node (lf 88521357615247) (lf 131955757547606) (lf 88521357615247) (lf 88521357615247)) (lf 34638307647519) (lf 123710025162911) (lf 3408215))) (node (node (node (lf 92918464454791) (lf 13087473688) (lf 92918464454791) (lf 92918464454791)) (lf 100616656707719) (lf 12101532530700077023300) (lf 1941613)) (node (node (lf 84672462880915) (lf 15033172003) (lf 84672462880915) (lf 84672462880915)) (lf 4228259887) (lf 53331750412361) (lf 2089087)) (node (node (lf 6789122479188201341064) (lf 109964048269376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 123709622395033) (lf 3506473)) (node (node (lf 18144022437905) (lf 983140) (lf 18144022437905) (lf 18144022437905)) (lf 140200551833759) (lf 53332689952801) (lf 3506533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28b60fd83d50819 0x28be3ab88230fdd 0xfc41694a318c0a 0x20cc3fc43e787ce) (w 0x1cfc3ee85588ff3 0x28ce0b8873f8ea6 0x16f42ac4a358b7a 0x28e62f68562946f)) (q (w 0x1e7a51dc83f0fb9 0x28f63a9879f907e 0x1fb451fc8331061 0x1814521c6f51483) (w 0x7241d081aa948b 0x51c2b24a478382 0x292e41f883c9493 0x293609e81430029))) (q (q (w 0x293e2ed845d0ad1 0x28da528c10b06e1 0x8ac0c34a378262 0xf941f782d294a7) (w 0x295e114818694ab 0x1eaa52cc57d139d 0x20b43e74a5b9066 0x263c1c9893a94bb)) (q (w 0x298641f87ea94bf 0x185a41ec609107a 0x8c42f28a638e32 0x1e5e411879694cb) (w 0x2574533c5f10ac9 0x1b0a534c94b117e 0x15dc4ea4a6b8c96 0x15fc4e04a6d9386)))) (q (q (q (w 0x1c32536ca6d0aea 0xffc1c44a6f8d46 0x29ce1ff838494e3 0x29d6492839112bd) (w 0x29d41c783931245 0x21d41c6887a94eb 0x1f7253aca7510f2 0x1fd43f947dd94c2)) (q (w 0x1824530c7b10fe7 0x29e652d879494ef 0x159a1b6c36d0812 0x297c4474a7b88c6) (w 0x29fe2ef856494fb 0x279a540c4650ad1 0xd441694a838c8a 0x2a1e2218550950b))) (q (q (w 0x1d8a544c5310c39 0x1fa43ea473b8e76 0x1d8e15f84a10f16 0x2a2e33e86ab05a5) (w 0x10aa546c4650029 0x1e32547c22907e6 0xe223c6c2bf0e6a 0x28a2548c3eb04fe)) (q (w 0x17c45244a938dce 0x2a5e10f8180952b 0x104254cc11d1139 0x250254dc60914c2) (w 0x125a54ec9210722 0xb4a54fc4950992 0x20cc3ca4aa185ca 0x245c4db80149547))))) (q (q (q (q (w 0x2a961c88974936f 0x2782553c7f50f35 0x159a554c9cf0aee 0x4642a84aab88ca) (w 0x221a556c4430b5a 0x18f2557c88d0ca6 0x9ec1c44ab18502 0x2ad61fb82d29567)) (q (w 0x2a3255bca790825 0x90c4c04a8d886e 0x95c1594ab993aa 0x208c4104abb84aa) (w 0x15a255fc7ad157b 0x1e2c15f4ac18bbe 0x8ac2f2861a8f17 0x19ac14182b49587))) (q (q (w 0x2b1e1408386958b 0x52564c19b0b19 0x504463c8bb118e 0x232a565c1470296) (w 0x2b2c47e899b149a 0x2b2e2cc81b6949b 0x2b3612b838711d1 0x2702567c2f10da5)) (q (w 0x20d2568c46908be 0x2b4e1b887978f2e 0x16641de8ad58df2 0x20d256cc10b15af) (w 0x1e5c37c4adb9046 0x97c56fc37715bb 0x2b8e34086fc95c3 0x2a1a572c5990df1)))) (q (q (q (w 0x25c0c04ae78b5a 0x2bae109860695d3 0x20c2576c097030d 0x2bbe2068a5b94b6) (w 0x2bc63ca88330ef1 0x622579c79706dd 0x208c3d64af58236 0x2b741b74af78ef6)) (q (w 0x21ba56ec3bd0b32 0x208c3e24af98412 0x121457ec7ef15f7 0x1dc4214aff8c12) (w 0x1dee411877a9603 0x19fc37b4b039026 0x1cdc41886f8960b 0x2c2652086f8960f))) (q (q (w 0xecc1b74b0b8c16 0x1cdc41886f6961b 0x2c3e12f86289063 0xa52399c7350e65) (w 0x2c4632b873584be 0x18a2589ca410c15 0x109a58ac25f0cba 0x1a044b94b1787c6)) (q (w 0x2bbc37c4b1992d6 0x2c6e53c840c95df 0x143c3054b1d86e2 0x13a434784b4963f) (w 0x2c8621b86d90da6 0x1b42591cb090c09 0x1a54592c6d905d6 0x296c37b4b278da2)))))) (q (q (q (q (q (w 0x2cae1d984131653 0x104a51ac1311469 0x1fd43e44b2d8642 0x1d7639e875c8f93) (w 0xf0452a4b2f82e6 0x2cc6111842d0856 0x1822599c12502e1 0x35c0784b358a2a)) (q (w 0x1cb43958000966f 0x1cb651881728e57 0x1b4c36c84cd0d29 0x2ce632e84829463) (w 0x273259dc19503dd 0x5c259ec9c50d02 0x1e459c4b3f80e6 0x2d06092816c9673))) (q (q (w 0x1e025a1c4c30de9 0x1cf43d047818e7a 0x2d1613e82d28f43 0x2d1e28786630909) (w 0x6540e24b4980f2 0x1cf639e879c9697 0x24e25a6cafd0c15 0x143c23f4b4f8a1e)) (q (w 0x1e1e3c382be96a3 0x12825a9c3cb0e25 0x296c37e47d18fa2 0x205640b881496ab) (w 0x65c2c64b578fe2 0x20cc3aa4b598bd6 0x205c3e348338f2a 0x3a25adc7590f8f)))) (q (q (q (w 0x145442c41e983d2 0x2bc0e44b5d8a1e 0x1e403a884c96bf 0x5cc517860a96c3) (w 0x28f651e817096c7 0x1c9639387250001 0x1df2393c19303dd 0x2d963ac877d902e)) (q (w 0x1eaa5b3c3ed0e19 0x2dae2098b69960e 0x28d25b6c5eb0e25 0x208c3ab4a358406) (w 0x5b25b7c7ad0eaf 0x4c44604b718202 0x2dd6419837296e7 0xdc25bbc2210391))) (q (q (w 0x1fb439bc7370f2a 0x2dbe5b781708f2b 0x1c4a5bcc07902e1 0x4340b94b7b87fe) (w 0x97c32e829696fb 0x2e060c981c296ff 0x2c725c1c0b501dd 0x2a9c1b84b858796)) (q (w 0x2e1e0b68aa78eb6 0x1f762ac87dd0c11 0x5b25adcb5b02e1 0xd6c0774b89820a) (w 0x2e3603c8b7e9717 0x2e3e08c819301fd 0x24925c8c3f90e25 0x1fda5c9c95f0502))))) (q (q (q (q (w 0x1e6c1b84b2f965e 0x2e5e530860a972b 0x3c407484cf0a71 0x2e6e37489229733) (w 0xdba5cec1970385 0x2e7e1048b1b9636 0x2e861de81fd1645 0x1bda5d1c6810de9)) (q (w 0x1f9a5d2c6870776 0x174e2e984a114ba 0x104a3f3c3a10785 0xb141e44a5d866e) (w 0x177c30a43c5878a 0x2e9e41a86f68793 0x18525d4c4390aa1 0xecc2094bab89d2))) (q (q (w 0xee41068412975b 0x1ed43ce8372975f 0x1334369479d9076 0xc5406b44cd8db2) (w 0x2ece03c82989763 0xd5c1f34bb58cc6 0x12125dbc427085a 0x63c3b14bb98a26)) (q (w 0x14c4337418f831a 0x2eee2b98491092a 0xda25dec6af05a5 0x10ac213831105ce) (w 0xda656d87fa8623 0x176c2b14bbf8dee 0x6ac1e081c69783 0x158a05fc2c5017e)))) (q (q (q (w 0x54c2b34bc38baa 0x2f1e0a989b6978b 0x18c636b86310db5 0x2f261f685dd0e1d) (w 0x216603c807310b1 0x2f2e1df83c105a5 0x5aa5e6c5e50e1d 0x17c1c34bcf8eba)) (q (w 0x208c4094bd180ba 0x2f44189828c97a7 0x5342b38387070a 0x10b41f48bca97ab) (w 0x2f2c58b4bd78856 0x2f5c1ac834d05a6 0x2f66292861c962f 0x29523fdc8230ff5))) (q (q (w 0x208e213842d06b2 0x2b325edc5df0c35 0x2f565ea8bdd829a 0x2f7e28f85db0c35) (w 0x2f862ea85a30c2d 0x1bda5f1c09115e9 0x1a5c3854be58d02 0x11ee23d862a97cf)) (q (w 0x18ce2b38633070d 0x60a3fec8170ff9 0x15425f4c1870056 0x2f4c3e24beb805e) (w 0x10b41ab8a548f8b 0xa141c14bed884e 0x2b6e56d882097df 0xe925f8c3e305a5))))))) (q (q (q (q (q (q (w 0xfb41c143a5832a 0x2fd62b6856497e7 0x70a5e4c7191791 0x193c4e34bf7832a) (w 0xc345504bf98cca 0x2fee28984869543 0x27f2399c7330001 0x7ca5fec6610cb6)) (q (w 0x3340784bff81a2 0xff61fe8ab49803 0x208255ac7c50909 0x17742b2482197a6) (w 0x300e34b871297a7 0x1eca602c6811651 0xc2c1c447b38f6a 0x301e28986c48617))) (q (q (w 0x2f7227dc0d309f5 0xb2c1e34bdd86f2 0xc2c21543c78582 0x2d54207430b87d2) (w 0x1ed43b54c098d02 0x2a4e3708a928ed7 0x1c3a605cabf0821 0x19844e64c0d8796)) (q (w 0xbbc1364c0f8cca 0x15c5d8426d8066 0x9b612a826c80af 0x1aca145c2570515) (w 0x10dc23a46b38cfa 0x1ac633e86b088eb 0x11ba238c43708e1 0x10d4225446f886e)))) (q (q (q (w 0x293e2b98a4e8897 0xa3a144c2570511 0x95c146428f84ae 0x11ce21b8472851b) (w 0x1a42349c67b0d25 0x19ec34a46918cf6 0x9be12a826e8d2b 0x9aa138c25504e1)) (q (w 0x954550426b84aa 0x1a3633b868c9543 0x110213cc25304f1 0x10cc22d44418862) (w 0x1166219845888b7 0x10fa132c25104c9 0x19e4350443f8862 0x99e12882668d43))) (q (q (w 0x2b12548c1551521 0xb1c5904ac5810e 0x2ec61168bec9643 0x2fa5d0c5991741) (w 0xde45ea40bf894e 0x1cc6398800097ab 0x2394c7290001 0x1ce401340018e5e)) (q (w 0x1cbe3c182be804f 0xafa39cc785057d 0x1f3425042bf8f12 0x1e163e784a08f07) (w 0x12823c4c7d30941 0x1f5c25047cd8faa 0x16163f085848943 0x16123b3c83f0ecd))))) (q (q (q (q (w 0x205c3a44585907e 0x9e40b80268e93 0x1d923adc7f50eb5 0x1ed43a547658f6a) (w 0x1d1e41587468e97 0x1e0a397c82b0e5d 0x20b439447839056 0x1ce641687388e53)) (q (w 0x1dba3c2c82d0f09 0x206c3ba476f9036 0x1ed640d87b88eeb 0x23dcc81b0f7d) (w 0x203415f4001901a 0x1e264068788857f 0x1cc23ddc7e90f75 0x1fa43e647318fd2))) (q (q (w 0x1dde3d387768f7f 0x1e4a3a2c7a70e89 0x26bc00a47938f4e 0x12ae25580148f4f) (w 0x5221ac4350029 0x26b400a47cd91e2 0x10be21780148f9f 0x5221bc4370029)) (q (w 0x12c400a44a5894a 0x1f4e49480148963 0x523eac9a30029 0x25f400a47d7932e) (w 0x1fa64dd80148fc3 0x523fac9bf0029 0x266c00a480d9366 0x206e4b18014902f)))) (q (q (q (w 0x52415c9a70029 0x267c00a482d90fe 0x21fe4a38014907f 0x5242bc8570029) (w 0x4c25a4015914a 0x229647a84b48027 0x12d2004c0090969 0x243c452400f801e)) (q (w 0x1e9e48787a6896b 0x1f3a127c24f0f99 0x23cc21747cd921a 0x1f3e1c68a90885f) (w 0x1f523e9c8e10fa5 0x23e43eb47d5920a 0x1f8647687e08faf 0x1fd23f4c91b0fd1))) (q (q (w 0x244c40647f5923e 0x205e47e8816901b 0x20aa40dc8e91035 0x21cc416482b9212) (w 0x20fe480883e905b 0x215a43fc8e510fd 0x226400a484b9096 0x2fe00280be802b)) (q (w 0xdba42bc25f06e5 0xecc45b48a584be 0x196c4e248f18762 0x2a8c45248f58cca) (w 0x3c00989b69253 0x189a4a3ca170012 0x4fc4db49638ff2 0x2bcc37b497d8292)))))) (q (q (q (q (q (w 0x3a4cbc25f0d02 0x9c24cdc5d70bc2 0x19ac56282b305ca 0xff41c2499f8506) (w 0x269e55f840c9347 0x26b619e8681180d 0x26be298866d092d 0x26ce1ee83d512f1)) (q (w 0x26ee4ab8653129d 0x26fe4e986591405 0x2a4646786591191 0x2b16329865f1389) (w 0x2bce4b5865912c9 0x2fb632286531411 0x301e1d983b91139 0x1784608c51f0c25))) (q (q (w 0x252432c894e9827 0x280432c89d0982b 0xe0c1fb8aa0982f 0xa0433482b50566) (w 0x306651f8be49543 0xa0431c4c1b9022 0x1b1260fc6a3183b 0x145414d8b039606)) (q (w 0x10aa610c33b00e6 0x2adc1b74c2387e2 0xd2c1ab8bf0956f 0x2c7a5f8c42d084e) (w 0x1ba45144c258436 0x30a62878486984f 0xb4a5a6cb4d090d 0x1caa615c3570696)))) (q (q (q (w 0x142c2504c2d8252 0xa4c1bd4c2f8a06 0x30c62db86048527 0xa52619c3390825) (w 0x206261ac25304a2 0x54407f4c378eba 0x285c61588669873 0x43a84c3b922e)) (q (w 0xfac1c2413b8276 0x1df4412475182b2 0x128261fc6f1187b 0x195c4ff4c4189ca) (w 0xfcc4604c438cc2 0xfb446e4c4592f2 0x251a622cc4507d6 0x3340f94c478bce))) (q (q (w 0x1d3e000874e9893 0x312e37186dd12f1 0x28e2626c6dd13c9 0x17a44a34c4f88ba) (w 0x40c3984c518bde 0x31563728a0a98a7 0x4c3f04c5788c6 0x3ca62cc009001e)) (q (w 0x3c3fa4c5b815e 0x3ca62eca1f0012 0x300262fc0af011a 0xfcc2144c018102) (w 0x318e05a80e898c3 0x240a632c50b0c15 0x1af2633c2510c4e 0x4cc6164c6989ca))))) (q (q (q (q (w 0x31ae0ac88c2985b 0x31b64538463115d 0x211a149c29302e1 0x1fd2637c2390446) (w 0x55c5404c7182b6 0x31ce37489749503 0x26844dc86810c49 0x7940df4c758862)) (q (w 0x31e6371897698ef 0x112a63dc6df1419 0x2aaa63ec4d3006a 0x30044db4aab82ae) (w 0x55c4db4c0198be 0x56c5e34c7f82a2 0x318638b8c60978f 0xd0c640c72f0f1d))) (q (q (w 0x145c3c187d88687 0x321623185629907 0x564643c56f0ac9 0x56c0a987e89913) (w 0x32363c984a09917 0x1bd2647c1590ad5 0x94414b4c918cee 0xb6437e4c9384a6)) (q (w 0x325e1d586f8992b 0x3182089c74f0225 0x17c44c9474f8446 0x1d744144c619186) (w 0x326e2f888da9933 0x28aa64ec4b9087d 0x1a8c36c4c9b9936 0x328603c8296993f)))) (q (q (q (w 0x127624f849d0a2d 0x288c4c887171455 0x328e2628624893f 0x5c4652cc990de1) (w 0x32a63518710994f 0x199c655c4630c6d 0xffc46d4cad8d46 0x32c62f888c0995f)) (q (w 0x1212249c5350925 0xb6437b4cb380f2 0xf4420642d98d16 0x32c66588978996b) (w 0x10d265bc0f70225 0xf3c2064cb98076 0x14442434cbb8756 0x32fe142838a997b))) (q (q (w 0x24009800f0fa9 0x325616d8c949983 0x1c3c38986a30e45 0x33162b78a7a9987) (w 0x5b2644c5f11911 0x30f414d4cc7994a 0x1f244134c3d8de2 0x332e351863c9993)) (q (w 0x32e2666c2230355 0x2afc3784cb984aa 0xe2a667c413157f 0x262c62c4cd182b2) (w 0x334e226856a98b3 0x104266ac7170e1d 0x1d143ed4cd787b2 0x2ae25f80ab0a2e)))))))) (q (q (q (q (q (q (q (w 0x257a28bc3f319a9 0x148c07747458dc6 0x4c21b47db81a6 0x1efc403868c99ab) (w 0x336e36f89d899b3 0x199c66ec6a30c71 0x32d61d58cb499bf 0x3386191832d0f15)) (q (w 0x205a671c6e312cd 0x27740098009001e 0x339e1f3870e99cb 0x121a674c0d701d9) (w 0x300257ec60915fa 0x1e941f04c018442 0x33ae5e385648f4b 0x1194676c15b0acd))) (q (q (w 0x33c6221849099df 0x179c02789470a4e 0x119462785630ace 0x33d63d9840c99e7) (w 0x33de3ab87ad0819 0x33e663f8c510ad1 0x339a67dc6ed1415 0x1f1c2434ce78e2e)) (q (w 0xf9c38647c78eb2 0x120a67ec71706b2 0x28f41bd4cff887a 0xda61b48624947b) (w 0x33f433386a30999 0x3212680c7170d46 0x11742b14d038ade 0x341e00580d69a0b)))) (q (q (q (w 0x251a684c463092d 0x3ba685c51b0a4e 0x8840754d0d815e 0x12b406985230b5e) (w 0x34461eb8aee9a1f 0x32e2689c5c31645 0x16645914d15801e 0x16641dc8aee9a2f)) (q (w 0x346e594840c9a33 0x34762df85b50f7d 0x1f4268fc6f30c09 0x18f2690c5bf0b6a) (w 0x3172568c6a515a2 0x232262eca1f0026 0x2312691c9d30be2 0x29ca692c9bd0be2))) (q (q (w 0x2d940b84d2782b2 0x34ae34086c49a53 0x14e2696c58f0c09 0x14343054d2f89d2) (w 0x34ce2cc86049a63 0x287a57ec51115f9 0x334a69ac67d0e16 0x28bc3044cd3824a)) (q (w 0x159a69cc1731a6f 0x119466a4d3b88da 0x3c4064cd588ba 0x18f269eca130026) (w 0x1c162318d030e0a 0x1a1c5aacb550825 0x17bc2b14d3f876e 0x20424b4d4188ba))))) (q (q (q (q (w 0x351637487f49a87 0x18ec31b83170511 0x125c017848e9a8f 0xc6e18d86b09a93) (w 0x722593c6a9164d 0x1aac3864d4b816e 0xd3c06880ee9a9b 0x35462d88b229a9f)) (q (w 0xd026a9c12f1195 0x100c3894c8d991a 0x32f603a8cbc9aab 0x11fc6abc4e10c11) (w 0xca466b4d5989fe 0x356e3dd880699af 0xac2640cc810681 0xa40774d5d80c6))) (q (q (w 0x1a8c36a4d5f81e2 0x17043044d618cd2 0x118c1408cca9ac7 0x179c2b14d658cda) (w 0x1a8c33386369acf 0x307e3348c1e9ad3 0x11c26b5c3b30ded 0x11ba6b6c62f09e6)) (q (w 0x35be02e84f10ac2 0x209a6b8c0fd0355 0x14443044d738fe6 0x47c0c44d758432) (w 0x13dc02a80d69aef 0x35ee3fd86249af3 0x33f26bec14d0305 0x14c2384cfd8d46)))) (q (q (q (w 0x15d40a38a7e9aff 0x3606520860694ff 0x1bf26c1c3b317c9 0xda61d9868106d2) (w 0x2c8a6c2c14d0ac9 0x18226c3c599077a 0x194c49c4d899ae6 0x170c5d04d8b9262)) (q (w 0x363e06881ec9b1b 0x1b126c8c14d0acd 0x13c42384d938a2a 0x365e2b385651b2b) (w 0x24ca6ccc143030d 0x6226cdc92b0c9a 0x2a3a6cec183009e 0x2c4c37e4a8f8e2e))) (q (q (w 0x367e32f89389627 0x18226d0c4fd01e1 0x5fa6d1c2090b7a 0x15626d2c11b0112) (w 0x30ac5984da788a6 0x1c3a5d8cbb1077e 0x1d45fd4da987fa 0x36ae29886da97f7)) (q (w 0x1bf26d6c6430c4d 0x165c3428b1f1482 0xedc64a84129483 0x36be298861a992b) (w 0x182a6d8c3b3132d 0x42c0b64db3841e 0x36de10d816c9b6b 0x2cd26dcc6ab0e21)))))) (q (q (q (q (q (w 0x15cc3094b35840e 0x1b844cc4dbb8a62 0x48422385509b7b 0x10cc32f8b509b7f) (w 0x15bc4ca4dc18862 0x371629b86189b87 0x18a26e3c6e31369 0x1a8c3854dc98cb6)) (q (w 0x2a562b88a949b97 0x291a5d5c5db1755 0x33242414dcd817a 0x37462f087109b9f) (w 0x19942414dd38d52 0x37226eac4310866 0x60a6e4c43104be 0x33243784dd78452))) (q (q (w 0x1e43328dd51bb3 0x376e36f89a49bab 0x37764d28a7b1329 0x186a6efc56f0929) (w 0x1cf44004de18a42 0x159427885669bc7 0x379e1138ae89bcb 0x37a6113809502fd)) (q (w 0xdba6f5c7790535 0x11a451c4ded9bc6 0x37c610486049bdf 0x185a6f9c3370821) (w 0x8bc30d4df58b52 0x158c02e85649bef 0x18c1b082b09bf3 0x37f60ab856a9bf7)))) (q (q (q (w 0x5c26ffc05b0acd 0xc6c3874e0180ea 0x197c6ec431b8e16 0xec41b84e039b82) (w 0x11ae235856a9c0b 0x10860c084210309 0x185a703c2030c09 0x8342064e098ada)) (q (w 0x38362d486189c17 0xf54707c2010819 0x384e2ee86129c23 0x1a4a186c30d0dad) (w 0x178c30a469385ee 0x385e2eb858c9c2b 0x386627584ed0e21 0x186a70dc0910921))) (q (q (w 0x17946fb4e1d8486 0xcf428986c29bef 0x388608b842e9c3f 0x1b0a711cafb0f59) (w 0x20f43814e258672 0x388608f8e20907b 0x14bc713c0b701e5 0x38ae28d86d89c53)) (q (w 0x23be4d488ef1901 0x19c24b0cdc712c1 0x117c24b46718522 0x320610a840c9353) (w 0x158a6e3c5bd0c09 0x15f40c44e2d88e2 0xf2c1c54e2f8136 0x38ce08f81849c63))))) (q (q (q (q (w 0x38d61408391070d 0x12626eccdd90905 0x2140c34e378a62 0x38ee0a68dbc9c73) (w 0x38f637085711331 0x1bc271fc2811bb5 0x37243fc8e41903e 0xecc5914e438cb6)) (q (w 0x391e1f683889c8b 0x19146ee4e498502 0x97c6f64ddd8cb2 0x372649383b31b92) (w 0xe601780390309 0x17d2725c0531b21 0x392c6de4e4d894e 0x25840c181871c42))) (q (q (w 0x15c46de89b49c9f 0x26546e0899c9b7b 0x1ffc53d87c917a6 0x31d44cc89bd134a) (w 0x194c37086dd0dbe 0x1ffe4da8dbd1342 0x36f632d89291c81 0x25ec4a28dc91369)) (q (w 0x37064b0838f0722 0x376a6e4ce431369 0x38fc4b04e518cd2 0xf2c190840a9c7f) (w 0x96471f8389055e 0x207c3d987f90c52 0x258421886f11052 0x191456389a49c7f)))) (q (q (q (w 0x249c4da8e511c7e 0x1ffc4d889611b92 0x1ffe4bd89451b82 0x60c0c380831c41) (w 0x23126e4c57b0486 0x25143e788a31742 0x1f3e4b08e21023a 0x7d44ca8afd10a9)) (q (w 0x60c031809b012a 0x37742d887cf030a 0x1b844cc85710aca 0x10c44da8dc9133a) (w 0x16c42b247cf9b82 0x7d43708b231332 0x267411a88a30b32 0x26d472787ff0486))) (q (q (w 0x1ffe4da8e3d1b82 0x392c245823f0139 0xe601c81850306 0x1f3c4938e431289) (w 0x1f3e1d989448917 0x1f3c4bd848b1369 0xdc2245c9a10ffe 0x122c4dc47cf8202)) (q (w 0x122e4da89611c76 0x1c2a3ffc09b030d 0x1dd413c48558bba 0x66e0cd80fe8eeb) (w 0x21f2462c3ff0715 0x29ba57ec48b1baa 0xa041c14a6f8e2e 0x15b44ce4dc1871a))))))) (q (q (q (q (q (q (w 0x370c37089991c06 0xaca6e1c6e11332 0x10326e4c66b0126 0x307c4934dd58766) (w 0x370c4d8896115fa 0x1b7c4d286dd137a 0x377465689949bbb 0x26f44d28dc31362)) (q (w 0x1b8436e86df1332 0x2360468490934b 0x1c54251851f164d 0x2a161a28a84964f) (w 0x370e26285830941 0x2be227dc51d09f5 0x197c3784af98436 0x3c009882c9bbb))) (q (q (w 0x2822710c88b0012 0x34f271dc64d0cbe 0x36d269eca130012 0x169469e4db583ee) (w 0xac1564e3d8b5a 0x2b92721c0371c7f 0x81c3044e4f877a 0xd4c1584e518a22)) (q (w 0x1bf2729c08b04d2 0x13e43584e5585be 0x39541b74e57863a 0x395651f8aa30776) (w 0x396616082cb0785 0x2b272dc2511619 0xee459140ad898e 0x33dc0b644c78b32)))) (q (q (q (w 0x3976340862699ef 0x94e12882531941 0x241a650c6dd1229 0x30fc1294e5f8dbe) (w 0x30fe36e891c84a7 0x1032730c6f11229 0x1cc0b94e6383f6 0x399e72581869ccb)) (q (w 0x30d633083391869 0x240078013049d 0x39a637188e6849f 0x182a735c5710ac5) (w 0x1a046334e6d8a22 0x1a8c5184e6f9206 0x82c0b94e718e2e 0x39ce34b86bc8417))) (q (q (w 0x240c63386811221 0x396e72d88e29ceb 0x242c2d685a5049d 0x240c3298e6e849f) (w 0x39d63348e749217 0x39bc48886a50c71 0x93e1278ba88d4b 0x38aa737c2031b8d)) (q (w 0x19644814e2b8d52 0x2a262bf8a889cef 0x187273cc09b0301 0x182273dc5310af2) (w 0x39fe2d88e7d89fa 0x2462740c6e11229 0x50453d4e839cb6 0x23ec0a68e689d0b))))) (q (q (q (q (w 0x23ec53d89151d02 0x359446f4e879d02 0x196432d891111ee 0x245474088fb0ca6) (w 0x2a8c40f8e609d13 0x3a2e2bb8a7a9cc3 0x3a3612085370c35 0x239c4838e891205)) (q (w 0x245437886e30dbe 0x396c551881f187e 0x1542744c919122a 0x3a3e0e48c7d98fa) (w 0xfb4748c14d0709 0x1a8c72f4e93871e 0x2454650891d0e1a 0x24541f68e689d2b))) (q (q (w 0x94e33282529d2f 0x328448e8e971d29 0x2bfa744ce8911d6 0x1ff44854e9580c6) (w 0x246474489110f32 0x1fe44854e97922a 0x244433086f1103e 0x3a2648a89191d12)) (q (w 0xfb47448dc111bd 0x241c74b8e5b11d6 0x1b7436f88e7123a 0x370648a89190dc6) (w 0x1bc272dc3a71d1d 0x2452744c9151cee 0x30fc48a4e779cee 0x3a0e74188ea987f)))) (q (q (q (w 0x20a439e8c3f0e2e 0x246261fcdc11d12 0x3a2440f87f91216 0x242e61f8911122a) (w 0x23ec485856f11ed 0x93c314490b9d02 0x245412886590d4a 0x93e14089031216)) (q (w 0x1904352c70511ed 0x370448a86f11d12 0x3a0447d8ca1123a 0x190473b86a4987f) (w 0x1a9674088fb1b82 0x39d4382824f11ed 0x42c44b86a51232 0x1cf43fc83730202))) (q (q (w 0xa0461f8829103e 0x328448e8dc104a2 0x397c4718e8111f6 0x1c1c1c2424f922a) (w 0x21c40a683910aca 0x370474088fb049e 0x93e650891d1216 0x1a966e087191d05)) (q (w 0x93e48a824f1cd1 0x23ac3cc877d1869 0x1c5438c86a51222 0x237c6e086dd123a) (w 0x240a352c915049e 0x245412788df0cb6 0x3a1a481ce610e0b 0x245436f89071216)))))) (q (q (q (q (q (w 0x16c468f89189223 0x21c40b38d0318ce 0x23fc74088fb1222 0xdbc36f89070d4a) (w 0x1fe4128890306e6 0x324c41387f3103e 0x1c1437888290f02 0x93c46f88e3122a)) (q (w 0x8cc1d888968d4b 0x534210818111d6 0x94c03b88711092 0x324c03186a511ee) (w 0x40437888290f02 0x1c14481836f06e6 0x23ec12886e311ce 0x237c4858dc11d02))) (q (q (w 0x93e4718915049e 0x35e2128c48b10f9 0x135434941eb83d6 0x10862bb8e8484a7) (w 0x370a245c7151825 0x19544d646938cee 0x1c161028cd68d4b 0x267a424c4af164d)) (q (w 0x85468c48718006 0x225e2b78cf290fb 0x34fa46fc4a31a1d 0xe3c01c48e3866a) (w 0x28400180a28073 0x1504251853e8143 0x14fe04388708147 0xe22a0c4a91a01)))) (q (q (q (w 0x196c4fb4039829a 0x264433464f8c9e 0x21c4db48719276 0x3ec2b348e79276) (w 0x93c0848c5291d7 0x23de0098d148213 0x220247dcbf91b35 0x257a42cc8591602)) (q (w 0x1ed421f48ff98d6 0xdca481c7d1087f 0x1c546e2490784c6 0x24466f186289217) (w 0x245628786811625 0x1b8448cc6eb1415 0x267e4fd8cc0923b 0x26b629885790c25))) (q (q (w 0x2c062ee85751d19 0x15e42d4823d0c39 0x1fb2593c71b0a62 0x2fe63408b1f12c6) (w 0x622609c65b127d 0x25c261ac57b0486 0x314e50b8c3f8dc6 0x285c633c6dd143d)) (q (w 0x324e37389e098d7 0x16645894ca19452 0x27f432c89cc9983 0x7f468b4cd7958a) (w 0x3406613897499e7 0x338a687c6af0c79 0x1abc3894d158dc2 0x347e37789e09a33))))) (q (q (q (q (w 0x35e668a8d3f92ea 0x27c26cdc6dd13e9 0x27526e0c9d50dc2 0x84c44a4dc38dc2) (w 0x81c4224dc5908e 0x2ef26e2cdc503fa 0x27325dec63f0cfa 0x212a72fc5150a22)) (q (w 0x218c00780090026 0x14ac2d586189cc3 0xfac1c683889cd3 0xbf418286c29ceb) (w 0x2f361f98bcc9cef 0x3a061c6828117e5 0x3a0e2ef81510ac9 0x232742c4631785))) (q (q (w 0x1484004408d888e 0x8040b84e878a5a 0x12ec3024e898262 0x93c0c74e978c12) (w 0x1c961278724831f 0x1ca2000c24f0001 0x93c3994729849e 0x1cae127872a8e67)) (q (w 0x1e2a398c24f0e61 0x93c3c6478b849e 0x1e1e12787868f1b 0x1ce2397c24f0e5d) (w 0x93c15f4739849e 0x4ee127813a857f 0x33823b1c24f0ec5 0x93c1a14ce1849e)))) (q (q (q (w 0x44e12781128687 0x30b265bc24f196d 0x13fc3b1424f849e 0x383e1ee8e0e985b) (w 0x278274cc1190fa5 0x26da74dc88f0ae2 0x1f9274ec1150236 0x1140ec47898f12)) (q (w 0x161c2fa404583ae 0x3a7e398878a8fcb 0x75e07b80f903ad 0xcce64183330ec5) (w 0x28825cfc3dd173d 0x27fc513866917ca 0x27fa750c2810c72 0x28fc750893b04be))) (q (q (w 0x25d45cf840d0f56 0x1c0c34b82091416 0x1b7437285c307ba 0x97c4964b9f8dd2) (w 0x14444344ea193ae 0x33d44204ea393a2 0x210610483dd173e 0x1ee03d87250e81)) (q (w 0x1d0613387310ee1 0x20fa3b8c50f0d85 0x27b40098009001e 0x33d639984a0973f) (w 0x10a2699c2151a65 0x1b8c43c4ea58472 0x3aa60a985649d4f 0x7860e381e10391))))))))) (q (q (q (q (q (q (q (q (w 0x3aae36e86df141d 0x3ab612185750c39 0xbde17b82f50391 0x16725a2c2571689) (w 0x1d022cec7830fc6 0x1d061b783710042 0x22461580b101d1 0x2ba62bb8ae88fc7)) (q (w 0x3abe2dc85b30fa1 0x22758c3fd0e25 0x15f42a84eb39a6a 0x124275ac447023e) (w 0x3ade22385510056 0x24da75cc2810c7d 0x199432f8a1306be 0x3af61f68c669d77))) (q (q (w 0x277275fca17187e 0x3b0e6558ec18dc2 0x3274182872f0f6d 0x18ac36286bf003a) (w 0x1fe440a8b110536 0x20a440f88250f02 0x265c37883bb075a 0x25c2762c25f0d02)) (q (w 0x3b1e33e86e3183a 0x18da764c25f0535 0x3b2e33e863900be 0x1162766c6e3142d) (w 0x37f222cc7d10f72 0x5341c347b988da 0x61c07d81889bfb 0x3b4636f8a069d9f)))) (q (q (q (w 0x285a769c1ff02e1 0x52c3d34ed58dbe 0x5ba76bcecf030e 0x1d8a76cc8290eba) (w 0x45c3d346878d0e 0x62408f8ed69db7 0x3b7612f83769daf 0x36d261ac11f1869)) (q (w 0x187276fc79b0eb6 0xd744314ee1848a 0x32cc242893700ea 0x319a771ca171d76) (w 0x285c75f867d0e1a 0x3afc20f83829dcb 0x2c444aa441f9dca 0x9cc1518937133e))) (q (q (w 0x1b3c5098321083e 0x3b9437888290f02 0x12bc2598a170c82 0x107e50b8c3f0952) (w 0x144c771844d0c6d 0xd741af8e611426 0x209c3e4841f0cfa 0x3b545038ebb0de2)) (q (w 0x12bc2598e21142e 0x9cc31c4b118952 0x2c4449b80790532 0x3aec37888290f02) (w 0x388450b867d0642 0x281c25484af0966 0x272a588c41f1daa 0x19f420f8b111d86))))) (q (q (q (q (w 0x107e50b8ed5140e 0x25c2588c6e1142d 0x107c75f86e31d22 0x12a425784b319ca) (w 0x25c41c78b11142e 0x107e50b841f0dc6 0x281c50b8281187d 0x398633e86391daa)) (q (w 0x25c2748c25f13f5 0x2c444ee4ebb8dde 0x35f61c78d7c9d7f 0xb1c333866b06cd) (w 0x612771c41f059a 0x61a772c141022e 0x1c546334ee7829a 0x19ec33e85370da2))) (q (q (w 0xb1c1b28367142e 0x222a774c41f059a 0x82446a4eeb8ae2 0xf2c1ff87b30822) (w 0x156c37887131052 0x19f44e5846f0cca 0x107c4c58321095e 0x3b2c1448c6b1d86)) (q (w 0x285c49b867d0c72 0x3b0e77489ed059a 0x285a776c67d0c6d 0x45421b4eef8dba) (w 0x3bc611981810236 0x85420983b91435 0x222c0a68ef11162 0x1e0414c806300f2)))) (q (q (q (w 0x199437888290f66 0x2c444ee84631396 0x18e476582730512 0x3ba44f68eed1d86) (w 0xc84487867d142e 0xb1c1b289371316 0x1bc2144c2cd083e 0xf2c10a82999816)) (q (w 0x19f4580870d13da 0x1b3c32083650642 0xb1c1b38289142e 0x319c20f898b059a) (w 0x97c61e4367942e 0x3bc40318b0192aa 0x243c0a683671162 0x19041b289370642))) (q (q (w 0xb341638a1713f6 0xd962368289083e 0x1e44fd83211601 0x24dc1b2888b06cf) (w 0x285c77189cb0c82 0xd9c77543658512 0x272c320893706ca 0xd961448a171dc6)) (q (w 0x1e0414a825f12a9 0x27ec19086f11052 0x19f41b2863f04e6 0x24dc1448641142e) (w 0x2922144ca171d82 0x16ec44589dd0ae2 0x30fa14ac5b10436 0x287a144ca170512)))))) (q (q (q (q (q (w 0x11bc4ee8bbd0b76 0xaa40bf8143028e 0x243c1638ee30546 0xa8e14484af05a2) (w 0xa56104829511a9 0x3b2c1508e2f08dd 0x287c31b8a950c72 0x25408e82a3052a)) (q (w 0x218c458888b11aa 0x87410a821b0412 0x262c257867d03ea 0x285a14ac289083e) (w 0x314a150c6410de2 0xa6450b42a387fe 0x100c14086390c82 0x19f438983cb0546))) (q (q (w 0x262c19082d1059a 0x27b414a8289083e 0x82454d429598d6 0x262c19083ff11aa) (w 0x30fc1e5850f083e 0x285c14a867d0e26 0x272c14486691426 0x285c63389ed1dc6)) (q (w 0xa8e33e8c1c852b 0xa5614482951cc1 0x302a1b2c3b31435 0x80438982a10796) (w 0x3bbc46a888b143e 0xc8433e8159029a 0x25c4151841f1316 0xa545fa82891d9a)))) (q (q (q (w 0x3afa14aca171d82 0xaa431942a188da 0x156c76689710546 0x12bc6b782a108de) (w 0x3ae214ac2950512 0xa861448c530cfa 0x2772154c11f1db5 0x118c15183679d76)) (q (w 0xa2415082951dc6 0x17c438942899da2 0x19f42ee8712852b 0x107e32289fa8543) (w 0x1e32237c67d10a9 0x70a2adc3a9075e 0x102a0e2c1c50062 0x97c55b463394f2))) (q (q (w 0x243e1db876290ab 0x1c4a524c21b0821 0xf2c3864a9b8bca 0x1e414d4b018cfa) (w 0x159c6bf8180977b 0xa846c284029817 0x2a5416882cd0bba 0xa2c02f8cec983b)) (q (w 0x17c6ff428b851a 0x35fe3c6880e987b 0x1d8a6ffc05f08e1 0xdac209469b8d36) (w 0xa261448a169c5f 0x2912730c11d0305 0x1a044b14eb98d02 0x2bdc14d4ebb84be))))) (q (q (q (q (w 0x2cbc58f4af78826 0x3b0e02c8470965f 0x30fa72ec25f1cb9 0x285c3868ecb87da) (w 0x2d9a768c67d0e2e 0x114c4ee4edb8cfa 0x14ec03a846f090a 0x13f425784a910c6)) (q (w 0x3b44633453b9396 0x319e50b8a131316 0x32da67ac10519e9 0x19a47634cb78046) (w 0xecc4524ec7942e 0x1bc4414873d1da3 0x27ec4aa8a170cca 0x3b545038ec7126e))) (q (q (w 0x1852763cc671426 0x3a7a771c5df0ada 0x16a47714ee985b2 0x3bb639788029dd7) (w 0x104a779c73119c1 0x32b47604ef599c2 0x17e43908ed5140e 0x284c4e58a17080e)) (q (w 0x3bde0a78b8e9d83 0x3b044f6871518d5 0x3b066338a131d8e 0x85c4f6853710c5) (w 0x3b545034ec78436 0x19f436989cb0cce 0x104276ac2890cf6 0x218c50f83371602)))) (q (q (q (w 0x1b5c76385371dde 0x1ecc144867b0cfa 0x13843e84b019052 0x182c30485910b2e) (w 0x8c3958b0113da 0x5c40b9804901ee 0x3b546598079090e 0x209c3ae87c90fe6)) (q (w 0x26ac33a86f11052 0x13f43698641142e 0x19ec33e86d71d8e 0x14ec6354b018512) (w 0x1bc441387c90a6e 0x281c3368641142e 0x1b5c58089370cd2 0x19ec33e82890da6))) (q (q (w 0x3bbc69a453b9426 0x14ec4f686090b62 0x3b1c37888270fe6 0x1b4c36b864109fa) (w 0xa2433d867d1d82 0x285c4458c671426 0x121c260860a8a77 0x14ec50d467b8a0e)) (q (w 0x10ec651860a8a77 0x1ca43c84a138a0e 0x1e461a0807100d2 0xf22580c5790c29) (w 0x1e424343c98ae6 0x328e299861498cf 0x34d63c382770e55 0x277254dc3ff1535))))))) (q (q (q (q (q (q (w 0x3b061e58b110542 0x1c642378edb06cd 0x287c76089ec86cf 0xecc4aa4ec19dde) (w 0x1ecc760840b1d8f 0x1bc441483671316 0x285c29d8a1b0cc2 0x24dc7778a1f13da)) (q (w 0x24dc1b3898b0672 0x14ec4f68eef143e 0x287c33e8b5286cf 0x1bd25a9c5b11dde) (w 0x3b144fd4ed58b06 0x80c304850f12aa 0x3b1638985f111aa 0xf2c50d8b1113ba))) (q (q (w 0x3bbc50f86750cfa 0x222c37888270fe6 0x285c1b389370cc2 0x4d43994edb8a76) (w 0xfb47624ef98256 0x209c3f986750cfa 0x1ecc524898b1436 0x14ec33086f11052)) (q (w 0x222c50b893706ce 0x287c58889dd1db6 0x3b1650b8c3f1dde 0x3b2c3894b5396a6) (w 0x16c45a98a491316 0x3bbc50f867d1d8a 0x222c37888290f66 0x285c1b389370cc2)))) (q (q (q (w 0x97414b4b538a76 0x3b6e1d686f69d8b 0x140c35c8efb8ec6 0x18143048e970b22) (w 0x17c446a89550406 0x19d433e83ed0e26 0x1fcc40f8a3f1356 0x198444586f1104e)) (q (w 0x286c198832706ce 0x24dc5a983391316 0x2c444ee8a170a76 0x285c61f8eef143e) (w 0x80c09782928ceb 0xfb41f9897111aa 0x19d42d887130796 0x1d745a983391316))) (q (q (w 0xd9c37888290f42 0x24dc3308eef143e 0x14ec4458a170cfa 0x192c1518a068527) (w 0xa4c29d8a170c82 0x5642ef8bf48547 0x19d633e8a9a86cf 0x20a43d98ec70819)) (q (w 0x262c46a82010de2 0x1b7450f8bc90cea 0x285c50d89ed1116 0x3b041518b1113ba) (w 0x1af2151ca17187e 0x27ea4d5c6c305b6 0x285c29d8a9b8ca6 0x8e46778b3696a7))))) (q (q (q (q (w 0x272c431856f0132 0x13f428785151162 0x2cde10186091b0e 0x3afc2f888d512aa) (w 0x287c389870d0e46 0xb3433e83cb1dde 0xa4c35a8289095e 0x209c3f98a1b0bf2)) (q (w 0x285c151888b0de2 0x86c6ea4ec18a76 0x17c459b88d49d8f 0x3b1c4c583ed0e26) (w 0x1b7450f8ebf12aa 0x12bc166867d1d82 0x1ecc50d82930512 0x1bc441387f31052))) (q (q (w 0x14ec50b82a31116 0xa265a98a17187e 0x3ca149c4550e55 0x138423f42a3814a) (w 0x2afc50b4b3789ba 0x235433a8c52957f 0xecc55f840d0402 0xa8438c83cb1316)) (q (w 0x25547778a1f08de 0x286c44589ed1d7e 0x1c4c76587228543 0x19f47778a1f0e16) (w 0x17e414485b10d6a 0xa2650b853b0542 0xa861ed83d10f15 0x285c29d8a9b0511)))) (q (q (q (w 0x11bc38c8c1c8513 0x2c444ee82890aea 0x11be4f68eef143e 0x44229dc5971a61) (w 0x1bc2088c7250e9a 0x2ba47474675934e 0x4742b888630466 0x333c2c788b1066e)) (q (w 0xf0c1048df11a66 0x1c4c2f888d51436 0x19f4163893718d6 0x2774144814d05a2) (w 0x209c3f983cb1622 0x262c50b846f0de2 0xb1c1c88384858f 0x2c444ee8289029a))) (q (q (w 0x3a441b742c78796 0x255437888290e7a 0x37a23a6c937142e 0x1cf446a88630f9e) (w 0x19d44148209043a 0x27740a6846f0de2 0xa241c88a171622 0x262c4aa82c70e9a)) (q (w 0x60a163ca17187e 0xe3c1c2474d8ae2 0x2c444ee8289029a 0x15c42b347cf858e) (w 0x25c475e87ce90c7 0xb1e50b82c71d9a 0x1b7c50f8e49140d 0xa241c98a170dba)))))) (q (q (q (q (q (w 0x53461f47cf987e 0x1c1428287629117 0x262c1b289549163 0xfac2fa42c7858e) (w 0xe3c6c2838907da 0x11bc2fc84b3095e 0xa221b2c2890ae2 0x34b42a842a98552)) (q (w 0xaa40c1803903ea 0xe3c1b28567187a 0xe6144857108de 0x314a1b2c50f0c01) (w 0x1bc441387f30072 0x2c444ee8a17058e 0x2c444ee82891116 0x15dc3ff4039942e))) (q (q (w 0x24de11a8e608fff 0xb1c01c87cf142d 0x27741448a171116 0x8746f940399622) (w 0x16c433e8712858f 0x15c42b247cf8072 0x16c458889dd0512 0x1f3c50f488b8072)) (q (w 0xb3446a84030b86 0xb3601c846f05a2 0x16ba4aac5771cf1 0xbc0148551037e) (w 0x10642b882a91dae 0x3acc3e78415082e 0xb343d385c3143e 0x52c0a08d7111aa)))) (q (q (q (w 0x16c44458147029a 0xb4458889dd0072 0xa2425984af0952 0x27ea014c46f0bf2) (w 0x3afc65589cb0cb2 0xa4320841f140e 0x1b0a014c67d142e 0x242a01cc4e509ba)) (q (w 0xbf413c42898bca 0xa6a154c2970536 0x1af450842cd80e6 0x7b60ca81ec85a3) (w 0x105e12f83b106ed 0x107e3338531091d 0x391a237c667091d 0x1dd43c344a9871e))) (q (q (w 0xe3c1f68384895f 0x19f6143863a8967 0xf8c1f4825705a5 0x1dd60148385070e) (w 0x1af2154c7730551 0x1e1a3b9c4db09c6 0x3340304325864a 0x1e9e11b8a8880c3)) (q (w 0xff23e7c38f0305 0x222e01483ed11da 0xcc619883270f0d 0xc9246ac88b0715) (w 0xeb41b74325865e 0xf3c1ec8786865f 0x12843bb827892e3 0x1c4a13cc44f08a6))))) (q (q (q (q (w 0x36ba3bbc1f309f2 0x95c1c1498b8afe 0x272e1f6870e934f 0x277622a806b0905) (w 0xf9a4f6c38f17e5 0xa416943e78052 0x27ee0148a5485a7 0x28c2503c0291661)) (q (w 0xa45e54a178052 0x287e0148bd69437 0xff2411c0291045 0xa44d143fd8052) (w 0x28c60148aa09347 0x2fc2004c0290011 0xa45db4a558052 0x2a6e0148c2a9513))) (q (q (w 0x4a007c029001d 0xa44cd40138052 0x2a860148ce69337 0x2c5a55fc02919f9) (w 0xa466a4b118052 0x2cc60148da8962f 0x2a125a9c0291761 0xa47434a858052)) (q (w 0x23de01488f69763 0x3ac25dbc0291ce1 0xa43f14bcb8052 0xa60148b448fc7) (w 0x1af435083270d89 0x2f5e004887e968b 0x206a5f8c1550711 0x4c40d49ed93da)))) (q (q (q (w 0x4c3f44c1d8012 0x4c007882a9857 0x88c4594c3f8012 0x19ac2474c53931a) (w 0x32ae3348cca98d7 0x3356009800f17ad 0x109c216835107cd 0x3412b89ec99cf)) (q (w 0x1f4a4f6c011000e 0x10aa67ec0090026 0x2a12696c3e7150a 0x34c6216842707c6) (w 0xf26b8c40105a5 0xecc37e4da9815e 0x240078c2a9b5f 0xea41d7878a9857))) (q (q (w 0x15fc04d89ae9bd3 0x37c62008d18935f 0x6226f9c6970e21 0x1c4634e49812a) (w 0x2f460e4e618022 0xc643894c1d9036 0x39e61d586749ce3 0x70a743c6810c55)) (q (w 0xf0469641c381fa 0x339e38c8ce7077e 0x1d8a696c0d101d1 0xd541694e91879e) (w 0x3ac633682b10692 0xfd61fd83f505a5 0x13c4759c4f30e15 0x1aac36b4ebd88ea)))))))) (q (q (q (q (q (q (q (w 0x4c00780149d7f 0x1c546e54ec18012 0x14c433686d89d97 0x33f60078cfc9d9b) (w 0x3b5e1f483e305a5 0x2c42777c51f0c31 0x2cec1694efd8e36 0x39d47304eff87ea)) (q (w 0x11fa730c00d04ae 0xd1450d44bb8976 0x60a698cd31143e 0x26da780c1450456) (w 0x1b0a781c155029e 0x11142484f0596ae 0x16c46014f078a4a 0x4f40a189b69e13))) (q (q (w 0x3c2e35386388287 0x251a786c5a3128d 0x251a787c5210a5a 0x3c462f085d70b56) (w 0x1872736c21d1cd9 0x178c4a34f138a6e 0x302619e8c089e2b 0x3aba78bc2390845)) (q (w 0x1ecc40c4f198e56 0x390e1478e429e37 0x1afa343c6850d0d 0x3a2226fc6c509be) (w 0x1f1c0b84f1d8eba 0x3c362d58f0c8f8f 0x3c7e2eb85e1128d 0x5c4790c075109d)))) (q (q (q (w 0x11d2791c1f50476 0x3c9624a849909d2 0x3c9e0f98e570e25 0x3ca63058a610825) (w 0x10da795c83302d9 0x13d44a34f2d97a2 0x391e1c68e469e5f 0x182a776ceed0d19)) (q (w 0x2cea798c2190a2a 0x1cac4b84b3b87f2 0xfee1fd838a9e67 0x219a79ac52b0c39) (w 0x149c36d4f3783fe 0x3cee100816c9e73 0x339a79ec1970381 0x286c2164ce7847a))) (q (q (w 0x1f1435e4f3f846a 0xd4c1a382d28f8b 0xf341e98e9e9e83 0x364e19e8d9287a7) (w 0x3cea74fc3f50715 0x2d5c3044f3b8262 0x86459f4b578d7a 0x399610c8e64967f)) (q (w 0xb4a7a1c73d06e1 0x1a7c3b140d581aa 0x27fc32a8a209e8b 0x3d2604289b69e8f) (w 0x362a7a5c05b0c75 0x303c4954d8b97fa 0x2aec54282b49e9b 0x2aee6098a02950b))))) (q (q (q (q (w 0x304e4f7865313cd 0x24827a7c65b110d 0x2a127a8c94f0cb6 0xa61c9809b0052) (w 0x4c004800f0fad 0x3d5641983769ea7 0x3d5e4fe864b13ed 0x3d227acc667139d)) (q (w 0x6742c64f498122 0x1ff432486269eb7 0x18c1398b7e9ebb 0xfe61fc8d709ebf) (w 0x5c26b8c3f503e5 0xa141fd4f6180ce 0x3d8e1958de887f7 0x104a34dc6990d35))) (q (q (w 0x3d9610e8a7794ee 0x2d7a7b3c25b06dd 0x162c0d54b5f8236 0x3dae03e89b69ed3) (w 0x3612742c5731d09 0x19245874f6d8ae2 0x2c3e38c8bcc8c93 0xa225e6c5711dc9)) (q (w 0x8947754289845e 0x39763218e5c9dcb 0x34c2775c23d1df9 0x19ac0144d31871a) (w 0x3bf62e18b348053 0x11623f1c0070fc5 0x19dc34344598866 0x1a6e33c869a8d0f)))) (q (q (q (w 0x9e25fcc65517f1 0x8fc3f1427988aa 0x9e621982788fc7 0x10ce10b807502e5) (w 0x3c0a7aecf5d0f31 0x176478a4f6f815e 0xfd45ff8efe9e2b 0x17cc35684fa97ff)) (q (w 0x3dc6106816c89f7 0x7ba6bfcd7f0d41 0x4c5eb4f73832e 0x266e2f085d71336) (w 0x2f5e19a832b0f19 0x21d27bac8f51255 0x19644984f4f9e9e 0x3d327bac8f51eea))) (q (q (w 0x38526cfcc0f1b3e 0x19145074e158a32 0x19144a84f4d9406 0xe444d14f77929e) (w 0x2a0e54189e89ef3 0x3dee44386451111 0x24227bec6451159 0x271a7bfc9050c8a)) (q (w 0x27da7c0c6590c8a 0x19367c089c50c9a 0x3e0612b8cdd123d 0xe0a5f6cbed1ead) (w 0x3e0e1408f5787fa 0x1d0615d83a90e81 0x3e164e6864b138d 0x1d547c3caa310ad)))))) (q (q (q (q (q (w 0x1e47c5c1731f13 0x4ac79583729f1b 0x1cfe39f816c9f1f 0x182782cf050c11) (w 0xa1c23381550102 0x28be517816c8103 0x3e4603c850f1a71 0x5ca7c9c0370aa1)) (q (w 0x1e43328ca5994a 0x3e5e1d48ce09f2b 0x3d8e2068f630821 0x4840e44f998542) (w 0x34c0f94f9b815e 0x3e7e27580f09f3b 0xdc215fc2bf0f49 0x1d745be47a5874e))) (q (q (w 0x3e8e1ee8b1c9f43 0x103420983350541 0x3e96264844a8543 0x37a2314c01d0c51) (w 0xa867cc82a10572 0x21fa15cc5330931 0x4645c04f998232 0x3e9e08c89b69703)) (q (w 0xebc1bb82d70825 0xebe276863e85af 0x28ca7d4c21b0ce9 0xaa27d5c06908aa) (w 0x7d40b842a98e52 0x37742878d888e53 0x3eb609a8f609b13 0x22fa7d5c1351f55)))) (q (q (q (w 0x38bc14d4faf8406 0x3ec610b8e009c5f 0x104c20683d119c1 0x3ed619a89709f67) (w 0x2dca7dbcac90025 0x1bbc4ba4b73826e 0x1ecc3c08e2e9f73 0x34de69b81709c5f)) (q (w 0x3eee6ee8d731849 0x4427dec6e112b1 0x97c443411184a2 0x143c19c8a769f7f) (w 0x45c08f883e94ef 0x3f0e06680ea9f83 0x3f1626484ed001d 0xe127e3c1010aa1))) (q (q (w 0x2bc41bb4fc99dae 0x18ce31988a495e3 0x20327e5c14514e1 0x1b7c4c34fcd822e) (w 0x3f4637189729f9f 0x3f4e4338075139d 0xd0a7eac10b170d 0x3d540b94fd785fa)) (q (w 0x12127aac3b10216 0x2a9c6db4b5b96b6 0xdda6dbc3b10216 0x175c6e54fd99bc6) (w 0x3a2603c8e889fb7 0x2e1a7eec137170d 0x38ec7c24fdf8262 0x3e1607d81229c77))))) (q (q (q (q (w 0x3f862bc85250c25 0x1de2666cccd038d 0x97c7aa4fe39252 0x1eac2044f55841a) (w 0xcec0398dea9fcb 0x7ca6f5cf8704be 0x1efc6704fe780b2 0x3fae19184109fd3)) (q (w 0x3faa6e3c2091b8d 0xd3c16943db87b6 0x3fae04b8490869f 0x3fb62be80970931) (w 0x3fbe11f838f0855 0x343a2cfc7890b3d 0x1bc77c4285850a 0x343e0378b7c8f13))) (q (q (w 0xed61da832d0825 0x274a3dbc7250f6d 0x47c7e64ff18dba 0x19dc33c82d09f9b) (w 0x11fc00e844085a3 0x35cc3784ff3890a 0x3fd605281c89ae7 0x1cca28ec51d1351)) (q (w 0x3fde08689a9820a 0x18a65be82630c51 0x18aa7fcc0cd0fe9 0x39f200dc01b003a) (w 0x197c4e94e7d8fe6 0x25cc32f89649ff7 0x3fee7fd8a249ffb 0xe2a7ffc10b1c09)))) (q (q (q (w 0xf8c1c1429d853a 0x194c4c24a85950a 0x90430a5001931a 0x1264029848ea007) (w 0x401e0aa838aa00b 0x22731c3b11cc5 0x33fa804c51b0a4e 0x8ec6514cff80e2)) (q (w 0xb3619d82cc9947 0x23e2803c287200d 0x283a805c9050cb2 0x1b94514500d8dd2) (w 0x404649487eca01f 0x215253cca791149 0x38c2809c2150762 0x35944ed501584e6))) (q (q (w 0x28745028a111392 0x196c329893512de 0x1b8c37086df0dba 0x40660a68e8aa02f) (w 0x406e2ee85730ac5 0x27e280ec3ed14dd 0x407e80e8a110ca6 0x19dc313825f12a5)) (q (w 0x1fe4740893513f2 0x287480f86f1103e 0x254a313ca0512de 0x262433b8a191ad6) (w 0x27e432c901692df 0x1bc456d896e93f3 0x18ea313c9f90c4e 0xe2a4fcc4630cd6))))))) (q (q (q (q (q (q (w 0x17745fa4a058502 0x284428782d095b7 0x15ac384863c85a3 0x405e1d98d1a9423) (w 0x340a313c6271429 0x37fc1c4501f8bba 0x408e0488e32a043 0x189e50a86df0c4d)) (q (w 0x2622812c56d0ac5 0x2852813c9531ad6 0x405a313c6270dba 0x181a80bc20107ba) (w 0xf5443e50298b82 0x9d613a8d34a057 0x1cac3e885950221 0x198c3b8411184a2))) (q (q (w 0x404e19c90129a6b 0x1a32816c14d0715 0x87430444c38986 0x40c62cc8914a05f) (w 0x195e34086570d7d 0x3f41d081b90349 0x3c6c36041b983ba 0x1b066fc84708743)) (q (w 0x1f240b88cd30909 0x3c6e41488270eba 0x1284093812d0e65 0x2ace1c68ab2a067) (w 0xb4a81ac05f0715 0x272a65fced7197e 0x1b8447e50378bae 0x282a81dc9172073)))) (q (q (q (w 0xbf414d503da01e 0xbf612f807916fe 0x34162ed85731a09 0x21665b088591255) (w 0x107a5b0c0731da5 0x34f461f8435162e 0x15cc00780130012 0x34f62ed8de0987f)) (q (w 0x14e26f0c00302b9 0x1c4c38784ed0d92 0x40fe2d28b589da7 0x410635684690c6d) (w 0x410e0ad81530869 0x5b2528c3bd14a1 0x2bda00cc1710032 0x2bde10d832d076e))) (q (q (w 0x411642780971291 0x3d9a823c38f1dd5 0x84c6c34f678776 0xca41958c82a093) (w 0x412e0a980fe8653 0x1b6a826c4370ac5 0x35863348d610e42 0x206a5d3cd7b174d)) (q (w 0xec44204d7b8dc6 0x41461d98840a09f 0x1af2829c51115fd 0x286c213469b8d36) (w 0x415e1d98370a0ab 0x23f423182570c75 0x17b42f38cd4a0b3 0x4176370894aa0b7))))) (q (q (q (q (w 0x18fa82fc079194d 0x1ba440d463f84ae 0x418e54a88baa0c3 0x1f72832c3b30815) (w 0x247a833c4530a1e 0x15d430d50698dba 0xf5483187f4a0d7 0xf2c816881b07ae)) (q (w 0xc846ae88e0a0c7 0x143c3b88e25090a 0x209c3e4825704aa 0x35ea3b8c825102a) (w 0x1dc448085dd1eda 0x4400680070fae 0x1fd47c089131bba 0x113434b900b0dba))) (q (q (w 0x1f5c12b863b0c72 0x2424008800d000e 0x3400387e12072 0xecc47247718022) (w 0x12ee26084ba9abb 0x389634086b91fe5 0x35527f9c2090ce9 0x3fcc48085dd1eda)) (q (w 0x2a54463891b1aba 0xb3c16486dd0fea 0x3400880070fc2 0x443f0825720c6) (w 0x19d26aac00d000e 0x355481c50638772 0x40926aac7710c82 0x1a04482506d8bba)))) (q (q (q (w 0x240428786bd20df 0x1fd4351906d1226 0x1bc441288150dba 0x190400680070022) (w 0x1c3eb891b0d2e 0x35540068d6d0022 0x1dc681c89090ee2 0x40b40a687090ad1)) (q (w 0x205c12b86e31036 0x3400380110dc2 0x205c2bb846320d2 0x3400380110dc2) (w 0x18fa6aac7711212 0x1dc46aa903908c6 0x245c43986df1212 0x3db46ca85668c7f))) (q (q (w 0x2c723b8c571029a 0x25541ca4d5587aa 0x11c481249558306 0x3656238856a9adb) (w 0x12d281cc4e908e1 0x186c2d085a70a32 0x169c5ec50718c2e 0x17842eb84b517b3)) (q (w 0x247a838c71920e2 0x21cc37689ed0dca 0x170430049ed8c7e 0x1c642ee906aa0e7) (w 0x247c3918710a0d7 0xf2c2d886970e02 0x1af4837891a8e03 0x143c2fc86b50e02)))))) (q (q (q (q (q (w 0x209440a821b1b12 0x197c203863f0de2 0x340088007136e 0x1bcc63487628e03) (w 0x24344798e790b2e 0x20542c1821b0cea 0x29241958335104a 0x18fc37888290f66)) (q (w 0x36247dd891b080e 0x18fc10d850f0cbe 0x1c063808917080e 0x1f4c6cf820320bd) (w 0x20b41c688c7136e 0x40b44d3812502b2 0x1c00886b50716 0x23b423b8257001a))) (q (q (w 0x2f724d3d03b0e02 0x222c8344bdd871e 0x245c38089a70586 0x4400680071036) (w 0x222e1de89968e03 0x1c0648b86e30e01 0x26da3c9c793067d 0x5742b549a78dc6)) (q (w 0x39e612f896298d3 0x28fc4b1836b17c9 0x1a0447286f1103e 0x1c4db891b0ca6) (w 0x40ee482800d0022 0x390282fc6df1055 0x1f4c4728e419f0e 0x27b448480291f0f)))) (q (q (q (w 0x4416188730c7e 0xa6167800d000e 0x40ec48286531f0d 0x340088007136e) (w 0x21fc1e58ec69f0f 0x1ec094881b0716 0x494020801b1b26 0x1fe440a816d02e6)) (q (w 0x207c41287b30eba 0x95c10d86f11052 0x194c340802911e6 0x26dc48d903b120a) (w 0x23e40068011000e 0x6e7c382910e02 0xd74156838d1af5 0x26dc12b82551096))) (q (q (w 0x3e1c0068011000e 0x41be031801b11da 0x4a40938e611035 0x340038011024a) (w 0x41bc10c8cc6a0eb 0x3e1c00d88ed20ea 0x40ec48286530052 0x340088007136e)) (q (w 0x1bc283bc70111f2 0xa483a90771db2 0x26dc81d89050ca6 0x23e40068011000e) (w 0x6c4768f870e02 0x1b7c33589089db3 0x18c425835d0562 0x44663816f0432))))) (q (q (q (q (w 0x95c12a800d000e 0x1bc4414875d11f2 0x1af42c88c4084ab 0x145429d8f310c12) (w 0x1040b2873320de 0x209c3f9890d11e6 0x9543788825102a 0x3e1c00d88ed1db2)) (q (w 0x23e448d86810052 0x26dc81d89050ca6 0x1c040068011000e 0x80c7308d7a8083) (w 0x954092804102e6 0xa437888290eba 0x26dc81d89050ca6 0x23e40068011000e))) (q (q (w 0x6c4768f870e02 0x1cf4483887e8037 0x194c378801b1052 0x444db903b120a) (w 0x241a00dc00d000e 0x16a42a840299546 0x40e41188bda8083 0x5962b2856302ba)) (q (w 0x185a12ac4cb0c2d 0x23ce2ea87018b42 0x241625685d51ad9 0x1c486c6e1136d) (w 0x2e9a620c00d0022 0x398621c8d6d8d02 0x104a76cc1591189 0x23827c3c33d042e)))) (q (q (q (w 0x198448488f913f2 0x26dc12b864b0cbe 0x23e60068011000e 0x12d281dc57920e1) (w 0xeba837c5a70b42 0x3a3a1d7c25709d2 0x16a411d86150a66 0x212c080810b1132)) (q (w 0x1ecc39e8f8706e2 0x177447c86f11052 0x18fc00d89010ada 0xb3c16183c3136e) (w 0x205c48d87e10766 0x1c006887f1882 0xfb438842c38022 0x8c4358815d059f))) (q (q (w 0x4481d8d031a0a 0x17745fa82c9001a 0x13cc16742c98e32 0x1c642ee847102ca) (w 0x8f46da801482cb 0x41bc5328617118e 0x20a43ae816508d2 0x58416487d71bba)) (q (w 0x40942b6887f0d6a 0x205c2ee8bf5024a 0x4400389b71882 0x24041618719001a) (w 0xebc83742c98036 0x90c83589090c2e 0x1c64164887313da 0x24042ee856d0586)))))))))) (q (q (q (q (q (q (w 0x1c62088170036 0xe2a00dc00d0022 0x2b32161c15907d6 0x3e5409288e1071a) (w 0x34003881b02da 0x6c83442c98022 0x44003800d136e 0xb3e29983c88037)) (q (w 0x2b021d7c15917fd 0x40921e4c575028e 0x418244cc01b086e 0x38842ba8567029a) (w 0x177c3fa88c70402 0x10dc25888990bba 0x226600d84a50956 0x293400d843710c5))) (q (q (w 0x2e7c10d82091c42 0x129425584b11132 0x41b2431c5530036 0x124244cc01b086e) (w 0x1f5a47cc5631cfe 0x16c42b78a4d9b12 0x6c21b856b0ace 0x1bc4329899e9583)) (q (w 0x6c25284ab0962 0x16c42bb8a4c933f 0x10dc0a6856b0ace 0x218c5604a4d8036) (w 0x12942558899173e 0x267a620c01b0962 0x1fa476387ad157a 0x12942558899173e)))) (q (q (q (w 0x20b443f801b0962 0x22645cf8863149a 0x6c25884a50956 0x12c425589471af6) (w 0x3d4a526c01b094a 0x194c6634e7f8ade 0x154408089b70faa 0x6c21a8e450b1e)) (q (w 0x16c4092814d105a 0x218c21b85630ace 0x12942558899173e 0x218e43f801b0962) (w 0x1c8c620855d0e1d 0x101c44c8863136e 0x218e52683cb0d6a 0x1fa443189a71035))) (q (q (w 0x293636e87f490c7 0x1fda431c9b710c6 0x1b744db4bcf979e 0x212c2bb8fea9883) (w 0x13f428785151ea6 0x12ac21b84350962 0x3b02722c01b094a 0x163c0fe8551023a)) (q (w 0x209c3f986010c12 0x231c2d88435133e 0x2e7c72289b70be2 0x12ac62087f50bba) (w 0x15c400d84b1094a 0x5c403188f89c8b 0x209c092875d0fe6 0x2b042b788f99052))))) (q (q (q (q (w 0x3d4c21b8435133e 0x17c446382031b12 0x26dc722882d0b62 0x31043fa85dd173e) (w 0x6c25284ab0962 0x23e647c85669583 0x1fd2722c1591af5 0x1c4a44ccc411132)) (q (w 0x1a5c722815d07da 0x209440a850f0d7a 0x22645cf89b70ca6 0x10dc2b587e90d02) (w 0x316462087f51582 0x129425884ab10c6 0x12ac73f87d50036 0x2b042b184a50962))) (q (q (w 0x158c2b8801b086e 0x267c00d84371582 0x1b846724899936e 0x12c425284ab1132) (w 0x1e745d148998036 0x1984720499f84be 0x226644c89b69583 0x37e2020c57b0081)) (q (w 0x17546fc4c598bb6 0x298e1218a629c83 0x32de0b88cb702e5 0x3b82722c6631441) (w 0x205a73fc71b0a6e 0x205a760c13f0292 0x30ca770c08900fa 0xee410686fb14b6)))) (q (q (q (w 0x297610e8a5c9fd7 0x40ee19b82050825 0xa6a1f0c2ff07c1 0x165c30550619a52) (w 0x34da838c50720d3 0x2ddc45c507580f2 0xef456f4b7790d6 0xecc58350778216)) (q (w 0x3e4a83cc58f1456 0x13bc0744f938076 0x41f611c907b81e6 0x5c283fcb09163d) (w 0x420609b836f1066 0x3fe2841c34b1435 0x89c0c080e9022e 0x42162f485649ff3))) (q (q (w 0x297258dc3b31635 0x41925cbc511172e 0x26cc58d50658672 0x16e427f87dc9367) (w 0x42265f28a02a10f 0x36b63408ded1b59 0x42c1b9812f1dbd 0x3b7e8448a249bdb)) (q (w 0x3aaa844c6e113c9 0x410c625508b9a76 0x5c2847c91f211b 0x3c6a848c069008e) (w 0x54c638509380f2 0x351e7a58d4698e3 0x34a603c8d2916fd 0x25746948ddf13a5)))))) (q (q (q (q (q (w 0x224c46e802d0406 0x54c0ac8c711972 0x351c1398287029a 0x49449f8a030c76) (w 0x169483e8008850f 0x5346254d478b5a 0x16b42d280089bbf 0x329c10788b91e97)) (q (w 0x224c03c826f1f26 0x118c23489d31bbe 0x2aec49f82870abe 0xeb41a14287824a) (w 0x2c1c59f8bbd05fa 0x207c3ae878120f2 0x1ad451586f11052 0x3e4c4e986730b1e))) (q (q (w 0x96450e855f08c6 0xa1c0928abb1406 0x9ac16a826f12ba 0x7d40744287927e) (w 0x1fcc59f860510d6 0x1bc441488270eba 0x3e4c2d881eb0b1e 0x7ae01681250ac6)) (q (w 0x3a445c8c7711b9 0x31de0fa820f0406 0x8642888f1b0de1 0x31dc653507980f2) (w 0x274c03c907910d6 0xa1c0f5856f0aba 0xdc16082e505da 0x24fc137826b005a)))) (q (q (q (w 0x7ae0928abb04da 0x7ae0f58ddf1125 0x22143c4691781 0x2f067c985a70b42) (w 0xa1c5e08c711895 0x3aac0f589f50ada 0x2894318828a83d7 0xe543908db1205a)) (q (w 0x132c0f182291326 0x161c2788c5d0bea 0x3e4c2b385651456 0x24fc2b88181030a) (w 0x78e4ae8037005a 0x207c45c83bd160d 0x13c462e86f10b5a 0x159c2b28a2b0b0e))) (q (q (w 0x3b7a145cf930b1e 0x78429788b9077a 0x18c662e85f509ae 0x237445c82031b0d) (w 0x16c42c585e9038e 0x13dc27580ec98ef 0x35d44358c770c62 0x1632318c5f90b62)) (q (w 0x13d462e80d703be 0x135c43580ed01e6 0x113465984fd0a22 0x1f243f986310ad6) (w 0x1bc440f8827147e 0x274c4ae85451456 0x78c449828b0ade 0xb0417282f105da))))) (q (q (w 0xec01b895d04d6 0x17e41378003005a 0x2aec136893f1406 0x159201bca2903d6) (w 0x9bc2b68bc10bb6 0x78e84587f483bf 0x7ac01b81df13e9 0x17542b240379452)) (q (w 0x101450289b283bf 0x7240fa823d1326 0x1fd423880ff034e 0x23dc221908b11ba) (w 0xb0416282ed05de 0x257413884f10bbe 0x9642a685670aca 0x7ae0ef8a2b0076))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,1261025489527685125),(13,1335409),(19,128450877253388956818538501),(20,1878056573507633157),(27,1144032514127732862),(28,13577312602189103489072),(32,1013417678835228820),(34,86441664369572614550798343),(43,113260906135695),(48,59847953106111429574983815),(61,178283314408939000453610389508),(64,8523301086194899755143),(70,7969930299079226695813),(80,900812294652559497),(81,1080987069898621072),(85,277323052425788736680382013444),(86,9887945740058838016004),(95,544755581855044992760196268165),(106,6862963503626974257287),(132,14942159953224739758086),(136,20771337599837721755763337266649415684),(137,19949194611137382822494212),(157,212945636025492529259076435972),(161,716156463525953656),(178,347126234128313064969727611938515478265990),(199,2150128559605231334346751075393563),(205,986374640124461203),(220,103914654621847),(225,66497856775238581576958099),(226,8117414157133615939717),(235,86441664369572614550757395),(239,1013430327178879126),(240,67405731857672160349945996),(241,628938829884007941536610238585),(244,552174456161016907438387986568),(245,345764273710587777789199904508872292810873),(246,57430876234641815261855886),(261,10330307299411780313096),(295,14647012062339038109700),(296,548888),(297,16108069005),(298,77379554490087315038904480),(306,10773132750418941878276),(307,10773348923201055662084),(309,11544101029),(311,11275640964),(312,11544076420),(314,2150098843603716459575852614696964),(316,2150158273491089243907087965470759),(322,9408884439712303341743),(323,1040455223477985487),(324,9408924968811890991249),(326,1035923583082487942),(327,1035927981531652230),(329,119989097659022580941733892),(330,1148548761293144223),(332,4464580475937247068192),(334,7010596014557349847190),(336,1000352270494138392211066626080),(337,7674638256168252801037),(340,402911604467305548626650698080924291088388),(348,70125999545369695016329352),(351,311992928758686608703401328670),(353,968380035039019167),(355,11806353092076256960529),(356,5679552583145823465645779762487316),(358,89464680084040120937947153),(359,68010194889099754821902481),(360,13577884560991651110985),(361,102266259734690),(363,96725429056282854917668884),(364,1711436584655921197),(379,8744747577974843482260),(382,732891939054826197901163962393),(389,77378373727311667563593878),(390,77380144857966262831538351),(392,5192891141994123632034088530215056),(397,9445881515601102094542),(402,14610298719827592028177),(404,17614096561584327188257083269163917359),(407,1387177408666705956),(408,14610330271413866733609),(409,1248986025796747394734326425294449235749904430),(417,277330607695589446404865884176),(423,8892168410377017901201),(434,12987016787982040137801),(435,123709488029855),(436,309519165813126863475016474677),(438,160950945671151468505186172948),(464,11843318662559812943920),(466,855787295844065437),(471,4503227301542266204636248473313425),(474,11806208965891655467037),(482,12886450332),(483,12685009052),(484,1013428126947205273),(489,2150098845719631841347876782391300),(493,11806488200064071442464),(496,96114251522628260181975070),(499,1148524020670759074),(506,860288145685758111),(508,1148522919883980959),(509,1040432130981879958),(510,1148522920622260386),(523,93091014645392451370721300),(527,72846304040972138493558980),(528,1040449724912705683),(535,80273342496835),(537,10330505479785952739345),(538,887298196832829572),(539,896305396087570564),(543,1787970838340345860),(544,1459221259950268420),(549,112163609419908),(556,262474119257666047147497807878),(557,12027736550504854511622),(565,999917328668999815),(567,72846304000435343800713412),(568,1035941177416278150),(569,1035945575462789254),(570,1035945575865442438),(573,881445952805698026144964837385),(581,9408924968811891458255),(585,72846340826363998915141768),(590,12396716470724299653136),(591,1157494381789184064),(592,15053020595190753755202),(594,923326993851793540),(596,9408708772936409096342),(597,932334193106534532),(599,262474118076966323544475885574),(600,986377388634980484),(601,1148524020133732502),(602,119860593524899),(605,12101532537847171063878),(609,13429734148748914237484),(611,4612122919272651685917),(614,9445818464106941358256),(623,13577312604388730724400),(637,77077544328550300773507217),(651,1148550411030372511),(654,70126220906301878401376392),(669,12987070831176427241489),(671,1040442027190591623),(672,77077913371520365246292130),(685,15089914069593136472110),(706,1860038329325281306),(718,262472305979671133941301526556),(719,307041169708493860410606764060),(745,2555846082063747991168796903096350),(787,876598),(788,881497936615941439803562860549),(793,30527775301255134706008105),(799,12886237208),(804,13134545706772720951337),(806,126457259958377),(807,126451958226985),(811,111225787599531549271654441),(824,128108541313065),(826,4464580475937247166496),(829,871608923411475771952847912968),(830,1044962120432017543),(835,309519165997544756919495245870),(838,13429734148748914294828),(840,16108069036),(841,15053034108739421585474),(842,15906472108),(845,500914421643819640010504582637496452988972),(848,13503584176538181550126),(850,111225787599526599590420497),(856,1080995317645164718),(857,1144045712428351662),(864,69521425955105635424600263),(896,9445746397715938082976),(898,1441187618040832017),(914,1751936540138848260),(915,67102393472023290916814995),(916,1261096408027676680),(917,1787965337157812228),(918,29319919527889374464344072),(919,1751958533056086060),(920,1823994134176776196),(921,1842008532686258180),(922,89464348029142593159110694),(923,229252201357332),(924,1769972931565568044),(925,3514653),(926,3547445),(927,28412966809682178847457300),(928,6247229765882245932743214602797062),(930,105565331071040),(931,3186959),(932,3481873),(933,3547409),(934,7932928701997742473364),(935,77077913200374231879377053),(936,968380035106267295),(939,3449113),(941,3514649),(942,3547417),(945,262470492037476332793191841836),(946,3547421),(947,3383583),(949,3547423),(951,3252517),(952,8486470657789723353222),(953,13577312604388730724423),(954,869295895434592406),(955,77077212287150924137488534),(957,3449129),(958,3481897),(960,3547433),(961,14352044320389790793794),(962,14499618272979467206722),(963,1783483730447679532),(964,123615875086324775648419849),(965,1819512527466643500),(966,1842030525603495980),(968,152458630924802334858062705820768063848457),(969,123615026459538941398024208),(970,194067829268500),(971,3121461),(974,209460522156052),(975,3383607),(976,3547447),(978,169337474686996),(979,77380144799410671112659097),(985,3547457),(986,3252549),(987,1463706163987136516),(988,1040453574142976135),(989,3318085),(991,14942340130748496445506),(994,12138466567739165966416),(995,257515709381282286892631638024),(996,3514697),(998,80273342496875),(999,65289115526649130328965268),(1000,14610298737421724516418),(1001,756685010740740136),(1002,80273342496868),(1003,900800198816596040),(1005,72845418376549429549342860),(1006,29319919505397767626555414),(1008,864771401797632064),(1009,58337533764408135539343493),(1010,9371954918371362455710),(1011,105565801250971),(1012,80273342496892),(1017,3514721),(1018,1143994578694602878),(1020,3416421),(1021,3449189),(1022,3481957),(1023,64987179224159200287596694),(1030,1080944183911415920),(1034,3481969),(1035,963850593599782998),(1037,819735405523927094),(1040,3088753),(1041,633898145016036472503902929055),(1045,1035908187637710950),(1046,684627416702812184),(1048,229256563884092),(1049,2531609),(1054,38387453493361538668937248),(1055,1008886589873487968),(1056,4685909879624235917343),(1060,1148550411701723343),(1061,657604719426961424),(1066,30527775292244086824968224),(1067,1387164214124421140),(1068,7379454317793766481929),(1073,7932757550916841644097),(1080,905298849701363728),(1086,563003284097843229),(1087,80273342496820),(1093,4612194980714175078429),(1099,9408924963313057587320),(1100,80273342496881),(1106,1387164214594281513),(1112,3568263527607189246879915393821370851401130001),(1122,1148518521434792086),(1123,711649014467035166),(1130,9408663730892821413952),(1135,596754806935844924858555269256),(1137,4612194975767178092576),(1139,7416248718502241697832),(1141,972895730300788883),(1143,277318820447446740839849852944),(1144,85766269542453),(1145,9445746396066469306528),(1146,109959283810345),(1148,7647003275660830321331304405401625),(1149,1035937876733272169),(1151,7932964725840985636894),(1153,262470492037476336092465086468),(1154,8486515704233505390726),(1155,1387164214124249093),(1157,77077913344508114605703313),(1158,80273342496855),(1159,20771337592410081520240230993746149422),(1160,1391669466240679972),(1162,309519165702428384634585186336),(1164,15436021847),(1166,1884247),(1172,1878056573977665577),(1179,7969862735736215904406),(1187,119860593524856),(1194,4381532849361260330193336778539156),(1200,1491011),(1201,1878060425221546020),(1207,25502941291),(1208,14610298723676822274079),(1214,824242854582845560),(1221,77380144799411770624311449),(1227,4612194980714644938793),(1229,1148541615004549172),(1231,37783101282031963524636692),(1233,9408668240540165488790),(1234,14563614787),(1235,80273342496823),(1236,123615100264518088329838596),(1237,13577312605488242360365),(1238,9445818456959444811977),(1239,8892344063958369771673),(1243,80273342496888),(1245,131949516365876),(1247,1144024264971591785),(1253,1153061707239137463),(1262,99135754523020228232028167),(1270,10939588632),(1276,1040449724912836774),(1277,869299742987010207),(1283,77378373727307818400473245),(1288,631419546256445733528854118550),(1289,881519697280694527320983674912),(1291,9445818464106941120684),(1293,869298643609600157),(1295,633883637574137181230851162269),(1302,11806208974138932191261),(1303,1589788262325731348),(1304,77077913371508819166044296),(1305,28412966809682178847457288),(1306,3579060201952221798408),(1307,12618009843414641926169),(1308,1148536666665377990),(1309,3383639),(1310,18740379517029239962648584),(1311,3416445),(1312,37783101264009320020279328),(1313,194072191795292),(1314,4612172460519766851616),(1315,544759509646406076895413289100),(1316,11806353092076257017881),(1317,3383679),(1318,1143994578694602873),(1319,1013428127551529110),(1320,1387177408263856153),(1321,68010047175512486482985096),(1322,633883637721715641268445642897),(1323,65289115531152180200521864),(1324,119307280253000),(1325,3121473),(1326,11806353092076122742801),(1327,833250051756654632),(1328,2892097),(1329,77077323035185857238147225),(1330,9408852908468805836959),(1331,1148536666664984726),(1332,7969669049061636210718),(1333,111225640025578959729721392),(1334,977365238222078024),(1335,1148550411634352318),(1336,9408668240539762811030),(1337,1148519072331456662),(1338,833201119059836952),(1339,279803768797938281253037219872),(1340,1445711009750097961),(1341,1040450275608436886),(1342,833231906056503320),(1343,123709487833241),(1344,8191327264457543114887),(1345,1035951067718557792),(1346,70124818809623892112752776),(1347,990910679036272788),(1348,633902376256405123706014400657),(1349,9408924976506190790818),(1350,7933005284632488460420),(1351,77077913200372032856121497),(1352,900806795013726238),(1353,2080855),(1354,140202162249881),(1355,65287861030954679275782280),(1356,84122639171612),(1357,869296994543485073),(1358,833250047327371304),(1359,8560262140434176327816),(1360,9408924967160811716770),(1361,3416373),(1362,833258850064728118),(1363,154485410668564),(1364,977365239832690760),(1365,972895730502197383),(1366,972890232944042131),(1367,1080947481573662744),(1368,8781695141206178586793),(1369,7121298996998146695318),(1370,13614165544744260255752),(1371,2398346974700163596320),(1372,7895931627206777421888),(1374,3449209),(1375,9408924972108614082722),(1376,4464621028124498665492),(1377,77380661308242536426627225),(1378,109959283875945),(1379,1040432681274646678),(1380,999920078253432979),(1381,703187724824897537175839735820),(1382,101166009729078),(1383,77380144857964061660651685),(1384,72846340961476933524832328),(1385,209460992057364),(1386,563000534983155732),(1387,563003283292266516),(1388,563003283292266521),(1389,140202833797270),(1390,563003283292323869),(1391,4612100382582011887636),(1392,37782658519624205663019028),(1393,14020088508101866258492),(1394,1711436584387575837),(1395,972890232944042132),(1396,64987179116064012466552977),(1397,106389051217826614903808017),(1398,65289410679057909309161617),(1399,4612100385331395133472),(1400,1337602078234935316),(1401,900819989153259574),(1402,65288783381671362859958405),(1403,2535558721303479567159450793091080),(1404,711652310518341665),(1405,3449161),(1406,66525352976425),(1407,257520848090832965900962103304),(1408,8302034753246813823136),(1409,10957874945921974403120),(1410,208923115102268),(1411,229256563753020),(1412,194072191664188),(1413,4612122918174146920480),(1414,1387177409069359140),(1415,140202833617055),(1416,633898145016018457555637633181),(1417,37782916796576829731733536),(1418,13134536684180303421481),(1419,65894390187793823386845316),(1420,1080963974516547638),(1421,4611978786491584512032),(1422,2398355985748044546068),(1423,12987016787981905764384),(1424,633898146676441616215547707565),(1425,4612122919274463854624),(1426,9445818464106941382829),(1427,1085491218744877213),(1428,176480005750844),(1429,4612172442924828983328),(1430,1441249191900184608),(1431,279803768724151286813908172808),(1432,9445881505702342918306),(1433,1261090910939324424),(1434,12987016787982039638033),(1435,12101532538946816909380),(1436,99135643779503741924089881),(1437,77077212197062438848536726),(1438,1080973870121197640),(1439,10330613552982870114321),(1440,1261090910939324436),(1441,1711436584052170821),(1442,61151911480016112704235382378603331625),(1443,99136086609449551411879944),(1444,99136086609449551411879961),(1445,66497856896837421320347788),(1446,257520848017045989605989679112),(1447,8855193813449733382184),(1448,99136086640987943144570948),(1449,77378373727300121617735825),(1450,37782916774043986845630496),(1451,279807698323500492044639010848),(1452,1148538865956675741),(1453,257515709381291294091886379016),(1454,900799097895395409),(1455,66497856775238581711151237),(1456,10330361345906179227665),(1457,29319845686869884097691656),(1458,2433305),(1459,1153061708312879287),(1460,176480005619772),(1461,4612100385331260817440),(1462,1148548761561579679),(1463,1445673074249875464),(1464,1261089811427696662),(1465,819741999438700567),(1466,154484940767252),(1467,5152276789770190108116287410634768),(1468,10330505466592283009046),(1469,1148548761762848927),(1470,10330415389651463372805),(1471,89464237222577360865640456),(1472,8117414157133750182035),(1473,62870636653085369849487502),(1474,7046949003121733664788),(1475,2213847997219260776468),(1476,10330415389651463487507),(1477,72845455256526777146785932),(1478,89464237222577360865640473),(1479,87421711728787),(1480,1148548761762881695),(1481,8523260544995784310824),(1482,235299515310100),(1483,240188175608732311526922518545),(1484,4868332964281059952614886513688712),(1485,100066833457192),(1486,66499000599473590939918484),(1487,1008926177124515936),(1488,4612122919271846371357),(1489,1711436585461653596),(1490,1711436585461260333),(1491,4612172464368527114300),(1492,120960775782469),(1493,68010194893611054185111712),(1494,11806479192865219412000),(1495,11806479192864883712025),(1496,1013429776952729733),(1497,89464347903039054343880729),(1498,89464679944432381115809817),(1499,77077913376038257987813548),(1500,99136086640974748803276808),(1501,569520428081633533429688893576),(1502,89464347903039054343864345),(1503,196271215050812),(1504,1013428677239939205),(1505,1013430327178879174),(1506,972895730301067411),(1507,968374535333118072),(1508,1148541614467588279),(1509,9408911456361258516642),(1510,968375085223272584),(1511,13023545444972391202824),(1512,109413756493959),(1513,1148541614534877334),(1514,69521204589656107308613785),(1515,15089945617330784911409),(1516,9445746394416463552672),(1517,77379554463065167451390111),(1518,968380035038994585),(1519,77380144799408473029337248),(1520,77379554476576516559077533),(1521,65289410679057909577621637),(1522,1711436585461653564),(1523,140754602934383),(1524,7969822190145161576581),(1525,990910675210543237),(1526,131956831363177),(1527,1040435979876753583),(1528,7010591510957521100935),(1529,1148524020201087142),(1530,123709958054038),(1531,66497856896837421320347796),(1532,309519165702428384634584989728),(1533,99136086640974748669124625),(1534,131949516365865),(1535,4503148070054836992469201363058833),(1536,515043811359123902082040602744),(1537,140202632265839),(1538,1445724207446794300),(1539,85770296107069),(1540,2535581005434108737882547497992209),(1541,4665489063924219245439207366377620),(1542,140754602934335),(1543,1080973869852729385),(1544,77380144799411771899838671),(1545,1080987063992262752),(1546,109959283810356),(1547,109959485268073),(1548,1878069771674361916),(1549,1661896989560578108),(1550,539804123523457941504101761078),(1551,1148550411634270377),(1552,279807093712985176152765308945),(1553,77380661164109754017374368),(1554,106389641527147772022104089),(1555,17046634551),(1556,99136086640987943144554504),(1557,119860593524860),(1558,17614238560735380151456110419145769004),(1559,123314603042287727034376258),(1560,12986944727639021322271),(1561,11806425149670160670752),(1562,8301904129062719258757),(1563,3023129),(1564,968361341395042451),(1565,869296994543140880),(1566,118761685573767),(1567,4564081967666118052877509807964262),(1568,80273342496895),(1569,7584161833),(1570,869299739899117598),(1571,9408843898520101027960),(1572,67102393472023290447011975),(1573,17047142521),(1574,139652339015766),(1575,1148536666665377993),(1576,1004420928095117432),(1577,8855162322339282550812),(1578,15436079224),(1579,968384434158952568),(1580,1013428677844263047),(1581,62870636594536924620849285),(1583,62871559003799854209179781),(1584,8228216236355917185054),(1585,53199119357155448965939336),(1586,12987016787981905797152),(1587,99135754491495030840434713),(1588,549710364511243523566135820422),(1589,69823436013043914066395305),(1590,7932996253789706584092),(1591,869283249304879120),(1592,9371914363979785339006),(1593,12214853752),(1594,195720653897795),(1596,12214829177),(1597,15436054649),(1598,990910678700294285),(1599,968361341193584760),(1600,11806353092076257116189),(1601,2271892346101135253292025345753104),(1602,1040453574210543817),(1603,122060220735638),(1604,1148536115969843359),(1605,968374535333118076),(1606,152464114477134587713712420648475194359824),(1607,999917328065290399),(1608,208915598762076),(1609,14362337400),(1610,114859759342597481028755488),(1611,1711436584052072507),(1612,3088665),(1613,1004420922860339230),(1614,1459210814321369092),(1615,77380661380308928101482672),(1616,17047404664),(1617,68010268698602296885616785),(1618,4464580457792821952520),(1620,9445881516150925017278),(1621,9408924972108949561510),(1622,1148550411634532553),(1623,1148522920621867038),(1624,8228216230858358964254),(1625,99135754491495030974652441),(1626,11806488233050628382752),(1627,5679245544697083730338796531679238),(1628,108312969494662),(1629,11806479192865621934111),(1630,99135754568056224505602065),(1631,69822587363727434275111062),(1632,37782916796570231319560221),(1633,9408879932265995960510),(1634,127008023060630),(1635,4464580457792821968916),(1636,3088713),(1637,9408924972660920205478),(1638,36558191927280464109599749622318907532),(1639,4464580475937112850464),(1640,968378385771577503),(1641,122060219670551),(1642,119860593524788),(1643,131954818097257),(1644,2271899778577775274351287710793772),(1645,126458199482454),(1646,1148550411701772454),(1647,1148550411634417830),(1648,14905446628855839596585),(1649,117659958976598),(1650,981902380337037398),(1651,77077322904561673680732317),(1652,4219251282054889266484086431613062),(1653,8191327264456334934136),(1654,972895730301067399),(1655,972895730502393991),(1656,7969930301278451712136),(1657,4612122919272316133405),(1658,17614096554156082120614521895129235460),(1659,19647332235236435579551764),(1660,65289927277984856847450232),(1661,15436021815),(1662,981897982156013608),(1663,99135754586070623149301765),(1664,17047142520),(1665,127008492937417),(1666,123709488226505),(1667,927837191354343567),(1668,70126220906306276918108296),(1669,1085487370991116408),(1670,62870636594536924620898437),(1671,10330415394599735599109),(1672,38388006873149807557795872),(1673,38388006895682649101434911),(1674,14362787961),(1675,4612122919272316141597),(1676,1148544913472209071),(1677,4612172442925433061408),(1678,122408425186410819356295234),(1679,14362279991),(1680,119688342092277903713206338),(1681,8228216240753963761694),(1682,1004420922859872286),(1683,1148536114828992671),(1684,250085952787394322802864758806),(1685,111225787599528250737033264),(1686,53199193144132843315757192),(1687,8855446076609772716231),(1688,77378373722800370482413725),(1689,12987070831177568362525),(1690,111225344864155832655675433),(1691,29319919473846178935914504),(1692,29319919473846178935898120),(1693,1040450275608019079),(1694,77379554463065167384281233),(1695,14362787960),(1696,972895730905194655),(1697,70125667467947571359654023),(1698,1143994578694602807),(1699,547227834528895546174341185669),(1700,8560262142083443769477),(1701,66498484090639526938181777),(1702,1153061708514181295),(1703,72845455265533977341075596),(1704,8227810860160369786912),(1705,7895918079571503816727),(1706,19647258425753687946420244),(1707,12986944721041146568736),(1708,871608923411475773052359835680),(1709,2990405),(1710,89618586804285),(1711,7674638256168252850309),(1712,596758434082315238355125010601),(1713,12986944721041146249247),(1714,77077913371525862804349097),(1715,1148538315999994054),(1716,1148550411634417862),(1717,1711436585125814325),(1718,4612194982366663966780),(1719,122608969900183),(1720,549700692145365843807275499662),(1721,23690420328),(1722,12986944728737324933137),(1723,7969822190145161461893),(1724,1753270),(1725,819735405523927161),(1726,65289927228437014676447380),(1727,311994441502579288907440308268),(1728,14056855885013754445856),(1729,14020088508101866037301),(1730,999917878961954969),(1731,4612122919271846379549),(1732,4464621025928227135520),(1733,131952670613609),(1734,4686035998005518393373),(1735,57430433512784046031290513),(1736,972895730301067417),(1737,111225344855152483302383633),(1738,69521425950597087591841926),(1739,8486475169636828758150),(1740,65288783381672462371586183),(1741,139653010104416),(1742,7969822190145161560199),(1743,1080973873006977129),(1744,6493974569610265034833),(1745,12986944724889504325663),(1746,55616491367525793297211525),(1747,12618036868861838041110),(1748,59243416400319521383055493),(1749,77380144848956865694474416),(1750,37783101291044111051563044),(1751,14020088505352482988085),(1752,4612194980714980483113),(1753,12986944727638283100185),(1754,10330415389101976133654),(1755,3578961113414436593686),(1756,9445881516150320775343),(1757,77380144799411771899830473),(1758,544991084275998761),(1759,990910678767476869),(1760,15034138720),(1761,123159664599136),(1762,711654512695975969),(1763,12986944727638753157151),(1764,69822882502617717389164677),(1765,1153061708514517214),(1766,4462669916623847844076646281920645),(1767,13909313446075121041416),(1768,9445881514501254799550),(1769,9445881516150522241214),(1770,11806479192865823432736),(1771,65289115531152180200521876),(1772,4464580480335830614024),(1773,15436030019),(1774,206716307120201),(1776,6715326495144419672197),(1777,2924853),(1778,118761685901462),(1779,65289410566464070132859025),(1780,14905446628856040955950),(1781,279805884676286938696990752785),(1782,2029380558681591226393),(1783,1148544913069760719),(1784,1148544913472086175),(1785,1153061707239112815),(1786,9445746397715736297629),(1787,77380661308242536426627217),(1788,122060287959175),(1789,72846340682231216505757705),(1790,968375087236694169),(1791,1035941177416278183),(1792,10330505461644010897425),(1793,544997683828957251),(1794,1387144422915022868),(1795,12986944728738600050713),(1796,9445746397716005183648),(1797,11806208975238779346969),(1798,9445746397715199426717),(1799,11806488200064943775769),(1800,11806208974138932191257),(1801,77380661308244735987212496),(1802,68010194893606655735627935),(1803,1148541614803345562),(1804,1153061706366836926),(1805,65289669010057028514816133),(1806,77379554490087314971697305),(1807,111225344864159680946511889),(1808,981897982155882520),(1809,2695489),(1810,54504919637412299927881254596147462193),(1811,62871706577752443885592712),(1812,72845344589573134576918664),(1813,77380661380308926490812592),(1814,69521425955105635424600198),(1815,8782540869556344792471200375939080),(1816,100616455241791),(1817,7969822186296669438085),(1818,1040432130579177622),(1819,72846340934460285912645768),(1820,65289410679057909309161607),(1821,1080990367828877417),(1822,1080985420429500528),(1823,55617081717386495296446597),(1824,1013430327178879111),(1825,4665409825786960047547857780129925),(1826,1080929888313614377),(1827,9408708772936610529430),(1828,65288783422205408773832849),(1829,7969961814377993674887),(1830,9371954918370355814558),(1831,1711436584387518493),(1832,12986944728737324982289),(1833,8560068465856640852101),(1834,1878069770264682541),(1835,131957436235919),(1836,12886450351),(1837,66498889973052344076763197),(1838,107599010140683813456879657),(1839,1080973868241920017),(1840,7268580177124371767356),(1841,11806208975238309601309),(1842,10330613552982870097937),(1843,534855083523314630902685024391),(1844,77380144799411770892746909),(1845,122060220711065),(1846,12986944727637813633041),(1847,12986944727638752878617),(1848,1148548761762783375),(1849,13577880060690827116624),(1850,7121267464103569645718),(1851,13577312602188096593959),(1852,15385071003414905135145),(1853,9445818456959310438560),(1854,1932159145617375264),(1855,8892344074404938391697),(1856,1148544911525994665),(1857,1013428677843869843),(1858,1040455223679312073),(1859,107599010140684363212816420),(1860,84628017435291377369079833),(1861,1040449724912705686),(1862,77380144799411771630887057),(1863,66498889973067737440952468),(1864,17614096554156082120668585983056642079),(1865,1148536115432972441),(1866,339227006414595908330892869664),(1867,1585320401457225760),(1868,6198813155830516449320),(1869,119305065381912),(1870,707149264137011320),(1871,6752283041383941660822),(1872,963862685005815845),(1873,900799098633592913),(1874,77378373754336014173970577),(1875,100065759666200),(1876,999917878961954963),(1877,17047535737),(1878,77379554481079565961142425),(1879,119687567288493311217205314),(1880,596747854320938922644857962632),(1881,1153061707239252167),(1882,120959769190533),(1883,8117540284314414530693),(1884,37783101282034715055587360),(1885,126035128889807458126962729),(1886,9445881510102470025350),(1887,77380661380311125580972207),(1888,7896030706402270937174),(1889,1035941177416278159),(1890,89464347812963213304201221),(1891,96718677692073663508422681),(1892,89464348029142593159110664),(1893,1148550411634614494),(1894,77380144857960215047700649),(1895,7969822190145161552008),(1896,11363757354888204820521),(1897,77077286141691661699842238),(1898,1711436585126060123),(1899,869299743725289634),(1900,1148536114761744543),(1901,1711436585125765173),(1902,11363649245956354154516),(1904,7895895594564756512854),(1905,8302025743298779676831),(1906,1013428127618293917),(1907,65289927187904618030112904),(1908,517249969057446105599272303691146228449284),(1909,72846082535910472508784797),(1910,277331515939669825596911108140),(1911,77380144799411771899764896),(1912,4381493223491685054086858595696774),(1913,2150098845719447346883892655210500),(1914,1000352269719158943043914375200),(1915,100615985537171),(1916,15089828501747556081668),(1917,517249969098023311461261407400700556984364),(1918,12987079847173117173777),(1919,4503148070659668846165739286274198),(1920,68010047175525681025196180),(1921,824246153117728888),(1922,279807698175895012607363776544),(1923,68010047270111171421732997),(1924,140200484135007),(1925,1085495069048692902),(1926,1013431426018943096),(1927,1013429776952729720),(1928,9408852910118408527992),(1929,77380144799410672119316625),(1930,1013432525396369528),(1931,58337681405931764137042065),(1932,2150175607069896720337864199553028),(1933,7647018130937722546051923184918536),(1934,15975272216736261414920),(1935,1148541615004549240),(1936,648558482005630985),(1937,693314430017724973846223855638),(1938,574473699433001609407595872390),(1939,631421964071222995437049077910),(1940,29319845686888028388589600),(1941,1391629878721429524),(1942,7342632904284024488068),(1943,981896882308636792),(1944,12987016787981905371153),(1945,2150098845719631791801134055735300),(1946,77380144799410672119685280),(1947,648584319253864473),(1948,77380144848956864352297136),(1949,10330568530181138620436),(1950,66499000473372251483439244),(1951,633883637574105654933947916441),(1952,837766848812695697),(1953,238048294379540),(1954,21103786620225480697445307646606786604),(1955,131949449257033),(1956,905307647540011128),(1957,121509860581509),(1958,1144040757646008425),(1959,756688308402987032),(1960,92367097765940),(1961,981897982156275784),(1962,30527775260712291088408584),(1963,9408668240540165521570),(1964,1085495618804056136),(1965,999920078253678749),(1966,11400574282943886073892),(1967,89466672481051857104838697),(1968,10330361346455935041543),(1969,1000352269977598010409617891360),(1970,29319919473864323226796049),(1971,1387177408263987241),(1972,1004404982089474194),(1973,5645361291824506896504),(1974,122060220588185),(1975,55314223019132888737226872),(1976,10330469431197724491796),(1977,67103463518288104782012566),(1978,109962438058089),(1979,126451958226996),(1980,77075773283475643096572054),(1981,1035911485299957784),(1982,702628069370552348),(1983,126454776930409),(1984,1085495069048594558),(1985,77077544224957611994587298),(1986,702645114888167556),(1987,11806425149670160539665),(1988,1265567024185417748),(1989,30527332484806378459922440),(1990,30528070408617470642561044),(1991,26296092093637178211598355),(1992,279803768797938268057018507284),(1994,4464440851152645595156),(1995,122105418783588687511167017),(1996,707147064107106356),(1997,8117414157133615865989),(1998,67103020796430335752716433),(1999,67405252188283597323616392),(2000,15975119076206586167301),(2001,38385793119739175386734612),(2002,114912388489348),(2003,707147064107106424),(2004,36573843402994766265679897),(2005,3468379739159299039239),(2006,10330568516987066195975),(2007,711622070928416793),(2008,10330505479785952755729),(2009,1000352270494106844473351020576),(2010,119687825583426245512011807),(2011,8191345273908451582099),(2012,12214796375),(2013,36574175444402937182822425),(2014,712756),(2015,684576283170218008),(2016,1008890439170834528),(2017,62870046294216368882516103),(2018,1076480171736342663),(2019,120960776175637),(2020,7121271975400181088406),(2021,9408668240539762811033),(2022,1080948033208762480),(2023,126456723087424),(2024,131953610137712),(2025,900799098364567561),(2026,2213847997219529236502),(2027,277330607695589446404731625488),(2028,1607818055877165076),(2029,9445881516150925041883),(2030,26296350433634148407255060),(2031,26296350424615404213313556),(2032,9445746397716005101769),(2033,1337624618693206057),(2034,15347983837391013412896),(2035,67102725648525156399890567),(2036,2150158270771006118245676664365097),(2037,309519165960660268822827343897),(2038,8560226109437798195345),(2039,77378373754333265394868369),(2040,139651399491656),(2041,36573843402994766265679903),(2042,8117414157133615890445),(2043,15089733919008555704326),(2044,345762777517657473029491026064037928534142),(2045,9372026963314640625769),(2046,8855337975369738035254),(2047,1387144422915022873),(2048,1080969471806218304),(2049,68010268698602297355346065),(2050,8560262142083443753095),(2051,1040435979809448071),(2052,1085487370991116421),(2053,109962102513769),(2054,139653412601911),(2055,17046634599),(2056,1589826197825953833),(2057,34155881083301065054822429),(2058,100615380787239),(2059,38388006945207401125765145),(2060,1040449724912951449),(2061,1148541614467653830),(2062,1148550411634352311),(2063,1148544913673740489),(2064,569514685130579030131716055190),(2065,7969898764532966408325),(2066,123709958054086),(2067,1711473419906547819),(2068,106389051208812818512216095),(2069,4612122903329061986333),(2070,968378385771577497),(2071,12986944728737795022865),(2072,309519165702428374188352077853),(2073,2150158270771006118226982751887364),(2074,896320791733518471),(2075,9445881507354026451127),(2076,1035942826683719814),(2077,11806208974137992667153),(2078,17047535736),(2079,140202430685341),(2080,1148545463832207567),(2081,7932987261437885997188),(2082,689126064366452752),(2083,72846082535909921343643801),(2084,4612122919271846354961),(2085,968374535534575763),(2086,67103352950414751847989380),(2087,4685909879623765975069),(2088,4686035998006323879967),(2089,257520848090801439051752808456),(2090,633883637795502612615481524381),(2091,1387177409069359124),(2092,1044962120633180246),(2093,1148540514956050484),(2094,14362288180),(2095,1035908187637710969),(2096,257506036793989633953746829320),(2097,37783396443433098956505117),(2098,96718677764131257546350633),(2099,279805582297442755326731616278),(2100,12987070831176628936736),(2101,77077323003654061233012889),(2102,140202833797318),(2103,123709890871459),(2104,12987070831176427577376),(2105,12986944727638283509791),(2106,240188780329932554224498057238),(2107,4612100378732580282393),(2109,7637744768020833730696),(2110,62569032400989367489888392),(2111,37783101264017566357487648),(2112,215419702752330945951726510088),(2113,7121294490099111927953),(2114,986407080079646870),(2115,29319661214948090383171606),(2116,139652339056761),(2117,9371918885171531669625),(2118,76774722532778844869394553),(2119,76774722532772796280324217),(2120,10330505465492771381255),(2121,7647018130937722546051923788955673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2530986,get4 s2530986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2530986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fe2136ca7b1d55 0x83c4358893012a 0x78445c8d872092 0x16c42fa82e505da) (w 0x15944ae82711456 0x153425184a709a6 0x7ac4fa826d0896 0xec48f908d0076)) (q (w 0x3ffc65e8b7683d7 0x20a4413873d0f92 0x9c44c982ed0de2 0x3aac1408e7512ba) (w 0x1012136c03b0872 0xa2e563838b071a 0xa0413882c1058a 0x1b8c4bc8eab04da))) (q (q (w 0x112c4fa84d3211e 0x150c44989d3137e 0x7ac2b8856f0ada 0xa0414541eb8076) (w 0xb041628ded12f2 0x257413888931172 0x11b43fa81170232 0x152401d82590ace)) (q (w 0xdc75588dd03d6 0x45c0f1426d9452 0xec0f585491126 0x28aa0f1ca29006e) (w 0x16c44fa820f1b0e 0x46445c85651d06 0x159c23687f512ba 0xec13681e31d56)))) (q (q (q (w 0x28a401b81eb0a92 0x28a448f803b211a 0x125414f89f88077 0x26fc7a6856f08c6) (w 0x118c75541e38c82 0x9b62d38f3483d7 0x1cf41b783b31455 0xa2e4c986f11052)) (q (w 0xe346258ac71d55 0x312c12c895d0516 0xb9676b8382853f 0x9a44ae828b071a) (w 0x3aac140829f18e2 0x78c12c891f1896 0xde51480370076 0xee08583bd06ed))) (q (q (w 0x9d20d5c5890355 0x19945de41e3875a 0x28a401b90888517 0xa7e1e58382806f) (w 0xbbe0e087e70391 0x104a202c4b90881 0x399a25cc3b90422 0x1cf482b44f1871e)) (q (w 0x118c20f45499052 0x10608e8040883f 0x3ce22a6c5a91601 0x5042b346318d1e) (w 0x128c25685ae8fcf 0x2c5c22e800891ef 0x26ce6818948923f 0x161c27584cb19a9))))) (q (q (q (q (w 0x28162d08cd489d7 0x2aee25385ab1b99 0x35a580c11b0301 0xf74577431d863a) (w 0xc46188870c962f 0x21fa5bbc2411e25 0x353a62ec14b0282 0x5448264c778a5e)) (q (w 0x48a653c56502ae 0x14ac66a4d4f8006 0x54c43f4dcd8a3e 0xd343594ddf82b6) (w 0x11b467646d18da2 0x399e32186249bdb 0x2c243004e758d02 0x3b7e50d84289d07))) (q (q (w 0x145a70cce190c35 0x308c79f4f138be2 0x1b4436d4c23846a 0x3cd60cb8cd48da3) (w 0x88c411834d1435 0x420c52a4823940e 0x2da425c4a55943e 0x182a5b4c89d180e)) (q (w 0x1b7c4a84a2f945e 0x3cfe37189409e73 0x416c7a6c6dd12b9 0x340c63584431f27) (w 0x3ad462e4c6b88c6 0x31ac2938f929ff3 0x26ec7bb8f511a06 0x15bc60a4c6b982a)))) (q (q (q (w 0x83c7ca4c6b98d6 0x3dde3608d669ea3 0x1caa18ec4f90639 0x3e4e03884f980d2) (w 0x1544264848d0895 0x41266b9860a891b 0x7ba826c14d1e7d 0x361283cc1590446)) (q (w 0x3a1466a50838aee 0x31ac82e50898a32 0x13ac681905ca11b 0x34bc2a28562a11f) (w 0x34be84784cb09d6 0x34bc30782871409 0x3732307d05d0996 0x3cfa502c60f0b42))) (q (q (w 0x86c8244d2f9b0a 0x1c5c6e5508f9286 0x21dc2b88d2ea12b 0x34be2d2889d041e) (w 0x213c43b82192091 0x13f427485231cd6 0x253484684eb0b1e 0x4122307c60f140a)) (q (w 0x13f43078cd51a5e 0x423426584eb0b1e 0x3ce482e8a05129a 0x183e2748a3889d7) (w 0x2562275c4eb12b1 0x208435e4a058dbe 0x3e6c60348218de2 0x8346634a39874e)))))) (q (q (q (q (q (w 0x47c0908877113a 0x8ec51c4d2f8202 0x154421c8ba7180e 0x49407e84b11a5e) (w 0x14f42b68bf51c82 0x163468186810a72 0x2394635905b129e 0x1ad425384ad09d6)) (q (w 0x423622585509473 0x25444ad8a3920b9 0x14545754a39940a 0x425e82d8dca95d7) (w 0x124284cc15110fd 0x1b744ac509b810a 0x37de2998df6a13b 0x135a726c4a31c99))) (q (q (w 0xd8c752509f817a 0x428637189589d4b 0x184a7e1c07d1f85 0x8841d74dcd9b9a) (w 0x316e0458c5a875f 0x1b8c4ae8e471281 0x13ac30b4e478dba 0x391c4ac50a38c36)) (q (w 0x16402a856a9c8f 0x1f2465b8cbca14b 0x1d401f89450eb6 0x55c1f98c48a14f) (w 0x86445f884f0be2 0xe1a624c1f50406 0x162c48f50a982a6 0x3fe43f38c8701fe)))) (q (q (q (w 0x15bc2a8844311ca 0x3fe685089408fcf 0x42864a4856f19de 0x15c462e817717d5) (w 0x2fae08f8beaa157 0x1b744ae904d17a5 0x1994824504d8ae2 0x25244ac8511040e)) (q (w 0x22fc2c78921109e 0x42ac04780890122 0x2da262ecc5d028e 0xe3c2d68943066e) (w 0x2f142c38bd5123e 0x1f9c2c78f3f1eda 0x21fc4ad8921022e 0x411404d80911d16))) (q (q (w 0x15c447289492142 0x8246038b228fcf 0x256c25985ad1286 0x16c42c385f519aa) (w 0x1dc47b68bc508d2 0x72c2b8858f1e7e 0x161e3f384770bf2 0x10e42b3844d1bb1)) (q (w 0x21fc08b85870aa2 0x1f9c63580630ae2 0x2da602985668b0f 0x16c457f4dd98ae2) (w 0x81c2b38565089a 0x161c044884f0a22 0x18c2b887e71bb2 0x41344a6458798d6))))) (q (q (q (q (w 0x1b7453445878b0e 0x25642b885530b0e 0x253482689588b0f 0x428a2c3c58718ba) (w 0x1d8a3f3c5dd0e32 0xd8c0794c5d8b6e 0x5347fc4dd9847e 0x41162cc895a9d17)) (q (w 0x3bc444e81fd0c0a 0x11b44a48e51109e 0x239436f895108c6 0x154c37f8a690b0e) (w 0x16c45e9894d0ace 0x1fcc74585710aca 0x31ac3784587904e 0x2a6454b45878b0e))) (q (q (w 0x161c7a64a69913a 0x4847cc458792b2 0x2a660ab9098952f 0x12c2703c5c31c0d) (w 0x247c223858d01fa 0x3bc638d826c9d17 0x2fd26a7c00b1a9d 0x169479e4f99824a)) (q (w 0x13e627c87d09e7b 0x3cd2700c2191c01 0x3cd60f981ef01a6 0x7240f384eb01dd) (w 0x2a6c05a83c1037e 0x227479a83e513f6 0x80c1078943117e 0x79e47281f50436)))) (q (q (q (w 0x2d2a826c0cd01dd 0xd2e1a58a9b1436 0x7241e083af1e7d 0x25744ac88e50be2) (w 0x1f9a5a5ca97213a 0x1f9e84e895d0ada 0x42744ae8c491695 0x1f9c4a68203117e)) (q (w 0x2d2e2c3887703ea 0x2dc0578a9903cd 0x80c45f85f11696 0x1f9c4a68c49152e) (w 0x25742c3887703ea 0x213c107889d213a 0x7d43f3894d0432 0x22720f3c58710ee))) (q (q (w 0x1d45ad4b4ba08a 0x13f422688771292 0x14c418d4c49909e 0x91462485252112) (w 0x428c092861309d2 0x2f4c2ee8719204a 0x42744ae85870ada 0x31260f3895918d6)) (q (w 0x2a5c2a884431d15 0x15bc64390a10ac6 0x572844c8e508ee 0x208284cc3f307da) (w 0x4262410c7130d2e 0x208420a84190386 0x1c5c4ab850f0d02 0x272c79f41c392b2))))))) (q (q (q (q (q (q (w 0x70c4a7441592b2 0x256c2c38c6b082a 0x25344ac909d12ba 0x2a5c84489491892) (w 0x10562348f388387 0x2b2466a509992b2 0x42660e1856b2132 0x7245ad82391e41)) (q (w 0x25041e080bb025e 0x1a0441083ed07ce 0x22fc84a89570a1e 0x2394256903f08e2) (w 0x161c43b81e718d6 0x256484e895d12b6 0x42244a48c49129a 0x42ae54b894f089a))) (q (q (w 0x21fc855841519a9 0x25640e1856b2132 0x10560ad8f3e8387 0x11b479c509992b2) (w 0x70c84cd0990ad6 0x42644ac41c392b2 0x25041408e46a133 0x32a2723c9590dc6)) (q (w 0x1a044104ca98e2e 0xfb465489570a1e 0x11c44a786e31282 0x2564635909d12ba) (w 0x128c4a48c49129a 0x8e405184d69043 0x112405f8a470d22 0x54c654887f017a)))) (q (q (q (w 0x2a5c25383ed191e 0x15ac62490892132 0x256479f909d12ba 0x42240e190991042) (w 0x28e4ac8f3912b6 0x32fa05fc005148d 0x291c1df83c102a6 0x70e11c80b70392)) (q (w 0x70c4278d731ae9 0x1b7c4a8887711ca 0x16c42f8905b0bce 0x25746358c49129a) (w 0x70e4ac8587213a 0x3e540ad8e471241 0x25440e18101152e 0x161c43b81e70dbe))) (q (q (w 0x2a5c2a841c392b2 0x2524850856f0886 0x20840e18f3e9043 0x25345a580a320b6) (w 0x42744ae89591892 0x20845a540a38b1e 0x17744a6905b0b1e 0x243a0e1d09d12ba)) (q (w 0x32ec524841307b2 0x307c7fc490f8436 0x33844908d8912ae 0x182427f87bf121e) (w 0x70c2d888270fe6 0x254c2c88945096e 0x1bc441487b31976 0x17c445f8c6b20b6))))) (q (q (q (q (w 0x25742ee894d0436 0x28c4ac8943213a 0x256479c858710ee 0x1c546e641c392b6) (w 0x163c84e895d0ada 0xd844904a498386 0x14c02c8b3901da 0x10542b54b4b889a)) (q (w 0x21dc65e884f1696 0x70c4ac8c6b0b0e 0xb4c1898638882b 0x71c34786cd0746) (w 0xb1c49041c789ae 0x2dc26a884f1ac2 0x10441d38321038e 0x372c66183cb1f52))) (q (q (w 0x15ac2a384710d46 0x128c84e895d0aca 0x20a43d98a972112 0x70c4ac8c6b0de2) (w 0x253410d88e50b1e 0x161c43b84a71492 0x2f2a0e3c0a31286 0x35c0ae831d0582)) (q (w 0x44c07980f50442 0x1a405b836101da 0x5c4427892100c6 0x5b47008b790032) (w 0x25744a281c7024a 0x1d740d684a3213a 0x31ac41086f11052 0x23942c781c312b2)))) (q (q (q (w 0x129c524894d0436 0x28c4a1858710ee 0x14bc7908f1a838f 0x253410d81c709fa) (w 0x208437884a71492 0x28c4a1858710ee 0x163c0e1895918d6 0x1af43918be6838f)) (q (w 0x1c2a163c4fd0a5a 0x2534391850f1ce6 0x8ec30a46cd92ae 0xb1c366856d1697) (w 0x255c34086a5109e 0x1bc44128815038e 0x31ac84e895d1042 0x256c2c781c312b2))) (q (q (w 0x71e4a780a31286 0x10e42a88d2f1f09 0x4944ab8681174e 0x25342b68bd31492) (w 0x257444e8c070b32 0x129c2c38c6b213a 0x250c4ad858f12b2 0x1b32163c94f0146)) (q (w 0x3b2366c9570d02 0x1e44908361214a 0x14bc20a8cb700c6 0x429c42780b70d9a) (w 0x1d743e488150436 0x20a44138825129a 0xfc6fc86f10ada 0xb1c0d68821038e)))))) (q (q (q (q (q (w 0x25744a2895b129e 0x25646358943213a 0x21dc051858f0386 0x70c84c41c78b0e) (w 0xc7476980ec858f 0x8840ae8bcb07fa 0x2bc01e826905de 0xd8408980f510fe)) (q (w 0x213c490806300d2 0x38045bc801902e2 0x23944a28125198e 0x20a43ae821b035a) (w 0x25244a1894d0de2 0xa741c2401990ee 0xf41348f3f07fa 0x44c07a887f015e))) (q (q (w 0x213c490806300d2 0x331c7008b7902e2 0x6b484e895d128a 0x1bc4414875d0436) (w 0x42244a480a31286 0x2564635858710ee 0x3d6472858f0386 0x1f44089c4ff1ac5)) (q (w 0x3d4093812d0e56 0x1fcc10d8953128a 0x28c4a186f1104e 0x161c43b90891292) (w 0x163c0e1895918d6 0x13cc5bd8f3e81eb 0x3d445f903f19aa 0x642b5844d19fe)))) (q (q (q (w 0x42744ae854b0a8e 0x1bc441387c9038e 0x21dc84489490146 0x70c4ac8c6b0b0e) (w 0xb1c2c885970b1e 0xc747384019929a 0x3b411084f501ae 0x248427e836118b6)) (q (w 0x213c2268b3908fe 0x112c01a8cbd005e 0x642a885630872 0x42744ae82c7152e) (w 0x1bc441387c9038e 0x21dc8448949129a 0x70c4ac8c6b0b0e 0x2a2c5e540198b1e))) (q (q (w 0x256c00c894e805f 0x37e484b89048033 0x642b68a490e2a 0x42240e3909d12ba) (w 0x185200cc58f0386 0x1d742b68f991e46 0x28e44a48ddd1052 0x2564844858710ee)) (q (w 0x250c00c89570b1e 0x42744ae81c30146 0x253c366895a806b 0x377401a8825102a) (w 0x2564635801912ae 0x252484e895d0146 0xd62c781c32112 0x253c3668a130b3d))))) (q (q (q (q (w 0x1fe40d68953128a 0x205441387f3103e 0x36242c184d9104a 0x31ac00c89571bba) (w 0x257405189430436 0xd466a894d213a 0x25648448949038e 0x161c43b858f0386)) (q (w 0x2eac0928f2281eb 0x3d42b68bd3204a 0x42744ae803519aa 0x3774414875d038e) (w 0x161c43b90891292 0x70c4ac801912ae 0x41144a640198b1e 0x255a01ac019113a))) (q (q (w 0x11fc5d38baf0d72 0x10e43d987c90e2a 0x154441488270e1e 0x418c69786f10796) (w 0x3f44ad887f180e 0x2564635858d129e 0x6444e820d0b1e 0x28c4a1858710ee)) (q (w 0x15b45e981251bf2 0x70c01a9025089a 0x1f4207ad09d12ba 0xa1c79c429d9f26) (w 0x71c4ac80f519aa 0x331a07ac0350ada 0x3d44a48e8b1f8e 0x23942c7895918d6)))) (q (q (q (w 0x6444e820d038e 0x28c4a1858710ee 0x4940e18df9204a 0x15b484e895d17a6) (w 0x29c445f4019806a 0x93c3958941025a 0x204201ac125128a 0x1a0432a86bd1062)) (q (w 0x111c8218cc481eb 0x71e32a8e1e8387 0x8dc002811b1575 0x10560a38a56858f) (w 0x88454d83e503d9 0xf9633286f083db 0x313223fc85902dd 0x42c45446b99526))) (q (q (w 0x356c20246cd9106 0x9416f86230986 0x131e10a84c685bf 0x208622480b309ad) (w 0x2166093812d1e65 0x1d742098171065a 0xf9433a88290f66 0x1caa482c6650402)) (q (w 0x1cba51cc127025a 0x19f2524c3d9079e 0x22644064a8b88ce 0x19946e783e4901b) (w 0x11b433e4a9380f2 0x6e00d89128cfb 0x24ea489cb6f1865 0x1b844414b398dc2)))))))) (q (q (q (q (q (q (q (w 0x2eae370892c96df 0xafa5d7c6e11381 0xcd415f4be78646 0x1b744494c498656) (w 0x32de100889498b7 0x103265fc6dd1325 0x33fe7c984131f6a 0x34be1c783ed0845)) (q (w 0x367c49d8e45139d 0x358637089e29ab7 0x33f26e6ced50ec5 0x2eaa6e7c5a10b4e) (w 0x2e9a70fc93b198a 0x2ce44964e458766 0x39c619b84b89c8f 0x27c419b859916d5))) (q (q (w 0x89c11588b510ce 0x2dae1d981f5043e 0x22fa745c57d2045 0x29a61dc83b314d2) (w 0x3b4e4ff8db11441 0x1b844ac8a8b1eb2 0x47c4db4ed588ee 0x24443f4f21822e)) (q (w 0xecc6038a69171e 0x199c24a4a698afa 0x3cce21b8435101a 0x12625b5cb6b12b1) (w 0x12e27acc4430a4e 0x22a442d833714f2 0x1b8453cc94b13ae 0x45c5c78a691bce)))) (q (q (q (w 0x33142be81cb0016 0x87c53c4a69828a 0x47c0488de70302 0x29e64a583b30afa) (w 0x199c53c8a8b102d 0x252c4eb8db113be 0x29a40a28cc50dc2 0x22d4108885494d3)) (q (w 0x24419b89b7171e 0x3c846f3818110ce 0x27fc5b58ed50766 0x15f453489e112b2) (w 0x387a108c145198a 0x8460a282111c6a 0x1bf417f84bd0ec5 0x325464b8413081a))) (q (q (w 0x1bf61228d3c897b 0x2632105c10b0415 0x23a2534c9831d96 0x23a61f683e70dc6) (w 0x30b2485c23b1215 0x3a5c30286090b22 0x16842d3894694f3 0x2e3e0ca81f096d7)) (q (w 0x3b02616cf810035 0xfa45594de7829a 0x1f8e16287e29567 0x3f825afc23316bd) (w 0x90c8354e1f8b4e 0xb3e11782ce9c6b 0x1dda20fc573083d 0x1455d47778be6))))) (q (q (q (q (w 0x13c60a484f09577 0x41e2760d08b0d71 0x8845ff4ed587d6 0x30fe25a8c3e97ff) (w 0xd2a790c44f210d 0x4147c7434b8472 0xaf615e83289f03 0x302a194c16108fd)) (q (w 0x15dc4aa447f9bca 0x2e5e10e8b9692ab 0x389215ec2bd0665 0x59423943338d6e) (w 0x11ce03c890482cb 0x2a1a25ecc910979 0xc3c06b46b78232 0x2802187c0f301d6))) (q (q (w 0x2492322ca0d0c8a 0xbba482c98d0cc2 0x409a129c25305ee 0x1c547ed42f78cee) (w 0x3246004880c9817 0x206a561c7151585 0x1be2712c4371b22 0x1a3c26b4f8f8b06)) (q (w 0x1ac45e540c18182 0x3652358c2c50596 0x37e27ccc00b02a6 0x9545ed4fc78bba) (w 0x176c30a42558bbe 0x56c1c54bdb8a42 0x121420284829fb7 0x17ac10f8f72880b)))) (q (q (q (w 0x1c062ec87009fc3 0x3922360c6c10ac5 0x19747644e498482 0x2c060488b009d93) (w 0x36fa202c7b70809 0x168c2c647b78b52 0xfb41884ff9832e 0x408e2f5870e8623)) (q (w 0x11d212ec25d0e65 0x1c5c64f50278cce 0x411636e8a2a993f 0x25da82dc203198d) (w 0x38e2831ca0d0dda 0x2f4a71cc14b0aee 0x2eca835c5750282 0x2a1283ccce104ea))) (q (q (w 0xeac6e64a858502 0xc8c16f895b0df6 0x2ecc33d8297065a 0x25245a48a9300f2) (w 0x13742b58c87089a 0x6484786050b62 0x1e044a2895304e6 0x1f2440f8a3f1052)) (q (w 0x31ac37888270fe6 0xb7e4ac821b080e 0xd445f85b70fa1 0x25144a982df14e2) (w 0x137414881610736 0x1e433d8407211e 0x113454980230f92 0x25247ca80f70ad6)))))) (q (q (q (q (q (w 0x1fcc30285b1190e 0x6463586f1104e 0x256484e895d024a 0x1cc483c40358436) (w 0x3dc01a89410266 0x25245498f950046 0x16c42b58c87089a 0x1fcc64a8c970c0a)) (q (w 0x209c3d98781147e 0x31ac3788829103e 0x86c4a2895312b2 0x1cb201ac019024a) (w 0x1e240b940f780f2 0x1a2c5aa42df82da 0x41a2345c32d076e 0x340c79c472d985e))) (q (q (w 0x25062988ac28f13 0x252a561c11d0311 0x2a6c6af4b558b0e 0x3cd40698a99171e) (w 0x213c2f883f319aa 0x22fc27585ad0b4a 0x7d410181e70432 0x25742c3887711ca)) (q (w 0x35cc4ac41e7a13a 0x17c47d7860489d7 0x79c44e4a998b62 0x79e2c38877041e) (w 0x325e4ac83ed1e7d 0x256464b8ca91e71 0x257454c8b1f12ae 0x79c2c38877213a)))) (q (q (q (w 0x1e244a441e78146 0x21dc0518a9903ce 0x256484e895d0b0e 0x28e4ac8c6b09d6) (w 0x1fcc3008f090d85 0x79e4128815104e 0x1c54136899b2145 0x1b0e38a89ac89d7)) (q (w 0x2bb225cc33d0971 0x10e45494789847e 0x2a5c4a4844d0aa2 0x16a47e38d03204a) (w 0x161c43b856d0bba 0x3eec54c89b29337 0x22744cd894d1486 0x161c00c88771fd6))) (q (q (w 0x256c4a8868120ba 0x42744ae499b9e9a 0x119e2338d42935b 0x25324cdc99b12b1) (w 0x340c051895d0bba 0x25644a8905d213a 0x25324a8c99b1286 0x4274051895d15b6)) (q (w 0x5c40928fbd1296 0x377403c88290eba 0x250c4ac89511292 0x1f9c4a649519336) (w 0x25440fa905d0146 0x266c4a1895910ee 0x1f9c7de8b548fcf 0x1eec64e47e7940a))))) (q (q (q (q (w 0x49439447bb8f16 0x15b44ae8bd309d6 0x11242a844eba13a 0xd3e1ad834e8e53) (w 0x40c20c5c18b01fd 0x3ca24a8c2150772 0x257610a83b90b32 0x266e27f844f15fd)) (q (w 0x3e4c7d585fb16b5 0x37224d9cef90e66 0x19946594a0584d2 0x1c6c1188e7a9487) (w 0x22746038e0a952f 0x2d45c54a999286 0x2d5629b861495db 0x3ec25c5d05d12b1))) (q (q (w 0x255c603cddd1932 0x25641a883551286 0x250c74089ac98d7 0xabc3348957180e) (w 0x22c43b884f18d6 0x4941408959011e 0x417264bc949158e 0x213c6358877029a)) (q (w 0x49414082ad06a6 0x4172635c959158e 0x350e43f8cd582a6 0x2524635804f192e) (w 0x350a635c959158e 0x218a64bc959009e 0x357e5c590a902b6 0x255c6af8e811285)))) (q (q (q (w 0x31ac1348c971462 0x3e0c4d68ac70502 0x350a518c9ad11ca 0x28c429f8f83140a) (w 0x26b44ac88e5158e 0x33544ac453f8502 0x2e2c2318a10940b 0xa044d68a050716)) (q (w 0x19ac5454a058cd6 0x404223803c9423 0x28c610b8959198e 0x4943d98e310821) (w 0x26ec3788a311052 0x213c19082e9042e 0x24c72982b11d62 0x2814508887f04d2))) (q (q (w 0x19ac14088e5058a 0x21dc4ac838d1286 0xa441bc853f153a 0x28162ac894a90ff) (w 0x2f2c22684630b62 0x26b447286af050a 0x15842268a04850b 0x4945e58ab10b62)) (q (w 0xff4140866b0716 0x28164d688e510fe 0x189419a832b0f75 0x253c34086bf0d7a) (w 0x281434b86a312ae 0x205414282d3073a 0x207441287f91476 0x11dc4a986f1103e))))))) (q (q (q (q (q (q (w 0x25641c6894312b6 0x19ac1c581250a7e 0x239443f83fd0502 0x4172142c017135a) (w 0x1eee4d689591aca 0x54c43189bb0509 0x255c7de894b02b6 0x21fc1fe838b0f76)) (q (w 0xa044d6895911ca 0xa1629f838d1286 0x643ddcc251299 0x424074889d1e46) (w 0xcac158878b0066 0x25144a98321066a 0x209c3f988290eba 0x256a019c9591bba))) (q (q (w 0xcc084c6bf0d02 0x1abc18e82d3073a 0x209440a88e50d2e 0x1a40318cc70006) (w 0x1d7445f820102e2 0xce4ac8ddd1052 0xcc5e58d6f1561 0xe2c0928c07109e)) (q (w 0x256447283fd19a2 0x2a7443b8281135a 0xe344a1829106f2 0xce14289490a7e) (w 0xe7c0e7c1cf057d 0x3e1c0718411060e 0x1d419e8217038e 0x394c4278513180e)))) (q (q (q (w 0x1bfc4a9803305aa 0x1d2c3d98281135a 0x377441288151052 0xa441bc8a9d10ee) (w 0x14fc4ac838d1286 0x73a019c2851292 0x1044183839f05c2 0x71c7c380e501c6)) (q (w 0x301c03a833d042e 0x20a43a587b30a26 0x71e6ee8825102a 0x1b120e7c3ff0529) (w 0xf6435086830a02 0x28e4208880b12e2 0x1a5c0e788bf0402 0x1bfc316894512a6))) (q (q (w 0x205441487b3135a 0x2a7443b8ddd104a 0xe344a1829106f2 0xa144a4853f12b2) (w 0x377441288150212 0x426142894912b2 0x28e43c38cbb12b5 0x20a43d989450402)) (q (w 0x21dc14289491bba 0x25641bc8291153a 0x424195833512a6 0xe344a1894f002e) (w 0x231445f89570a7e 0x42614089ad024a 0x6600c8adb0f75 0x25246ee88270fe6))))) (q (q (q (q (w 0x21dc1c68943050a 0xde44d68291153a 0x73e29f895712b2 0x104c36282dd08f5) (w 0x32a14ac3350d06 0x75c19581d3166e 0x2924392841101f2 0x3a1c4ad40cb8e8e)) (q (w 0x254c065876d04ca 0x209c3e4876b128a 0x5c414a8069198e 0x209440a82010eba) (w 0x20a43d9881f0ff2 0x32e4a789591bba 0x3e4c4b88a9912b5 0xf4057889d0206))) (q (q (w 0x40414a80cb0872 0x22fc1008cc702e2 0xaac08481cf02b2 0x251400b8033054e) (w 0x1fe4414875d0f66 0x37744128815103e 0x253c4ab81c7109e 0xe344a182851292)) (q (w 0x14fc1488a9d10ee 0x25641bc89ad0dfe 0x377c00c403392a6 0x377441387f30066) (w 0x250c4a4895712b2 0x14fc54e8877071a 0xa144d6829106f2 0x256200cc9ad183e)))) (q (q (q (w 0x1abc18f4033982a 0xcc00c905c8197 0x40da00cc959050a 0x16646d940338e32) (w 0x86c01a8b7881f3 0x13ac4a680a31286 0xd62c3887700f2 0x256401a8c9907c9)) (q (w 0x15ac31a8712806b 0x252401a895a8147 0x253c3f38957195a 0x644ac905d1242) (w 0x13fc3044019935a 0x256400c8f38806b 0x40e25e860a8033 0x1c646738a550621))) (q (q (w 0x71e26485508213 0x15320e7c5a91695 0x9962f281d7844a 0x3cfa142c4ad0635) (w 0x3b0a00cc9590032 0x12d448f429589ea 0xaae2f08eee854f 0x339216ec4c11685)) (q (w 0x3392170c5d70bc2 0x185c30d85a10a3e 0x3164007430784da 0x8c481439d9c82) (w 0xe7e2b688f28047 0x11ee10185bd20e9 0x13ae772903f1761 0x3e1c07283a71fe9)))))) (q (q (q (q (q (w 0x32943d9874b0202 0x377410b80751052 0xd2c69640e5867a 0x16945ce453f9436) (w 0x6ec6c78a1a8a9b 0xfbc50d45878442 0xd5c4fd8b8e87df 0x7c05646359536)) (q (w 0x26d200fc2e30362 0x2bc07640ad934a 0x1a0e2f68c468363 0x15bc392c1c30929) (w 0x1d1e049866b08c6 0x1ca23b6cd3b1019 0x52c69d478b8b4e 0x2160428d988f77))) (q (q (w 0x1f9e0488fcd0311 0x2032142c5e70509 0x2942405c1210232 0xea40ec10b1e56) (w 0x3fe2427c67f1eba 0x54464345d98bb2 0x36fc6a08f4a90c7 0x15bc5408863101a)) (q (w 0x179c5648a8c90c7 0x21fe1d6837090ef 0x288244ec23d1be9 0x426c40648bf8dc6) (w 0x23962bb842108c6 0x2a1a479c5e70ac9 0x1b844ef49218b4e 0x251636f8a089287)))) (q (q (q (w 0x25124a4c6dd1449 0x4c44ef894b998a 0x8e44328b3f024a 0x1d7439e8a511166) (w 0x273451186f11052 0x223400c8a211272 0x25365108d8b13de 0x1b844ef814d1295)) (q (w 0x25cc4e68a21129a 0x252c510494d917e 0x1d1c4a2494b939a 0x6c4a58153101a) (w 0x22fc4b98cef1442 0x250c4a689cd0ade 0x38f46df47479442 0x2f146768c4f101a))) (q (q (w 0x282445984630ade 0x277c36f8a2515b2 0x273451186e10dba 0x27bc51088bf12e6) (w 0x20342108bd49297 0x15dc71c87ff17d2 0x1b7451047ff829a 0x20342be87e6929b)) (q (w 0x12cc1c78149027e 0x252c446894d144a 0x1d1c45f8973139a 0x322451247478032) (w 0x235c51089df0dba 0x273445f89730e8e 0x12623a3ca210dc2 0x3adc01584630cde))))) (q (q (q (q (w 0x15cc29285a70f16 0x54c406466f888e 0x2f244a447e782b6 0x19ac542494b9286) (w 0x252c510494d871a 0x1d1e45f874712e6 0x352245fc5dd1661 0x15cc755866708c6)) (q (w 0x387c004494b8a62 0x34144a585dd206e 0x1b8466d494b8e36 0x18c61ac8630929f) (w 0x24471b90271e0d 0x111425180030afe 0x17dc2a08474888b 0x387c2d38a971d6e))) (q (q (w 0x1c6c25184a70af2 0x252c00180070a62 0x40dc6e9800892a7 0x254c35c871b07da) (w 0xe224a5c7471296 0x1ae2028c051009e 0x374a4a9c71b206e 0x254c67286b907da)) (q (w 0x254e3a3871b0dc2 0x54c8218437091d 0x10d4247495782b6 0x77c48f800f0026) (w 0x255e2b98d0512ae 0x54c5e281df123d 0x293c00749598ae6 0x256e2b9815b1c82)))) (q (q (q (w 0x255c4ac866720bd 0x36ea4abc95b0a62 0x341425a906f0baa 0x1d1c38d895312ae) (w 0x199c82c44b59296 0x110c091855092a7 0x445ee8b270b4e 0x2f4c75549578ae6)) (q (w 0x3aaa4adc5730cce 0x1c6c4ad8631117e 0x22fe2b98a7b12ae 0x22fc0ad81530949) (w 0x15e449048bf92ae 0x24841218f849243 0x1c6c2bc8b2717b2 0x18c44d186b292af))) (q (q (w 0x19b45638ab31d9a 0x128c38d838d06be 0xa3418b8b668c63 0x4431885410716) (w 0x17dc1f681231a9e 0x2f644908a970486 0x15e45938e1f0b4e 0x128c25388bf12ae)) (q (w 0x1d1c38d894b096a 0xc5e0908bf68247 0x3fc225ac123175d 0x271a2fbcf53206e) (w 0x17dc14386318dbe 0x3fc22fbc71b0ada 0x14ac2d386130bba 0x1c6c25a856d0bee))))))))) (q (q (q (q (q (q (q (q (w 0x158a091c1230e8e 0x1b844ec416582ca 0x17de37089d6896b 0x33d21d0c3a10825) (w 0x37a47d946b3821a 0x13b429c48bf87b6 0x17ae2f58f7289db 0x35aa4a5c5d70e1d)) (q (w 0x2e0444c47978f2e 0xa4c4d949579f36 0x30a2149c10d020a 0x10f408680290f86) (w 0xa82014c65500e2 0x2c0c16642a19a3a 0x133c27642cd8676 0x13b6296861c899f))) (q (q (w 0x230232ac5b31489 0xedc3c6495b828e 0x42611e8108876f 0x3d0a4d2cad317c9) (w 0x2fba4d6c3bd0216 0xc8c53c43e987d2 0x82465d8413065a 0xa4c16f49b38b7a)) (q (w 0x164427f87d10942 0x3c6430286091d2e 0xa4e7d6867b16fa 0xa4a3b6c7e70ed9) (w 0x24a43aa87c30fda 0x97c7c0865d00f2 0x11ee098847a8527 0x26ee12f8b7502dd)))) (q (q (q (w 0x36c44f14a0580f2 0x22444c4a099302 0x60c0c48d9d027e 0x28c61f58bf09423) (w 0x220d5c1ab037d 0x3e8a0dfc5ab0b46 0x2b3c50b4a818402 0x2a164948754942f)) (q (w 0x1a52543d0910551 0x378c74342f585ea 0x2a2e56986fa8d2b 0x1ca60048f4b0e51) (w 0x3a0a54bc33d1ec9 0x3f1424b4a998b22 0x329a31ec4950c7a 0x2e9477d4a9b8be2))) (q (q (w 0x2ac60a5880c953b 0x1592559c6ad1ba1 0xeec0f14ab19562 0x15920f1c37912c2) (w 0x722558cab10282 0x117c27d4ac7999a 0x13ee1138fc288bf 0x2c6a365c6cb01e5)) (q (w 0x4dc6a94acf84be 0x13c02d863c826f 0x3ac17480c28c7b 0x3c64840c381e2) (w 0x8ec27642e98026 0x2f8469e82e889db 0x2d2a276c23b09da 0x1a7441e4b038a5a))))) (q (q (q (q (w 0x2cde72f8864964f 0x26044ef895113ad 0x241a4a8c9e31152 0x4340388b7d1066) (w 0x4cc13b8d289067 0x9de29282e88267 0x26ee086806f1375 0x1cf441d83bd17c9)) (q (w 0x2bdc1e94b4394a2 0x97c5678133020a 0x258403c865d1f1a 0x4ce10d883306f2) (w 0xf4e1d9879706dd 0x1e5e0b881051f25 0x2814694810503c5 0x1d54494812f0406))) (q (q (w 0x4bc10189bb16f2 0x26ee7c9817083c7 0x185c29685d705d1 0x1b02567c2450c3a) (w 0x177457bc5631d66 0x2dd660c89c49697 0x399a5c5c3d71639 0x8044924b8f8872)) (q (w 0x5146d24b9d917a 0x111c7924baf8442 0x16641098b0a9763 0x20760fb881c97ab) (w 0x375a5f7c4cb1d69 0x4745734bf1828e 0x8e41b18e2697ef 0x16b42b786b6982b)))) (q (q (q (w 0x17c40a887268d6f 0x39ca393c22307e6 0x307e49887130d02 0x3e6c1d38ae31261) (w 0xc740744ae38b5a 0x3096371893a863b 0x37744128815183d 0xfb428b89391b3e)) (q (w 0x307e49e893b1256 0x1ccc5c4ca391711 0x311e2e084a10fa2 0x23ee6ad901d11f5) (w 0x1c4034875d188d 0x22f43788f1b1052 0x24b47498875183e 0x24f42cb80191672))) (q (q (w 0x16c42fd85fd0b06 0x23ec4958935124e 0x2eaa623c93b1246 0x24e408e8a110ae2) (w 0x29d444d8a550e2e 0x7d410181fd10ea 0x238449d8923080e 0x1aac58286d698b3)) (q (w 0x226c75283a71436 0xd8c38b88e10b32 0x182449c84fd127a 0x39444268c591b12) (w 0x207c51f8c4707da 0x23ec37888270fe6 0x2c1649d892b1246 0x17c428b8b4f183d)))))) (q (q (q (q (q (w 0x2c1445e8b39125a 0x1f9a582c92b1246 0x2d3e643856f1b7e 0x2f1435b88f3123d) (w 0x33bc6df87d302a6 0x2ce44968c1f8ade 0x2c1449e85991136 0x2c1649188e10b1e)) (q (w 0x248c59cc8e1183d 0x16946278cfc983f 0x307e60f856f0b5a 0x2cc442683c11d49) (w 0x24e428885b10e2e 0x80c58f90490c0a 0x209c3f983ed11c2 0x1d32623c93b0de2))) (q (q (w 0x3a4c43a474d823a 0x248c47d8b05188e 0x311e49d8c1f1256 0x21340668ae30fa5) (w 0x24e443a8cfd1e62 0x7cc3bb8e930bd6 0x17c40ac85170e4e 0x1fcc62388bd0446)) (q (w 0x1bc440f8827147e 0xfb449d8c1f11f6 0x23ee49e8b051246 0x3a4c43a8ad90031) (w 0x248c47d889b127a 0x17cc7ce48fb9756 0x24ec61288fa95c7 0x4340b748fb927e)))) (q (q (q (w 0x1b8c4914b0580e2 0x309636f8932983f 0x24ec7238bc9183d 0x23ee49f88fb125e) (w 0x24fa623cf4b1f35 0x3e3c25e4c598dba 0x32460908e9898d7 0xc36355830d0e19)) (q (w 0xd25becf9316f9 0xecc55340358b72 0x142c3428b12954f 0x12b42f38f76992f) (w 0x329e2c88b229933 0x1436344850d1625 0x33362bd811f0f15 0x121a66ac3ff2045))) (q (q (w 0x38d216ec2dd0a12 0x52c6624cdb8c1e 0x2f4e07d8bd299cf 0x415267ac5751931) (w 0x96c1bb430b8616 0x5540a7881686ef 0x216c3d28ea4829f 0x3afa0aacf9503fe)) (q (w 0x2ef220dca1b0836 0x106c21483211d42 0x106e49688fd09aa 0x72450d86ab16cd) (w 0x232c0aa81010836 0x3394734852b0bca 0x16a41f690370556 0x34c449690471106))))) (q (q (q (q (w 0x1cf43c0871b047a 0x23f477586f11052 0x5564ef81230d72 0x15ec18382e11899) (w 0x220a183c71b0486 0x22a4183841b94a2 0x1bc4414873d13c6 0x13560fb8f94860f)) (q (w 0x106e4f1841b1151 0x106c121857b1de1 0x1bc4414873d060e 0x275a0aac9df02aa) (w 0x48c0aa83078cb2 0x16b417441558032 0x1e4597441b8b4a 0x1e9632989d68d57))) (q (q (w 0x17841f687191c31 0x379c7bc8310965f 0xba42d38ccd159e 0x109c215903705ce) (w 0xe3c1f68719165e 0x55435a8c4d0af6 0x23f44ea84071572 0x19ac28e415593c2)) (q (w 0x2abc6b643118132 0x6247ec887111a 0x3ac05281b70216 0x2b3e619893a9573) (w 0x13d45058b8f0921 0x27fc5108ab90622 0x12e44334ab9916a 0x1d943fd8acf1572)))) (q (q (q (w 0x1bec41d88350f66 0x15e430a858f16d6 0xee451089ff0d02 0x2ae64c788b5041a) (w 0xee460c87ab0971 0x2e3e433898f116a 0x6407e8e311cc5 0xa042c68447136e)) (q (w 0x2dac4a3849908ce 0x3844188866b12ea 0x15e460c87ab159e 0xee44ff89211e3e) (w 0x2782188c98f041a 0x15442238ceb123a 0x1eac708897516d6 0x263c1dc85791832))) (q (q (w 0x1a045df8e6688cf 0x117475e4bbf8772 0x1544248861108c2 0x282c2338bbf0872) (w 0x2e3c11788d90622 0x28842bc888f1572 0x22d44ff89211e3e 0x2b3a188ca27131e)) (q (w 0x2e3c4ff8099180a 0x22d410683b913fe 0x14cc5c74461931e 0x27fc44784610622) (w 0x3e1a188ca271442 0x328c4338c190f56 0x248478f85790b52 0xecc00c4461931e))))))) (q (q (q (q (q (q (w 0x223c4c7831108c2 0xc465138a2113fe 0x40dc244901b1a7d 0x2dac4a385510c26) (w 0x1c644908f1f0af2 0x27844e58fb888c3 0x3c7c38c84611a0a 0x9da188c3111242)) (q (w 0x1d2c07142778a32 0x119e2b98d0888c3 0x122610b833d1655 0x263a28cc589034d) (w 0xeac1db45899e76 0x118c70d88e48757 0xeec1308dac876f 0x23962cb8c9684c3))) (q (q (w 0x2ae6248804f0acd 0x36047274acf88ca 0x36fc7d34b8f8b32 0x175c2d1890a977f) (w 0x30162b78c4e8b47 0x129264bc5dd0d85 0x33a2651cdbf0232 0x118c7e74ce58582)) (q (w 0x15cc4c785251d6e 0x23ac5e981ea99d3 0x263c4768ce9094a 0x2f4e2b9892119de) (w 0x118c5e48eab18a9 0x33a6490857311d6 0x2f246748eab1451 0x24842b988eb08c6)))) (q (q (q (w 0x26dc3db88b491d7 0x1b745e488b899d3 0x33a409188990f6e 0x33a62b98cef08ee) (w 0x265c49f894d1d55 0xef45e4802b1406 0x226422380190aa2 0x15cc67784770246)) (q (w 0x2f24514412399d2 0x48c5e48a2a929b 0x2f0c13b4123929a 0x48a4a6c5731d6e) (w 0x315c0914bc38dba 0x14c44a641239786 0x2f0c4db81231d6e 0x2562091c57319de))) (q (q (w 0x48e091801111d6 0x28a446c8a81111d 0x45c4788eab11d7 0x24845e986b70202) (w 0x2f144ac85dd08c6 0x15cc00880191d52 0x1a42478c12306ce 0xc44108f4119ca)) (q (w 0x19bc12386b10056 0x420c30a801b101a 0x177480f8c97169e 0x34142b98cef06ce) (w 0x248429288f10246 0x1fd40f58eb692b3 0x23c429289590dba 0x405a0f5c57319de))))) (q (q (q (q (w 0xc444784d70cfe 0x289c46c89b71d6a 0x644ac81eb1452 0x1494221892117a6) (w 0x48c2b98cef06ce 0x1ac438f41eb91e2 0x126412380ed0d9e 0x185a367c6130c2a)) (q (w 0x14cc35882470e3e 0xb2c06b86cf0a62 0x16340158031034a 0x111c00485510baa) (w 0xd9c00387b71d6a 0x48c682857319de 0x20b2091c1eb11e2 0x1fd2123c63f1c4a))) (q (q (w 0xb2e4068c971882 0x23c42b98cef0246 0x30fc35a82e88247 0x48c3168e850d63) (w 0x282a091cd0503d6 0x48c742896d0dc6 0x1b3e371896c83d7 0x7ac35847b78246)) (q (w 0x1edc50541eb9a0a 0x1244027880c8f6f 0x3314231894d01f6 0x110c49087b7083e) (w 0x7ae2b981eb0a4a 0xb0417583971c85 0x135c77186910462 0x3ad4018866f02ba)))) (q (q (q (w 0x18b409180fb101a 0x110c567892103d6 0x403a20fc5730a4a 0x7ac20f8adb0dbe) (w 0x45c4f68436883f 0x7aa26bc1611d6a 0x325c0918d010dbe 0x1634004441f883e)) (q (w 0x34145fa8f8503ba 0x2c3c51441dd883e 0x1a042448c57131e 0x289c4478a2110ce) (w 0x149629886df13fe 0x5740ef82a70acd 0xa9e2b98d05073a 0x4a337c41f0246))) (q (q (w 0x15cc07d8a4f03be 0x149430a40fb883e 0x177c812801903ba 0x15cc07d866f059e) (w 0x5dc5dd40fb83d6 0x203421a8567135e 0x18b42b9839d09ae 0x27b408b8eb5083e)) (q (w 0x3b920bbc1eb02c2 0xe74153880d0a62 0x5dc07d8dbf0232 0x3ee20f81230ae6) (w 0xe742a884470595 0x3ee2b9841f01f6 0x17542b280fd0b19 0x107c68280fb0026)))))) (q (q (q (q (q (w 0x1b7c35840fb8ae6 0x16842d38d0516d6 0x89473440fb81f6 0x1c2c20c87128247) (w 0x7762f3870a82ef 0x58c3958e970fa1 0xd9c4bb4163821a 0x7ae4f988db13c6)) (q (w 0x2c7c7c985830fa1 0x80c0898a131b12 0x209c3f9881f0ff2 0x15bc47c42a78de2) (w 0xa9c4bf84630386 0x20a4082875d02e2 0x263480086f1198e 0x26044c4897b11da))) (q (q (w 0x261436f89870dc2 0x177476542a78406 0x18540df88a08597 0x12140fa81f709fa) (w 0x209c3ae87c902e2 0x25fc03c8ddd1052 0x11342af846308d2 0x1f8447f81250bba)) (q (w 0x24944c6815302b6 0x1b8c4af82cb120a 0x1b844c086df130e 0x264a0dfc6dd1326) (w 0xb3e4c786dd20da 0x1b8c4af82a70031 0x6fc16742a7931e 0x23fc09282a71306)))) (q (q (q (w 0x1b8c4af814d10f6 0x4845d441bf931e 0x2e8c45086250b1e 0x26444c28db50d02) (w 0x1fe451f856d0032 0x1bc4414881f0eba 0x3b2c4af88ff0fce 0x17e42ee8a690cbe)) (q (w 0x1b8c5c989f912fe 0x263c36e89930522 0x2fd47b6812510f6 0x1b8c4c9895f0bba) (w 0x3e6a153c98f0dba 0x19644c242cf874e 0x177465f439d931e 0xb2c4c94419931e))) (q (q (w 0x2fd415386dd037e 0xaa20dfc98f0832 0x3a740bf42a78f02 0x219c61d8c628833) (w 0x6ac0e4441f858a 0x298a0d5c2c50782 0x135e2ee8e350996 0x36ba292cbe31bcd)) (q (w 0x1314346455f95a6 0xecc37c8d6b0c4b 0x1ac668e8a788cdf 0xd3638b834d0849) (w 0x12b42538539061d 0x46c5d780af148e 0x46e11980050006 0x18923dbc6e313c1))))) (q (q (q (q (w 0xaec1978edb04be 0x207c51f88290e7a 0x277c80e894e8577 0x278468a898113c2) (w 0x227c1de89768c4b 0x23e62cc8a8a91e3 0x1cda2d7c4cb0b5d 0x1bb44ba4905877a)) (q (w 0x256636f88ae929b 0x2b644c4c6df1111 0x27e636f89e8935f 0x1b7c4b64a4f88c6) (w 0x2dcc09b896692db 0x29a637088a894c7 0x353202ec05d2069 0xf842094a8b8e2e))) (q (q (w 0xf861d9821b1d8e 0x3992567c6eb13c1 0xcec28a86c5186e 0xb7c7d68ff695a7) (w 0x2b6c0a68c1e85bf 0x16725b9c6dd127e 0x31622e4c5c90ba2 0x3ec7ba45d18bba)) (q (w 0xca40fa8b549727 0x302c62c432982da 0x24fc8218b9a96ab 0x40438a85510f16) (w 0x3ec47083290c26 0x174429581250ada 0xa1c6e78b5519fa 0x1bc4414875d0ada)))) (q (q (q (w 0x30945b988751726 0x174611786148653 0xca61948adb18b1 0x324444d8a511279) (w 0x177c2b68df90032 0x2b6c5ce8b408f17 0x1e2c36e893f11f6 0x20a439e875d0202)) (q (w 0x2dcc43a8b930de2 0x914747889a8f17 0x213449283a7077a 0x24c45fd8d831832) (w 0x154449e80190872 0x28fc2b68dcf0f16 0x1bc441387c9103e 0x24ac5b988751726))) (q (q (w 0xca6194893901f6 0xca42b682871849 0x1e2e38a8dd28653 0x40ba194c3291755) (w 0x2b94497484d8a22 0x23ec49283b30652 0x2ce4089892a91c3 0x163c2cb85910ec6)) (q (w 0x248c6b586f905b6 0x104c20682ff07aa 0x249c49a82091976 0x1b844968329125e) (w 0x23ec49283b3127e 0x1fb43d588e11136 0x248c6448f749273 0x24e445e86f10dc6)))))))) (q (q (q (q (q (q (q (w 0x24fc370892d103e 0x35ac31089309273 0x24941d986f106de 0x24e649c8aa311f6) (w 0x24ac49882d914f1 0x17b42f38cfd15ce 0xf544918d850b62 0x32ec209840d05fe)) (q (w 0x2a5408e88bd0412 0x24bc49389350ae2 0x24c6370892d0652 0xecc20982db1ad5) (w 0xf84089869285b7 0xecc3718d6b0df2 0x1e3439c87a30436 0xbfc493893514f2))) (q (q (w 0xb6c76383b30826 0x23ec492892f0436 0x22f4693892287c3 0xf364928cbb079a) (w 0x1b844968d031849 0xaf428283408d27 0x329c3048e97185e 0x1e3c49586930b62)) (q (w 0xf34397878d07c2 0x3b1c20982ff05b6 0x24c443a839b0436 0x20a441387b30fe6) (w 0xecc470889b1272 0x24d449f88fb124a 0x24b4194892f124e 0xaf600c86dd0dc2)))) (q (q (q (w 0x11aa1e6c5ad1a95 0x332465e43e182ae 0x16c4661446b8de2 0x21f426389330796) (w 0x24fc47d86df124a 0xca6194892f0dba 0x118c7a58bc50fa5 0x3dd42b78b3919de)) (q (w 0x24cc37886412082 0x1b8c36f893f1246 0x2af4194889b0dba 0x1b8449682bd106a) (w 0x39215ec93b127a 0x140435e40e58a26 0x14162ba90028653 0x31aa289c1530ad5))) (q (q (w 0x104a349c4dd0766 0x378206ec0dd01be 0xe9c5c340df800a 0x273c6d389e08e73) (w 0xe4e1c982bc8f47 0x39223e9c5d5128d 0xcf415e8867154a 0x1fc4db48758672)) (q (w 0xce407482bd0116 0xecc619489b8642 0x22f643d888d1122 0x27bc511821b1759) (w 0x223a470c98d111a 0x23ee1f688930dba 0x248e44386591101 0x24961dc81fb1a35))))) (q (q (q (q (w 0xdfc3f38e3f0aa1 0x220c12c8adb0ada 0x22142d486e107a6 0xd4c492886d15f2) (w 0xecc68d82051086 0x21ec1ff886f0796 0x1b7444983fd11f6 0xaf421c828110e6)) (q (w 0x641d9899711fa 0x21ec44386810d6a 0x2dba1bfc98911f6 0xa04655888108c6) (w 0x3dec4438f4f0cb2 0xdfc44686dd1126 0x29e40898c5c87a7 0x3fcc1658884924b))) (q (q (w 0x641d986e11106 0xdfc44683d31312 0x1b7444983ff10de 0xf4e47d887b0796) (w 0x2c4a47dc1931871 0x89c7ce49278426 0x20a43d981029257 0x209c3f9881f147e)) (q (w 0x1ede3db89668207 0xaf2496d0090921 0x27b448442b7856e 0x3514210900c9213) (w 0x3ccc4a9880c925f 0x24ce5ae8b369263 0x24d60a0814b136d 0x233445581f910b9)))) (q (q (q (w 0x1b8c4b449399b8a 0x24f651f8ae49277 0xaf2042c2290109 0x170c5c740838106) (w 0x3cc27780d6927f 0x8fc16083570fc6 0x14ac75644ef8112 0x13c43b847e38b56)) (q (w 0x97c5788ec893db 0xef42cc86fa94f3 0x12a44b68974954b 0x2424712814b187a) (w 0x2f74712490982c2 0x312c4ba496d9036 0x1eec48485671e5a 0x2f344b6800d0296))) (q (q (w 0x52c3718cfa8297 0xacc15e49098f76 0x2af654685668567 0x15dc2a984211261) (w 0x29bc1f6893a9263 0x2a7c5cf4a6f93e2 0x17bc2f48b9e95cb 0xf44196878c95e3)) (q (w 0xf6c2ad840d0826 0x156e1ac82f887a3 0x21ba59bc57519b5 0x21b259cc20d03f6) (w 0x1c4a59ccb39196e 0x8044424b418d5a 0x225257ccaf9119a 0x223a5aac2150412)))))) (q (q (q (q (q (w 0x223a5aec8d90402 0x323a5b9c8b5041a 0x1b7c4684b8f886e 0x27d407d89d29727) (w 0x2bf657e89949737 0x1c6c30985dd1499 0x2e762d3856d101a 0x382a5d4c7151c25)) (q (w 0x3b9440d801507ae 0x1ecc70788bb06ce 0x23b46ae86f11052 0x26dc32c8b9d0c7e) (w 0x1fd43ea87d7086a 0x15b422585a71752 0x246c40680fb1f4a 0x243440b43d7886a))) (q (q (w 0x10d21ebc3d71177 0x41647bf48ed9236 0x120a486c6412016 0x2a4c3e482bd1bf6) (w 0x11ac22688271096 0x10e4406863b0de2 0x20fc21a82571972 0xb8c1a1425787ae)) (q (w 0x18ac19782fd1da2 0x1cf43fc89290516 0x20a440f825f0f02 0xaf41f2801908d6) (w 0x254c3eb82570cd2 0x10e43e68899101a 0xf5c41f88ed0faa 0x329a12bc435121a)))) (q (q (q (w 0x95c82f428b9f1e 0x25b212bc435122e 0x21cc31f8571134e 0x1b8421a881704ae) (w 0x329212bc435122e 0x19b415e42e380c6 0x9de29882768687 0xb821ebc0110fd1)) (q (w 0x5640a742e18bba 0x10d62ef8af0829f 0xaaa241c57f1281 0x48439442ab8e2a) (w 0x18ee2bc8bd88c57 0x30522d5c5ab1605 0x17b4642466d8a5e 0x135e2ba84d68e53))) (q (q (w 0x2a2a1a6c3f10699 0x197417e43f187e2 0x21ce11c8a5485fb 0xeda33cc6791afd) (w 0x19dc77643b78aee 0x13be00184ee91db 0x240a33bc67719b1 0x10c401149038862)) (q (w 0x10c611089568047 0x18d2486c0af1a8d 0x16e44cd46358446 0x161e1f78586922f) (w 0x1c3a4a0c3b30e6d 0x164432a495387ce 0x39632f80e48cab 0x2a5a29fc22d0a7d))))) (q (q (q (q (w 0x1a1419949578a2a 0xd461a882bc8667 0xaf21a9c3530579 0x9a415e435586aa) (w 0xd161a282bc84d3 0xaf21aec35d0579 0x19a415e435f86be 0x19ae33582bc8cd3)) (q (w 0xaf21c6c38d0579 0xd2415e436186c2 0xd1e1a382bc8693 0xaf204ac0950579) (w 0x26c15e40998132 0x23e04782bc8137 0xaf2045c08b0579 0x21c15e407f80fe))) (q (q (w 0xe461c882bc810f 0xaf213dc27b0579 0xa0c15e427d84fa 0xa0614082bc8507) (w 0xaf2049c0930579 0x9fc15e42a5854a 0xabe15782bc84ff 0xaf2156c2ad0579)) (q (w 0xac415e42b5856a 0xa36148828c8563 0x9aa137c29104dd 0xa44050426b8522) (w 0xaf614886728143 0x27a04ec2910139 0xa441cd409f8522 0xe6614883988737)))) (q (q (q (w 0x30c2148c2910729 0x9dc24743958b22 0xd7c15a45738ae6 0x15dc04d84948ce7) (w 0x16c40928d369337 0x269e21b85630ace 0x124e1a180990925 0x123c03184fd134d)) (q (w 0x212c10c856f092a 0x2e7c4cd882d0926 0x95c3eb83430ae6 0x12c42528437101a) (w 0xd0c24a42578956 0x1b8440b44938136 0x12ae1c98c22894b 0x12c61de8599124d))) (q (q (w 0x205a249c57d0925 0x15ce37186e11c4a 0x205c2b886e312d9 0x25b632d87d4924f) (w 0x15c4493863f0ae5 0x15ce3708161102e 0x26da035c06b1de5 0x10dc31b45738ae6)) (q (w 0x1fd440686a3185a 0x18fe1d98d10886f 0x3b2419780471dd1 0x1e412f8b8d05fa) (w 0x2de408287d5008f 0x1e043e6842f1f2a 0x343c40f8a3f0e7a 0x25b437888290eba))))))) (q (q (w 0x15cc41689b70fd2 0x16c4681905e902f 0x24a473c86f30c0a 0x1fcc40b87d70faa) (w 0x25b4378881f104e 0x417a40bc9b70fd2 0x1f5c12b834320b2 0x203440b89b70aa6)) (q (w 0xa041c6838884af 0x206c41583eb124f 0x28e412786df118e 0x20b43e6842f0fa2) (w 0x415c1250ae6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,52),(13,1966243),(15,1207024627612819469),(17,32039854985043498058162197),(19,128450877253388956818538501),(20,34155881083305463101202437),(23,77077913330977522031362210),(25,1148541614736023735),(26,12986944724889437282336),(27,17047003262),(28,13577312602189103489072),(29,11363757328497979400217),(32,123708212748441),(34,86441664369572614550798343),(35,284377895766299539827196684444626906325016880376594436),(40,855785096552194183),(43,113260906135695),(46,109414159147143),(48,59847953106111429574983815),(53,17613751723478934258198337182077362180),(61,178283314408939000453610389508),(63,79723788034088),(64,8523301086194899755143),(65,84121834545192),(66,65289410719603500497707143),(67,110510113611816),(69,79723788017704),(70,7969930299079226695813),(71,84121834528808),(73,110510113595432),(74,84122371432488),(76,110510650499112),(77,110511187370024),(78,7379346223155702169641),(79,7379382251952721133609),(80,900803498022608937),(81,77077544396111991228653718),(85,277323052425788736680382013444),(86,1777731),(95,544759509646406076895413239941),(96,72845898136035275568423069),(97,515044717463179285298995593348),(101,77077544251975361669415054),(106,6862963503626974257287),(110,11806281034482084618249),(111,819742003801809029),(114,4462526301070741855843290250944529),(122,37783101322569309785497660),(123,240188780772654411993527296020),(124,12987070831176628543513),(125,15101255881),(129,62642404842752793205375061250470805536),(132,631421963886624947013768462493),(136,20771337599837721755763337266649415684),(137,12986944720490987782175),(141,326708295090608247005702492863723866226821),(145,77380144799411770892738717),(153,20771337619650504671476792990126907417),(155,963857185367072791),(157,212945636025492529259076435972),(161,716156463525953656),(165,534855083855360523979652628534),(167,824246153117728854),(170,7896075758891352981590),(177,32154218092820564943392167222132992806042644660230),(178,347126234128327920552983898231282475352198),(187,1148548761762930849),(197,82473305399323),(199,2150128559605231334346751075393563),(205,986374640124461203),(213,477897147109524877472645136524),(216,62870636581019528467644549),(220,103914654621847),(223,1040455223410688064),(225,8523364146487838040226),(226,8117414157133615939717),(227,990910679304741012),(231,8302034751047790207121),(235,8302034746649273950365),(238,1153061708313092311),(239,1013430327178879126),(240,67405731857672160349945996),(241,20771337619650504671431755893536186393),(243,7647099827424861158051550180540464),(244,552174456161016907438387986568),(245,558499136123879454),(246,477898356109135971996419629198),(261,10330415388002196004872),(264,69822882498108619330920513),(291,534855083818295888600763908120),(295,14647012062339038109700),(296,548888),(297,72544293924466170686316692),(298,77379554463065167250063519),(299,532358347629451392407619149856),(302,123615100264526885496700934),(304,4612194981816908029997),(306,9408852901870729158813),(307,10773348923201055662084),(308,95118829854760),(309,11544076329),(310,9445818456959042035872),(311,11074043945),(312,11544076420),(314,2150098843603716459575852614696964),(315,123709689569481),(316,2150158273491089243907087965470759),(317,100617059360808),(318,127005338427432),(319,100616522227752),(320,127005875298344),(321,127004801294376),(322,9445881515601102069975),(323,1040455223477985487),(324,9408924968811890991249),(325,14020088499305101885472),(326,1035923583015108649),(327,1035927981531652230),(328,105565532897321),(329,1393940871415209480194240137420358345258434585),(330,126457260597391),(332,4464580475937247068192),(334,2150158270771006149771421596925961),(335,101167352037439),(336,435582533445409076593525453312685498605600),(337,7674638256168252801037),(338,101715899654184),(339,589386341539979826604579982953533270966276),(340,402911604467305548626650698080924291088388),(341,9408924968811891384480),(342,6789194543930004275240),(343,8560118009300832780328),(344,8560081975006121230376),(345,8560118003803140194344),(346,8560118009300832550952),(347,8560118009300698333224),(348,70125999545369695016329352),(349,933516806482952131245741875241),(350,131957033336873),(351,311992928758686608703401328670),(353,968380035039019167),(355,8301958157964865118341),(356,5679552583145823465645779762487316),(357,1148550411634614487),(358,279807093712908614959100010513),(359,8117288054693976645693),(360,13577884560991651110985),(361,102266259734690),(363,96725429056282854917668884),(364,1711436584655921197),(365,114859759342582636816474144),(366,940933566386292390880713711624),(367,1012719580152844824450391343129),(368,1148541615004549206),(369,5054952868928081305620),(370,7121271975400181121186),(372,131956026753228),(375,66498004403236016451911820),(378,15906472125),(379,208920095203435),(382,89464237222577361268318233),(387,963836847757901897),(389,5192774760820757443078421294063766),(390,9445881516151260446895),(391,515045321926098099812703469702),(392,77077876451008417751007352),(395,66497856896837421320347781),(397,9445881515601102094542),(398,591788537418144567137638875270),(402,14610298719827592028177),(404,111225344864161882050256969),(407,1387177408666705956),(408,14610330271413866733609),(409,812186593374793230410540695601),(417,132506789158952),(418,106114751782952),(419,97318524297256),(420,132503030849576),(421,544751954487240799467821211788),(422,9408924951217557668015),(423,1085469776657268881),(424,106114751766568),(425,97318390079528),(426,132503030833192),(430,106114751537192),(431,132504104607784),(432,132503030603816),(434,12987016787982040137801),(435,123709488029855),(436,309519165813126863475016474677),(438,160950945671151468505186172948),(443,11363464594522804396052),(447,57732960079545391746261016),(454,106115288719400),(456,101717107744808),(457,106115288473640),(458,12987070831177366765599),(460,101717040627753),(461,105565532651561),(462,105560163295296),(463,1153045214363574432),(464,279807698323392388059114111008),(466,855787295844065437),(469,15089999660526313381934),(471,549710363957796167558068674705),(474,11806208965891655467037),(475,72544072541028086879649945),(482,12886450332),(483,12685009052),(484,1013428126947205273),(486,7564011834922329342097),(488,1012731670886960647221872500768),(489,7047480478460130828312),(491,89619191332988),(493,11806488200064071442464),(496,999917328669073543),(498,206716306792489),(499,1148524020670759074),(500,1040437629144195247),(503,7121303503895436451997),(504,140203907358895),(506,860288145685758111),(508,1148522919883980959),(509,1040432130981879958),(510,1148522920622260386),(514,54500457445390403898905619738776354820),(522,65289927228437564365152392),(523,93091014645392451370721300),(524,455610297282771298690152841336),(525,131956228079773),(527,477897147109520365625875038224),(528,1040449724912705683),(535,80273342496835),(536,66497856770734981546819697),(537,10330505479785952739345),(538,1004420928095117408),(539,8560329661988497031294),(543,1787970838340345860),(544,1459221259950268420),(546,72846082630497610763542661),(549,112163609419908),(556,262474119257666047147497807878),(557,12027736550504854511622),(559,9408879922918737567889),(560,130869171668525777130995720),(563,70126220946838673564442760),(565,36573843402999164714557457),(567,72846304000435343800713412),(568,1035941177416278150),(569,20106723552424035064771149813984206852),(570,1035945575865442438),(573,29319661219451688064376857),(575,569517707998534876020811677844),(577,9408924968810615922841),(580,37783101313542317509124113),(581,9408924968811891458255),(582,8117540284860613075076),(585,8892235975917911089192),(590,12396716470724299653136),(591,1157494381789184064),(592,15053020595190753755202),(594,963850593599783033),(596,9408708772936409096342),(597,633902376256351068415522447400),(599,262474118076966323544475885574),(600,37782916796570230849773585),(601,1148524020133732502),(602,126458199482470),(604,11806479219254303629329),(605,12101532537847171063878),(606,517282369375186869726752533728843304239136),(609,13429734148748914237484),(611,563003286044024861),(614,9445818464106941358256),(615,8855513638850856026253),(618,36572699452641923228180500),(619,9408852905719288570009),(623,13577312604388730724400),(629,77077323003627120782090373),(630,633897843965317322347839201425),(631,58337054081508224680427653),(632,65289927228437014676447367),(636,17614096554156082378927485722017472516),(637,7674561691126296838279),(642,68010268698601747599532177),(646,309515538777373061912037949457),(649,999917328065290387),(651,1148550411030372511),(652,995397782834741403),(654,70126220906301878401376392),(658,4381498181901893465709297769046102),(669,12987070831176427241489),(671,4462608014786254088084278891085960),(672,77077913371520365246292130),(676,1697925783357923348),(678,8080520668986331078804),(685,72846488364282292471103628),(687,37782916774043986845671444),(697,84122438516868),(706,1860038329325281306),(707,477901982886594815883943747725),(708,84631891463228132818100244),(718,262472305979671133941301526556),(719,307041169708493860410606764060),(721,9408924968811823866001),(725,8302034751047588880529),(727,1008927827197304988),(740,2576128491969815615461235752165404),(744,68010268698602297355395217),(745,2555846082063747991168796903096350),(748,123709756268701),(757,77077101530108795473338518),(763,14362288228),(775,1148536666665394383),(786,1148535560240545856),(787,876598),(788,881497936615941439803562860549),(789,981903479848280197),(792,126457259958344),(793,30527775301255134706008105),(794,549703714644382320567417708686),(797,1153045213423935648),(798,574474001738252496559116836999),(799,38388006873149807222235168),(802,126452159684713),(804,13134545706772720951337),(806,126457259958377),(807,126451958226985),(810,4612172460519565484064),(811,111225787599531549271654441),(820,132506789404712),(821,128108608430120),(822,8892253987565024190600),(823,940944446718664416743829970988),(824,128108541313065),(825,72846340790327503301443624),(826,4464580475937247166496),(827,277331515718263861816842534956),(828,38085258954455229361668140),(829,871608923411475771952847912968),(830,1044962121572868231),(833,1148540514956050552),(835,309519165997544756919495245870),(837,37782658519626953905217568),(838,13429734148748914294828),(840,16108069036),(841,63144820480370397701593152072028954656),(842,93394131760212470410018852),(845,500914421643819640010504582637496452988972),(848,13503584176538181550126),(850,111225787599526599590420497),(853,279803768724151291762180300820),(856,36998185298977635240150162691437845901240288247840),(857,2150158270771006118239077379776518),(859,968386633316671635),(860,17047404665),(864,8486502191785355886792),(865,9408924968812025708745),(869,636374026791797746632246788232),(870,7895909108658213396501),(871,126456051998822),(872,5192925804921273141655915116216513),(894,77379554463065167384551569),(896,9445746396066468855967),(898,1441187618040832017),(914,4706091021635264648516825269944456),(915,9408807857625299656851),(916,9408879927867479810249),(917,1787965337157812228),(918,67797767502730360792979213779187810336),(919,1751958533056086060),(920,1823994134176776196),(921,1842008532686258180),(922,89464348029142593159110694),(923,229252201357332),(924,6973107968236325093396),(925,3514653),(926,3547445),(927,28412966809682178847457300),(928,6247229765882245932743214602797062),(930,105565331071040),(931,131954348261448),(932,3481873),(933,3547409),(934,7932928701998010933398),(935,77077913200374231879377053),(936,968380035106267295),(939,3449113),(941,3514649),(942,3547417),(945,262470492037476332793191841836),(946,3547421),(947,3383583),(949,3547423),(950,72544072545535533589348484),(951,3252517),(952,8486470657789723353222),(953,13577312604388730724423),(954,869295895434592406),(955,9408771827179080376470),(957,3449129),(958,3481897),(960,3547433),(961,14352044320389790793794),(962,14499618272979467206722),(963,1783483730447679532),(964,65289410719603500095029393),(965,1148550411231813822),(966,1842030525603495980),(968,152458630924802334858062705820768063848457),(969,123615026459538941398024208),(970,194067829268500),(971,8052809881137044388154088483897365),(974,209460522156052),(975,3383607),(976,3547447),(977,103371053684300245210218518),(978,963836848294928470),(979,77380144799410671112659097),(985,3547457),(986,3252549),(987,14362787926),(988,1040453574142976135),(989,1040450275608043655),(991,14942340130748496445506),(994,12138466567739165966416),(995,257515709381282286892631638024),(996,3514697),(998,80273342496875),(999,65289115526649130328965268),(1000,14610298737421724516418),(1001,8302039254097527931000),(1002,80273342496868),(1003,900800198816596040),(1005,72845418376549429549342860),(1006,29319919505397767626555414),(1008,864771401797632064),(1009,633898146196749701958205677721),(1010,9371954918371362455710),(1011,1080982120351064196),(1012,80273342496892),(1017,3514721),(1018,1143994578694602878),(1020,3416421),(1021,3449189),(1022,3481957),(1023,72543482182154138043023513),(1029,131951932645510),(1030,131951194325124),(1034,3481969),(1035,532358347629451392406343983136),(1037,819735405523927094),(1038,4611924726252015132694),(1040,8707854109071897665669),(1041,77380144655275689210273949),(1045,262722248392057308141427677216035532103684),(1046,684627416702812184),(1048,229256563884092),(1049,3726571094801333297157),(1054,38387453493361538668937248),(1055,1008886589873487968),(1056,4685909879624235917343),(1060,1148550411701723343),(1061,657604719426961424),(1062,12986944728737325260817),(1063,4807240592208833571637136569114649),(1066,30527775292244086824968224),(1067,1387164214124421140),(1068,2150098845719631791801134525636612),(1073,8855437072708851196061),(1080,905298849701363728),(1081,77378373727311666691154065),(1082,4564076997165470506666353974755377),(1083,5172559208745083154613084496306308),(1086,563003284097843229),(1087,1387177408666705940),(1093,4612194980714175078429),(1099,9408924963313057587320),(1100,80273342496881),(1101,3245547058904539065788997959163953),(1102,9445746397715736567965),(1106,1387164214594281513),(1112,3568263527607189246879915393821370851401130001),(1117,117657543164036),(1118,792354167776054554273559871512),(1119,1000352270494106844472881258528),(1122,1148518521434792086),(1123,711649014467035166),(1130,9408663730892821413952),(1135,596754806935844924858555269256),(1136,792354168956826373406656471088),(1137,4612194975767178092576),(1138,4612194978516762591264),(1139,7416248718502241697832),(1140,1148524020670759033),(1141,628921298135198623602299019284),(1142,33853944789819433645621292),(1143,277318820447446740839849852944),(1144,819740898182479925),(1145,1148538315999994006),(1146,109959283810345),(1147,123160135065756),(1148,37782916796559235733495828),(1149,968361341596369043),(1150,72541157550092636624748568),(1151,7932964725840985636894),(1153,32039854985043498058162180),(1154,1878069767647240212),(1155,1387164214124249093),(1156,534855083855360523979652653188),(1157,77077913344508114605678737),(1158,66800272769640569601327237),(1159,3568289390562598732611920067987327424508715033),(1160,1391669466240679972),(1161,279794096136858633875023380488),(1162,309519165702428384634585186336),(1163,31435650370187261385113608),(1164,15436021847),(1166,1884247),(1167,8043748802220925706402),(1168,123708817088660),(1169,900803496478842904),(1170,3925101313739088668212658934113614508121653279),(1171,8523265061247782141992),(1172,1878056573977665577),(1173,67103020796429785594249361),(1174,596752993362621062023832731781),(1175,628938527136057708017261264951),(1176,69823399088004176815374468),(1177,1080973871396167761),(1178,968358042658701432),(1179,7969862735736215904406),(1180,1008893188419747873),(1181,123157517115488),(1182,1878069770600284189),(1183,314474552489378214395135647773),(1184,1878069768452743188),(1185,131955757621360),(1186,131956831363184),(1187,119860593524856),(1188,139654083846256),(1189,1153061707440677054),(1190,12214796391),(1191,15436791929),(1192,72543445248118195042828361),(1193,9445881505703014006946),(1194,532374972499518620730500759700),(1195,4169401061503622676497),(1196,126454307168284),(1197,7932919690950062030878),(1198,4612122911576070422557),(1200,1491011),(1201,1878060425221546020),(1206,5387052824449145184297),(1207,25502941291),(1208,14610298723676822274079),(1214,824242854582845560),(1220,126454038732824),(1221,77380144799411770624311449),(1227,4612194980714644938793),(1229,70125630542932577147363368),(1231,37783101282031963524636692),(1233,9408668240540165488790),(1234,4612194980714644938772),(1236,123615100264518088329838596),(1237,13577312605488242360365),(1238,1950127361685168153),(1239,69518843001056065634082845),(1241,3925366737142386083887481578132847604015636511),(1243,80273342496888),(1245,983009018693486852242999001106),(1247,1144024264971591785),(1253,1153061707239137463),(1262,99135754523020228232028167),(1270,569517707998534894164766883993),(1276,126458870571104),(1277,869299742987010207),(1282,30528070408617470172774420),(1283,77378373727307818400473245),(1284,64684615408069254316466217),(1288,534845714311215542739106144369),(1289,881519697280694527320983674912),(1291,9445818464106941120677),(1293,869298643609600157),(1295,633883637574137181230851162269),(1302,11806208974138932191261),(1303,29319845686869884097708052),(1304,7121271975399778410631),(1305,28412966809682178847457288),(1306,3579060201952221798408),(1307,12618009843414641926169),(1308,14647012049144898576388),(1309,3383639),(1310,18740379517029239962648584),(1311,3416445),(1312,37783101264009320020279328),(1313,99136381680793537099407385),(1314,4612172460519766851616),(1315,544759509646406076895413289100),(1316,14352044306644888551455),(1317,3383679),(1318,1143994578694602873),(1319,8265109729456038027360),(1320,1387177408263856153),(1321,68010047175512486482985096),(1323,65289115531152180200521864),(1324,119307280253000),(1325,3121473),(1326,11806353092076122742801),(1327,833250051756654632),(1328,2892097),(1329,963870386418819095),(1330,9408852908468805836959),(1331,1148536666664984726),(1332,117658214146076),(1333,111225640025578959729721392),(1334,977365238222078024),(1335,9408924972110694588512),(1336,9408668240539762811030),(1337,1148519072331456662),(1338,833201119059836952),(1339,279803768797938281253037219872),(1340,250085953045702788528489005064),(1341,1040450275608436886),(1342,833231906056503320),(1343,123709487833241),(1344,38385793119739175319576596),(1345,1035951067718557792),(1346,1265567024655278121),(1347,1814684250760838246568048957738652370049526488246761095172),(1348,633902376256405123706014400657),(1350,7933005284632488460420),(1351,77077913200372032856121497),(1352,900806795013726238),(1353,4464440867097980248089),(1354,140202162249881),(1356,4612122919274396909628),(1357,9408812373319756275844),(1358,517249969199440316075822910370519823327278),(1359,8560262140434176327816),(1360,9408924967160811716770),(1361,3416373),(1362,14020088505352818434077),(1363,1265580219130355732),(1364,977365239832690760),(1365,972895730502197383),(1366,972890232944042131),(1367,1080947481573662744),(1368,8855437073259546484868),(1369,9445881510652964102334),(1370,13614165544744260255752),(1371,2398346974700163596320),(1372,65289927296000907242143879),(1373,68009641239055924328562821),(1374,65289927264454266152173700),(1375,9408924972108614082722),(1376,4464621028124498665492),(1377,7969822190145430036616),(1378,109959283875945),(1379,4462669912998103529001676059066508),(1380,999920078253432979),(1381,703187724824897537175839735820),(1382,101166009729078),(1383,14362280039),(1384,72846340961476933524832328),(1385,279807093712985176152027070481),(1386,563000534983155732),(1387,563003283292266516),(1388,563003283292266521),(1389,140202833797270),(1390,563003283292323869),(1391,4612100382582011887636),(1392,37782658519624205663019028),(1393,77076658808251026444042385),(1394,4706073691079214479008087099375712),(1395,972890232944042132),(1396,64987179116064012466552977),(1397,106389641527148872808505361),(1398,72845455256526777952116878),(1399,4612100385331395133472),(1401,900819989153259574),(1402,65288783381671362859958405),(1403,77380661330763833635692744),(1404,1008893188150665249),(1405,3449161),(1406,109959283499049),(1407,257520848090832965900962103304),(1408,65289410570969868984828037),(1410,10330505473188882989061),(1411,229256563753020),(1412,194072191664188),(1413,4612122918174146920480),(1414,1387177409069359140),(1415,140202833617055),(1416,633898145016018457555637633181),(1417,37782916796576829731733536),(1418,13134536684180303421481),(1419,38388006873149807557607455),(1420,1080963974516547638),(1421,4611978786491584512032),(1422,2398355985748044546068),(1423,12987016787981905764384),(1424,633898146676441616215547707565),(1425,4612122919274463854624),(1426,9445818464106941382829),(1427,314470925711982435748956061728),(1428,176480005750844),(1429,4612172442924828983328),(1430,1441249191900184608),(1431,77077323008157111104757920),(1432,9445881505702342918306),(1433,1261090910939324424),(1434,12987016787982039638033),(1435,9408852905719422787737),(1436,711654513232584737),(1437,77077212197062438848536726),(1438,1080973870121197640),(1439,10330613552982870114321),(1440,1148544913472348350),(1441,4612194980714174980121),(1442,61151911480016112704235382378603331625),(1443,99136086609449551411879944),(1444,99136086609449551411879961),(1445,77380661330765482903134408),(1446,257520848017045989605989679112),(1447,72543740522156606535164061),(1448,99136086640987943144570948),(1449,77378373727300121617735825),(1450,711654509541597217),(1451,279807698323500492044639010848),(1452,1148538865956675741),(1453,257515709381291294091886379016),(1454,711652312061845537),(1455,8117414155484079988869),(1456,10330361345906179227665),(1457,29319845686869884097691656),(1458,2433305),(1459,1153061708312879287),(1460,972895727079465095),(1461,123709890871416),(1462,1148548761561579679),(1463,117657945710616),(1464,1261089811427696662),(1465,702645112807104545),(1466,15385485346126300774460),(1467,77380144799410672119259281),(1468,10330505466592283009046),(1469,1148548761762848927),(1470,8052809881137044388154088483864581),(1471,89464237222577360865640456),(1472,8117414157133750182035),(1473,62870636653085369849487502),(1474,7046949003121733664788),(1475,2213847997219260776468),(1476,8052809879020944493906429049200644),(1477,38385793119740276307656724),(1478,89464237222577360865640473),(1479,549710363957751129911654924420),(1480,1148548761762881695),(1481,126454441386014),(1482,235299515310100),(1483,29319845655362830996938769),(1484,4868332964281059952614886513688712),(1485,1144032511308595272),(1487,1008926177124515936),(1488,4612122919271846371357),(1489,1711436585461653596),(1490,1711436585461260333),(1491,4612172464368527114300),(1492,77077913344507014826090704),(1496,574473699433001609403569324165),(1497,89464347903039054343880729),(1498,89464679944432381115809817),(1499,77077913376038257987813548),(1500,99136086640974748803276808),(1502,89464347903039054343864345),(1503,66498889977554293899706488),(1504,1013428677239939205),(1507,968374535333118072),(1508,1148541614467588279),(1509,9408911456361258516642),(1510,968375085223272584),(1511,13023545444972391202824),(1512,109413756493959),(1514,4612122911575734722577),(1515,15089945617330784911409),(1517,68010194893611054184792209),(1519,77380144799408473029337248),(1520,77379554476576516559077533),(1521,65289410679057909577621637),(1522,1711436585461653564),(1523,20937491029981659904123799625613516830),(1524,7969822190145161576581),(1525,990910675546087557),(1526,131956831363177),(1527,941365035552415877),(1528,65289927228437564365152404),(1529,1148524020201087142),(1530,123709958054038),(1531,972890232944042137),(1532,309519165702428384634584989728),(1534,131949516365865),(1535,549700692145365843257385468049),(1536,515043811359123902082040602744),(1537,140202632265839),(1538,140202162643145),(1539,36574175336301699497377809),(1540,2535581005434108737882547497992209),(1541,1148550411634614491),(1542,140754602934335),(1543,1080973869852729385),(1544,77380144799411771899838671),(1545,1080987063992262752),(1547,109959485268073),(1548,1878069771674361916),(1549,1661896989560578108),(1550,539804123523457941504101761078),(1552,279807093712985176152765308945),(1553,633902376256387104909458383001),(1555,17046634551),(1556,99136086640987943144554504),(1557,119860593524860),(1559,123314603042287727034376258),(1561,11806425149670160670752),(1562,8301904129062719258757),(1563,3023129),(1568,80273342496895),(1569,7584161833),(1570,869299739899117598),(1571,7600905323069748420741),(1572,2555863416547921549635402221363230),(1573,17047142521),(1574,139652339015766),(1575,1148536666665377993),(1576,1004420928095117432),(1577,8855162322339282550812),(1578,15436079224),(1581,139648178266136),(1583,62871559003799854209179781),(1584,8228216236355917185054),(1586,12987016787981905797152),(1587,99135754491495030840434713),(1588,549710364511243523566135820422),(1590,7932996253789706584092),(1591,869283249304879120),(1592,9371914363979785339006),(1593,12214853752),(1594,195720653897795),(1595,72845344585069535083765900),(1596,12214829177),(1597,15436054649),(1598,990910678700294285),(1599,968361341193584760),(1600,11806353092076257116189),(1601,2271892346101135253292025345753104),(1603,122060220735638),(1604,1148536115969843359),(1605,968374535333118076),(1606,152464114477134587713712420648475194359824),(1607,999917328065290399),(1609,14362337400),(1610,114859759342597481028755488),(1612,9408875425917187055816),(1613,1004420922860339230),(1614,1459210814321369092),(1615,77077913376038258994585776),(1616,17047404664),(1617,544758906843896893748045586566),(1618,4464580457792821952520),(1619,4612122919274396745760),(1620,9408924972110560370878),(1622,1148550411634532553),(1623,1148522920621867038),(1624,8228216230858358964254),(1625,99135754491495030974652441),(1626,11806488233050628382752),(1629,11806479192865621934111),(1630,99135754568056224505602065),(1631,139650862620736),(1632,37782916796570231319560221),(1633,9408879932265995960510),(1634,127008023060630),(1635,4464580457792821968916),(1637,9408924972660920205478),(1638,123708816695429),(1639,4464580475937112850464),(1640,968378385771577503),(1641,122060219670551),(1642,1153061707037728927),(1643,131954818097257),(1646,1148550411701772454),(1647,1148550411634417830),(1648,14905446628855839596585),(1649,117659958976598),(1651,1040449724912705671),(1653,8191327264456334934136),(1654,972895730301067399),(1655,972895730502393991),(1656,7969930301278451712136),(1657,4612122919272316133405),(1658,77077507516136843392909465),(1659,19647332235236435579551764),(1660,65289927277984856847450232),(1661,15436021815),(1663,3568273057008499690310134700855043786350411785),(1664,17047142520),(1665,127008492937417),(1667,927837191354343567),(1669,1085487370991116408),(1670,62870636594536924620898437),(1671,10330415394599735599109),(1672,38388006873149807557795872),(1673,38388006895682649101434911),(1674,14362787961),(1675,4612122919272316141597),(1676,1148544913472209071),(1677,4612172442925433061408),(1679,14362279991),(1680,119688342092277903713206338),(1681,8228216240753963761694),(1682,1004420922859872286),(1683,1148536114828992671),(1684,250085952787394322802864758806),(1685,111225787599528250737033264),(1687,77076142290422408846508185),(1689,12987070831177568362525),(1690,111225344864155832655675433),(1692,29319919473846178935898120),(1696,972895730905194655),(1701,66498484090639526938181777),(1704,8227810860160369786912),(1706,19647258425753687946420244),(1707,12986944721041146568736),(1708,871608923411475773052359835680),(1712,14362312825),(1713,12986944721041146249247),(1715,1148538315999994054),(1716,1148550411634417862),(1717,1711436585125814325),(1720,549700692145365843807275499662),(1722,12986944728737324933137),(1723,7969822190145161461893),(1724,1753270),(1725,819735405523927161),(1726,65289927228437014676447380),(1728,14056855885013754445856),(1731,4612122919271846379549),(1732,4464621025928227135520),(1734,4686035998005518393373),(1736,972895730301067417),(1737,111225344855152483302383633),(1738,69521425950597087591841926),(1739,8486475169636828758150),(1741,139653010104416),(1744,6493974569610265034833),(1745,12986944724889504325663),(1748,59243416400319521383055493),(1749,77380144848956865694474416),(1751,14020088505352482988085),(1752,4612194980714980483113),(1754,10330415389101976133654),(1755,3578961113414436593686),(1756,9445881516150320775343),(1758,544991084275998761),(1759,990910678767476869),(1760,15034138720),(1761,123159664599136),(1762,711654512695975969),(1763,12986944727638753157151),(1765,1153061708514517214),(1770,11806479192865823432736),(1772,72845455346594921403482248),(1773,15436030019),(1774,206716307120201),(1778,118761685901462),(1779,824242854582845526),(1781,279805884676286938696990752785),(1782,1040450275608289415),(1783,1148544913069760719),(1784,1148544913472086175),(1785,1153061707239112815),(1787,77380661308242535956865169),(1788,122060287959175),(1790,968375087236694169),(1791,1035941177416278183),(1792,10330613570575056158737),(1793,544997683828957251),(1794,1387144422915022868),(1795,12987079838376688607257),(1796,9445746397716005183648),(1798,9445746397715199426717),(1799,11806488200064943775769),(1802,68010194893606655735627935),(1803,1148541614803345562),(1806,77379554490087314971697305),(1808,981897982155882520),(1809,2695489),(1812,72845344589573134576918664),(1813,77380661380308926490812592),(1814,69521425955105635424600198),(1815,8782540869556344792471200375939080),(1816,100616455241791),(1817,7969822186296669438085),(1818,9408852905719489896601),(1819,72846340934460285912645768),(1821,1080990367828877417),(1824,1013430327178879111),(1826,37782916828106974120386613),(1829,7969961814377993674887),(1830,1144037465621373086),(1831,1711436584387518493),(1832,12986944728737324982289),(1834,1878069770264682541),(1835,131957436235919),(1836,12886450351),(1837,66498889973052344076763197),(1838,107599010140683813456879657),(1840,7268580177124371767356),(1841,11806208975238309601309),(1844,77380144799411770892746909),(1845,122060220711065),(1846,12986944727637813633041),(1847,12986944727638752878617),(1848,11806479192864413949969),(1850,13134644792563942072388),(1851,13577312602188096593959),(1852,15385071003414905135145),(1854,1932159145617375264),(1855,8892344074404938391697),(1858,1040455223679312073),(1859,107599010140684363212816420),(1860,84628017435291377369079833),(1861,905324690440110213),(1862,77380144799411771630887057),(1863,66498889973067737440952468),(1864,17614096554156082120668585983056642079),(1865,1148536115432972441),(1866,339227006414595908330892869664),(1867,1585320401457225760),(1869,119305065381912),(1870,707149264137011320),(1871,6752283041383941660822),(1873,900799098633592913),(1874,77380144655278989489971345),(1875,100065759666200),(1876,999917878961954963),(1877,17047535737),(1879,119687567288493311217205314),(1882,120959769190533),(1884,37783101282034715055587360),(1885,126035128889807458126962729),(1888,1144033062675341433),(1890,89464347812963213304201221),(1891,96718677692073663508422681),(1892,89464237222577361335427080),(1893,1148550411634614494),(1895,7969822190145161552008),(1897,8855000171309066264617),(1898,67103315957858958371430554),(1899,869299743725289634),(1900,1148536114761744543),(1901,1711436585125765173),(1902,11363649245956354154516),(1903,633883637795466583818462560413),(1904,7895895594564756512854),(1907,65289927187904618030112904),(1909,72846082535910472508784797),(1912,8892344072205176938656),(1914,1000352269719158943043914375200),(1915,100615985537171),(1916,15089828501747556081668),(1918,12987079847173117173777),(1919,4503148070659668846165739286274198),(1920,68010047175525681025196180),(1921,824246153117728888),(1922,279807698175895012607363776544),(1925,1085495069048692902),(1926,1013431426018943096),(1927,1013429776952729720),(1928,9408852910118408527992),(1929,1148550410560610463),(1930,1013432525396369528),(1931,58337681405931764137042065),(1933,7647018130937722546051923184918536),(1934,15975272216736261414920),(1935,1148541615004549240),(1936,3579060206902842753046),(1939,631421964071222995437049077910),(1942,7342632904284024488068),(1943,981896882308636792),(1944,12987016787981905371153),(1947,648584319253864473),(1950,8080394567646874599564),(1954,21103786620225480697445307646606786604),(1955,131949449257033),(1956,905307647540011128),(1957,121509860581509),(1960,36573585040478146920652820),(1962,30527775260712291088408584),(1963,9408668240540165521570),(1964,8892375597402568597640),(1965,999920078253678749),(1967,89466672481051857104838697),(1968,10330361346455935041543),(1969,1000352269977598010409617891360),(1971,1387177408263987241),(1972,1004404982089474194),(1973,5645361291824506896504),(1974,122060220588185),(1975,55314223019132888737226872),(1976,10330469431197724491796),(1981,1035911485299957784),(1982,702628069370552348),(1986,702645114888167556),(1987,11806425149670160539665),(1988,1265567024185417748),(1989,30527332484806378459922440),(1991,1711436584253612092),(1992,279803768797938268057018507284),(1993,14647043593583743614985),(1994,4464440851152645595156),(1995,122105418783588687511167017),(1996,69521425950597087592112275),(1997,8117414157133615865989),(1999,67405252188283597323616392),(2000,15975119076206586167301),(2002,114912388489348),(2004,36573843402994766265679897),(2005,3468379739159299039239),(2008,10330505479785952755729),(2010,119687825583426245512011807),(2011,8191345273908451582099),(2015,684576283170218008),(2016,1008890439170834528),(2019,1148541614534877319),(2020,7121271975400181088406),(2021,9408668240539762811033),(2023,126456723087424),(2024,131953610137712),(2025,900799098364567561),(2026,2213847997219529236502),(2027,277330607695589446404731625488),(2028,1607818055877165076),(2029,968378385771577479),(2030,26296350433634148407255060),(2031,26296350424615404213313556),(2032,77077101530108245583274134),(2033,1337624618693206057),(2034,15347983837391013412896),(2035,67102725648525156399890567),(2036,2150158270771006118245676664365097),(2038,8560226109437798195345),(2039,77378373754333265394868369),(2041,36573843402994766265679903),(2043,15089733919008555704326),(2045,9372026963314640625769),(2046,8855337975369738035254),(2047,1387144422915022873),(2050,8560262142083443753095),(2051,1040435979809448071),(2055,17046634599),(2056,1589826197825953833),(2057,34155881083301065054822429),(2058,100615380787239),(2059,38388006945207401125765145),(2060,1040449724912951449),(2062,1148550411634352311),(2064,569514685130579030131716055190),(2065,1153061707037786271),(2066,123709958054086),(2067,72846377778403339872559238),(2068,106389051208812818512216095),(2069,4612122903329061986333),(2070,968378385771577497),(2073,2150158270771006118226982751887364),(2076,1035942826683719814),(2077,11806208974137992667153),(2078,17047535736),(2079,140202430685341),(2080,1148545463832207567),(2082,17046667385),(2083,72846082535909921343643801),(2084,4464580493531446640672),(2085,968374535534575763),(2086,62870636594538024132509831),(2087,4685909879623765975069),(2088,4686035998006323879967),(2089,257520848090801439051752808456),(2091,1387177409069359124),(2093,36573843402976072084668436),(2095,1035908187637710969),(2096,257506036793989633953746829320),(2097,15436529788),(2098,96718677764131257546350633),(2099,279805582297442755326731616278),(2101,1148541614467260563),(2104,12987070831176427577376),(2105,12986944727638283509791),(2106,240188780329932554224498057238),(2107,4612100378732580282393),(2109,7637744768020833730696),(2110,62569032400989367489888392),(2111,37783101264017566357487648),(2112,215419702752330945951726510088),(2114,986407080079646870),(2118,8117540282115323756676),(2120,10330505465492771381255),(2121,7647018130937722546051923788955673),(2122,1148550411634589889),(2127,71334740861516989099909253),(2132,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2530986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac27f8d570909 0x5c433d836b0516 0x20a43ae8817194a 0x1fcc3e4881f147e) (w 0x95c32c86f1104e 0x15cc41689b70fd2 0x145c3fa49a784c6 0x182446385b10b7e)) (q (w 0xa2c3e884ff0226 0x10bc082836b1f26 0x15cc416880d0f9a 0x207c51f82570fd2) (w 0x1d3a52ac8270fe6 0x16fc37b87f5074e 0x356430488c70c46 0x2b6400a84ff0226))) (q (q (w 0x28fc406881706be 0x209c3f987c9103e 0x1fa412b86590de2 0x2a2e2b9882d136e) (w 0x206c1648b8f118d 0x15cc4168129024e 0x1fd43a788c68253 0x20ac69085b70593)) (q (w 0x10bc2d881291f26 0xd7c2b9882d0f9a 0x16444154129901a 0x1d741d381290c0a) (w 0x1bc441387f31052 0x15cc41687e9198e 0x2a2c1b881298cb2 0x205c56c801514aa)))) (q (q (q (w 0x196437888290e7a 0x20b44db87e904ae 0x98e4d382630ae6 0x44c3fa8517118d) (w 0x3c6c7c987d11a42 0x16442d88373020a 0x1f34217860b0c12 0x98c414873d101a)) (q (w 0x1bc441387f320e2 0x95c2b9882d0cb2 0x5c23a7c7e9136e 0x4340828f931056) (w 0x16441b987d11037 0x1d7440b87cd085e 0x41c413188290e7a 0x196437888270fe6))) (q (q (w 0x1fa44db8573105a 0x98e12b874f09fe 0x20342db85b50591 0x20b440d89b68593) (w 0x1f3421787d10ae6 0x32944838128885f 0x2c1c1d382c9085e 0x1d3c27f82630c0a)) (q (w 0x1d7439e87f320e2 0x1bc4414881f104e 0x1fa456c80150cb2 0xd7c2b9882d136e) (w 0x1f5412b880d102e 0xa5c16c8fd68253 0x59c42b42578536 0x1cf451f832f04ae))))) (q (q (q (q (w 0x1bc4414881f0f02 0x22643e6896d04be 0x4a410c89b70fd2 0x1f843ea8573105a) (w 0x108c13d8a1a82cf 0x5641f58acd0712 0x35ec131c379071a 0x203410c884b06c6)) (q (w 0x540fa8203118e 0x1f840b3812915b2 0x15cc41689b70fd2 0x20343348436802b) (w 0x205c36e905f0253 0x20b44db80150436 0x1c545a540158ae6 0x2034526856d01f6))) (q (q (w 0x59e4db8015107e 0x207c49486dd0251 0x59c3ea86590de2 0x1f5c4db87e90766) (w 0x59e00a883f01f6 0x31043fa85dd2129 0x5441f81670fc2 0x17740b24015901a)) (q (w 0x417a0b2c56d01f6 0x22ec00ac9b7002a 0xa6e1c6842a82cf 0x20a200ac0150949) (w 0x59c00c42c9935a 0x28fc7c78102885f 0x1fcc30584dd103e 0x86c6674103904e)))) (q (q (q (w 0xa0433482b0886f 0xa94854842e894b 0xe3433942a5805a 0x5141b0824a89bb) (w 0xad471b81891e96 0xe442be8eb51d16 0x322a339c4dd088e 0x15bc66284950126)) (q (w 0x246c6b084630386 0x280432d8645182e 0x1d3e29884668387 0xacc1c182691dad) (w 0xe446fe47cd871a 0xd4c04580f28fab 0x9fc21747d78162 0x1bc432081c28fc3))) (q (q (w 0x42c7028aa3103e 0x23141ff80a28387 0x51c55485688fd3 0xd541a482d28feb) (w 0x2dfc03587348693 0x34ac513406b8cba 0xcec76487811032 0x205e32e851100ee)) (q (w 0x61474e84651b21 0xe4404d8577029a 0x20ae28190289037 0x20b6001857d1761) (w 0x20fe04d8343092d 0x212e51383b311d5 0x289a3e9c5db0fa5 0xe345f94857a0a2)))))) (q (q (q (q (q (w 0x3f4c5dc48998502 0x413245dc9cf10ce 0x1a6419448c78696 0x3cc02680ee8653) (w 0x23ae015809e8d33 0x30d248dc1170f9d 0x524217496d811e 0x246a4d3cecf030e)) (q (w 0x144217491b827e 0x14043e84051934e 0x2774243872b0a12 0x40408285510872) (w 0x121e582807902de 0x26b64d38083085d 0x10ba4eec02104cd 0x2fa42788a4d822a))) (q (q (w 0x5341c782351afa 0x2a2e08c842e94ab 0x388254bc08f1c65 0x221a554c5a10b4e) (w 0x35c0774acd9d76 0x2c0e041890895e3 0x2d2e13f815b0711 0x2e3e2b38de52041)) (q (w 0x61c0c18e4b1499 0x45c2174a4d829a 0x2eae0df8986973b 0x15bc6778a8b0aa1) (w 0x2eb608283729517 0x36fa14dc3ed0535 0x169443b4baf9e96 0x21de6028baf1ace)))) (q (q (q (w 0x2c425d8cebb103d 0x2ec0d54b11871e 0x1ca46b38ae48357 0x192c04d89e908c6) (w 0x3fa325c6410cc2 0x37bc4fc41998332 0x53449d4ae593aa 0x2b945cf88f31773)) (q (w 0x260a479c88513aa 0x2004537873d161a 0x97c36f8b1513d2 0x279c00c89f31386) (w 0x4742d685510872 0x1f5614087d49003 0x1b7c37189e912d2 0x6641a486d495cb))) (q (q (w 0x1a8c3dd81290cd2 0x200457246d58dfe 0x200644289d511e6 0x2e3a479c3bd13e5) (w 0x2541254ae5829a 0x3b2586c1850306 0x23cc5c24b158a5e 0x4047e080191696)) (q (w 0x22ac1c8814d161a 0x9fc2544b0d880e 0x2ee40c241498292 0x118c39244a99f82) (w 0x25a44fc87258cd6 0x270c4f889010dc6 0x16be2d784909203 0x279a53dca7b13f1))))) (q (q (q (q (w 0x5a43aa8aa31dba 0x23340fb8a7b024a 0x18c37189691912 0x27e253dc8f30216) (w 0x29ec4f84a6f94de 0x293c4f84a7b8032 0x27bc4cb89e6949f 0x2e7c67889f30a4e)) (q (w 0x644798a4f1ace 0x23ce4558c0514f6 0xe3c0018e4b1211 0xc1c98b029213) (w 0xd443e68270949f 0x19ac14082b50566 0x29ee6bb89a68f9b 0xa32581c04f16d1))) (q (q (w 0x54c85483850626 0x61c0418fc08627 0x3544db4b698306 0x7bc0f98193032a) (w 0x8fc04e818481ab 0xe3c217891b027e 0xa0433482b4970b 0x195c1828734971f)) (q (w 0x2c42774305864e 0x195e20d843089df 0x1a14197825d0941 0x1ed4220425d8d0e) (w 0x1cd609f84b28d0b 0xe1a5cfc281070d 0x4141b84bb984fe 0x2f0e2ae862a9777)))) (q (q (q (w 0x3d5c3ba805b0519 0x10941a6835f06b2 0x341eb4bc587da 0xe345e243d7800e) (w 0xfb41c68b4a978b 0x15040ee8c2a9697 0x2d9a1ebc3d70d46 0xfcc6544b678d46)) (q (w 0x31ec5b38c7897a7 0x1aa430786d896cf 0x1b6613d83828c1f 0x3c2a1a6c3c70699) (w 0x30421e3c66904fa 0x22c18e4bd98bb6 0x3f1c716431d8006 0x3e942a84bdd8bba))) (q (q (w 0x254c1f984ee97e7 0x2ac4174853d1296 0x2cdc2ba8e3509ae 0x142277c5dd0036) (w 0x15ec121896d0e6a 0xba229ec38d07da 0x1cd45978051199a 0xfb42bd838f0486)) (q (w 0x252c17449538066 0x3c0b3494b9566 0x2cdc67a80090026 0x8f476f44d789ae) (w 0x3c004842e965f 0x133428f80098026 0x302c334835f193e 0x15ec70e400f8d46))))))) (q (q (q (q (q (q (w 0x2cde13680088027 0x185c28f85a10011 0x15ec121801304da 0x1c045ef80088027) (w 0x9562b6823104aa 0x246c1c7896d1359 0x2cda28fc57b0486 0x246e2b68bdf073e)) (q (w 0x178e38085e30011 0x2f7c5f087e30011 0x168413b47018486 0x1f8e2bc861b0c2e) (w 0x1f8c2f085d70011 0x133c07445e18c76 0x395c535832101e2 0x23c0b344cf8d2e))) (q (q (w 0xbc415b40838106 0x9a43f042eb85d6 0xffc79347e1870e 0x1cc47b149ad8be2) (w 0x113425d4a6b90b2 0xb4616889c88977 0x17c459bc3ff0e1d 0x2f5e5eb84a097bf)) (q (w 0x1dbc402490f921e 0x17ac004426784ce 0x13fc83945eb8eee 0x2fee1c88ee697c3) (w 0x304644881c3116d 0x3c405b80cf05d1 0x148417440cf8d32 0x31a2067c0cf0a5a)))) (q (q (q (w 0x12b425384711f6e 0xcd40388858982b 0x8ec1128846982f 0x99e133866e983f) (w 0x1c543c590230011 0x309606980088f17 0x44003800d085d 0x268c3f082b6800f)) (q (w 0x2f1436c8a1a801b 0x21e4436801187da 0x1f8638b840714ea 0x1a6a084c38d0211) (w 0x1a6e2c885970de6 0x26aa57ac23515e9 0x140c6b149ab8d2e 0x30b611088609857))) (q (q (w 0x76c0e985b70321 0x76e17f82be83a7 0x26c1c88be3134d 0x224d3c57f046e) (w 0x30c61138fe115c6 0x15ca61ac78f0681 0x80c4484c398282 0xd7478b4c3b91b6)) (q (w 0x1b3e36f86ce987b 0x26c39a814d0019 0x2a7c174400d871a 0x26c2bb8d670e52) (w 0x2e3a61fc4630cd6 0x4fc1fb80830692 0xa041c883870706 0xfde14086388707))))) (q (q (q (q (w 0x315e3348c418d46 0x2262ccc030d79 0x1a8c38b81dd2082 0x3c61f84ee98bb) (w 0x24c094400f8e32 0xd4c0794087810e 0x3172094c221016a 0x1c5c3518669099a)) (q (w 0x55c03044ef86be 0x186236828300fe 0x160c2e0859717ad 0x36248248ccf079e) (w 0x824287865f1fe6 0x2cd62de8b348507 0xdbc1b88be513b9 0xb6c33a89710ede))) (q (q (w 0x1ecc32f83b30402 0x207c51f88290e7a 0x1794385436f9bba 0xc7a3b7c7150d46) (w 0x9f420080d1068e 0x3e5c33a431f8d5e 0x5644d642998532 0xa3618a828c868f)) (q (w 0x352a051c0a30715 0x1c8c60644018466 0x3622357c40720ca 0x25c414c49ad95f2) (w 0x1cf4395873105ae 0x49c096806f0f66 0x1bc46638ca51052 0x80c43d42998406)))) (q (q (q (w 0x27c18749dd98c2 0x31a6838892498c7 0x1cac399872d0fa1 0x5c46638067020a) (w 0x30ac414875d1a1e 0x1bc441387f3072a 0x165c632472d8cc2 0xe54819872c8e67)) (q (w 0x20a43ae8d0f1856 0x1bc441387f30e66 0x2a72396c2030cc2 0x319618286810ee6) (w 0x9e41d685b31531 0x114c2878e77095e 0xfb47f7427988aa 0x27cc10a8cce9533))) (q (q (w 0x196c4f34c6b8762 0x23046588516990b 0x260a28bc6ff12be 0x32bc4bb4c8b94de) (w 0x25dc1f689909923 0x156e05a855a992f 0x327e2ee87150e1d 0x30c2654c3ad0df1)) (q (w 0xf3c4924c31828a 0x44c83890329957 0xe54414875d16f2 0x32be41387f30406) (w 0x80c41480791f42 0x26ae4d58712996f 0x28e42b584bb0fa1 0x2ccc2b544bb824a)))))) (q (q (q (q (q (w 0x1e4223cc44d08f2 0x22c406479180ea 0x301418d4b3380fe 0x32ec1ca890e9973) (w 0x33667b689889993 0x2b962b8839115c9 0x26b644689ad1101 0x16c42f8870715ca)) (q (w 0x1a6a66dc6cf19b2 0x3364367469b902a 0xc7968cec99b3 0x1dc42b883910016) (w 0x16c44d68ce58036 0x1b3c66d8bdf19b2 0x26b63678ce5110a 0x1cc419a89711ec5))) (q (q (w 0x131408286c51f26 0x12ec0e1859f02da 0xde43138c2b06de 0x1f24414875d0f66) (w 0x160c7018825102a 0x209c3f98b1f1b12 0x143c78d807100d2 0x2e4c0e1c6f10436)) (q (w 0x2f7c4a280190c62 0x26b471d86cf0e46 0x16c46c4863099b7 0x243a4a2c9450436) (w 0x33244e8490f9976 0x362428189951a46 0x86c2d886091d2e 0x26b44a28cda9993)))) (q (q (q (w 0x331c0938a6a928b 0x20a439e87b305ae 0x26ac4b842d78de2 0x3e4c3988f630796) (w 0x1a403882d7020a 0x205441487b31e36 0x27e216bc6f1104a 0xc6a4a2cfcf128a)) (q (w 0x2a3218dcc050e46 0x26c7458567179a 0x26ae2b78391029a 0x26b62c78dbf1515) (w 0xecc6c38b2310da 0x21ec442889115f2 0x1b7c6364a6b8ade 0x49456c856719b7))) (q (q (w 0x404651816d1822 0x1fcc302858f0aa2 0x1bc441488270eba 0x110c2b78cef08ee) (w 0x33964d58af91356 0x2b6430289ad1141 0x1fcc672899113ba 0x1bfc5f686f1104e)) (q (w 0x6c4d58a6b0ade 0xba4221831b0b62 0x301439182850032 0x27e436789451912) (w 0x7040c981668037 0x16b405b807f0116 0x40a142c3611c52 0x1fcc1dc8d330b32))))) (q (q (q (q (w 0x2eec3c84103904e 0x13fc414873d1e36 0x37fc02d856a8637 0x133e26787128773) (w 0x41ea279c4f30e25 0x73c4344945815e 0x5844c88c11180e 0x73c60c885e935b)) (q (w 0x5b4085895890bf 0xecc603885f1672 0x20a43ae881f02c2 0x15b44d68fcf0de2) (w 0x229a535c367024a 0xecc6da8f8710be 0x29ac4bf89d11192 0x1ecc40f81250ada))) (q (q (w 0xd9c37888290eba 0x21940e788b290bf 0x273446b8fb11b6a 0x1b3c1b3885f131a) (w 0x38ec37888290eba 0x13a456d812519b2 0x6c2b68bdd204a 0x26a482d44e98032)) (q (w 0x1ccc1ca84bb0942 0x30ac242801d163e 0x23042878b510406 0x1fcc3e4862712d2) (w 0x764b086f1104e 0x227a42fc2391731 0x13e24d4c96915b2 0x30ac0b88733020a)))) (q (q (q (w 0x1fcc101905b072a 0x20a43ae8b05104e 0x307429f44f98de2 0x55c81f84311666) (w 0x214427c88c102a2 0x1d7431389691c02 0x4944b086f11052 0x25120abc0070836)) (q (w 0x12ea4a2c35d1666 0xe5458f8f1b00e2 0x1fcc3e4820309f2 0x29ae28786f1104e) (w 0x494700894510a1 0x88c3938777101a 0x29ac4608c4507c2 0x1bfc31389691352))) (q (q (w 0x258437888290eba 0x8e426743e189b2 0x5c443488b700c6 0x30ec2878e011b6a) (w 0x5844f98a0d11b6 0x209440a88290eba 0x1dde1f68e3b0de2 0x189c71d84f913f1)) (q (w 0x2ccc267494586f2 0x380444a8c6f108e 0x2334468850f15b2 0x4940568777128a) (w 0x11c46ca8563191e 0x2054414875d1f32 0x38ec66c86f1104a 0x13a43678b4b07da)))))))) (q (q (q (q (q (q (q (w 0x2ccc057907c899f 0x494700884706ba 0x2254289856b101a 0x2b642798e0314d6) (w 0x336437888290eba 0x13a45a583ed1c76 0x136436783790c4e 0x5644fc8c7b099e)) (q (w 0x13a41f6838d070a 0x41c414e44cf8d9e 0x4141ca811302e2 0x288c46b905b0406) (w 0x1d7426789b113de 0x1bc441387f31052 0xde43138e3b19b2 0xe341c28159024a))) (q (q (w 0x18c436784e907da 0x2d2c1c2815302ca 0x58436783ed071a 0x54e00c84e919b2) (w 0x30ac4818e751159 0x1fe43f983950e66 0x225440f88270406 0x262456c86f118da)) (q (w 0x189c644856318f6 0x24c480801706f2 0x6c23b87471eda 0x1b3c3f38baf01f6) (w 0x54c2b78c05190e 0x25920a9c01917da 0x3ffc4af41658dc6 0xecc141429d913e)))) (q (q (q (w 0x189c4bb895f1182 0x5947e886e312c2 0x54c6818a951276 0x40e10a8102899f) (w 0x2eec274cbe50e81 0x3c6c1958069057e 0xecc10d843705b6 0x257c287836f1d8e)) (q (w 0x1bfc4b9896512ee 0x20a439e87b312c2 0x25bc0a98d031d4e 0x133c378881f147e) (w 0x3ff2195c93b0dc6 0x340c19584cf8dc6 0x23c4660432b82a6 0x1b8c4bb8b19113e))) (q (q (w 0x7d457a8d031266 0xe4c0478189047e 0x15c40a98ab1023e 0xe4c558808f0952) (w 0xcac0a985710f76 0xc7c50d84308953 0x1d40348851003a 0x15ac226846d090a)) (q (w 0xf844d481570836 0x259443c89770a1e 0x54c1958d0312e6 0x12a437888270f92) (w 0x133c49d86e3000e 0x25aa00ec1531a06 0x25dc4af8b191c8a 0x16842a884390dc6))))) (q (q (q (q (w 0x2ac4666811f05d2 0x54c2b68287001e 0x13ac14e4157803a 0xdbc42888c11536) (w 0x2b6c09281bf180e 0x1c2b689770c4e 0x2274528889e853b 0x20a439e829d0e32)) (q (w 0x259443c89771bba 0x54c2b68d0312e6 0x335c3718157003a 0x21ba00ec1531a06) (w 0xecc391828317be 0x223412883790c4e 0x22440abc88510f6 0x3db40a98d031102))) (q (q (w 0x70c46d429d803a 0x27cc4c889d117be 0x740a98d030e46 0x233a0e1ca23053a) (w 0x2f9463a8b3d0506 0x54c68183b31ad6 0x28fc3fc83790c4e 0x1c8c5ef86f1103e)) (q (w 0x30ac53542e9803a 0x25ec4bf88c30406 0x189c0a98d0305d2 0x1bc441387f306f2) (w 0x743918bdf053a 0xcae16d8c6885d3 0x86c76382ff1976 0x26344e688e111ae)))) (q (q (q (w 0x54c68182e91362 0x20a43d983790c4e 0x209c3f9881f147e 0x2f7c7b6829d0de2) (w 0x2332174c01d0e46 0x27bc4e1898306de 0x340c3918bdf05d2 0x741bc862702a6)) (q (w 0x54c44c81c3053a 0x1eac59641c3803a 0x250459c82b1053b 0x154408081210056) (w 0x23f438984390c5e 0x2aa4448837f0766 0xae5e08281111a 0x26b410084fd05ad))) (q (q (w 0x26e451189d111b6 0xd9c2b683790c4e 0x233a16bcadb024a 0xdbc5ba42e99832) (w 0x1c4a174c3b305d2 0xf2c190831d863a 0x103420980af0476 0x22cc7d8820110ca)) (q (w 0xecc17489cd11ae 0x1d7439e8fff05ae 0x1bc4414881f0f66 0x4941bc86271a06) (w 0x1f9c44c81bf0056 0x4094143836715b6 0x747b681c30ada 0x54c6818cd702a6)))))) (q (q (q (q (q (w 0xae1a980e8803b 0x247a00ec01d0031 0x2ebc43b8a8d155a 0x3a60038c050ade) (w 0xcaa0a9c9a910f1 0xf643d98a3f0fe6 0x20a440f8827079e 0xecc10486f11fe6)) (q (w 0x189c4b2895f1182 0x31e437181bf92c2 0x340c00e84ef0387 0x30d216bc6cf1276) (w 0xc6c2e98783109a 0x10dc145907105fe 0x21e41d9821b1d8e 0x1bfc2a9896512be))) (q (q (w 0x20a43d989610d6a 0x28fc4b788270fe6 0x1b8c00e86f1103e 0x72c68184ef18f2) (w 0x2e4416982d5152a 0x7416b83c70d46 0x6449d80070d9e 0x2b647be88ae85af)) (q (w 0x158c7bd82e981d2 0x2bca18dc6450ade 0x2bcc16b432b8dc6 0xb5e37186cf1a06) (w 0x19d417f8cab1725 0x20a43d982db199e 0x41c41d9881f147e 0x189c37888270fe6)))) (q (q (q (w 0x2be46ed863106f2 0xdfe16b8c7b1eda 0xfb41c683c10849 0x22bc1af87171542) (w 0x2b6436f8007130e 0x31ec1bf83e19312 0x27e416b8f6d003a 0x22bc2358c2c86ff)) (q (w 0x188c36f89c71112 0x21fc76d802104ce 0x28fc16d82bf065e 0x207c17f87b30e7a) (w 0x40c66786751052 0xde437f83b30de2 0x1ad41f081f50396 0xde43138f6d003a))) (q (q (w 0xa540f98565015a 0x31ec0ac83ff191e 0x8616b837f13f2 0x1d742a88b7110d9) (w 0x4124414858f0b32 0x2b627e8f6d0de2 0x27e2081c7170535 0x14d449c8c7b015a)) (q (w 0x3a422380930932 0x158c754812502ce 0x15bc6438c891bf2 0xb5c00e80210686) (w 0x2b61b581728043 0xb5c00e8c570041 0x99e3548dfe8043 0x3db4541831b0c99))))) (q (q (q (q (w 0x1904620802105ae 0x6416b801d0042 0xb2c38a8af68043 0x8414dc56d01f6) (w 0x2ec41f2401d803a 0x303c4b9896512d6 0x7463c80218dc6 0x15aa16bc6cf1a06)) (q (w 0x113410d820311fe 0x1f242878b492126 0x323c61d431b904e 0x143c5a49093089a) (w 0x209c3e489d11122 0x303c16b8f6d0de2 0x31ea1bfca23003a 0x38bc7ca43e19a06))) (q (q (w 0xdfc4f9446b80f2 0x55c440437f87c2 0x1cb418d88c882af 0x189c3918bdf02ae) (w 0x303c378837f06f2 0x7416b8f6d15fa 0x1bc4566881e8637 0xf867b6801d181e)) (q (w 0x323c4688e5d119d 0xd1a254cb49089a 0x12a446488a70446 0x2e3402582a88953) (w 0x5bc08288cf04be 0x15ac6478125160a 0xde403c8b49089a 0x1f2441487810eba)))) (q (q (q (w 0x2b1a025c62d104e 0x203420e85ad017a 0x17ac81f8b3b1016 0x1ee469382231dee) (w 0x23244538bdf02b2 0x2b6439684a90096 0x189c18d83ed07c2 0x1fe457e837f06f2)) (q (w 0x1bc441387c9103e 0x12e00e8c0f05ae 0xc8c8388cab11ad 0x86c16d8ec717be) (w 0x189c4c6872311c2 0xf3218dc88d06f2 0x349c499880b083a 0x11341a38cb30f72))) (q (q (w 0x5646478c530bd6 0xfb465b88d717be 0x2b64459831b080e 0x1fcc02589cd111a) (w 0x209c3d98a3f0f92 0x1bc457e8829103e 0x189c7b6801d181e 0x12e1bf82d706f2)) (q (w 0x228c459872d1129 0x158c074898915b2 0x12c2b78d031912 0xde43138f6d003a) (w 0x27e4025c37f05ae 0x1ecc357837e8637 0x27bc33086f11052 0x10121a3c04b003a))))))) (q (q (q (q (q (q (w 0x5c4082812d008e 0x1e043ae8f951a1e 0x207c51f88290e7a 0x1e437888270f92) (w 0x260c1f680a287c3 0xc6c02582d7068e 0x265c20d82ce8147 0x22ac15e89e72082)) (q (w 0x7d40ff810b10ba 0x5640b8816f119a 0xc6c05181250fce 0x22141bf89c300f2) (w 0x20a43ae82d71eda 0x744f786610de2 0x106c5a740a38096 0x28c2b78c0511e6))) (q (q (w 0xb5c7b6804b110a 0x19940e1404b803a 0x183a051ca95003a 0xd646e584710ce2) (w 0x37e405187171542 0x12c00e85711cd6 0x28e0b28ea7000e 0x2a4c3e880470d09)) (q (w 0x41c4145810509fe 0x3e54687909308f2 0x19941d9821b16f2 0x20a439e87810eba) (w 0x209c3f9881f147e 0x11a0e1c01d07ca 0x70c3a242bd975a 0xf9440f8a3f05ee)))) (q (q (q (w 0xb3e0b28961003a 0x258465b86e30a2d 0x1b8c31342d787ca 0x594203801d05ae) (w 0x12c63c80a3059e 0x28c68186ce8147 0x28e41d487868147 0xfc14642cf88e6)) (q (w 0x29c411081f30fd2 0xb3c46d8c910276 0x4147518323065a 0x343c849846b024a) (w 0x304410d8b791f2a 0xde431389910736 0x19944488afd0aa6 0x27441f288290eba))) (q (q (w 0x2d9a146cf6d003a 0x28c025828d0e2e 0x32dc69388c2851b 0x3fa466741c38386) (w 0x44c1ca8cbb20e2 0x349c1d9886f15f2 0x2bf41bc862710f6 0x1ecc332839b051a)) (q (w 0xf9441387f31052 0x70c0518f6d003a 0x2bf41bc862707ca 0x28c7b6839b051a) (w 0x3d8439541c3803a 0x434082875d1472 0xa64414832d12e2 0x86c37884371f52))))) (q (q (q (q (w 0xb3e47a801c8533 0xb3c14c8d271191 0x70c440897f0766 0x2bf41bc86270736) (w 0xa3400e80a31eda 0x70c38b89ca8387 0x336a0e1c0a30096 0x3a463d828d935e)) (q (w 0x11dc2b78d030ac6 0x28e0518f6d0386 0x2be40e1cd0f08e5 0x1d744ce89eb119a) (w 0x349c44283e51052 0x1b8c4b48f6d0736 0x7453789830766 0x12e02580a313e6))) (q (q (w 0x12c4e18d0313f1 0xeaa025c0190146 0x3384667841107b2 0x32ec08984a10f7e) (w 0x20a43d98665072a 0xf9441387f320e2 0x1c5444e895e8147 0x24a44b988f10766)) (q (w 0x1b8c2b6896b1d76 0xf94332881f18f2 0xb3e00c801d0096 0x59216bc7191139) (w 0xb3e02580fb059e 0x7dc27e81cf116d 0x2d840b88a4310d2 0x20a4413875d0f92)))) (q (q (q (w 0x22440f5807907ca 0x36c444341eb8bf2 0x327c4468bc910f6 0xf4c025801d1eda) (w 0xc6e00c82cf1eda 0x6459c810b1141 0x186c30a87190b52 0x5bc52181f509fa)) (q (w 0x209c3ae87c902e2 0xc6c03c83e51052 0x15b400e855303d6 0x40942268adb024a) (w 0xb3c1b38f6d06f2 0x3b2c4e641eb8096 0x3ec4e889c5132e 0x274400e83b30c62))) (q (q (w 0x6402580fb03d6 0xb3c0f58bc912fe 0x25ca00ec04b01f6 0x474200404b9b12) (w 0xb3e08f857283d7 0x12a18dcbcd0312 0xa041c4404b8406 0xd1e1c8814d15ca)) (q (w 0x36245118c5718f5 0x1bfc64d85b10412 0x742ee8c7913e6 0x288c2778c7a86b3) (w 0x325c1a38c3b1b12 0xde44f983591322 0x17c42ee85b118f2 0x6fa1acc477003a)))))) (q (q (q (q (q (w 0xdfe37189691ffa 0x1b8c4b48af3037d 0x742f885dd037f 0x521d4c35908ee) (w 0x227c49b862b0282 0x179c2f685b11b0e 0x15c400e85dd12d2 0x254315814a802b)) (q (w 0x81c0fe8851113e 0x29d42b88a4f002a 0x1bfc4b48cb110f2 0x742f385ed0bba) (w 0x561d4840706b2 0x15c449b862b1871 0x371404a831a8757 0x5218dc57103ea))) (q (q (w 0x12c65840158dc6 0x17742d886ff12d2 0x5600a86e3003a 0x12e00e85dd14dd) (w 0xea400a84ef0d9d 0xea6854876c802b 0xe440a68281152e 0x17740ab801b0ae2)) (q (w 0x9ec8544157803a 0x2dc61e8a471436 0x7d410388430803 0x3624003886f071a) (w 0x17c42d8841b1016 0x742f685e70012 0xfb41a3888d1696 0x11dc00a835902ae)))) (q (q (q (w 0x10145d0886c880b 0x55c1f6834710de 0x11dc00e85f10b62 0x1dc21a3c01506b2) (w 0x55c2b889091132 0x742ee8347110a 0xd1e00a835908ee 0x28fc3f982db1249)) (q (w 0x209c1ec83cf0f66 0x1bc47f98829103e 0x26c44c684058766 0x235a238c2031b12) (w 0x1fcc2388c611992 0x1bc441488270f66 0x17c42d886ff19ae 0x17b42f38009096e))) (q (q (w 0xde4313835908ee 0x11c600e8347002a 0x3bc52380572151 0x13f41ae80b70472) (w 0x1fcc6ba860910ca 0x202c66b86f1104e 0x16c46c488b30836 0x17b42f380090be2)) (q (w 0x2d2c1c6801d08ee 0x106c405840088f3 0x8641018895108e 0x2d2c1f6847903ea) (w 0x17c456c8471071a 0x742f685e70012 0x1c1a3801506b2 0x15442ae83848803))))) (q (q (q (q (w 0x11e63f3838488e3 0x11c620d880b08e1 0x11242388a511155 0x2d2c1f6873d08f2) (w 0x37744c18829071a 0x100446689ef06de 0x242f885dd068e 0xd6400e85ed0bce)) (q (w 0xd1e00a83790c4e 0x10120adc15b1771 0xf4c7ed440195f2 0xd6413f815b0722) (w 0xe0c3b843d3802a 0x248c20044a9800e 0x17741e984a910f6 0x179c00484b70be2))) (q (q (w 0xd6423b801d0bda 0xd1c00a83790c4e 0x361c45043d384a2 0x56c2544401880a) (w 0x17c41e9886f0722 0xd1c00a8477003a 0xb6c1ec88ee82b7 0x10147f98ccf1976)) (q (w 0x28fc41487b30766 0x32321e9c6f1103e 0x182465382ff09fe 0x2be47d48ccf05b6) (w 0x1bfc6928c610766 0x2425b85f10bba 0x189c1ac85ed0bce 0xd1c35a801506f2)))) (q (q (q (w 0x28fc41487b302c2 0x209c3f98d75103e 0x56c00e85b10de2 0x4140968162880b) (w 0x58e101817302e2 0x58c0388b891f25 0xe541e9897b0fa2 0x1d743f98d750226)) (q (w 0x80c3788829104e 0x1ec416d866e80e3 0x200c3aa875b147e 0x44c23e878302c6) (w 0xecc65386590c12 0xf6447643d38406 0x3b1c65d82db1ad6 0x1fdc3f687b3147e))) (q (q (w 0xe7432c83d30406 0x12dc03886591342 0x1012038c6b50012 0x16c40ad80711522) (w 0x742f685e70be2 0xde4313835908ee 0x2c32038c347002a 0x5344008b6903ea)) (q (w 0x154c44285710722 0x56e00e85f10bba 0x10cc7d8810d1471 0x25c4524878f0682) (w 0x1d7451f841305b6 0x20a440f83d90f66 0x8041d986f10cea 0xe7432c89e6873b))))))))) (q (q (q (q (q (q (q (q (w 0x2674466898302b6 0x742f885dd00e2 0xde4313835908ee 0x1c61a386b5002a) (w 0x56e0038d870fc1 0x286c0ad8ad912b1 0x109402586d903ea 0x13bc38b84a90206)) (q (w 0xe345a583ed06be 0x541bc834700e2 0xd6423b801d0b62 0x1b8c6584015800e) (w 0x5600a80188097 0x16c4038cd891445 0x8244c8415b803a 0x7437f815b1936))) (q (q (w 0x235c051898c868f 0x20541688afd1b12 0x199423b86f1104a 0x263475d898486b3) (w 0x36c446743d38412 0xd641e98c6111ae 0x17c42d886ff068e 0x1994378881f003a)) (q (w 0x86c4ee4347802a 0xd1e1a3801886b3 0x7ac1d389291401 0x21a445b841b07a7) (w 0x1bfc64d8e5103fa 0x17b42f380090b62 0x207c00e815b1122 0x199437888270fe6)))) (q (q (q (w 0x24a44fe415b802a 0x163c45981eb074e 0x18146c3888d1266 0x242d88d890c12) (w 0x11dc00e85ed0bce 0x1bc441387f3103e 0x10160ad80150cca 0xd1c23b8a550041)) (q (w 0x862b8815b002a 0xd1e4598ebb1159 0x7f42cc836511ad 0x207c010834688fb) (w 0x1fcc0ad840508fa 0x5433286f1104e 0x8600e85b10be2 0xdcc1d381010799))) (q (q (w 0x210c443825f132e 0x2234437886d1ca2 0x10140fa847d0042 0x242f885b102b6) (w 0x1cf400e85ed0bce 0x1bc441387f31052 0x1c2010c0150cca 0x233a038c1611876)) (q (w 0x2d24300859118ca 0x1c465b88d70a1e 0x1fcc40a82d10042 0x20943c08a3f0f92) (w 0x2bf4414881f104e 0x12dc2f885b10de2 0x742f685e70012 0x6400a866508ee))))) (q (q (q (q (w 0x1c61e980088043 0x398c1da83231d21 0x1bc441487b318d6 0x264424f8b6682b7) (w 0x56a1a3c6ff0d6a 0x163c03888b70b26 0xd1c10486050226 0x326c50c8e5110d2)) (q (w 0x17742d886ff1122 0x179c0048021096e 0x207c128801d0bda 0x199437888270fe6) (w 0x24a44c24071802a 0x100442981eb074e 0x182428884b70146 0x209c3f986050b1e))) (q (q (w 0x207c51f896f0b62 0x2400a86650de2 0x56e00e85ed0bce 0xf4e1d98ce1199d) (w 0xf4c461815b10f5 0x1e0c3df88030576 0x1ad425b85f112de 0x17b42f380090042)) (q (w 0x13fc40f8a3f04a2 0x1fcc30285910c12 0x5433286f1104e 0x56e038801d0b62) (w 0x3a3c268830d1435 0x1c5c08e82350aa2 0x1b8c44f42bb800e 0xaec42283631532)))) (q (q (q (w 0x17b42f380090ae2 0x144427e8d8708ee 0x1fcc302858f0c12 0x5433286f1104e) (w 0x8438b801d0b62 0x1a641f880d6861b 0x8e41e9c0b701de 0xc34436884306c6)) (q (w 0x361c27e851102b6 0x242f885b10c12 0x8400e85ed0bce 0x199437888270fe6) (w 0x2bb20adc071002a 0xbbc52382c11a0e 0x14bc05b85ad023a 0x7f410488531142))) (q (q (w 0xb060fa80091ca2 0x31841d98929119d 0x21ea160c5b10582 0xb06160830d95f2) (w 0x16b408e81c70575 0x22b433f8e78838f 0x1bb445786a30dae 0x1bc440f81fd113e)) (q (w 0xd8c54c804b0cca 0x15c40e38dc50a5e 0x179c00485f10dfe 0x5423b801d0bda) (w 0xf4a025c0210e2e 0x210c436852f06c6 0x12c4378e5103fa 0x1c40ad81f50582)))))) (q (q (q (q (q (w 0x1bc440f88270fe6 0x17c42ee85b10dfe 0x2401080150cca 0x6400e85ed0bce) (w 0x97c31682a88097 0x1b8c5008c7b025a 0x2bf403c86ff1936 0x343c5bc878108ee)) (q (w 0x3e5408288290eba 0x54332804b0de2 0x11c4674071803a 0x25bc0388caf02b7) (w 0x1e0423b8afd0be2 0x2de440f8a3f0e7a 0x414414875d1a1e 0x199402586f11f2a))) (q (q (w 0x189a038c01d002a 0x56a15dccb7025e 0x101c1a382bb11a6 0x2de4687810500e2) (w 0x8400e85f11f2a 0x1e043ae847715fa 0x207c51f88290e7a 0x54332804b0de2)) (q (w 0x318c47580be80e3 0x19b405b85ad0d32 0x211c44a852f06c6 0x7d4107820306b2) (w 0x6205fc1610012 0x1fcc6ba80bf00e2 0x8402586f1104e 0x179c2f685b10dfe)))) (q (q (q (w 0x199423b801d0be2 0xecc4f94021802a 0x12c49489e68097 0x64378881f1306) (w 0x177401080150cca 0x3aec4f3404b803a 0x207c4f98a6f13de 0x5433280190de2)) (q (w 0x12c00e85dd0042 0x224461f89d0802b 0x1e3c61783408043 0x19d41ec8a490f1a) (w 0x32ec16d88b1199e 0x28fc41487b30766 0x209c3f98395103e 0x15bc5fb404b8de2))) (q (q (w 0x12c450897f10f6 0x18240108d8705ee 0x207c4138a3f0fe6 0x17742d8801b0de2) (w 0x17b42f38009096e 0x861288015003a 0x31e2038c01513a1 0x10e472240bf9356)) (q (w 0x15444bf89c5167a 0x16b400a811d17ee 0x742f685e70012 0x328c6778ea682b7) (w 0x16b40ad888115ce 0x742f685e70012 0x1c20adc007002a 0xdfa038c891187e))))) (q (q (q (q (w 0x6c03885f102ae 0x2aba038c01d0bba 0x177400d8071187e 0x1b3a010c021003a) (w 0x21bc038cc3f1356 0x17c437f80211a46 0x860038015003a 0x55e1a1809b1eb1)) (q (w 0xaee44889d10ae2 0x134436a85610c6d 0x18ac08e85510992 0x17b42f380090b5a) (w 0x1c35186690ae2 0x18c41c181be8583 0x15c40ab85f10bba 0x742f685e70012))) (q (q (w 0x26220dfc007002a 0x110c293848f08c6 0x6fc44083430ade 0x179c00480210576) (w 0x8600a801d0bda 0x3a2c75a85610b5d 0x224405f89d0837f 0x361a05fc007002a)) (q (w 0xeac45382bb8b62 0x179c2b88a4f0726 0xd0600a801d0bda 0x26c5e681bf02cd) (w 0xe4c1d583410886 0x242ee8571149e 0x6fe00e85ed0bce 0x16b43158a8b1d4d)))) (q (q (q (w 0x6fc44084430ade 0x2400a8021017e 0xd0600e85ed0bce 0x11e404987251311) (w 0x1b8c53a815307da 0x15bc20385dd0682 0x8405f81bf1102 0x2fe003801d002a)) (q (w 0x293c0ab84a90d9d 0x17b42f380090ae2 0x3a9a0a9c4ef003a 0x26407482490206) (w 0x110c2938f59091e 0x54c44083430ade 0x177401080bf06be 0x17b42f380090be2))) (q (q (w 0x31ea010c015003a 0x544e88c792032 0x97c48888a4817f 0x15444e284390207) (w 0x54e1d985ad023a 0x229a0dfc25f15b9 0x16c40a982499b0e 0x742f685e70012)) (q (w 0x25fc47a8571002a 0x336a0a9c0bf002a 0x1b3c0a685671b0e 0x2fdc05f80150b62) (w 0x179c004857102a6 0x59a05fc01d0bda 0x1eec21083b717de 0x2fc1a0c4430ae2))))))) (q (q (q (q (q (q (w 0x17b42f3800902a6 0x118c2374347803a 0xd1c29380bf06b3 0x242b881530886) (w 0x2fe00e85ed0bce 0x22f4436893d0f55 0xecc440856f02b6 0x8405f889110f6)) (q (w 0xd644c44153802a 0x2204221856f0a4e 0x17b42f38009002a 0x19840a9415b803a) (w 0x8405f815b111a 0x27441a08c7a817f 0x17b42f38009002a 0x3a4c8314153803a))) (q (q (w 0x544e881530a82 0x17b42f38009017e 0x25920a9c007003a 0x56e00a86e31d26) (w 0x16c44cb8d871159 0x179c004857117ee 0x25621a3c01d0bda 0x2fdc1a08347077a)) (q (w 0x15c400a874702b6 0x742f685e70012 0x16c40e382488683 0x742f685e70012) (w 0x9261a08571002a 0x9242a08e930d9d 0x2fc01081530682 0x742f685e70012)))) (q (q (q (w 0xf5c3224153800e 0x5400e85ed13a2 0x2ebc43642498e2e 0x33147df87e715ba) (w 0x1b7c371888910f2 0x742f688910042 0x540a988810ade 0x842a089888043)) (q (w 0x540a98881017e 0x742f685e70012 0x7f44614021800e 0x25fa05fcb551142) (w 0xc320a9cd230412 0x2fc0a9856f17ee 0x14a40748490817f 0x45c0b341538132))) (q (q (w 0x158418781810166 0x25c294849108ca 0x56c2218bf71b8a 0x179c00485f10ae2) (w 0x56e0fa801d0bda 0x159c248804f02cd 0x14a407486b70c56 0x15bc221884310da)) (q (w 0x21bc440820703fa 0x1bfc01080bf02b6 0x179c00485f10bba 0x6400a801d0bda) (w 0x182402589d08043 0x16c437888270fe6 0x17b42f38009096e 0x265400e86ff1a46))))) (q (q (q (q (w 0x332a025c0151392 0x3104318404f8502 0x12c3208cd702ca 0x6a025c01512fe) (w 0x18c66284990686 0x4046638ca5024a 0x18242c784fd0aa2 0x1bc441387f30c0a)) (q (w 0x15bc2ee80210b62 0x17b42f380090886 0x328c7c2401b803a 0x18f404984cb091a) (w 0x118c6628495091e 0x2fe00384430ade 0x149c32282e9091d 0x6c32080bf17da))) (q (q (w 0x24025856f0886 0x58400e85ed0bce 0xecc4e8401b8042 0x23d44e489950532) (w 0x5437f8d2312fe 0x31e2025c01d0042 0x3a414689911822 0x331c0928cc50ace)) (q (w 0x18142c785510202 0x16c437888270fe6 0x15bc0108161002a 0x2400d804b0886) (w 0x56e00e85ed0bce 0x2ff429383590c9d 0x12c2b7844302b6 0x17b42f380090036)))) (q (q (q (w 0x1a64187401b803a 0x58c11c80b700c6 0x274456c8395114e 0x1d1c4998c2b06ba) (w 0x17b42f380090be2 0x265437f8d230036 0x20a43ae80151392 0x209c3f9860909fa)) (q (w 0x12e00e85b10042 0x1bc402584ef0c61 0x335c025c0150036 0x56c277864c82b7) (w 0x336a025c01b0096 0x159c0748c7b15b2 0x4046638125198a 0x1fcc302858f0aa2))) (q (q (w 0x542d886f1104e 0x56e221856f0042 0x17b42f380090096 0x3df46364163803a) (w 0x149c56c848f01d2 0x190405f8bed0492 0x12c2b7844302c6 0x742f685e70012)) (q (w 0x6c0108161002a 0x1d1c39689d08097 0x1bfc691804b0036 0x8400a89c9132a) (w 0x23a43864163803a 0x1a8c55f86d70d1e 0x58c38b86df138e 0x209c3f9860909fa)))))) (q (q (q (q (q (w 0x179c00485b10de2 0x6c00e80150bda 0x58e02588f5000e 0x17b42f3800902b6) (w 0x1504327415b803a 0x12c0b1815b17fa 0x17b42f380090036 0x2ae200dc007003a)) (q (w 0x3a45738ca30a52 0x211c2b784430b5a 0x8641018d23112a 0x242f886ff041e) (w 0x12e00385ed0bce 0x84025801b0031 0x270a00dc015003a 0x742ee801500e2))) (q (q (w 0x2fa010c0070036 0x2a2c49d40718cd6 0x110c2b785ad0c56 0x179c00480151386) (w 0x742ee801b0bda 0x240408582e282b7 0x84442815b1156 0x5400d89c30ade)) (q (w 0x27e20adc01d0bba 0x110c2b7852706b2 0x177400a801b1386 0x742f685e70012) (w 0x2a0c32580be82c7 0x58c4f7815b0c82 0x15bc2f685e70012 0x177400a801b1386)))) (q (q (q (w 0x322c4f7415b803a 0x279c4948ebb0766 0x6c4f986f1103e 0x1774642801d0bba) (w 0x21720b2c01b003a 0x7dc0ff88ab02a6 0x22120a9c4430ade 0x58c0ad81530042)) (q (w 0x17b42f3800902ca 0x6c4e185f1119a 0x6400e85dd002a 0x38a461280f0802b) (w 0x761b0801b8442 0x38a400d85230011 0x17bc6b8402186c2 0x56429180d315da))) (q (q (w 0x12820a9c0070442 0x16d428385ff07a2 0x1a7c1938d3482b7 0x5961c8888e82c7) (w 0x20f47a285bf164d 0x2d41fc80d482cf 0x8206ac007015e 0x5cc43380630442)) (q (w 0x7443340218866 0x93200ecd0b10e2 0x6c600180d70362 0x35520fbc94d1415) (w 0x3ffa124c10b0762 0xf3c5eb428d8e7a 0x282c32189fe8533 0x45c3dd89b685c7))))) (q (q (q (q (w 0x1dc45e88cec85d3 0x282c376897502ca 0xc362a98e9b111e 0x100c49a8f5b0c55) (w 0x37bc1c183c70aca 0x2a5474d82c11986 0xb060038553111e 0xc3e376881b12e9)) (q (w 0x223c1608a0b061a 0xb0645a85f9080e 0x6c418a83190715 0xd84297808b01da) (w 0x1405e8a47049a 0x30473e87b081db 0x86c1e583fd1d8e 0x1c143b141b1800e))) (q (q (w 0x2bfc3d984511976 0x18244338fd30fee 0xb5406084fd0a5e 0x9fc217819905a6) (w 0x3b40d8838b04f6 0x152c2a389ff0c8e 0x26d450a85f9080e 0x23644e7821b02c2)) (q (w 0x17b42f386830b62 0x282c51380070aba 0x3b63cb8cf68183 0x18a408987d10976) (w 0x1fe457d87570fe6 0x3b1c3d587ad0f62 0x86c2c885970766 0x11442e08e948333)))) (q (q (q (w 0x9a43b1803d09fe 0x3d6c01782d50176 0x26d450a909f128e 0xee41c5402f800e) (w 0x3e640178bc7136e 0x1c4c35486c70d92 0xf2c1ec83cf0e1e 0x151c4ff86470332)) (q (w 0x86c4da8a150a96 0x30446c89cf1416 0x166445a82c103ee 0x163c51385970b22) (w 0x49c5be8a38805f 0x1fcc08987d101da 0x3b1c3d687b10eae 0x3b62060c21b0766))) (q (q (w 0x323c2f88b7b04ce 0x365a076ca290be2 0x18ac5e3856700ba 0x1c4a0cccc990bda) (w 0x664675862b0d52 0xbc0608c990796 0x273c0fb80ed11b2 0x16442cb89b5142a)) (q (w 0x166451482c1116a 0x251a017c58f144e 0x313c43b8bbf15ce 0x3b6003856f112e) (w 0x3041ea83f712e9 0x19a44e789b5142a 0x188c6ac41998d46 0x93c68d87d10c42)))))))) (q (q (q (q (w 0x1fcc157827306f6 0x1ec412c879f15f6 0x375458d87a90f5a 0x6c610d88330766) (w 0xe5c0d883cb1985 0x28542fc840712ea 0x19a40b08a27136a 0x6c41408ed88363)) (q (w 0x17c45c8834913fe 0xbc351819911b2 0x28a416080ed139e 0x22d42c885970b1e) (w 0xbe0038a270b32 0x6660a3821f08fd 0x154c4478e9b023a 0x18ac47d842e8363))) (q (q (w 0x51c3dd8de5210a 0x154c4478e9b023a 0x13f4718883c849b 0x1a3c26686db0d2e) (w 0x93e0ac85b118a2 0x2bec240861f0909 0xf2c7638d1b0f5a 0x22c433851119a2)) (q (w 0x26dc13484a500c6 0x93c2b587b9089a 0x56474f835513fe 0x1ba44ba82811dee) (w 0x3154334824d0436 0x414446c83b3139e 0x3bdc4db424f800e 0x36fc374897519de)))) (q (q (q (w 0x1c8446c824f0ade 0x163c01786ff20a2 0x166445a85f9080e 0x8246ea402f944e) (w 0x51c4ba88d907aa 0x254119818117f6 0x1eac4088d9310ce 0x27fc7a386811832)) (q (w 0x154c4478e9b023a 0xcca133ca210766 0x25c422883290f6a 0x2054209833517ae) (w 0x1fbc3f887b315f6 0xe8213dc3cf0fee 0x1a1c5eb85b11be6 0x9ea160cc2b0c12))) (q (q (w 0x26d450a8a0b05c6 0xe2c5e18bc684f7 0x9ec140870f0bce 0x1ecc2098bd709b2) (w 0xf3c4ba82c10fee 0x28a41e583d507b2 0x26d450a88410182 0x86c510850f0766)) (w 0x13dc9cf04ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(3,163),(4,14631420108),(6,42373848417047213172763827082978598952),(7,77077544409622790311977000),(8,42540468476322858400333041556482400296),(9,9445818456959444590745),(10,17114521721),(12,52),(13,596752993067360545410701729928),(14,596752992809029566083107192848),(15,1207024627612819469),(16,3122432396220687201509160207233720764307021844),(17,32039854985043498058162197),(19,128450877253388956818538501),(20,34155881083305463101202437),(21,52291945309536319553208360),(23,596752083126013056805318860840),(25,1148541614736023735),(26,12986944724889437282336),(27,17047003262),(28,13577312602189103489072),(29,11363757328497979400217),(32,123708212748441),(34,86441664369572614550798343),(35,284377895766299539827196684444626906325016880376594436),(37,77077249216616735378251801),(39,77077913376038258323415080),(40,534847527736942039470343078020),(43,113260906135695),(46,109414159147143),(48,8523364123394603802664),(53,3300654585889090928969156612836980741860638724),(56,69823509831547605520416808),(61,178283314408939000453610389508),(63,79723788034088),(64,8523301086194899755143),(65,689131016530862120),(66,65289410719603500497707143),(67,8523301065852458090536),(69,79723788017704),(70,7969930299079226695813),(71,84121834528808),(73,110510113595432),(74,84122371432488),(76,110510650499112),(77,110511187370024),(78,7379346223155702169641),(79,7379382251952721133609),(80,900803498022608937),(81,20771641868173959839391464044267569183),(85,277323052425788736680382013444),(86,84627058114512158158168072),(95,574474001738247995158714056744),(96,1393940870750453478199875775019644083323002905),(97,515044717463179285298995593348),(101,77077544251975361669415054),(103,4868335443787030466444542472159367),(106,5172564142671518223296825515942008),(110,11806281034482084618249),(111,819742003801809029),(114,4462526301070741855843290250944529),(116,1148536115969974429),(118,77077913321986266903060600),(122,37783101322569309785497660),(123,240188780772654411993527296020),(124,12987070831176628543513),(125,15101255881),(129,3837377668281373466665),(132,631421963886624946462603321384),(136,20771337599837721755763337266649415684),(137,12986944720490987782175),(141,326708295090608247005702492863723866226821),(145,77380144799411770892738717),(148,62870525909568882736169000),(153,20771337619650504671476792990126907417),(155,963857185367072791),(157,212945636025492529259076435972),(161,716156463525953656),(164,9408708772935536533544),(165,534855083855360523979652628534),(167,824246153117728854),(169,72845713664078841734471825),(170,7896075758891352981590),(171,8892303533760947888168),(173,3568292112821534112499934936021202642653323305),(177,111225861386500695405223977),(178,833266544430874648),(179,11601929382713601264145401872846676276594642092064),(187,1148548761762930849),(197,82473305399323),(199,2150128559605231334346751075393563),(204,569517707998534875471324323988),(205,986374640124461203),(213,477897147109524877472645136517),(216,69521167628600219838382104),(220,103914654621847),(223,4612140935319623376925),(225,3122269042073628697510251163484095463016357913),(226,8117414157133615939717),(227,631422265786092509336582725785),(231,8302034751047790207121),(233,389329885011952274136308944037612114558990),(235,8302034746649273950365),(237,311992928758686608703602655262),(238,1153061708313092311),(239,1013430327178879126),(240,67405731857672160349945996),(241,20771337619650504671431755893536186393),(243,7647099827424861158051550180540464),(244,552174456161016907438387986568),(245,8117490733720444018833),(246,477898356109135971996419629198),(251,15436529784),(261,10330415388002196004872),(264,69822882498108619330920513),(291,534855083818295888600763908120),(292,19647073949294206656946201),(294,8523364123395408986136),(295,2854823453340690804187255393003833200583548968),(296,548888),(297,72544293924466170686316692),(298,9445818456958974828703),(299,34713964567058121642165622660210844466789243551752),(302,28135300469020532069232304747031250388287192449030),(304,4612194981816908029997),(305,532372554315810976548017905704),(306,9408852901870729158813),(307,326706798431135473593411100165371127463960),(308,95118829854760),(309,11544076329),(310,9445818456959042035872),(311,11074043945),(312,11544076420),(314,2150098843603716459575852614696964),(315,123709689569481),(316,275381711741017452637800187494103010184647222095085607),(317,191583867530398431662780187766499471106651780496556063),(318,127005338427432),(319,100616522227752),(320,127005875298344),(321,20771641885507841357956162095315124255),(322,4888568318259059134431117915365416),(323,1040455223477985487),(324,9408924968811890991249),(325,14020088499305101885472),(326,1950094376336334873),(327,1035927981531652230),(328,105565532897321),(329,1393940871415209480194240137420358345258434585),(330,126457260597391),(332,18777495598732707710884520403459776543),(333,1148550411231936727),(334,1873594756127752224),(335,101167352037439),(336,435582533445409076593525453312685498605600),(337,7674638256168252801037),(338,64986515060305552884154408),(339,589386341539979826604579982953533270966276),(340,402911604467305548626650698080924291088388),(341,9408924968811891384480),(342,6789194543930004275240),(343,8560118009300832780328),(344,8560081975006121230376),(345,8560118003803140194344),(346,8560118009300832550952),(347,8560118009300698333224),(348,70125999545369695016329352),(349,8227810860157752311837),(350,284377895766299539827196684444626906325022927824805892),(351,311992928758686608703401328670),(353,968380035039019167),(355,8301958157964865118341),(356,1697925782552420377),(357,1148550411634614487),(358,279807093712908614959100010513),(359,84122639941766),(360,13577884612119143186529),(361,102266259734690),(363,9408852909568317464733),(364,1711436584655921197),(365,114859759342582636816474144),(366,940933566386292390880713711624),(367,1012719580152844824450391343129),(368,1148541615004549206),(369,126451891183721),(370,7121271975400181121186),(372,69823436044542719890063480),(373,8744801627218558124072),(375,66498004403236016451911820),(378,15906472125),(379,208920095203435),(382,89464237222577361268318233),(386,7464659632430172956683038963916841),(387,963836847757901897),(389,5192774760820757443078421294063766),(391,64987179102553211570806824),(392,77077876451008417751007352),(393,69521167556555819269013545),(395,66497856896837421320347781),(397,4361173674477892109143088461840417),(398,42373645531046617687820266533746155560),(399,9408879905323732836392),(402,14610298719827592028177),(405,109963377582185),(407,1387177408666705956),(408,14610330271413866733609),(417,132506789158952),(418,106114751782952),(421,544751954487240799467821211788),(422,9408924951217289158812),(423,1085469776657268881),(424,106114751766568),(425,97318390079528),(426,132503030833192),(428,72846304000439192561197252),(430,106114751537192),(431,132504104607784),(432,132503030603816),(434,12987016787982040137801),(435,123709488029855),(436,309519165813126863475016474677),(438,160950945671151468505186172948),(439,20771641885507840472476410611734143001),(443,11363464594522804396052),(449,631422266339395731462660988968),(454,106115288719400),(456,101717107744808),(458,12987070831177366765599),(460,101717040627753),(461,105565532651561),(462,1393961290185095814482701465898801829138128921),(463,1153045214363574432),(466,855787295844065437),(468,594281042293027091716181901444),(471,549710363957796167558068674705),(474,11806208965891655467037),(482,12886450332),(484,1013428126947205273),(486,7564011834922329342097),(493,11806488200064071442464),(496,1393961289188134176071618127767760830663483417),(498,206716306792489),(499,1148524020670759074),(500,1040437629144195247),(503,7121303503895436451997),(504,140203907358895),(506,860288145685758111),(507,1071984270166646824),(509,1040432130981879958),(510,1148522920622260386),(522,65289927228437564365152392),(523,93091014645392451370721300),(524,455610297282771298690152841336),(525,131956228079773),(527,477897147109520365625875038224),(528,1040449724912705683),(535,9798992004),(536,66497856770734981546819697),(538,1004420928095117408),(539,36573843402994766131363865),(543,1787970838340345860),(544,1459221259950268420),(546,72846082630497610763542661),(549,112163609419908),(556,262474119257666047147497807878),(557,12027736550504854511622),(559,9408879922918737567889),(560,130869171668525777130995720),(563,70126220946838673564442760),(565,71946919700934206938922365670058623001),(568,39881363383265574314021885645264494726),(569,20106723552424035064771149813984206852),(570,1035945575865442438),(572,8855405533766423601284),(573,29319661219451688064376857),(575,569517707998534876020811677844),(577,9408924968810615922841),(579,2010843690588830088015105641280566067100310208471248347158),(580,37783101313542317509124113),(581,9408924968811891458255),(582,8117540284860613075076),(585,8892235975917911089192),(590,12396716470724299653136),(592,15053020595190753755202),(594,72846303851798961427906600),(597,633902376256351068415522447400),(599,262474118076966323544475885574),(600,37782916796570230849773585),(601,1148524020133732502),(602,126458199482470),(604,11806479219254303629329),(606,517282369375186869726752533728843304239136),(609,13429734148748914237484),(611,563003286044024861),(614,9445818464106941358256),(618,36572699452641923228180500),(619,631418941572174998429397884981),(622,72846340790326953545629736),(623,13577312604388730724400),(628,4237560836368344502931028946313400354525560838),(630,633897843965317322347839201425),(631,9408924972110090608680),(632,65289927228437014676447367),(636,1393961290351249313963069763188386117678473238),(637,7674561691126296838279),(642,68010268698601747599532177),(646,309515538777373061912037949457),(652,995397782834741403),(654,70126220906301878401376392),(655,1013416031312617512),(658,4381498181901893465709297769046102),(669,12987070831176427241489),(670,9408852893623183941672),(671,4462608014786254088084278891085960),(676,1697925783357923348),(678,8080520668986331078804),(685,596758432680200539923281059985),(687,37782916774043986845671444),(706,1860038329325281306),(707,477901982886594815883943747725),(708,84631891463228132818100244),(718,262472305979671133941301526556),(719,307041169708493860410606764060),(721,9408924968811823866001),(725,8302034751047588880529),(740,2576128491969815615461235752165404),(744,68010268698602297355395217),(745,2555846082063747991168796903096350),(748,123709756268701),(752,1153061707440529568),(753,77379554494590914330362015),(757,77076548127786584186790038),(763,14362288228),(786,1148535560240545856),(787,876598),(789,981903479848280197),(793,30527775301255134706008105),(794,549703714644382320567417708686),(797,1153045213423935648),(799,38388006873149807222235168),(804,13134545706772720951337),(806,126457259958377),(810,4612172460519565484064),(811,594273485473384615731014975601),(820,132506789404712),(821,128108608430120),(822,8892253987565024190600),(823,940944446718664416743829970988),(824,128108541313065),(825,328070753502336526901525417706488188674088),(827,277331515718263861816842534956),(828,38085258954455229361668140),(829,871608923411475771952847912968),(830,1044962121572868231),(833,1148540514956050552),(834,1787984032748314628),(837,37782658519626953905217568),(838,13429734148748914294828),(840,16108069036),(841,63144820480370397701593152072028954656),(842,93394131760212470410018852),(844,7674638256168252833927),(845,4739078514648672952913756274100571299570466860),(848,13503584176538181550126),(850,111225787599526599590420497),(853,279803768724151291762180300820),(856,36998185298977635240150162691437845901240288247840),(857,2150158270771006118239077379776518),(859,968386633316671635),(860,17047404665),(864,8486502191785355886792),(865,9408924968812025708745),(869,636374026791797746632246788232),(870,7895909108658213396501),(872,5192925804921273141655915116216513),(894,77379554463065167384551569),(896,633898146196754211055391187097),(914,571993588077110152815224881192),(915,9408807857625299656851),(916,9408879927867479810249),(917,1787965337157812228),(919,1751958533056086060),(920,1823994134176776196),(922,1148524020133732499),(923,229252201357332),(924,6973107968236325093396),(925,3514653),(926,3547445),(927,28412966809682178847457300),(932,3481873),(933,3547409),(934,7932928701998010933398),(935,72846340961486832418758792),(936,968380035106267295),(939,3449113),(941,3514649),(942,3547417),(945,262470492037476332793191841836),(946,3547421),(947,3383583),(949,3547423),(950,72544072545535533589348484),(951,1148550411634614431),(952,8486470657789723353222),(953,13577312604388730724423),(954,869295895434592406),(957,3449129),(958,3481897),(960,3547433),(962,14499618272979467206722),(963,1783483730447679532),(964,65289410719603500095029393),(965,9408924968810817503391),(966,1842030525603495980),(968,18610672720312785016853357644136726537),(969,123615026459538941398024208),(970,194067829268500),(974,209460522156052),(976,3547447),(977,103371053684300245210218518),(978,963836848294928470),(979,77380144799410671112659097),(985,3547457),(986,3252549),(987,14362787926),(988,1040453574142976135),(989,1040450275608043655),(991,14942340130748496445506),(994,12138466567739165966416),(995,257515709381282286892631638024),(996,3514697),(998,571989053793553297518934163496),(999,65289115526649130328965268),(1000,14610298737421724516418),(1001,1013432526134935672),(1002,1040449723704746024),(1003,7674624745369370665000),(1005,72845418376549429549342860),(1006,29319919505397767626555414),(1009,1153045214564786336),(1010,9371954918371362455710),(1011,1080982120351064196),(1017,3514721),(1018,549710364511139938023779254344),(1020,3416421),(1021,3449189),(1022,3481957),(1023,72543482182154138043023513),(1029,131951932645510),(1030,131951194325124),(1034,3481969),(1035,297139765309574571438891147281),(1038,4611924726252015132694),(1040,8707854109071897665669),(1041,77380144655275689210273949),(1045,106389641527147772424486943),(1046,70126184003803229971349637),(1048,229256563884092),(1049,3726571094801333297157),(1055,72845750562080487002808360),(1056,4685909879624235917343),(1060,1148550411701723343),(1061,76772619401269363232645140),(1062,12986944728737325260817),(1063,4807240592208833571637136569114649),(1066,30527775292244086824968224),(1067,4686013480008187027487),(1068,2150098845719631791801134525636612),(1071,39881383643390443759082513017571754120),(1073,8855437072708851196061),(1080,905298849701363728),(1081,77378373727311666691154065),(1082,4564076997165470506666353974755377),(1083,77077101647232625173348509),(1086,563003284097843229),(1087,1387177408666705940),(1093,4612194980714175078429),(1099,9408924963313057587320),(1100,1148544911525994536),(1101,3245547058904539065788997959163953),(1106,1387164214594281513),(1117,812149117375392979105582989337),(1119,1000352270494106844472881258528),(1122,1148518521434792086),(1123,36557989103176568615828316027817656455),(1130,9408663730892821413952),(1135,596754806935844924858555269256),(1137,4612194975767178092576),(1138,4612194978516762591264),(1139,7416248718502241697832),(1142,33853944789819433645621292),(1147,123160135065756),(1148,37782916796559235733495828),(1149,968361341596369043),(1153,32039854985043498058162180),(1154,1878069767647240212),(1155,1387164214124249093),(1156,7969961819877565210759),(1157,77077913344508114605678737),(1158,66800272769640569601327237),(1159,29231426697018210614844962595620083348570378592281),(1161,279794096136858633875023380488),(1162,309519165702428384634585186336),(1163,31435650370187261385113608),(1164,15436021847),(1165,1153054010859249824),(1166,1884247),(1167,8043748802220925706402),(1168,123708817088660),(1170,3925101313739088668212658934113614508121653279),(1171,8523265061247782141992),(1172,1878056573977665577),(1173,67103020796429785594249361),(1174,596752993362621062023832731781),(1175,628938527136057708017261264951),(1176,69823399088004176815374468),(1178,968358042658701432),(1183,314474552489378214395135647773),(1184,1878069768452743188),(1185,131955757621360),(1187,119860593524856),(1188,139654083846256),(1189,77380661375804778315612350),(1190,12214796391),(1191,15436791929),(1192,72543445248118195042828361),(1193,9408920465210451878041),(1194,532374972499518620730500759700),(1195,4169401061503622676497),(1197,7932919690950062030878),(1198,4612122911576070422557),(1201,1878060425221546020),(1206,8301904129062719234088),(1208,14610298723676822274079),(1214,824242854582845560),(1221,77380144799411770624311449),(1227,4612194980714644938793),(1229,70125630542932577147363368),(1231,37783101282031963524636692),(1233,9408668240540165488790),(1234,4612194980714644938772),(1235,8301940157310250983464),(1237,7933005275836395495464),(1241,3925366737142386083887481578132847604015636511),(1243,80273342496888),(1245,983009018693486852242999001106),(1247,1144024264971591785),(1253,1153061707239137463),(1270,569517707998534894164766883993),(1277,869299742987010207),(1282,30528070408617470172774420),(1283,77378373727307818400473245),(1284,64684615408069254316466217),(1288,534845714311215542739106144369),(1289,881519697280694527320983674912),(1291,9445818464106941120677),(1293,869298643609600157),(1295,633883637574137181230851162269),(1302,11806208974138932191261),(1303,29319845686869884097708052),(1304,7121271975399778410631),(1305,28412966809682178847457288),(1306,3579060201952221798408),(1307,12618009843414641926169),(1308,14647012049144898576388),(1309,3383639),(1310,18740379517029239962648584),(1311,3416445),(1312,37783101264009320020279328),(1314,4612172460519766851616),(1315,544759509646406076895413289100),(1316,14352044306644888551455),(1317,3383679),(1318,534855083523314630902953484420),(1319,7969961819875551797288),(1320,1387177408263856153),(1321,68010047175512486482985096),(1322,7969961819877565243545),(1323,65289115531152180200521864),(1324,119307280253000),(1325,3121473),(1326,11806353092076122742801),(1327,833250051756654632),(1328,2892097),(1329,963870386418819095),(1330,9408852908468805836959),(1331,1148536666664984726),(1332,117658214146076),(1334,977365238222078024),(1337,1148519072331456662),(1339,279803768797938281253037219872),(1340,250085953045702788528489005064),(1341,7969822202790015082632),(1342,833231906056503320),(1343,123709487833241),(1344,38385793119739175319576596),(1346,1265567024655278121),(1347,1814684250760838246568048957738652370049526488246761095172),(1348,633902376256405123706014400657),(1350,7933005284632488460420),(1351,77077913200372032856121497),(1354,140202162249881),(1358,517249969199440316075822910370519823327278),(1359,8560262140434176327816),(1360,9408924967160811716770),(1361,3416373),(1362,14020088505352818434077),(1363,1265580219130355732),(1365,972895730502197383),(1368,8855437073259546484868),(1369,9445881510652964102334),(1370,13614165544744260255752),(1371,2398346974700163596320),(1372,65289927296000907242143879),(1373,68009641239055924328562821),(1374,65289927264454266152173700),(1375,9408924972108614082722),(1376,4464621028124498665492),(1377,7969822190145430036616),(1378,109959283875945),(1379,4462669912998103529001676059066508),(1380,999920078253432979),(1381,703187724824897537175839735820),(1383,14362280039),(1384,72846340961476933524832328),(1385,279807093712985176152027070481),(1386,563000534983155732),(1387,563003283292266516),(1388,563003283292266521),(1389,140202833797270),(1391,4612100382582011887636),(1392,37782658519624205663019028),(1393,77076658808251026444042385),(1395,972890232944042132),(1396,64987179116064012466552977),(1397,106389641527148872808505361),(1399,4612100385331395133472),(1400,4219251282054889275498432847511686),(1402,65289115531151080688779397),(1405,3449161),(1406,109959283499049),(1407,257520848090832965900962103304),(1408,65289410570969868984828037),(1409,118761685328007),(1411,229256563753020),(1412,194072191664188),(1413,4612122918174146920480),(1415,140202833617055),(1416,633898145016013942411003928729),(1417,37782916796576829731733536),(1418,72845344589564887233036424),(1419,38388006873149807557607455),(1422,2398355985748044546068),(1423,12987016787981905764384),(1424,633898146676441616215547707565),(1425,4612122919274463854624),(1426,9445818464106941382829),(1428,176480005750844),(1429,4612172442924828983328),(1431,633893309312767016789217656989),(1432,9445881505702342918306),(1433,1080944184649654312),(1434,12987016787981569875985),(1435,1153061707239055519),(1437,77077212197062438848536726),(1439,10330613552982870114321),(1440,1148544913472348350),(1441,4612194980714174980121),(1442,61151911480016112704235382378603331625),(1443,99136086609449551411879944),(1444,99136086609449551411879961),(1445,9408807857626910089256),(1446,257520848017045989605989679112),(1449,77378373727300121617735825),(1451,279807698323500492044639010848),(1452,1148538865956675741),(1453,257515709381291294091886379016),(1454,711652312061845537),(1455,8117414155484079988869),(1457,29319845686869884097691656),(1458,2433305),(1461,123709890871416),(1462,1148548761561579679),(1463,117657945710616),(1464,1261089811427696662),(1465,702645112807104545),(1467,77380144799410672119259281),(1468,10330505466592283009046),(1469,1148548761762848927),(1471,89464237222577360865640456),(1472,8117414157133750182035),(1473,62870636653085369849487502),(1474,4381495708741897957551517144743977),(1475,2213847997219260776468),(1477,38385793119740276307656724),(1478,89464237222577360865640473),(1479,72846303856306410151280680),(1480,1148548761762881695),(1482,235299515310100),(1483,29319845655362830996938769),(1485,1144032511308595272),(1486,84122639843460),(1487,1040432681274490920),(1489,1711436585461653596),(1490,1711436585461260333),(1491,4612172464368527114300),(1492,77077913344507014826090704),(1493,1013428126544085056),(1494,1387137824704372755),(1495,972890782699856005),(1497,89464347903039054343880729),(1498,89464679944432381115809817),(1499,77077913376038257987813548),(1500,828762946817548328),(1502,89464347903039054343864345),(1503,66498889977554293899706488),(1506,5192928280801130175824103510130728),(1507,968374535333118072),(1508,1148541614467588279),(1509,9408911456361258516642),(1510,968375085223272584),(1511,13023545444972391202824),(1513,9408924972110560370847),(1514,4612122911575734722577),(1515,2292174755704676234238833057022001),(1516,77380144799410672119767247),(1517,68010194893611054184792209),(1518,77077507516135194125517000),(1520,12986944727638216351775),(1521,65289410679057909577621637),(1522,1711436585461653564),(1523,20937491029981659904123799625613516830),(1524,7969822190145161576581),(1525,990910675546087557),(1526,131956831363177),(1528,65289927228437564365152404),(1529,8117540284864102826116),(1530,123709958054038),(1531,972890232944042137),(1532,309519165702428384634584989728),(1533,65289927183388373549121576),(1535,549700692145365843257385468049),(1536,515043811359123902082040602744),(1537,140202632265839),(1538,140202162643145),(1540,2535581005434108737882547497992209),(1541,1148550411634614491),(1542,140754602934335),(1545,1080987063992262752),(1546,313096668106818813329494530969756731900038),(1547,153825243599987664419887988331581316194313),(1548,1878069771674361916),(1549,1661896989560578108),(1551,1013398437380734992),(1552,279807093712985176152765308945),(1553,633902376256387104909458383001),(1555,17046634551),(1556,99136086640987943144554504),(1557,12987016787981033013279),(1559,123314603042287727034376258),(1560,631411082262931280449613537425),(1561,11806425149670160670752),(1563,3023129),(1565,711652312330543137),(1566,58337681405931762861875240),(1567,77077876478037715384999976),(1569,7584161833),(1571,7600905323069748420741),(1572,2555863416547921549635402221363230),(1573,17047142521),(1574,139652339015766),(1575,1148536666665377993),(1576,1004420928095117432),(1578,15436079224),(1579,1148550411634270248),(1580,911200946126250429721539838032),(1581,139648178266136),(1582,77077913376038259464437953),(1583,62871559003799854209179781),(1585,283149160955990372486338690967632228679721),(1587,99135754491495030840434713),(1588,479138343962291096286975437379767795712031),(1592,9371914363979785339006),(1593,12214853752),(1595,72845344585069535083765900),(1598,990910678700294285),(1599,968361341193584760),(1600,11806353092076257116189),(1601,2271892346101135253292025345753104),(1603,122060220735638),(1607,999917328065290399),(1609,14362337400),(1610,114859759342597481028755488),(1612,9408875425917187055816),(1614,1459210814321369092),(1616,17047404664),(1619,4612122919274396745760),(1620,1711436584052023349),(1621,32154429962150614369998101988517061029858499624991),(1622,1148550411634532553),(1625,99135754491495030974652441),(1626,11806488233050628382752),(1627,62642404865037224442543075635033792537),(1628,77380661375804228358561993),(1629,11806479192865621934111),(1630,99135754568056224505602065),(1631,139650862620736),(1633,9408879932265995960510),(1634,127008023060630),(1637,9408924972660920205478),(1638,123708816695429),(1639,4464580475937112850464),(1640,968378385771577503),(1641,122060219670551),(1642,1153061707037728927),(1646,1148550411701772454),(1647,1148550411634417830),(1649,117659958976598),(1651,1040449724912705671),(1653,8191327264456334934136),(1655,972895730502393991),(1657,4612122919272316133405),(1660,65289927277984856847450232),(1661,15436021815),(1663,3568273057008499690310134700855043786350411785),(1664,17047142520),(1665,127008492937417),(1669,1085487370991116408),(1670,62870636594536924620898437),(1671,10330415394599735599109),(1672,38388006873149807557795872),(1673,38388006895682649101434911),(1674,14362787961),(1675,4612122919272316141597),(1676,1148544913472209071),(1677,4612172442925433061408),(1679,14362279991),(1683,1148536114828992671),(1684,250085952787394322802864758806),(1685,111225787599528250737033264),(1687,77076142290422408846508185),(1690,111225344864155832655675433),(1692,29319919473846178935898120),(1696,972895730905194655),(1704,8227810860160369786912),(1706,19647258425753687946420244),(1715,1148538315999994054),(1716,1148550411634417862),(1722,12986944728737324933137),(1724,1753270),(1728,14056855885013754445856),(1731,4612122919271846379549),(1732,4464621025928227135520),(1734,4686035998005518393373),(1741,139653010104416),(1744,6493974569610265034833),(1745,12986944724889504325663),(1748,59243416400319521383055493),(1749,77380144848956865694474416),(1751,14020088505352482988085),(1752,4612194980714980483113),(1755,3578961113414436593686),(1756,9445881516150320775343),(1758,544991084275998761),(1759,990910678767476869),(1760,15034138720),(1761,123159664599136),(1763,12986944727638753157151),(1765,1153061708514517214),(1770,11806479192865823432736),(1772,72845455346594921403482248),(1774,206716307120201),(1778,118761685901462),(1779,824242854582845526),(1781,279805884676286938696990752785),(1782,1040450275608289415),(1783,1148544913069760719),(1784,1148544913472086175),(1785,1153061707239112815),(1787,77380661308242535956865169),(1788,122060287959175),(1792,10330613570575056158737),(1793,544997683828957251),(1795,12987079838376688607257),(1796,9445746397716005183648),(1798,9445746397715199426717),(1799,11806488200064943775769),(1802,68010194893606655735627935),(1803,1148541614803345562),(1809,2695489),(1812,72845344589573134576918664),(1813,77380661380308926490812592),(1819,72846340934460285912645768),(1824,1013430327178879111),(1830,1144037465621373086),(1831,1711436584387518493),(1834,1878069770264682541),(1836,12886450351),(1837,66498889973052344076763197),(1840,7268580177124371767356),(1841,11806208975238309601309),(1844,77380144799411770892746909),(1846,12986944727637813633041),(1847,12986944727638752878617),(1848,11806479192864413949969),(1851,13577312602188096593959),(1852,15385071003414905135145),(1855,8892344074404938391697),(1858,1040455223679312073),(1859,107599010140684363212816420),(1860,84628017435291377369079833),(1861,905324690440110213),(1862,77380144799411771630887057),(1863,66498889973067737440952468),(1865,1148536115432972441),(1869,119305065381912),(1870,707149264137011320),(1871,6752283041383941660822),(1874,77380144655278989489971345),(1877,17047535737),(1879,119687567288493311217205314),(1882,120959769190533),(1884,37783101282034715055587360),(1885,126035128889807458126962729),(1888,1144033062675341433),(1890,89464347812963213304201221),(1891,96718677692073663508422681),(1892,89464237222577361335427080),(1895,7969822190145161552008),(1897,8855000171309066264617),(1898,67103315957858958371430554),(1899,869299743725289634),(1901,1711436585125765173),(1904,7895895594564756512854),(1909,72846082535910472508784797),(1912,8892344072205176938656),(1914,1000352269719158943043914375200),(1915,100615985537171),(1916,15089828501747556081668),(1918,12987079847173117173777),(1919,4503148070659668846165739286274198),(1920,68010047175525681025196180),(1921,824246153117728888),(1922,279807698175895012607363776544),(1926,1013431426018943096),(1927,1013429776952729720),(1928,9408852910118408527992),(1929,1148550410560610463),(1930,1013432525396369528),(1933,7647018130937722546051923184918536),(1934,15975272216736261414920),(1935,1148541615004549240),(1936,3579060206902842753046),(1943,981896882308636792),(1944,12987016787981905371153),(1947,648584319253864473),(1950,8080394567646874599564),(1955,131949449257033),(1956,905307647540011128),(1960,36573585040478146920652820),(1962,30527775260712291088408584),(1963,9408668240540165521570),(1964,8892375597402568597640),(1967,89466672481051857104838697),(1971,1387177408263987241),(1972,1004404982089474194),(1973,5645361291824506896504),(1974,122060220588185),(1975,55314223019132888737226872),(1976,10330469431197724491796),(1986,702645114888167556),(1987,11806425149670160539665),(1988,1265567024185417748),(1989,30527332484806378459922440),(1992,279803768797938268057018507284),(1993,14647043593583743614985),(1994,4464440851152645595156),(1997,8117414157133615865989),(1999,67405252188283597323616392),(2002,114912388489348),(2004,36573843402994766265679897),(2005,3468379739159299039239),(2010,119687825583426245512011807),(2011,8191345273908451582099),(2019,1148541614534877319),(2020,7121271975400181088406),(2021,9408668240539762811033),(2025,900799098364567561),(2026,2213847997219529236502),(2028,1607818055877165076),(2030,26296350433634148407255060),(2031,26296350424615404213313556),(2033,1337624618693206057),(2034,15347983837391013412896),(2035,67102725648525156399890567),(2036,2150158270771006118245676664365097),(2038,8560226109437798195345),(2043,15089733919008555704326),(2045,9372026963314640625769),(2047,1387144422915022873),(2050,8560262142083443753095),(2051,1040435979809448071),(2055,17046634599),(2056,1589826197825953833),(2057,34155881083301065054822429),(2058,100615380787239),(2059,38388006945207401125765145),(2060,1040449724912951449),(2062,1148550411634352311),(2066,123709958054086),(2067,72846377778403339872559238),(2069,4612122903329061986333),(2070,968378385771577497),(2076,1035942826683719814),(2077,11806208974137992667153),(2078,17047535736),(2079,140202430685341),(2082,17046667385),(2083,72846082535909921343643801),(2085,968374535534575763),(2087,4685909879623765975069),(2088,4686035998006323879967),(2089,257520848090801439051752808456),(2091,1387177409069359124),(2096,257506036793989633953746829320),(2099,279805582297442755326731616278),(2101,1148541614467260563),(2104,12987070831176427577376),(2106,240188780329932554224498057238),(2107,4612100378732580282393),(2109,7637744768020833730696),(2110,62569032400989367489888392),(2111,37783101264017566357487648),(2112,215419702752330945951726510088),(2114,986407080079646870),(2118,8117540282115323756676),(2120,10330505465492771381255),(2132,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2530986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4434b80f513fd 0x1af42728bd681eb 0x1a0476d8d2b0c12 0x3d1c51f88150fe6) (w 0x1eac3d787b113fe 0x285407a83cb1baa 0x288428783b3136a 0x17c44e782670436)) (q (w 0xb061408cd081eb 0x346c186c68113fd 0x25d462a82c10796 0x236407a8a290dd2) (w 0x273c133821b04f6 0x25d207aca210766 0x2b9c5e381011aaa 0x3a443b89470ace))) (q (q (w 0x21041048a29189e 0x40f2133c0070ade 0x218c63f85f1198a 0x15bc6df826711b2) (w 0x22d4017872301ea 0x16641d985970b22 0x17e4203858f144e 0x1c1fa8384805f)) (q (w 0x39dc082825c81eb 0x5cc36280390092 0x1d5c40a8b471766 0x1ebc5518afb0ef6) (w 0x30cc53b87ab0f5a 0x198c19c850f1226 0xe610d80790766 0x1d7483a8d0f10b1)))) (q (q (q (w 0x1d8c3fb84ff0b82 0xf3c1ec821b1956 0x96c55b425d8182 0x28541d9825d065a) (w 0x27fa12dc21b136a 0x4ce69389750266 0x5841cd825b11b2 0x27fa12dca15080e)) (q (w 0x41409d9091171a 0x1d5c6878b7902e6 0x1e44da85530ef6 0xf6c19686b084bb) (w 0x1fbc65a8413117e 0x4144374825d0f5a 0xecc10d825b1452 0x96e4e789b5142a))) (q (q (w 0x5348168f5f0301 0x10341e583d512ea 0x6c213dc3b30412 0x9ec0d8c8d9049a) (w 0x1de452e88670466 0x4744ff89290f56 0x273c12d888f1d36 0x2af212dc3b30aa6)) (q (w 0x282c37689751dee 0x99c46c8c7f198a 0x22d412d856f1b7e 0x192212dc0070766) (w 0x5ca133c25f1fb2 0x164412d42c1954e 0xbc2c785990b2e 0x96e32e89fe805f))))) (q (q (q (q (w 0x22017c02f144d 0x27fa18ac5210a5a 0x383c3d583199252 0x1ba44ba836711b2) (w 0xecc01789f1111e 0xcb66d889fe8653 0x2f72194c329144d 0x3b4c24587151b96)) (q (w 0xca451485dd144e 0x27c42b680fb0b1e 0x17243814329805e 0x1ea452586390d2e) (w 0xf7480b8e0f098a 0x28541b3828111b2 0x27c41d9888f136a 0x282c3348c73005e))) (q (q (w 0x289c19481ad0dca 0xcf41868b2a8653 0x1c7c2768867042e 0x163c37f83291442) (w 0x27c42b6888f080e 0x226a194ca27005e 0x2bc72c833381ae 0x3a3c5ac8ac90d8a)) (q (w 0x2f6c78784fd1f4a 0x3e1c43381cf0476 0x1a0460c87ab1022 0x28842a889ff1e8e) (w 0x17747e3829b1016 0x289c1d983291452 0x163c07d856d139e 0x223c01789f1080e)))) (q (q (q (w 0x33c05789b68653 0x33e599823b20f6 0x33c07980b70011 0x33e599823b1e1e) (w 0x5ca03fc07f085d 0x1034209816d182e 0x2bc21a0c7ab0eaa 0x14143e980b70d32)) (q (w 0xc84433853717b6 0x24a43d5840b2076 0x3a3c72c8a270766 0x27fc203857501f6) (w 0x1c5451483dd023a 0x29fc46c82371236 0x1d341c88c72868f 0x176c2ea862b126a))) (q (q (w 0x31ca1a4c2370aea 0xd1c1a4837f9eda 0x8dc48d87151452 0xbc4f88329068f) (w 0xcb451343498b1e 0xd241c9ca21065b 0x5840b28a4c872f 0xb1c1cb8c730743)) (q (w 0x15d42ee87d31452 0x27c41948a7f046e 0x1bfc38f42c7805e 0xb1c30b8349080e) (w 0x27c41948575046e 0xe821d5c58f005e 0x5840b2814d17d2 0xf0c06b802a82cb)))))) (q (q (q (q (q (w 0x2ac45af80af1cb2 0x3c3c70b8e41033a 0x15d411b861517b6 0x27fa015d06b0106) (w 0x1eac51f819d97ca 0x81419e84110743 0x289c1d9802b10ce 0x25d41d583d51452)) (q (w 0x2884163839702ca 0x8dc53f88d90692 0x101c2c783290aea 0x2362015c02f13e2) (w 0x17742ef8a291502 0x22d4447810b0762 0x1ba41b3897482cb 0x212c01789f1058f))) (q (q (w 0x223c085829b1452 0x27c40158165116a 0x26944ff4165805e 0x42c0b28a21144e) (w 0xac45a83b1111e 0x1c0c273811082cb 0x1d9c52581d9008a 0x41c08781af0f52)) (q (w 0x7ec1ee8b1d1cc6 0x27c42d885df11b2 0x5841d88a15005e 0x22d4513859b02ca) (w 0x1160b2837f0056 0x27fc60c88751fc9 0x1ba43728a0b05d2 0x236466681fb07ba)))) (q (q (q (w 0x15d41d885df0fa6 0x302c64c41119442 0x122c298852b0012 0xe846ea41af9752) (w 0x23644ba81fb07aa 0x28845138a951eda 0x11451485dd035e 0x22d41d881650aea)) (q (w 0x163c01789f10056 0x1cf451f80468057 0x1fb408681050f02 0x35d469c90750fee) (w 0x88c185402f8a22 0x11600383eb02b2 0x1aca0b2c3bb06ed 0x1d620ecc45108ae))) (q (q (w 0x2e1c0b683ad0d36 0x9601284408617 0x239a194c28118a9 0xa043e690a90126) (w 0xfbc0f74349800e 0x1121bbc1931702 0x23643748975071a 0x22d4015898f0b86)) (q (w 0xa7c0b3437f8b32 0x2e944ff86811db6 0x1fb45058a3f0502 0x80c28a8efd0dca) (w 0x11443988d910ce 0xdfc3748975071a 0x26d450a802b131e 0x166445a85910b2e))))) (q (q (q (q (w 0x11651380071442 0x1c111815106ed 0x219c40b89fe82a3 0x28841bc839916a6) (w 0x223c37f871d008a 0x170c46c8863139e 0x289c2cc88b50b62 0x1c015898f13e2)) (q (w 0x58c1868a9c82cf 0x59c12e88351026 0x170c46c8863139e 0x28542d885fd0b7e) (w 0x22d42c88597136a 0x1145108a270b32 0x27c444786ff0e3a 0x10c406681ec82c7))) (q (q (w 0x30841d388670852 0x310c340825f132e 0x88c1f5815913fe 0x22d4015898f0b1e) (w 0x59e0038a210b32 0x2d5c51c869d0fa1 0x273c287802920ea 0x8e47cd87e7198a)) (q (w 0x282c61083a710ce 0x1b94340825f132e 0x236410189ff1886 0x58c374897502ce) (w 0x2854015898f0b1e 0x22d42c88597136a 0x1145108a270b32 0x27c444786ff0e3a)))) (q (q (q (w 0x54454685688053 0x116003856f1b7e 0x3e6c057808b0a7d 0x7020b1c0070446) (w 0x4640c98b810b0e 0x98a0b3c0070446 0x3f4c82942638446 0x343214fc9cf10ce)) (q (w 0xa5481c829f0472 0x2f3a186c003089a 0x3f4c14f8d7503b2 0x273c4da8a1510ce) (w 0x2e3c01682ae86ef 0x1b9450586690502 0x10ba016c38d06be 0xe340168bc71772))) (q (q (w 0x42a2016c6e912ea 0x25d41c6802d0652 0xb6015898f0dd2 0x1e0439e80170579) (w 0x2d6c02c87cb136e 0x20d422681f31966 0x97464783eb02b2 0x1e432e86e912ea)) (q (w 0x97c46c89b5142a 0x36fc63f8044857b 0x27fc15e89cf0ade 0x170c46c822302a2) (w 0x163c2d885fb0bfa 0x166445a802b131e 0x14bc05b88c6808b 0x286a0a8c0070446))))))) (q (q (q (q (q (q (w 0x251c05e81c907f6 0x7cc0cb829509ea 0xfac0ac8c8f1daa 0x88c23b86e912ea) (w 0x36fa0cbc0070242 0xaf64e782958ade 0x1ee462a4197832e 0x166445a8197085e)) (q (w 0x65e2c7802b131e 0x9ac01e8c770141 0x7842b78a1b0782 0x48405e84490c56) (w 0x1c2f485ef0446 0x1cc10c802e8143 0x273c2b78aaa805f 0x10bc0a88867005e))) (q (q (w 0x28540cb8c510142 0xb402289ff136a 0x289c2cc88b50052 0x27c4015898f111e) (w 0x46447d40a18b1e 0x289c2cc88b50142 0xd8c6d040a193e2 0x194414f8aff0472)) (q (w 0x16423680531416 0x2f622689cf00f2 0x3f2427e841d0dad 0x11341868aff0d4e) (w 0xf0450d84770ad6 0xcbc12b4151800e 0x2a8c51f877d032f 0x4945bc87550eb2)))) (q (q (q (w 0x291c25382f502a2 0x8e41b18f9b015e 0x1e432e802f10ce 0x2854015898f0b1e) (w 0x236410186b5136a 0x48400289ff04be 0xaf45138599116a 0x289c2cc88b50b1e)) (q (w 0x19b479780f082a3 0xd8c27e81190336 0x2bfc4db809f0472 0x2f403c865d053e) (w 0x321c2b589cf089a 0x263c4ff8151178e 0x1142cc88b50056 0x25d41018029005a))) (q (q (w 0x223c05088d90dd2 0x70205eca2713e2 0x3e6c05783bf1ed2 0x54609080050472) (w 0x544433802f0579 0x44a0f0c9b5142a 0xaa4250877f0fe6 0x3e2c08681051fee)) (q (w 0x26d450a803f0dca 0x1e412f86e90406 0x13dc7cf42578cba 0x27c08c819b0bea) (w 0x8e41b18257136e 0x285423b802f10ce 0x25d45e386ff136a 0x27c444788d90dd2))))) (q (q (q (q (w 0x66e0cd891e805f 0x159c6778bbf151a 0x2f1c01789cf0ade 0x2f472689ff03c2) (w 0x163c05086e912ea 0x16442cb802b131e 0x11437f8599116a 0x223c5138029005a)) (q (w 0x22ea014c00713e2 0x13942708f470f8a 0x218c0b185d3139e 0x26d450a85530396) (w 0x3e6a016c5b11442 0x3f4c7fb82390e72 0x15ac2268b5b00d2 0x11dc44789b501be))) (q (q (w 0x1d6440a8c58805f 0x2bc18e40459c02 0x114433823906ba 0x1a04447802f07da) (w 0x1165108f4713fe 0x219c10c8c0316ad 0x17c41f98163005a 0x3d1c510850f1452)) (q (w 0x112016c295139e 0x170425087d11472 0x5c4da8a150b62 0x288414a89cf0a1e) (w 0x11644788d90406 0x1dcc19f80d9053d 0xb6439787630f1e 0x205476d8d2b0602)))) (q (q (q (w 0x18243f687f1147e 0x2364101804516ae 0x2854015898f005a 0x16442cb888f136a) (w 0x27fc34080291452 0x273c7a38a210a1e 0x289c2cc88b5052a 0x15aa016c58f13e2)) (q (w 0x88c63f842f1fce 0x1162f883f30e4e 0x1104012810d06e5 0xe341f68478804b) (w 0x1af418089248143 0x1fdc5d28edb1a56 0x1d643ae8a3f102a 0x2f6340850f0eaa))) (q (q (w 0x28fc0ea8edb0321 0x1fdc3f680c50ed6 0x13642e08c2b10be 0x3fdc00084a10ec2) (w 0x18c034810506ba 0x38040b8816d10ce 0x3d1c3408833017a 0x26d450a847713fe)) (q (w 0x80c5138a21116a 0x646c812f13e2 0x98424884fd0615 0x282c17188e70202) (w 0x1c435b8ae70886 0x301443b89ff128e 0x44e7856f01d2 0x28842c88597136a)))))) (q (q (q (q (q (w 0x2844ba812f0406 0xb402288d9111e 0x166445a80291452 0xac4c789f1144e) (w 0x2f140174001800e 0x12843e883c11472 0x16c42fd85c11542 0x16442cb89b5142a)) (q (w 0x3c4c46c82030e2e 0x273c4ff8647111e 0x289c2cc88b501da 0x13bc505858f13e2) (w 0x263c0148a290002 0x5e00380170056 0x2ec5e28c15158d 0x3c4c55082c50782))) (q (q (w 0xc002871709de 0x4bc1bb402d800e 0xfc450d8bc512ea 0x48400b802d02a2) (w 0x80c38b85910b2e 0x191c4478f1311b2 0x22d407689cf13fe 0x163c4f88a270b32)) (q (w 0x28a400084ef1416 0x1c015898f0052 0xf045e2894c802f 0x1c2778a0b0e2e) (w 0xe345e389a2805b 0x5c01686ed12ea 0x27c45138599116a 0x28a400084ef1416)))) (q (q (q (w 0x1c015898f0052 0xe9c21888668003 0x1a0412f8997059a 0xe022800313fe) (w 0x1d742508ff702e5 0x2bfc3e5812d0b82 0x198c03c8b4916b6 0x27fa00bc2030a1e)) (q (w 0x15ac0928b79017a 0x288433189b5142a 0x11c4ff402d8406 0x1e0439e8a3f005f) (w 0x1fdc3f6810d020a 0x16c43048f9120ea 0x80c00b844d005a 0x198c287800311b2))) (q (q (w 0x5e51089b5142a 0x12c0928b7115cd 0x158c2b389470eaa 0x21dc4ff8c431d76) (w 0x273c2b780e9180a 0x1c5138a21002e 0x165c015898f0b1e 0x289c2cc88b50b22)) (q (w 0x78c4e58974802f 0x1c5c4478a1513fe 0x3c4c46c80ed139e 0x4b40ec82a6805b) (w 0x182483a8aff0fee 0x414086820300f2 0x27fc12f81e31a72 0x16442cb89b5142a))))) (q (q (q (q (w 0x163c07689cf00f2 0x263c78988d90406 0x12e2cc88b50056 0x2dc077804d013d) (w 0x8e41b181510cda 0x12c27e851110ce 0x3c4c01685b10d06 0x3b44e7802b131e)) (q (w 0x22d44478001002e 0x289c0148a290b32 0x1332016c58f13e2 0x282c3518c5d157e) (w 0x273c01686410ca2 0x400b80ed0e2e 0x166445a80291452 0x27c44c7888f144e))) (q (q (w 0x6003802b0b1e 0x22d44478b4313fd 0x286a00bca21144e 0x48481c8e8f07d2) (w 0xe3467590251bf2 0x8f42b6861501f6 0x163c6398029800e 0xea2016c02b131e)) (q (w 0xe343728a0b0502 0x175431586e912ea 0x263c2b6802d0bb6 0x451480170056) (w 0x37c7c28bf2805b 0x2b6c5e48a650c26 0x17742c780fb0ada 0x4015898f0e32)))) (q (q (q (w 0x13600381088097 0x1c64025823d1c11 0x163c016804b8bba 0xb6000802b131e) (w 0xef4034c99713fd 0x37b44058e8e813f 0x8f42c784770ada 0xac4c786e912ea)) (q (w 0x2ec07d89ce8177 0x265c1d386e51416 0x289c514801713fe 0x12c0168a210002) (w 0x4015898f0b1e 0xf8c1c68424802f 0x3f40d281b902ba 0x251c5fa8df90b1a))) (q (q (w 0x246c3098bd90a56 0x1c6c2c7856d04aa 0xac4c7835f0002 0xe34775402d802e) (w 0x8f448d404b800e 0x438d802d0177 0xb600b802b131e 0x1c1c6828105c9)) (q (w 0x19a436d868f18e6 0x263c1af871b207a 0x1f4c2958a290056 0xb60008017005a) (w 0xb405ec5dd0535 0x1b42016c0170002 0x27fc338825f109e 0x223c50586c10c1a)))))))) (q (q (q (q (q (q (q (w 0x6bc48d88b5144e 0x37e38d856d17b2 0xaa4053843d004d 0x1e640b48127025a) (w 0x24a401d87550ef2 0x1ba412d89ff04be 0x28a443380df0c5a 0x6bc73f88d903ea)) (q (w 0xef42b682551236 0x26d42c788b50216 0xb403c871b144e 0x263c00b80fb139e) (w 0x2ec44780010056 0xac4c780170e36 0x162c4a340018002 0x20a00bcde50aca))) (q (q (w 0x6240c180278282 0xb6000802b14be 0x3ad46818683125d 0x282c74787bb17ee) (w 0x25d44cb86ed074e 0x8d4016858f13fe 0x58474d8a55023a 0x289c2cc88b50aa6)) (q (w 0xac4c7800113e2 0x3ad449a8cc481bf 0x286c1f88c2681df 0x1bb450580ef1d1e) (w 0x29544ba80df1442 0x22d474d811d046a 0x154c4f88a270b32 0x263c00081610b1e)))) (q (q (q (w 0x2e7206fc0070056 0xb42ba8a4f12da 0x37c121857514be 0xb6015898f0002) (w 0xba450589ed1299 0x3ec1218575023e 0x37c015898f0002 0x3f638d891a81df)) (q (w 0x1e643fe8e871442 0x27fc452865d04be 0x273c07785510872 0x15d42c783bd01f6) (w 0x263c0008a270486 0x3be06f802d0056 0x4262ba871b0e01 0x27fc452825f0d29))) (q (q (w 0x273c21c83a70cc6 0x47407d80411d1e 0xb451382430b1e 0x22d40848a210aea) (w 0xac4c780df01de 0x2c52340018002 0xb683f89ce8057 0x42c4ff868111f1)) (q (w 0x22d406fca27077a 0x3be51089f1111e 0x31fc057808b20f9 0xd7411180d303e6) (w 0x5641a880f48243 0x2fa093c38d04c6 0x340c3358c510bd2 0x31fc0b3842e82a3))))) (q (q (q (q (w 0x22c20f416782c6 0x4842b589fb18fe 0x106c628846901a6 0x219c03081670b5a) (w 0x22ea030c0070446 0x273c06c8e0119a6 0x58c090841a81b3 0x219c2f883f3008a)) (q (w 0x116101821911b2 0x24545fc875d0159 0x1d479889ff0fee 0x40a88061139e) (w 0x74a030ca21111e 0x1e1c1ef837b0606 0x5c46548f930ebe 0x1d743b58a3f1caa))) (q (q (w 0x1fdc3f681050f42 0x4bc2878b1f145e 0x21dc05f8682815b 0x273c2b78d030cd6) (w 0x403088d9015a 0x6b451089b5142a 0x1145148007111e 0x223c3748a2919f6)) (q (w 0x1164f88a2701de 0x10e406c85ed08e1 0x1d7457d8867197a 0xe9c3fb87ef187a) (w 0xe344e7802d163e 0x28a41f68b4b05c6 0x23641018a0b0dca 0xb60008a21024e)))) (q (q (q (w 0x15bc60288770c55 0x1b9451480a1005a 0x27fa016c0071416 0x288451485c31d72) (w 0xb410180011132 0x1144ba812711b2 0x27c444780ef144e 0x42c56b8a26805b)) (q (w 0x27c4022c88f116a 0x1bb42778a0a80c3 0x28601686e91452 0x2b62d685a50011) (w 0x219c7e9851116c5 0x3c4c61340d9939e 0xeb41dd878681df 0x5463ed89468243))) (q (q (w 0x301443b85ad0011 0x3b6003856f01da 0x4943728b9f1415 0x18243fb875d02d6) (w 0x2364101838d0b86 0x13bc0084167824e 0x46003838d0e2e 0x219c7e9851102cd)) (q (w 0x59e4e780111452 0x9a41408bc7070d 0x2d437282f91416 0xe341af8c3d1dae) (w 0x5ae00380111452 0x6461c6834918a9 0x291433f816b02ce 0x28a468983a70b86)))))) (q (q (q (q (q (w 0x49c46c82030022 0x31c07041678002 0x28e43a18121003e 0x273c7e985111c02) (w 0x219c10189b5142a 0x5ac0b38191021a 0x1fdc33f875d0e96 0x344c7038a45074e)) (q (w 0x23642e182030002 0x460088a29024e 0x128c7268baf19d5 0x12b422e892c803f) (w 0x3865d78093088e 0x289c050801112e9 0x27c4447802d00c2 0x288406f888e8023))) (q (q (w 0x289c1d9907e805b 0x288410d8001139e 0x282a030c9f1131e 0x21dc00486ed00e2) (w 0xecc6888a29180a 0x86c000856f144e 0x27c4008898f111e 0xb445a8061000e)) (q (w 0xb64f88011111e 0x16c41508cb91451 0x1fcc43886050e4a 0x20e428585150f66) (w 0x1a046d78b131076 0x289c39189ff0766 0x26d450a80010ade 0x27c44c78a210436)))) (q (q (q (w 0xb44ba8061000e 0x289a016c88f0022 0x263c1d8800115aa 0x18644788b50216) (w 0x1c63aa8905144d 0x82030c01100c1 0x35543aa88d9207e 0x182a010c3b30e6e)) (q (w 0x1ec43fb86050d26 0x1d543ad875d147e 0x31fc06a87da8143 0x6c142808b0012) (w 0x3561b0903f0442 0x23641ea85b70181 0x219c2d884fd01aa 0x39b4302860b20e2))) (q (q (w 0x86c4da8a150002 0x840808b09144e 0x1ba45148a270766 0x27c44c7821b0002) (w 0x1c841274021939e 0x27c44c786ff144e 0x236409483ae81bf 0x182c0e885b109fa)) (q (w 0x1fb40318ec70c0a 0x1cdc0b681730f56 0x86c05083b301b2 0x49e0038001136a) (w 0x182c43384fd01a9 0x3562f880011cda 0x104c6548c9503b5 0x1fb43d98a3f1d8e))))) (q (q (q (q (w 0x40e580d50fee 0x289c1d9821b142a 0x7444dd40d59452 0x2f841ca80c10fa2) (w 0x86c050860520e2 0x1e4442c81708183 0x3b1c2098c9507b2 0x1fdc3f687b3147e)) (q (w 0x41406a88d90182 0x2840938101021a 0x406f8a270766 0x263c10d89b5142a) (w 0x25d44e786b513e2 0x4401680610042 0x299c5144021911e 0x15bc6db8b8b024a))) (q (q (w 0x92446c810b0762 0x289a030c98f0436 0x23640ac8c870576 0x3d6434140d5a09e) (w 0x5cc0928063190e 0x35451480711ee2 0x42c4c7821b0ade 0x1861a1806112ea)) (q (w 0x159c08c86b70335 0x25d46778bc7085e 0x15bc51480e10dd2 0x1c03088b501da) (w 0x27c4447802d0042 0x1aac4e740118022 0x27fc4458a268043 0x44030c8b5005b)))) (q (q (q (w 0x1a1419840719442 0x2bec5fc8bbd05ba 0xeb41b58781147e 0x4343fb87ed0fde) (w 0x8458f8b4d1616 0x198c2878079142a 0x106c1a540d5939e 0x1c0f680e701a6)) (q (w 0x3861d3806881bf 0x5641f580df0852 0x23644338b530732 0x3540fa82030432) (w 0x440008a270e3a 0x223c4f880711442 0xbc5bc40e7800e 0x1d743c0873d147e))) (q (q (w 0x43408287f70fda 0x28540008021163e 0x108a010c9cf136a 0x7c431a8399037a) (w 0x106c2f580d302b2 0xfcc2f880030b5a 0x80c10c88d910ce 0x39c513802103ea)) (q (w 0x223c4e7850f0cc6 0x1c4510801113e2 0x80c3034003800e 0x16c46288c9d11b2) (w 0x4346818e8715ce 0x1e7450587fb0202 0x45d186e5106a 0x864ff856f08ee))))))) (q (q (q (q (q (q (w 0x110c2948ab902b9 0x242f88bc70d6e 0x30142b38563175e 0x8451480e910ee) (w 0x219c18281210f6a 0x30843bc87ed1022 0x289c3408ebb132e 0x15bc4ff8c4304be)) (q (w 0x223c50a80710006 0x1c510801113e2 0x36c45134003931e 0x441c980028043) (w 0x97c83b8a268007 0x223c00088b513fe 0xbf433b402f8022 0x21fc37a90710ec6))) (q (q (w 0x28fc3be87f702ca 0x1d543ac875d1546 0x3dc0b985b50b7e 0x9cc5c6407180f2) (w 0x39e63982c313fe 0x273c44787590efa 0x2b52074cf131452 0x9642ad41198002)) (q (w 0xe64211837313f6 0x49e00383630446 0x4ec01f8c47085d 0x27fc12f8bad120e) (w 0x49c1bc8ef702a6 0x2a8c51f86f50cfe 0x72c4da80010aa6 0x223c08c83a70446)))) (q (q (q (w 0x49c3bc80e6824f 0x86443380e902de 0x28547898a2900e2 0x289c03c86b5136a) (w 0x44001802f139e 0x39e000888f13e2 0x10b475283ed0731 0x28a455087170782)) (q (w 0x1c41b182390b62 0x236410180d901ee 0x44e78a2701ce 0x27c444789b5142a) (w 0xbc00186b50022 0x2ebc2174071800e 0x15bc77b8cef1a82 0x35045d78c7e81b3))) (q (q (w 0x15bc3728a0b198a 0x2efc82589b681cf 0x379400b87e5175e 0x15bc677801f190e) (w 0x18c7c48168802f 0x111c22e851b0922 0x5c0928bc7175e 0x236410186e912ea)) (q (w 0x3b44ff8a2901ce 0x223c4c780710ade 0xbc001801113e2 0x5cc0508a26803f) (w 0x26d400089cf00f2 0x18fc51340718436 0x3a600080d912ea 0x28a4074885711b1))))) (q (q (q (q (w 0x86c03880e981da 0x444f8888f003e 0x263a00fc02f0006 0x9743f7407181de) (w 0x72c4e780010c16 0x10bc1d38c4681df 0x4ec3bc803f1252 0x27fc1398d29171a)) (q (w 0x144443381530586 0x1c44ba8ef701de 0x41408689b50aa6 0x263c11181cb139e) (w 0x15341e6894681df 0x2e343bc8929074e 0x54c16189ff04e6 0x864433807112ea))) (q (q (w 0x263c080822301de 0x116c2404071939e 0x1a3424d85070dca 0x4843e082fd0986) (w 0x4b451c8ff7100a 0x1d743c08afb16f2 0x29143fb87ef0776 0x4342e18e071a26)) (q (w 0x28f2077c20300f2 0x32a4634827507be 0x1d7451f8e550fee 0x4340978b790eaa) (w 0x3de1018079020a 0x38c0638121160d 0x2de46548a39064a 0x1fb43ae874b147e)))) (q (q (q (w 0x434288860b0fee 0x36e2063c20300f2 0x3a941d38a1b1aa2 0x25d41f680c710ce) (w 0x3bc514871701ee 0x1c446c8203144e 0x28540008553139e 0x1c4c786b5136a)) (q (w 0x146c1ac8c5480e3 0x5c5e38baf088e 0x28a407386e912ea 0x27c4038856f01da) (w 0x13fc3d9815a802f 0x1be45858b231076 0x4cc51440718766 0x28540008a2700e2))) (q (q (w 0x31e4e7821b136a 0x1ecc3988cbb1de9 0x3045bc87f7025a 0x236451380a10766) (w 0x285400089cf018e 0xe6c074821b136a 0x41400b84070436 0x223c017801f021a)) (q (w 0xe001801113e2 0x28e40e6832501c5 0x63403980a702d2 0x223c08581188023) (w 0x5e45a8a27077a 0xe7c5b58f0f0c39 0x7e122856d0dfa 0x18ac854876d1415)))))) (q (q (q (q (q (w 0x176c2ea83290dca 0x16a42b6838d0052 0xa600b800318e6 0xa451485dd05ad) (w 0x263c00b80030ada 0x44cf89fe8053 0x3a3a017ca21144e 0x8f42d480a781c2)) (q (w 0xbc080810b116a 0x15b4510888f144e 0xa64c780290006 0xb4a017c00707cd) (w 0x1c4fd40c1800e 0x3860038a06818f 0x287a073c0071435 0x1c1fe40e9800e))) (q (q (w 0x3de0038a8881df 0x2afa08cc0071541 0x1c5e54127800e 0x4ce0038efe825f) (w 0x2ffa09dc0071d3d 0x1c8234153800e 0x5760038c2282b7 0x21ca0b3c007075d)) (q (w 0x1c5984169800e 0x636003834e82d7 0x2a320c8c0071045 0x1c006419b800e) (w 0x6e60038382801b 0x12aa0dec007165d 0x1c58841cd800e 0x74e003872483a3)))) (q (q (q (w 0x268a0ecc0070f99 0x1c7ab41db800e 0x1e00389aa83c3 0xa600180fb0051) (w 0x1ba405ec0bd1451 0x5a0f1c0290006 0xa40f189750096 0x4200bc003131e)) (q (w 0x1cec0d981b701b6 0x1e643cd87490eb6 0x1e412f8a790076 0x22d44ff83bd0216) (w 0x23640fa823d10ce 0x412a891b003e 0x289c44789b5142a 0xc4c780290e36))) (q (q (w 0xc07d89cf002e 0x289c340855e8023 0x22d408583b113fe 0x288444780110002) (w 0x39640dd8332802f 0x3edc2ec8e170d8a 0x202c00484fd1d1e 0x17747e385ab039e)) (q (w 0x8ec2768bdb0e3e 0x1ecc40a8f8710ce 0x1a046d7883b106e 0x15b42d489ff1e8e) (w 0x288400b8a270766 0x4420380030002 0x236200bc9cf111e 0x1ba458b897506ce))))) (q (q (q (q (w 0xec45b980030002 0xc05e8011116a 0x236200fc017144e 0x20ec3d98e0f058e) (w 0x16a40d78a290df2 0x223c00180010ada 0x7c51380110766 0xe00180fb002e)) (q (w 0x2fc4008c1170105 0x62200bc14714ae 0x24d4041811f02ee 0x1a5c2d885650282) (w 0x20543f986bd0c0e 0x1a0455288371072 0x24fc51489ff1e8e 0x293c00b88d90636))) (q (q (w 0x58400085531d36 0x273c28788b50006 0x297c51089f1144e 0x24fa00bc98f0006) (w 0x18400b401f83fa 0xc449a40179442 0xd743c480f30312 0x13f428a8867047e)) (q (w 0x10ba014c09b0aee 0x51c114808517d2 0x1a5c0bb40318aee 0x204430386bd0b62) (w 0x1a0460c81890fda 0x2f3421789ff023e 0x26c2bb8a4f05c6 0x7f400f8a290052)))) (q (q (q (w 0x26c014841511b2 0x15dc4c7800114be 0x27c51083bd0006 0x236201dca21116a) (w 0xa40188a29003e 0x263c5108a5f187e 0x288200fc0030842 0x289c01d801f013e)) (q (w 0x5e4f888b5002e 0xc0b085531d35 0x5345dc8770803f 0xc67d89750722) (w 0x16c47b6894c8053 0x104c3d887f30c0e 0x450580290672 0x22d41d882150006))) (q (q (w 0x28844e7850f002e 0xe84516403193e2 0x28a454a8a2711b2 0xec400186e90077) (w 0x12e5108017116a 0x25d2030c391173d 0xc02580858faa 0x404c4ff40318062)) (q (w 0x22d451080310097 0x36ba018c9f1002e 0x1a04516809f94b6 0x28a454a8a2711b2) (w 0x288400089ff0dca 0x2f650580030762 0xc405e800712e9 0x1e00188b5002e))))))))) (q (q (q (q (q (q (q (w 0x22d4003802d1441 0x236462887f4800f 0x30fc54f8a29209e 0x11dc2a9809b0cd6) (w 0x12c23180030aee 0x27c400b8031000e 0x403a003ca21116a 0x5e0018a0b09ae)) (q (w 0x3e001800f184d 0x5c007851f12e9 0xef40348003131e 0x28a2007ca21144e) (w 0x53450586e515b6 0x5e67d89750006 0x7ec31f402d800e 0x453f88d9144e))) (q (q (w 0x288401d89750006 0x3c4ba83b10006 0x1c001802d0faa 0x18cc4ff402d916a) (w 0x25d453f88d907aa 0xb419c83b10006 0x288445a8007001e 0x3db40888a26805b)) (q (w 0x22d4003800f0006 0x2b6c003400f805a 0xb6001802d029a 0x3e016800f1451) (w 0x3a016c38f0ffd 0x309a003c00701f6 0x3e4c7800709de 0x27c445a81bf13fd)))) (q (q (q (w 0x25d40fb800f144e 0x3a6c4848770801f 0xc600181610aa6 0x2fc40c287e517d5) (w 0x1cf41ba8101170a 0xe3c4f88e4f1076 0x58474d8de51212 0xc7b6814d0aa6)) (q (w 0x97c5138e93077a 0xc43ea88b513fe 0x3e4c7800f0006 0x263c007824301f9) (w 0x2c52007c0070006 0x76c12583550172 0xc60a6839117f6 0x181c1da84ff031d))) (q (q (w 0x1fcc3d583d90366 0x2e54482887d0e76 0x2c9201dc2150762 0x14bc07787070e12) (w 0x11fc125805d0ce2 0x12dc018803b0202 0x28a454a868311b2 0x1642d88a2718aa)) (q (w 0x1dc47b685671606 0x285400085531d36 0x1c45a8161136a 0x5340078407139e) (w 0x27c40018cfb12ea 0x2a5481588d88063 0x289c3748a290006 0x12e00788b513e2))))) (q (q (q (q (w 0xc60188003010a 0x28544da800100e1 0xc445a8215139e 0x16651389f1001e) (w 0x103465d901500d5 0x1eac3bc8107021e 0x27fc25b89290076 0x3db446c85b10d06)) (q (w 0x28544da8001152a 0x22d410a83b1139e 0x12c4ba814d0062 0x27c40078a270006) (w 0x2c5a018c0591452 0x23645148a2703f6 0xec4000836715b6 0x5340078031116a))) (q (q (w 0x33ec007c9750006 0x3e374800e8077 0xec00782cb1451 0xa3a007c0070062) (w 0x40f4006834d112e 0xd0c1af809b056a 0x3c003816114fa 0x26da006c98f0006)) (q (w 0x15dc4848e8b0626 0x3c0fb838f029a 0x36006898f0006 0x3db42d88b23144d) (w 0x8541d880030002 0x343768975116a 0x3402006c9f11416 0x3c0068031a032)))) (q (q (q (w 0x342318d690006 0x3c07d800f000e 0x360638426800f 0x4743a680270311) (w 0xc0038235003e 0x263c001816114fa 0x60c08a8082801f 0x20c57a4027830e)) (q (w 0xee0138141126a 0xc0038a5503ed 0xa025c98f003e 0xcb40144059952a) (w 0xea025ca210096 0xee0018007046a 0x31ca02ec7170399 0x1c001801f14aa))) (q (q (w 0x6ac08c406b931e 0x11fc3418141126a 0x3c4c11a811d038e 0x263c0358a29003e) (w 0x6c2035c0070006 0xc0b08a2720a2 0x66446c4071800e 0xc08e8a2720a2)) (q (w 0x1ac514801f000e 0x27fc19b8854810b 0x53423f823310ce 0xecc376820912ea) (w 0x47454a8a2711b2 0x21403580070006 0x12c5058029003e 0x29f401d402993e2)))))) (q (q (q (q (q (w 0xee4c7800302c2 0x12e001830f000d 0x1c4c78a551299 0x282c01480030aee) (w 0x282c510804b065a 0x3b481e404b8052 0xa60258029000e 0x4540cd8a9f19f1)) (q (w 0x87c0a389551602 0x12e0018577000e 0x15dc28d845d107d 0x5e00b802880d7) (w 0xa600780711451 0xecc10483d515dd 0xa402c8a2711b2 0x25d44f8800f0002))) (q (q (w 0x3e00b80030faa 0x29a014c1610499 0x1ba45148def0836 0x29544ba811d144e) (w 0xc4c78235003e 0x28840078017000e 0x1c0148002803f 0xe4c00f4029802e)) (q (w 0x7744a3401f801e 0x1a8c38b8def038e 0x29544ba8c270ae2 0xc00380170ae2) (w 0x9ea00fc01f131e 0x219c3d587790466 0x27fc1d98b971252 0x408e8571144e)))) (q (q (q (w 0x27c44e780070006 0x3c00f802911b2 0x16a408e80a6801f 0xc00382370aea) (w 0xdac14b401f801e 0x27fc7a383688053 0x40208439144e 0x3c5108007139e)) (q (w 0x7c51340018006 0xc00785750076 0x3c32000c0011442 0x4244c78347050e) (w 0xc00785750002 0x9da000c017000e 0x236442b89f11d0a 0x125c51484070096))) (q (q (w 0x26c61f90190076 0x118c00185770cd6 0x3402007c0170002 0x40038235005a) (w 0x2fdc4a3401f8006 0x1c00f87291ace 0x423180030aee 0xe4c0074007802e)) (q (w 0x5a003c007131e 0x32b400180010062 0x600b8001000e 0x38411183510019) (w 0x1e2d380088007 0x10e4006c0990571 0x5e07d89ee801f 0x4cc06083171e05))))) (q (q (q (q (w 0xe34073842306a2 0x4650401f87d6 0xc678a85d0805b 0x324a01dc55502dd) (w 0x1c64387404b8002 0x1c60008d7880b3 0x88c1f68d19003d 0x28840348898803f)) (q (w 0x289a053c02d010b 0x2164c7802d010a 0xfb451090070861 0x30841b58ad2817b) (w 0x11ec46c80bd10ce 0x278428788990cc6 0x44e7802d1442 0x1bcc1d3858f111e))) (q (q (w 0x2ad2063c3bd116a 0x167426f844f0a02 0x12dc03c86630642 0x252c026823d0852) (w 0x22d406389f10e32 0x2141d383bd0de6 0x28544da807107da 0x273c4c78a2113c2)) (q (w 0x282c513888f0002 0xdac5de40c7805a 0x1e43ae878102de 0x1afc34b870c81b7) (w 0x236409880db1032 0x198c2148321161e 0x21402683a70de6 0x1c6411e807107da)))) (q (q (q (w 0x16442ca89f1116a 0x263c51089e1018e 0x289c4478001139e 0x347a042c02d1416) (w 0x2d9415440c78002 0x36e03c8fab02e2 0x1ab40e484d3128d 0x15446f8871301ce)) (q (w 0x3b6111903f07e6 0xe3418f80e71879 0xec5a440ef87da 0x22d443380ef00f2) (w 0x1f0c3f680f91e62 0x236428787370eaa 0xee00089e10b7a 0x3b4077cb410835))) (q (q (w 0xec080810b116a 0x27c42c085bd11b2 0x44e78a2113c2 0x16c401683ed111e) (w 0x3b638c89ca8077 0x16c40168a0b0076 0xfb4077801e8077 0xfb407780bc803f)) (q (w 0x219c10c80d4817b 0x16f446c801f017a 0xb451089e113e2 0xe9c2d8888f0002) (w 0xec07683bd116a 0xee0168a0b0b62 0xb740b782790051 0x1e43318b490aae))))))) (q (q (q (q (q (q (w 0x28fc57d88151132 0x1fbc3f8875d0f02 0x143c30087f70fda 0x28844f08a1513e2) (w 0x223c00089cf005a 0xa605383bb06f2 0x2f64e78a0513fd 0xdac1e68f3701b5)) (q (w 0x2f4080810d020a 0x198c58788d90262 0x1c644a5804d047a 0xe9c1de88b50052) (w 0x27844da803b014e 0x223c00089cf1442 0xb41f683791416 0x214513898f00e2))) (q (q (w 0xee0008ace8053 0x44f086eb0051 0xb7c61b8b448053 0x22d4404801f1886) (w 0x17f42fd87850942 0x28544da85970b32 0x27fc3408a0b0dfe 0x16e42d985b11442)) (q (w 0x44f085bd11b2 0xd7404c82a2809b 0x219c16f8acb045a 0x1454617875d0eca) (w 0x2a94589883b09fa 0x26d408583bd041e 0x21600089e1142a 0x26622f80810cad)))) (q (q (q (w 0x265c61083a710ce 0x22d400f8c4304be 0x16f446c804d010a 0xb444785b10b66) (w 0x27fc3408071131e 0x282c5138a210052 0x76200fc00113c2 0x10c2026c38d010e)) (q (w 0x30841d388670102 0x134621825f132e 0xb437f888f1dee 0x27fc3408071131e) (w 0x22d42c78a210052 0x2165058a270b32 0x1d8c033832720c1 0x140c5ab408788b2))) (q (q (w 0x30ba043c08709c6 0x1f7439f80671fee 0x4c41018087146a 0x16442cb808511b2) (w 0x223c23b8a15136a 0x97c621801f0d02 0x27fc4cb83bb075a 0x263c01480711132)) (q (w 0x282c5138a21005a 0x236200fc00113c2 0x1fb44338e6f0132 0x222c4b18c21116a) (w 0x97c4cb83a7003e 0x27fc34088991886 0xa44c7802d111e 0x27840388a0b144e))))) (q (q (q (q (w 0x219a00fca210002 0x27fc62181011bd6 0x17841888899048a 0x282c0148a21111e) (w 0x7c4f8871900e2 0x2784375898f005a 0x2cdc46c401f8002 0x2e1a014c5b10b7a)) (q (w 0x3eac79084a11fee 0xcd427482be810b 0x28fc763841305fe 0x4c409587b30e7a) (w 0x182404287f70fda 0x164401c80291f56 0x278437f8a15136a 0x290428783790002))) (q (q (w 0x41fc10d83b31442 0x86c0168a21139e 0x17e4203872300e2 0x223c00f8a270766) (w 0xa601489e08073 0x203412985291041 0x117c0408221128e 0x243a042d03f1dee)) (q (w 0x1a0410d88310f56 0x1f742718b56810f 0x1a0410d80870a06 0x1fdc0218f1c810f) (w 0x10e10d86090fba 0x3fdc02186bb1655 0x86c5c386550942 0x1ec78e40998766)))) (q (q (q (w 0x140c61580430fee 0x21446c80870132 0x2e1c080810d020a 0x11dc5058a15136a) (w 0x27fc34086551b62 0xecc4ab88670436 0x44f08407144e 0x202c04240439442)) (q (w 0x10c09888d90102 0x22d4014895710ce 0xb42c785970b32 0x17e4203872300e2) (w 0x2784513888f0766 0xe4510801f0002 0x3bdc60040299416 0x22d46e3832111b2))) (q (q (w 0x1ecc14687f30826 0x145441d883910ce 0xa458986fb09fa 0xecc01c89ff0d02) (w 0x44f08a21144e 0x1c4447801f0436 0x9dc13240298076 0x10e01d8a0a8073)) (q (w 0xc8419e80cf10cd 0x36c43408b2b1442 0x22d477b903f13fe 0x251a03dcb870216) (w 0x54c3568f031042 0x33c1a98691025e 0x219c18a89ff1b62 0x85c2d48ef7207e)))))) (q (q (q (q (q (w 0x7c510888f16e6 0xb42f28a2700e2 0x288403d802913e2 0xa44f8888f005a) (w 0x7c51383b300e2 0x2061d98fd480f7 0x2161d989410681 0x1bec7c98f1d1075)) (q (w 0x33fa043c59d0fa2 0x10ec41887c70f56 0x3d1c34080870a12 0x1734042810513fe) (w 0x2d7404080290b8e 0x1ec46c89b5142a 0x7c51383b3139e 0x44f0888f1442))) (q (q (w 0x2cac7da8d1a8103 0x41439589ff0d02 0x2045c38fab021a 0x26d403d88d916ba) (w 0x223c51089e1142a 0x7c51383b30002 0xe2a03dc9cf1416 0xffc4ff8db10502)) (q (w 0x1ec092813111b2 0x223c0168a2113c2 0x7c51380710002 0xc446c407b9416) (w 0x342c48b6b0886 0x21c43aa851d0a66 0x12244a0866b10ce 0x27fc0808db10d02)))) (q (q (q (w 0x282c03d83110af2 0x223c0168a2113c2 0x27c4000801f080e 0x3601d8a270052) (w 0x34038901d0059 0x108a00fc043131e 0x39a014c22301ce 0x207203dc42907f6)) (q (w 0x3d9c25740818262 0x15645bf82fd08aa 0x2a8c51d877d065e 0x1e43aa87530eb2) (w 0xfdc038408584be 0x343518669010f 0x28a435180868133 0x10c00686690096))) (q (q (w 0x16640508172810f 0x27fa053c21b0216 0xecc50a821b0526 0x273c0438a2713c2) (w 0x223c00f800113e2 0x2a8c52840bd936a 0x1cec0db40cf8eaa 0x172c3e8859b172a)) (q (w 0x1e2a06ac3b30b8a 0x36e38a83ff0246 0x1a8c6058b211995 0x1bac50586690502) (w 0x1bbc4ba816b06aa 0x27843738a290e2a 0x16c405e800d0002 0x3be7aa89fe81db))))) (q (q (q (q (w 0x3b403c801f116a 0x1c207ec88f139e 0x28a407e810981b6 0x16c405e800d0096) (w 0x3b403c80ee81fb 0x3be00f888f139e 0x219c19b8ec913fd 0x3bc45a85a91216)) (q (w 0x3a2451487590efa 0x1e407e88d90dce 0x344f085b101da 0x2f44478001139e) (w 0x33c0b940ed803e 0x22d45b9810b01df 0x3f600f8a27111e 0x12c51485e50211))) (q (q (w 0x3f607e80bd001a 0x1bbc334804f12e9 0x28a422684531416 0x2d7409886e71466) (w 0x344f080fd11b2 0x7c4478001139e 0x2144ff404f81da 0x3a243778a3308a6)) (q (w 0x3f446c8b5d0262 0x7c4f08a15009e 0x289c4478001139e 0x2b8c5b5404f81da) (w 0x494117828907fe 0x3f745c388d912ea 0x22d45b9810b0102 0x289c1d9800113c2)))) (q (q (q (w 0x223c0278fd3003e 0x2f4006804b1452 0x38a478f8e0c810b 0x28a438a80850476) (w 0x1e429b83610096 0x2f402780631fa6 0x13e006888f139e 0x1cac25080a901a9)) (q (w 0x172c2e2806d1df2 0x4d408580cf02e6 0x34c5b540858256 0x219c11780310186) (w 0x38dc7ac8447010a 0x173c46c8f710af2 0x33c0b980630a62 0x13c2dd89f1144e))) (w 0x42c4da8a15001a 0x223c00f8b73116a 0x18c00113c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429388853),(1,77378373745326614755123240),(3,123709890969806),(4,14631420108),(6,131951596863541),(7,70125999545369691593154600),(8,689132665798303784),(9,9445818456959444590745),(10,17114521721),(11,1080982121558704224),(12,52),(13,596752993067360545410701729928),(14,596752992809029566083107192848),(15,83570937298997),(16,4427727539977884966953),(17,32039854985043498058162197),(18,97934355033536117044846617),(19,534845713462651804549718122536),(20,58337681387912967446847645),(21,544759509646406076895413239943),(22,17046634549),(23,140200686117036),(24,70123453606416459915583541),(25,1148541614736023735),(26,12986944724889437282336),(27,17047003262),(28,9408852907368287297693),(29,8053907509),(32,123708212748441),(33,15436021813),(34,702645112807366709),(35,284377895766299539827196684444626906325016880376594436),(37,8523808821),(38,69822882543157809274404904),(39,109961364308021),(40,534847527736942039470343078020),(43,113260906135695),(44,1148541614937350334),(46,77077913200367633534492712),(48,1040432129505411112),(52,4612226512509106298921),(53,8892299031260832145448),(56,12214796341),(61,42539981579638037361679291224593506454),(63,657605269384101928),(64,4612077860734107885593),(65,689131016530862120),(67,83570937208872),(69,79723788017704),(70,7969930299079226695813),(71,84121834528808),(73,110510113595432),(74,84122371432488),(76,9408879892676731117608),(77,110511187370024),(78,7379346223155702169641),(79,11843372704654755897397),(80,695760084589329389408634708000),(81,20771641868173959839391464044267569183),(83,309514328707733704326712074248),(85,277323052425788736680382013444),(86,14832746653),(93,9445818456958974828701),(95,574474001738247995158714056744),(96,12483674284),(99,8053514293),(101,77077544251975361669415054),(103,1265580218324852761),(108,968384433085472925),(109,77077913344508112122667165),(110,11806281034482084618249),(111,72542670417314758125600913),(112,9445602261634255151261),(114,4462526301070741855843290250944529),(115,106115557081245),(116,77378373727311667630702749),(119,37780887361960107594383368),(122,828762948294140054),(123,77380661164111953577377937),(124,12987070831176628543513),(125,15101255881),(129,3837377668281373466665),(137,12986944720490987782175),(141,326708295090608247005702492863723866226821),(144,14610384314609596538926),(147,1148550411634352305),(148,62870525909568882736169000),(155,963857185367072791),(157,824253300950163606),(161,716156463525953656),(164,9408708772935536533544),(165,534855083855360523979652628534),(167,824246153117728854),(168,4888600517998891772894538535895160),(169,67102135271649454511538321),(170,7896075758891352981590),(171,8892303533760947888168),(173,8892344059559316529305),(174,77380661164109754017226905),(177,66498041238175718642327592),(178,11363757328498583478292),(179,67103315912816914783772817),(180,9445602261634724896913),(181,1153061707239055532),(197,82473305399323),(198,132503634845841),(199,2150128559605231334346751075393563),(200,9445818439364708130973),(203,284377895766299540824219170094193011852618574971666440),(205,968384434159108228),(206,1711436585931513916),(220,77077913371508267396014120),(222,77379554359468629979152541),(225,3122269042073628697510251163484095463016357913),(226,8117414157133615939717),(232,77380144655275139320225945),(233,69823436044569110450864168),(235,8302034746649273950365),(237,1148519072331563158),(239,1013430327178879126),(240,1148519072331563174),(243,7647099827424861158051550180540464),(244,552174456161016907438387986568),(245,8117490733720444018833),(261,10330415388002196004872),(264,69822882498108619330920513),(291,534855083818295888600763908120),(292,19647073949294206656946201),(296,548888),(298,9445818456958974828703),(306,9408852901870729158813),(307,31133566403657354145243156),(308,95118829854760),(309,11544076329),(310,9445818456959042035872),(311,11074043945),(312,11544076420),(315,123709689569481),(318,127005338427432),(319,100616522227752),(320,127005875298344),(321,20771641885507841357956162095315124255),(325,14020088499305101885472),(327,1035927981531652230),(328,105565532897321),(332,18777495598732707710884520403459776543),(334,1873594756127752224),(338,64986515060305552884154408),(341,9408924968811891384480),(342,6789194543930004275240),(343,8560118009300832780328),(344,8560081975006121230376),(345,8560118003803140194344),(346,8560118009300832550952),(347,8560118009300698333224),(352,37781330178395118065844232),(356,1697925782552420377),(359,84122639941766),(360,13577884612119143186529),(365,114859759342582636816474144),(367,1012719580152844824450391343129),(368,1148541615004549206),(373,8744801627218558124072),(375,66498004403236016451911820),(379,208920095203435),(386,7464659632430172956683038963916841),(387,963836847757901897),(393,69521167556555819269013545),(394,123709689569425),(396,1878067019338129449),(399,9408879905323732836392),(405,109963377582185),(406,540494082053939241),(407,1387177408666705956),(417,132506789158952),(418,106114751782952),(422,9408924951217289158812),(424,106114751766568),(425,97318390079528),(426,132503030833192),(430,106114751537192),(431,132504104607784),(434,12987016787982040137801),(435,123709488029855),(438,160950945671151468505186172948),(439,20771641885507840472476410611734143001),(454,106115288719400),(456,101717107744808),(458,12987070831177366765599),(461,105565532651561),(462,1393961290185095814482701465898801829138128921),(466,855787295844065437),(482,12886450332),(484,1013428126947205273),(496,1393961289188134176071618127767760830663483417),(498,206716306792489),(523,93091014645392451370721300),(524,455610297282771298690152841336),(525,131956228079773),(528,1040449724912705683),(535,9798992004),(538,1004420928095117408),(539,36573843402994766131363865),(543,1787970838340345860),(546,72846082630497610763542661),(549,112163609419908),(557,12027736550504854511622),(560,130869171668525777130995720),(563,70126220946838673564442760),(565,71946919700934206938922365670058623001),(569,20106723552424035064771149813984206852),(570,1035945575865442438),(577,9408924968810615922841),(579,2010843690588830088015105641280566067100310208471248347158),(580,37783101313542317509124113),(582,8117540284860613075076),(585,8892235975917911089192),(590,12396716470724299653136),(592,15053020595190753755202),(594,72846303851798961427906600),(599,262474118076966323544475885574),(600,37782916796570230849773585),(601,1148524020133732502),(602,126458199482470),(604,11806479219254303629329),(606,517282369375186869726752533728843304239136),(611,563003286044024861),(618,36572699452641923228180500),(622,72846340790326953545629736),(630,633897843965317322347839201425),(632,65289927228437014676447367),(636,1393961290351249313963069763188386117678473238),(637,7674561691126296838279),(646,309515538777373061912037949457),(652,995397782834741403),(655,1013416031312617512),(658,4381498181901893465709297769046102),(669,12987070831176427241489),(670,9408852893623183941672),(676,1697925783357923348),(706,1860038329325281306),(708,84631891463228132818100244),(719,307041169708493860410606764060),(721,9408924968811823866001),(745,2555846082063747991168796903096350),(748,123709756268701),(752,1153061707440529568),(753,77379554494590914330362015),(763,14362288228),(786,1148535560240545856),(787,876598),(789,981903479848280197),(797,1153045213423935648),(806,126457259958377),(820,132506789404712),(821,128108608430120),(823,940944446718664416743829970988),(825,328070753502336526901525417706488188674088),(828,38085258954455229361668140),(829,871608923411475771952847912968),(830,1044962121572868231),(837,37782658519626953905217568),(844,7674638256168252833927),(848,13503584176538181550126),(850,111225787599526599590420497),(860,17047404665),(865,9408924968812025708745),(869,636374026791797746632246788232),(870,7895909108658213396501),(917,1787965337157812228),(922,1148524020133732499),(923,229252201357332),(925,3514653),(926,3547445),(932,3481873),(935,72846340961486832418758792),(936,968380035106267295),(941,3514649),(942,3547417),(946,3547421),(951,1148550411634614431),(954,869295895434592406),(960,3547433),(963,1783483730447679532),(966,1842030525603495980),(969,123615026459538941398024208),(970,194067829268500),(977,103371053684300245210218518),(978,963836848294928470),(979,77380144799410671112659097),(985,3547457),(987,14362787926),(988,1040453574142976135),(991,14942340130748496445506),(996,3514697),(999,65289115526649130328965268),(1000,14610298737421724516418),(1002,1040449723704746024),(1003,7674624745369370665000),(1009,1153045214564786336),(1010,9371954918371362455710),(1017,3514721),(1020,3416421),(1029,131951932645510),(1034,3481969),(1045,106389641527147772424486943),(1046,70126184003803229971349637),(1060,1148550411701723343),(1062,12986944728737325260817),(1066,30527775292244086824968224),(1087,1387177408666705940),(1100,1148544911525994536),(1106,1387164214594281513),(1122,1148518521434792086),(1130,9408663730892821413952),(1135,596754806935844924858555269256),(1137,4612194975767178092576),(1138,4612194978516762591264),(1142,33853944789819433645621292),(1147,123160135065756),(1153,32039854985043498058162180),(1156,7969961819877565210759),(1158,66800272769640569601327237),(1162,309519165702428384634585186336),(1163,31435650370187261385113608),(1164,15436021847),(1166,1884247),(1168,123708817088660),(1171,8523265061247782141992),(1172,1878056573977665577),(1173,67103020796429785594249361),(1176,69823399088004176815374468),(1184,1878069768452743188),(1185,131955757621360),(1187,119860593524856),(1188,139654083846256),(1189,77380661375804778315612350),(1191,15436791929),(1192,72543445248118195042828361),(1193,9408920465210451878041),(1197,7932919690950062030878),(1198,4612122911576070422557),(1201,1878060425221546020),(1208,14610298723676822274079),(1214,824242854582845560),(1221,77380144799411770624311449),(1227,4612194980714644938793),(1229,70125630542932577147363368),(1235,8301940157310250983464),(1241,3925366737142386083887481578132847604015636511),(1247,1144024264971591785),(1284,64684615408069254316466217),(1288,534845714311215542739106144369),(1289,881519697280694527320983674912),(1291,9445818464106941120677),(1304,7121271975399778410631),(1307,12618009843414641926169),(1308,14647012049144898576388),(1309,3383639),(1311,3416445),(1316,14352044306644888551455),(1321,68010047175512486482985096),(1323,65289115531152180200521864),(1324,119307280253000),(1326,11806353092076122742801),(1327,833250051756654632),(1328,2892097),(1329,963870386418819095),(1332,117658214146076),(1334,977365238222078024),(1337,1148519072331456662),(1339,279803768797938281253037219872),(1341,7969822202790015082632),(1346,1265567024655278121),(1347,1814684250760838246568048957738652370049526488246761095172),(1351,77077913200372032856121497),(1361,3416373),(1362,14020088505352818434077),(1363,1265580219130355732),(1369,9445881510652964102334),(1371,2398346974700163596320),(1373,68009641239055924328562821),(1376,4464621028124498665492),(1377,7969822190145430036616),(1378,109959283875945),(1381,703187724824897537175839735820),(1384,72846340961476933524832328),(1388,563003283292266521),(1391,4612100382582011887636),(1392,37782658519624205663019028),(1393,77076658808251026444042385),(1396,64987179116064012466552977),(1397,106389641527148872808505361),(1406,109959283499049),(1407,257520848090832965900962103304),(1409,118761685328007),(1411,229256563753020),(1415,140202833617055),(1423,12987016787981905764384),(1425,4612122919274463854624),(1428,176480005750844),(1433,1080944184649654312),(1434,12987016787981569875985),(1437,77077212197062438848536726),(1439,10330613552982870114321),(1443,99136086609449551411879944),(1444,99136086609449551411879961),(1454,711652312061845537),(1455,8117414155484079988869),(1461,123709890871416),(1462,1148548761561579679),(1463,117657945710616),(1465,702645112807104545),(1467,77380144799410672119259281),(1469,1148548761762848927),(1471,89464237222577360865640456),(1473,62870636653085369849487502),(1475,2213847997219260776468),(1478,89464237222577360865640473),(1480,1148548761762881695),(1482,235299515310100),(1483,29319845655362830996938769),(1485,1144032511308595272),(1490,1711436585461260333),(1491,4612172464368527114300),(1493,1013428126544085056),(1494,1387137824704372755),(1498,89464679944432381115809817),(1499,77077913376038257987813548),(1500,828762946817548328),(1513,9408924972110560370847),(1514,4612122911575734722577),(1521,65289410679057909577621637),(1522,1711436585461653564),(1523,20937491029981659904123799625613516830),(1525,990910675546087557),(1526,131956831363177),(1536,515043811359123902082040602744),(1540,2535581005434108737882547497992209),(1541,1148550411634614491),(1542,140754602934335),(1545,1080987063992262752),(1548,1878069771674361916),(1549,1661896989560578108),(1551,1013398437380734992),(1556,99136086640987943144554504),(1557,12987016787981033013279),(1559,123314603042287727034376258),(1560,631411082262931280449613537425),(1561,11806425149670160670752),(1565,711652312330543137),(1566,58337681405931762861875240),(1572,2555863416547921549635402221363230),(1573,17047142521),(1574,139652339015766),(1579,1148550411634270248),(1581,139648178266136),(1583,62871559003799854209179781),(1585,283149160955990372486338690967632228679721),(1587,99135754491495030840434713),(1588,479138343962291096286975437379767795712031),(1592,9371914363979785339006),(1598,990910678700294285),(1600,11806353092076257116189),(1601,2271892346101135253292025345753104),(1607,999917328065290399),(1616,17047404664),(1619,4612122919274396745760),(1627,62642404865037224442543075635033792537),(1629,11806479192865621934111),(1631,139650862620736),(1633,9408879932265995960510),(1634,127008023060630),(1638,123708816695429),(1639,4464580475937112850464),(1642,1153061707037728927),(1646,1148550411701772454),(1647,1148550411634417830),(1649,117659958976598),(1651,1040449724912705671),(1657,4612122919272316133405),(1665,127008492937417),(1669,1085487370991116408),(1671,10330415394599735599109),(1674,14362787961),(1675,4612122919272316141597),(1685,111225787599528250737033264),(1687,77076142290422408846508185),(1690,111225344864155832655675433),(1706,19647258425753687946420244),(1722,12986944728737324933137),(1724,1753270),(1728,14056855885013754445856),(1731,4612122919271846379549),(1732,4464621025928227135520),(1734,4686035998005518393373),(1741,139653010104416),(1745,12986944724889504325663),(1748,59243416400319521383055493),(1749,77380144848956865694474416),(1758,544991084275998761),(1760,15034138720),(1761,123159664599136),(1772,72845455346594921403482248),(1774,206716307120201),(1778,118761685901462),(1779,824242854582845526),(1782,1040450275608289415),(1784,1148544913472086175),(1785,1153061707239112815),(1787,77380661308242535956865169),(1793,544997683828957251),(1802,68010194893606655735627935),(1809,2695489),(1812,72845344589573134576918664),(1813,77380661380308926490812592),(1830,1144037465621373086),(1836,12886450351),(1837,66498889973052344076763197),(1840,7268580177124371767356),(1841,11806208975238309601309),(1844,77380144799411770892746909),(1848,11806479192864413949969),(1852,15385071003414905135145),(1858,1040455223679312073),(1859,107599010140684363212816420),(1861,905324690440110213),(1862,77380144799411771630887057),(1870,707149264137011320),(1877,17047535737),(1879,119687567288493311217205314),(1882,120959769190533),(1885,126035128889807458126962729),(1888,1144033062675341433),(1890,89464347812963213304201221),(1891,96718677692073663508422681),(1892,89464237222577361335427080),(1895,7969822190145161552008),(1901,1711436585125765173),(1904,7895895594564756512854),(1912,8892344072205176938656),(1915,100615985537171),(1920,68010047175525681025196180),(1922,279807698175895012607363776544),(1928,9408852910118408527992),(1933,7647018130937722546051923184918536),(1935,1148541615004549240),(1950,8080394567646874599564),(1955,131949449257033),(1956,905307647540011128),(1960,36573585040478146920652820),(1962,30527775260712291088408584),(1971,1387177408263987241),(1973,5645361291824506896504),(1974,122060220588185),(1975,55314223019132888737226872),(1987,11806425149670160539665),(1994,4464440851152645595156),(2002,114912388489348),(2004,36573843402994766265679897),(2021,9408668240539762811033),(2030,26296350433634148407255060),(2031,26296350424615404213313556),(2033,1337624618693206057),(2036,2150158270771006118245676664365097),(2038,8560226109437798195345),(2043,15089733919008555704326),(2045,9372026963314640625769),(2047,1387144422915022873),(2050,8560262142083443753095),(2051,1040435979809448071),(2056,1589826197825953833),(2060,1040449724912951449),(2062,1148550411634352311),(2067,72846377778403339872559238),(2079,140202430685341),(2082,17046667385),(2085,968374535534575763),(2088,4686035998006323879967),(2091,1387177409069359124),(2099,279805582297442755326731616278),(2104,12987070831176427577376),(2109,7637744768020833730696),(2112,215419702752330945951726510088),(2114,986407080079646870),(2118,8117540282115323756676),(2132,968375087236694163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2530986 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x240a042c2810275 0x97c1338adf0982 0xd0c4ff8a0b00de 0x33c0b980310cce) (w 0x28542e285cb144e 0x11dc006800113c2 0x7c1d88b73009e 0xc644788b50216)) (q (w 0x3e406e84bf1905 0x1cec3f987ab1596 0x16e40538b950e6e 0x1be08583b10b66) (w 0x2dac7aa83431091 0x7c00686c313fe 0x1c3a053c88f009e 0xbc417582b106fa))) (q (q (w 0x5ac1a183551b56 0x162446c40a98e2a 0x1e6c2bc875b1bee 0x1cc43389ff082e) (w 0x25d405380630152 0x101c00089e11fba 0x42c00f83b1009e 0x29e0068715111e)) (q (w 0x28a4513806f13e2 0x26d445a8b730062 0x1ad400089e1142a 0x11dc447801f001a) (w 0x75a018c5b1009e 0x173c4f888d90a62 0xc42d889e10b76 0x1be000800d009e)))) (q (q (q (w 0x1cac75787950a75 0x2cec0c6406d80da 0x1b443382211802 0x5b409281350256) (w 0x25d477b8aa702e6 0x16c450a89b51fba 0x40fc685821b0766 0x28a44478a27003e)) (q (w 0x16f446c803100de 0x34027800113c2 0x12842cb850c80db 0x28a404c891c8153) (w 0x26600089e100de 0x165c1978fe90825 0x1d6c0508aa30f62 0x29ca050c3b30eaa))) (q (q (w 0x1c40508171024a 0x26d404c839b04be 0x16cc10d8407142a 0x23640378a290b72) (w 0x7c4ff89e10b7a 0x2664478001144e 0x1960328ff70151 0x12843d58597160d)) (q (w 0x19c1908ff70826 0x194433801d0036 0x342c036809900c6 0x16f446c903f13fe) (w 0x26d410d85b30b72 0xecc44789e1142a 0x340278031144e 0x1bc514801f0002))))) (q (q (q (q (w 0x19e2d486c280cb 0x1bc514806513e2 0x13c00685b10062 0xb42f280a68063) (w 0x44f0808111b2 0x7c5b988b5111e 0x116513804513e2 0x1822032c21b0581)) (q (w 0x2a8c3f987ab01ba 0x7403283710f36 0xb481f804f001a 0x2e1c09888d9008a) (w 0x289c1d980310436 0x223c00089e1003e 0x741cd8a72803b 0x49409888d9005a))) (q (q (w 0x86c7ee8b8712ea 0x223c203800113c2 0x7600f8a270766 0x992032cef7085d) (w 0x2d747ef406d8a62 0x44f0806d11b2 0x114027888f001a 0x27c400f8a270766)) (q (w 0x337a00ec02d003a 0xc8400d406d8502 0x6e8408ab700c6 0xd6c07a8f6f05dd) (w 0x6c4ba8ef71802 0x40fc68581010442 0x101c1cd802d008a 0x21c12f8b230b1e)))) (q (q (q (w 0x34027801d13fe 0xecc00089e10062 0x223c00f821b144e 0x219c19b8ab68037) (w 0x27fc043825f0036 0x289c447821b0766 0x24a43ef401b803e 0x1bc26d8a3680df)) (q (w 0xb7c25090110c12 0x21c5918597150a 0x86c653801b11b2 0x44f08a15136a) (w 0xecc44789ff0062 0x19a00dc01f144e 0x6c4f889211e3e 0x11400e8101005a))) (q (q (w 0x5fa006c00d009e 0xe3c6bc401b92fa 0x263c00ec001001a 0x62408f8142803f) (w 0x39a018c22914ae 0xe0708003068a 0x30440782d50f25 0x1a5c1808b910d42)) (q (w 0xc7c40a86bd1a56 0x12c45528867106e 0x143c4ff8f470d02 0x23642dc85b11442) (w 0x18b400089e10b7a 0x9f406540459452 0xd44060404f868a 0x7940ca804f0052)))))) (q (q (q (q (q (w 0x2f5445a402987e6 0x4f443381ef0326 0x13e0068083012a 0x50c01480e70389) (w 0x37c4022817f116a 0x13c01885450a96 0x28844e7850f0086 0x23641f982290b62)) (q (w 0x28a400089e10b7a 0x289c0068a5f0096 0x6745104029931e 0x282c3d187df147e) (w 0x22646bc40438002 0x28a40008043008b 0x289c4c780290096 0x2a9428a8d808053))) (q (q (w 0x8fc45a88670b32 0x10e00681f5046a 0x29427e80eb10cd 0x1fcc565860715d6) (w 0x2a9441d88390eca 0x22d402a859903fa 0x3b3c080811d02be 0x10c0c48a7b030e)) (q (w 0x27fc46c86810b7a 0x2784006857d0062 0x2884014809b0002 0x3452f8a27131e) (w 0xd7c547802c8053 0x285c15b4043801a 0x1c5c1af86690d46 0x10ac179802e8097)))) (q (q (q (w 0x219c11f80f71bb2 0x1fac30184fd0a22 0x12c50587a31476 0xbe38b89cf06be) (w 0xbc04187351af1 0x342cc81fd005a 0x278402188d90b7a 0xd7c02e402f8002)) (q (w 0xbc45a8ca10087 0xc2017c00d0002 0x363445a403194b2 0x15f4561404b9452) (w 0xc446c804b046a 0x3401784770136 0x2edc17586d28097 0x13e38b835f0d46))) (q (q (w 0x614249854f0b19 0x2c02d805f034a 0x10941f68709051e 0xb1417582ed0da6) (w 0x251c027882d04e2 0xad4000857d02ae 0xd7c715809b056e 0x10c1a687170686)) (q (w 0x26c018804b001a 0x297c014802f08ee 0x2e513898f001a 0x25d4014c1450965) (w 0x1a4510402f818e 0x28a2005c00b144e 0x24642d885bb17a6 0x2c8a018c00113c2))))) (q (q (q (q (w 0x22d443385990426 0x1c5c547819106c6 0x74018800d005a 0x57467988b48063) (w 0x1c5c01d8a0b024e 0x16f400e800d005a 0x44f0803111b2 0x2e4c78a270016)) (q (w 0x106200ec08302fd 0x12cc0164031846a 0x263c00680c712ea 0x2bfa005c00b024a) (w 0x30201dc4530ca2 0x108c1a28351074a 0x8d401683a707e6 0x2c51383bd116a))) (q (q (w 0x10e0068a5f131e 0x219c092820720cd 0x20c61e80311416 0x1cd41f681491132) (w 0x10c46c85bd00e2 0xe9c4c7800d14be 0xef445a802d139e 0x2784510800b144e)) (q (w 0x106c0f540318002 0x16f401788d88087 0x263c016800113c2 0xc24230402f801a) (w 0xec78287f70cf2 0x23641038b35122e 0x278437f80770052 0x28844e786630a1e)))) (q (q (q (w 0x150c1358da88053 0x3a745af80891422 0x7843ba805b12fa 0xc84014886706ae) (w 0xbc06389751a5e 0x45108031003e 0xeec1d6802d074e 0x289c1de88b5046a)) (q (w 0x7e006898f0016 0x7c38b81d11af1 0x289c1de88b5046a 0x263c0068001005a) (w 0x2f8c028401f8016 0xe3c39a83ed0afa 0x8d401680c712ea 0x3451383bd116a))) (q (q (w 0x2e00f800b131e 0x33400fc117059d 0x87c77b801c8053 0x7608e8391028a) (w 0xbe4268a6114b9 0x2b2018c0891ed5 0x38a40a8403b91be 0x47479e82ef06b6)) (q (w 0x101c2fc803b001a 0x3d240c0403b8016 0x11dc52c8ef7023a 0x14e2025c21f028a) (w 0x9a483d803d0892 0xf61a987d70162 0x251c06881a30181 0x89c49581f303de))))))) (q (q (q (q (q (q (w 0x14668b8a26809f 0x1560a2839114e5 0x143c19c895d144d 0x14bc3658b7a80b7) (w 0x89c0b5804f0166 0x13e04483ff028a 0x3cc66a86c916d9 0xb141ad80b10352)) (q (w 0x7bc0028089009e 0x161ff8145044e 0x2e4347826f05f1 0x684060818d128e) (w 0x334002842f033e 0x2b8c0f981ef01a2 0x16645cb8867044e 0x16c5108a27078a))) (q (q (w 0x5141ff81ad080e 0xb41d8807100aa 0x164e7800b001a 0x85400285b100a1) (w 0x2472002c00b0762 0x16f4263404f8372 0x2c00288d9144e 0x7a2002c00113c2)) (q (w 0x10c0e082ef05ce 0x2dc10f811d0b5a 0x25408d801a8087 0x163c08e83910466) (w 0x27fc352891510ce 0x8246d187f1102a 0x289c1d9805511b2 0x2c016800d00e2)))) (q (q (q (w 0x22d42fc800113c2 0x273c510850f000a 0xffc6f98d348037 0x16f43d788d9102a) (w 0x273c53b8c330b62 0xc402140518672 0x2b8c387800d1dee 0x23641ff81451862)) (q (w 0x7d410e820910ce 0x1c8c1d9807100a2 0x34510801b144e 0x2784005802d080e) (w 0x1445a85f90002 0x224057803a8037 0x87443381f5001a 0x6c005820911b2))) (q (q (w 0x6a021c005116a 0x34038802d009e 0x38a027c00113c2 0x1ebc0f98749018a) (w 0xcdc0178a5d0b62 0xea017c0770a22 0x219c6188031016e 0xffc0a28ef7005e)) (q (w 0xecc4e7800d043e 0x22d400d8071144e 0x2c027802d000a 0x1bdc19188ec805f) (w 0x32ec20988a51ece 0x1fb43d9873d147e 0x19ba018c3b30fee 0x28fc40388a51ece))))) (q (q (q (q (w 0xd43d587bf1546 0x2c8c2cb80311366 0x23641d985bd194e 0x26d4513804f005e) (w 0x27844e7800b142a 0xbe00d86b50002 0x2dc27d804300c9 0xb41ff8c310a5e)) (q (w 0x22d4038820911b2 0x874433801b000a 0x16006800b005e 0xec402a833910a9) (w 0x12c4ff88b5042a 0x14005802d001a 0x27842de88d900e2 0x161200dca210002))) (q (q (w 0x1e342858c2f031e 0x32ec415860707b2 0x20e43d987f31cc6 0x2a94471883b105e) (w 0x163c04f402f8b32 0x25f419e8eb50826 0x474119818510ce 0x28544da802f116a)) (q (w 0x7d402a88d90036 0x26c2be839114f6 0x1c451386810766 0x2884006800b005a) (w 0x27fc010800513fe 0x7a00dca210016 0x20b44be81851772 0x26c0dc83910686)))) (q (q (q (w 0x6c01680710002 0x8600680050afa 0x89c0c0802901e1 0xec45704029828a) (w 0x23dc8138fec805f 0x15f475a8447011a 0x1d940da40318a6a 0x32425e80ab1076)) (q (w 0x25f40c5403583aa 0x4e4018842f006a 0x41c087872b007e 0x1f6424e802f0202) (w 0x16f44b88a490c0e 0x25c29a802911b2 0x320420988670642 0x1eac3b487ed1ce2))) (q (q (w 0xec42cc868b160e 0x28544da88b5042a 0x11dc00089e10bf2 0x2c006857d0d6a) (w 0x289c00289ff0042 0x82014c0710036 0x2c51383b30632 0x317c4be8180805f)) (q (w 0xc8411980970a6a 0x1eac52e841310ce 0x12c46c8209005e 0x289c01483b3023a) (w 0x2c006857d0042 0x1600d8071000a 0x29ea005c7190bc1 0xe441158f010022)))))) (q (q (q (q (q (w 0x306c35240118af6 0x9044338a2713fe 0x273c510839114f6 0x263c45a83b10af6) (w 0x27c4038800d0a3e 0x129c225401b800a 0xb1428c81a70aa2 0x3fc3738a2903b6)) (q (w 0x20c0478117027e 0xe4400089e10036 0x27c403880110af6 0x20a00dc00d000a) (w 0x8dc0138a7b027e 0x144f8857b0036 0x6e00680710722 0xe241e58b29081d))) (q (q (w 0x7d40c2801f04fe 0xcf41c8809b14f6 0x303460440218d02 0x3ad478f858f0c22) (w 0x289c010897d199a 0xec443386e71452 0x27fc4c781f50482 0x44f0851f14f6)) (q (w 0x26c2bf8a210722 0x27c400d89a7116a 0x6e0068071000a 0x44f080611239) (w 0x1c3a010c00d00e2 0xd5413482ad0702 0x28a438a8f1f02d6 0x844be8ccd0dce)))) (q (q (q (w 0x6c1c8800113c2 0x3400289f100e2 0x175c24686128043 0x76c16281a70a32) (w 0x8dc3738a290e2a 0x45c09f80ff0306 0x440108083011e 0x27c400089e10af6)) (q (w 0x340388391000a 0x3c7c00940118036 0x1c542bd82431de2 0x288419680108027) (w 0x340168953131e 0x6e038800513e2 0x2d45c1869901ad 0x7241778e5905ce))) (q (q (w 0x6c009800c8043 0x3b22009c00513e2 0x22d41d889ff1fc6 0x4419b89cf00ee) (w 0x4e0168013131e 0x3a32013c6a90e15 0x1c542bd826d1e3e 0x4c014c8670482)) (q (w 0xb400289f1001a 0x179406d40138036 0x12147118408805f 0x1c3c22986510796) (w 0x13f44a38c0b1416 0xaac38a86191cd2 0x14ac2bd861c8063 0xcdc10280311e3e))))) (q (q (q (q (w 0x273c00889e100ee 0x263c0008a270766 0xbc46c871502b6 0x8dc016801b00e2) (w 0x3400289f10026 0xd6c02b81e08063 0x5f40bd869901d6 0x251c05b80211d3a)) (q (w 0x219c29b85a316ee 0x8dc0ad82ab0062 0xb40178715001a 0x27c4038801b0026) (w 0x27c400985a9000a 0x9c5b54013800a 0xb429887150c26 0x34009857f0036))) (q (q (w 0xe12013c00513e2 0x4040bc836d0796 0xec40fc825f1242 0x9c78f844512fa) (w 0x263c19b80710002 0x120c46c80110486 0x27c4009802d0036 0x27fc00688b5000a)) (q (w 0xb400d87150bc2 0xa400289f10026 0x27c4016801b001a 0x3c444c54001800a) (w 0x1c5400082370f4e 0x27c4009802d0036 0x3ba000c00d000a 0x16107810b00f2)))) (q (q (q (w 0x36120809514f5 0x3bdc217827f1461 0x58c599890c8023 0x4677b801106ba) (w 0x4e4b1836b0df5 0x11d200dc08b00fd 0x2013c48f200a 0x16c478d40298dc6)) (q (w 0x1b74000402d9aea 0x23740fa8c68805f 0xc84001830101d2 0x1c7445c8edb0d7a) (w 0x2b645d286811a56 0x28741c68a031456 0x143c0148979137a 0x1fcc40f8a3f144a))) (q (q (w 0x1bc44128815104e 0x423b802f1ff6 0x10bc405803c8007 0x3bdc11081671666) (w 0x279446e886b0f72 0xecc370836f1f0e 0x362445c85b11456 0xc4c9821b1ffe)) (q (w 0x1bc441487b30e7a 0x28945078a1d12f2 0xa423b802f1ff6 0x366c00086df0002) (w 0xe0008c5b0002 0x7d40ac80df00f5 0x13842cf403187d6 0x2c7c33d810b0b06)))))))) (q (q (q (q (q (q (q (w 0x2bf43328f951b12 0x2d2403c87f308ee 0x41f288270f92 0xee6258000806b) (w 0x18246ba803110d5 0x143c3f98c8f0b62 0x209c3e48b49089a 0x1ae4000800307ca)) (q (w 0x32dc38e88b911ba 0x264c01d8a2b000a 0xb4457e802f141e 0x11dc1f28825102a) (w 0x1600080030cca 0x16002802f1449 0x86c23583391291 0x19941f28829000a))) (q (q (w 0x3d42001c0010006 0xa002c0010216 0x46cd80010dbe 0x3452001c00118b6) (w 0x1b840004031802a 0xc00a89e30077 0xc4001403d8002 0x53c46240318002)) (q (w 0xa0481f84d90c56 0x1bfc4ec88a90ba6 0xfe0e58001002a 0xfa021c8991141) (w 0xc00a85810dc2 0x209440a82d11c06 0xc456c865f08ee 0x2c7c2c88d8920e2)))) (q (q (q (w 0x46ee88270fe6 0xfb4493403f807a 0xdbc27c8981024a 0x380c00a89d91196) (w 0x3774412881505a2 0x1b84000865f08ee 0x401e8003007e 0xe34008403f8062)) (q (w 0x46457898710c2 0x17cc3159007085d 0x3bdc81f88991986 0x16041ff80110086) (w 0x2b6423b8003002a 0x86c0188001007a 0x2342008c03f0432 0x80c00888c31132))) (q (q (w 0xc018803f0436 0x400180151286 0xc668a80008023 0x121c20d86ad16f5) (w 0x2bf42d885b30aaa 0x205416888290eba 0x19945a38477104a 0xf9441387c900f2)) (q (w 0x401c405403d8002 0xf41b2858f0aa2 0x278c61d803107fe 0x160401a84b514d2) (w 0x1fcc0028003002a 0x11dc412881505a2 0x1e43328c290872 0x441f288270f92))))) (q (q (q (q (w 0x3aec2fb40058002 0x207c0018015000a 0x4008866507ca 0x1401d89de800b) (w 0x1b7c0008003002a 0xc00a8dc30002 0xc00a8b6f0002 0x411400040038002)) (q (w 0x41648ddc800b 0x227c1b388948023 0x202c72d8c188063 0xa44bc8ded1406) (w 0x283c45c823d0b52 0x207c23b8011005e 0xd62b680011bba 0x13b430b85df108d))) (q (q (w 0x440188c1f0b52 0xecc7c3856d06de 0x46ee88290f66 0xd45d5871f0052) (w 0x1400180010d72 0x3aec0178a028023 0x46ee881f0cbe 0x28e2002c0050022)) (q (w 0x4b43c384af1d8a 0x1436e8a1c8023 0x1b7c00040058002 0x278a002c0050063) (w 0xf60008035802a 0x415c4c083f300b1 0x1cf42f28001002a 0x401e8ddd1052)))) (q (q (q (w 0x53a01fc0050006 0x4a40a982ef015e 0xa44b38ef71666 0x2604072885b062a) (w 0x4042f28015161e 0x481f85a9044a 0x2c3c50489d68087 0x5401f86cd0086)) (q (w 0xfe00180050002 0x276c1b780451301 0x10e000801513b2 0x2ed41ab827311a9) (w 0x1c6417d8327037a 0x260442d83ed0022 0x22a40928a63026e 0x13540b7820103fe))) (q (q (w 0x10c03c8f9502ca 0x1e043ae865f10fe 0x276c6ee88290e7a 0x400a88cb1332) (w 0x116c2808c668023 0x3fdc3de87c1004a 0xf840b88049008e 0x1cf43c0875d0cbe)) (q (w 0x209c3e4881f147e 0x20a40868079020a 0x318a012c0011bba 0x216c18a80b70056) (w 0x12dc55d802503fe 0xfb4019894b1566 0x40423b8719047a 0x10c01489670b52)))))) (q (q (q (q (q (w 0xfc46580110d9a 0x266400189d9007a 0x4002801513b6 0x26041d98472804b) (w 0x440868043004a 0xc01e803f1196 0x1400a899913b6 0xe00086df0002)) (q (w 0xa002ca3f0025 0x2522001c0010dc2 0x250c0018001002a 0x2dba001c0030002) (w 0x40178893002a 0x5462d40038006 0x4e00080119106 0x9610c85110059))) (q (q (w 0x25e2015c62513c9 0xa92016c967002a 0xe3426e82af0cfa 0xce140866906be) (w 0x278c00080151455 0x283c00a89d8807b 0xf6017803c807f 0xf201ac0351455)) (q (w 0x2a1a021c0010dc2 0x11dc57e86651a1e 0x1e045c6875d00f2 0x20a439e825f175a) (w 0x952022c00107ca 0x5446e40478e36 0x544c040499196 0xcc4f2404b9326)))) (q (q (q (w 0x1d40124033a03a 0xb2012c8270fe6 0x402580330dc6 0x280c12f81968067) (w 0xac00a8a1d004a 0x1e0403c86650d6a 0x207c51f88290e7a 0x13e000803307ca)) (q (w 0x1352023c0470005 0x22e2028c0010216 0x11c46e80510176 0xcc02789f50e36) (w 0x1ad4025802b002a 0xbc01f80430006 0x6c43540338002 0x1bc41aa8025094a))) (q (q (w 0xdc4df80851dee 0x11dc00a81591172 0x6c66e89e48037 0x2b64014802d0502) (w 0x6e000803f0cd2 0x964ea801513e9 0xb200dc0010036 0x1dbc4f2802906ce)) (q (w 0x6e000803f0036 0x276c4cc83070739 0xe72023c0010d6a 0x544de8a1d137e) (w 0x11dc00d8049008e 0x280a00dc0010d6a 0x544fa821b008a 0xb41b380010052))))) (q (q (q (q (w 0x4024801b0052 0x11e49489d6808b 0xf9440f83b3008a 0x10c01980030036) (w 0x70a022c001005e 0x28fc17b80450402 0xf94414881f0eba 0x101c1d9801b15fa)) (q (w 0x400184770066 0x4370802f0086 0x6e2b68c7c8007 0xce4ed80151439) (w 0x1164cc80151379 0x4400086df0005 0xe00086e10002 0x119a008d0a90099))) (q (q (w 0x275a026ce8504ee 0x2892027ca03002a 0x22028c9df002a 0x340c2f785e9017e) (w 0xe681f803880ab 0x402bc0151d55 0x74c0498c7080b3 0x82a02dccc50ade)) (q (w 0x545cd405d80e6 0x1f8c31d85e280bf 0x19ac02a40658af2 0x270400a89d280ab) (w 0x22e400a88a880cf 0xeb45f289d680d3 0x42037c81f147e 0x2792008c38d0502)))) (q (q (q (w 0xa401680111132 0x19c01f804b0023 0x1c6000802f0006 0x10dc7d4806f1891) (w 0x277c02786530de2 0x12402a89e500da 0xa401680430766 0xcc01f806700e2)) (q (w 0x156000802f0006 0x8a02dc01500b5 0x25043f9828b1856 0x2e9c40f8827147e) (w 0x239434086530de2 0x279403689df009e 0xa4016805500b6 0x19c03883b30436))) (q (q (w 0x10c001803f0066 0x4370802f0002 0x192011c0010dbe 0x27544f287190462) (w 0x12c024806700be 0x38542ec800880ab 0x262d485791242 0x4001801100cd)) (q (w 0xfa008c0010096 0x401780110062 0x22008c0010dc2 0x3ec46586cd044a) (w 0x398402740098202 0x16a42bc85510f4a 0xbc033806900be 0xecc01180010006))))))) (q (q (q (q (q (q (w 0x40401d80430022 0xb8436140318216 0x1442d489e51242 0xbc033806900be) (w 0x8c00180010062 0xc608581010076 0x401886dd0049 0x1a018c03b0046)) (q (w 0xd0c36188490b42 0x2e9c007885a800f 0x434086530912 0x13c2bc80fb0766) (w 0x44021800f8cd6 0x8c01280fb13be 0x4001802f00ce 0x1c02dc94f0076))) (q (q (w 0x3ec4f280490bca 0xc0338023004a 0x19601d802f0002 0x315c013844305c1) (w 0xd0c2988849000e 0x16c003c57901f6 0x27940328249005a 0x94001806701f6)) (q (w 0x4011803b005e 0x277a013c011041a 0x35540168007001e 0xecc01c88cb0402) (w 0x253c07d89e50002 0x9c034800101f6 0xc40178067004a 0xc01180110076)))) (q (q (q (w 0x19a003c0430002 0x4001802f0012 0x46de804e8013 0x10c02f802b0766) (w 0x4001802f000e 0x1524378400f8bf2 0x2402a80010cc2 0x17e4001802f0086)) (q (w 0x260038001001e 0x461d982011865 0x914454805d10b5 0x3ec4f2800b047a) (w 0x1ecc3ae80110096 0x198400486f11052 0x19c0038043001e 0x260008003005e))) (q (q (w 0x10dc01482db17cd 0x1ecc1d9821b1d8e 0x1cf4197881f147e 0x432d86f11052) (w 0x364625400b84be 0x13c005802b002a 0x12456c80690066 0x2e00080670002)) (q (w 0x1f446418a39167d 0x1a24302860b0b82 0xe544948e790de6 0x209c3ae87f31a1e) (w 0x196c3788829103e 0x40228033009e 0x10fa005c00b0406 0x484002810d0982))))) (q (q (q (q (w 0xc143408ac11d0e 0x20a43c0899704be 0x209440a881f0ff2 0x13c00086610de2) (w 0x94000800b0066 0x10c00080030012 0x4370802f000e 0xecc60c40038026)) (q (w 0x43708002800b 0x5d456886728007 0x29ec1c389df1bce 0xe4423b809b2032) (w 0xc1c4e040078502 0x2600180010faa 0xc004857d000d 0x3ec326400b8c82))) (q (q (w 0x2c007c9e913b2 0x40644eb400b8002 0x1ad40018ac517da 0x2e00580010ca6) (w 0x460058ce30001 0x24c421a87e51d69 0x339c681874f00d6 0xc04d8001002a)) (q (w 0x29b432081570022 0x277a008c00308ee 0xcaa008c011002e 0x3c00880010016) (w 0x26c026400b8002 0xc5628c1313ae 0x432986b50c82 0x194c4fb400f8016)))) (q (q (q (w 0x2e00780010016 0x27640008c571899 0x312a007cd7913be 0x54008c0030faa) (w 0x3c02c800f0002 0x22a425c885a801f 0x35e40208391001a 0xecc3d58ba70872)) (q (w 0xc2bd8681000a 0x366e089d713c6 0x344c0853d0f6d 0xc6e0802f13ca) (w 0xa005c00f0016 0x4401f400d8faa 0x2c0178001002a 0x4fc04182b28017))) (q (q (w 0xa040dc8061006e 0x3e33480030722 0x2e00086e10015 0x464b382111195) (w 0x4480c895b1989 0xad4002829c8023 0xb41c88281000e 0x448288209009e)) (q (w 0x19ac04d80010766 0x24c2002c0030afa 0x118c673899b088e 0x144f1866b0136) (w 0x7402440058006 0x9441d989510506 0x144203800302c2 0xa6466740078002)))))) (q (q (q (q (q (w 0x284c2cf83b11cc6 0x44c304860b0b6e 0x1c7e588cb0412 0x13c0b0825113ca) (w 0x143c14080030722 0x20a43d9800f00a2 0x209c3f9881f0ff2 0x243ea80010de2)) (q (w 0x14017802d00ce 0x2c31380030002 0x1b8c00086e10c5a 0x344f240058002) (w 0xec016804b1132 0x1b7400280010052 0x44a780058002 0x26486811a800f))) (q (q (w 0x40028057000d 0x400a8c4a800b 0x3ad4825819a800f 0x3db42fa87e50b16) (w 0x3bdc31582468017 0x42145818de506f2 0x5340b0821f0302 0x2c0518066801b)) (q (w 0x9442b38de5006a 0xc0a6800502c2 0x12410483790c4e 0x400a89f50aa6) (w 0x16c46c380348017 0x7a007c5531eda 0x53400080151d82 0x2e00580118006)))) (q (q (q (w 0x12c005800d0005 0x1c01780010aa6 0xc00780008017 0x27d40058069042a) (w 0x42a9804b002a 0x1c0088007005e 0x272005c0030ae2 0x6c5f58fa50042)) (q (w 0x16a40208b031bca 0x15d40c0800501f6 0xc0a68003046e 0x1c1b3800b000e) (w 0x36001811d0016 0x1eac55188a5009d 0x1a41d880051ce2 0x2dfa007c0010aa6))) (q (q (w 0xe2c49482730ef2 0x412c0d383a3009e 0x18c03e8089085e 0x14574818100ce) (w 0x5340ef80010aa6 0x4400182410aea 0x1b8c4bc800f10d6 0x542a980690762)) (q (w 0xd400185750002 0x2c0008553005e 0x14c00f400d801a 0x15d41488a530306) (w 0x3411581470792 0xd9c00280030016 0x5465f800b001a 0x1084189400b8002))))) (q (q (q (q (w 0x140018091085e 0x15dc4848e8b0296 0x534005838f06f2 0x612006c0070006) (w 0x1f9400f908d17d6 0x3db44848de51c9a 0x540a6838f0ae2 0x2c0038003001a)) (q (w 0x13c400f400d8002 0x3412185750306 0x1c0a6800b071e 0x2c1c787510006) (w 0x3454003c003000e 0x11c40f400b8002 0x1c00080050de2 0x1f3a006c03d0766))) (q (q (w 0x8d41c7857d0a4a 0x189435c400f823a 0x4003800d0023 0xc842c781e68027) (w 0x5fc6f380090236 0x1c7439a83ed1dc2 0xe3c08e86b502d2 0x143c00086f1046a)) (q (w 0x3704005800f1382 0x275a004c003000e 0x2442d833b1a56 0x1bc42878825102a) (w 0x344c0800f1382 0xf40058001000a 0xc0038dc11152 0x40c00240098026)))) (q (q (w 0x10421c89d70766 0x5544c088a9007a 0xc00580090bf2 0x440004003800e) (w 0x265c4eb4009800e 0x1c002800d0012 0x1b8401e8003077a 0x1c2fb40038002)) (w 0x1400080030cb6 0x32 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h44 h59 h64 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2530986 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z783,(R (R Z4146 u114 114) u126 126),Z783,Z783⟩,Z1599,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z174,Z3928,Z174,Z174⟩,Z971,(R Z1840 u44 44),Z2764⟩,⟨⟨Z459,Z4000,Z459,Z459⟩,(R u21 Z1133 21),Z2017,Z3231⟩,⟨⟨Z613,Z4069,Z613,Z613⟩,Z1384,(R Z2274 u124 124),Z3515⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z805,(R Z4162 u124 124),Z805,Z805⟩,Z1651,Z2554⟩,⟨⟨Z192,Z3946,Z192,Z192⟩,Z1020,(R u37 (R Z1888 u5 5) 37),Z2832⟩,⟨⟨(R u106 Z503 106),(R Z4017 u90 90),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1182,Z2046,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z657,(R Z4087 u114 114),Z657,Z657⟩,(R u85 Z1481 85),(R u106 Z2356 106),Z3579⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,Z821,(R Z1737 u42 42),Z2647⟩,⟨⟨Z293,Z3965,Z293,Z293⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R Z2883 u64 64)⟩,⟨⟨Z542,(R Z4034 u90 90),Z542,Z542⟩,Z1205,Z2063,Z3351⟩,⟨⟨Z719,Z4104,Z719,Z719⟩,Z1540,Z2391,Z3651⟩⟩,⟨⟨⟨Z139,Z3911,Z139,Z139⟩,Z901,Z1798,Z2665⟩,⟨⟨Z375,Z3982,Z375,Z375⟩,(R u21 Z1084 21),(R u37 Z1969 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z565,Z4051,Z565,Z565⟩,Z1227,Z2214,Z3446⟩,⟨⟨Z754,(R Z4130 u124 124),Z754,Z754⟩,Z1579,Z2416,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,Z4150,Z787,Z787⟩,(R Z1627 u28 28),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z178,Z3933,Z178,Z178⟩,Z983,Z1845,Z2770⟩,⟨⟨Z470,Z4004,Z470,Z470⟩,(R u21 Z1145 21),Z2023,Z3257⟩,⟨⟨Z617,Z4073,Z617,Z617⟩,(R Z1392 u123 123),(R u101 Z2311 101),Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z809,(R Z4166 u124 124),Z809,Z809⟩,Z1656,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z262,Z3951,Z262,Z262⟩,Z1033,(R u101 Z1892 101),Z2840⟩,⟨⟨Z515,Z4021,Z515,Z515⟩,Z1190,Z2050,Z3319⟩,⟨⟨(R Z669 u69 69),Z4091,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1501,(R u106 Z2368 106),Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,Z825,(R u106 Z1756 106),Z2651⟩,⟨⟨Z318,Z3969,Z318,Z318⟩,(R u85 Z1065 85),(R u101 Z1932 101),Z2893⟩,⟨⟨Z546,(R Z4038 u90 90),Z546,Z546⟩,Z1215,(R u106 Z2158 106),Z3395⟩,⟨⟨Z723,Z4108,Z723,Z723⟩,(R (R Z1552 u90 90) u126 126),Z2398,Z3658⟩⟩,⟨⟨⟨Z150,(R Z3916 u126 126),Z150,Z150⟩,Z921,Z1808,Z2680⟩,⟨⟨Z400,Z3986,Z400,Z400⟩,(R u85 Z1105 85),(R u101 Z1985 101),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R Z586 u28 28),Z4056,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1231,(R Z2221 u123 123),Z3462⟩,⟨⟨Z765,Z4134,Z765,Z765⟩,Z1584,Z2421,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z791,Z4154,Z791,Z791⟩,(R (R Z1631 u28 28) u64 64),Z2477⟩,⟨⟨Z182,(R Z3938 u126 126),Z182,Z182⟩,Z989,Z1866,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z481 u42 42),Z4009,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1159 85),Z2029,(R Z3262 u123 123)⟩,⟨⟨(R Z643 u5 5),(R Z4077 u126 126),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1428,Z2332,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,Z813,(R u37 (R u1 Z1666 1) 37),Z2627⟩,⟨⟨Z285,Z3956,Z285,Z285⟩,Z1038,(R u101 Z1898 101),Z2855⟩,⟨⟨Z519,(R Z4026 u114 114),Z519,Z519⟩,Z1195,Z2054,Z3325⟩,⟨⟨Z688,Z4095,Z688,Z688⟩,Z1512,Z2382,Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R u1 Z836 1) 21),Z1771,Z2657⟩,⟨⟨Z334,Z3974,Z334,Z334⟩,(R u85 Z1073 85),(R u101 Z1937 101),Z2906⟩,⟨⟨Z551,(R Z4043 u90 90),Z551,Z551⟩,Z1219,(R u106 (R Z2165 u105 105) 106),Z3427⟩,⟨⟨Z743,(R Z4112 u126 126),Z743,Z743⟩,Z1557,Z2402,Z3665⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,(R (R Z934 u90 90) u114 114),Z1814,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z404,Z3990,Z404,Z404⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4060,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u106 Z2253 106),Z3495⟩,⟨⟨Z774,(R Z4138 u124 124),Z774,Z774⟩,Z1588,Z2427,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z795,(R Z4158 u126 126),Z795,Z795⟩,Z1642,Z2485⟩,⟨⟨Z186,Z3942,Z186,Z186⟩,(R Z1014 u28 28),Z1870,Z2812⟩,⟨⟨(R u106 Z492 106),(R Z4013 u126 126),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1169 85),Z2042,Z3300⟩,⟨⟨Z650,Z4083,Z650,Z650⟩,(R (R Z1444 u90 90) u124 124),Z2345,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,Z817,Z1712,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z289,Z3960,Z289,Z289⟩,(R u21 Z1044 21),(R u37 Z1906 37),Z2875⟩,⟨⟨Z530,Z4030,Z530,Z530⟩,Z1200,Z2058,Z3334⟩,⟨⟨Z700,(R Z4099 u126 126),Z700,Z700⟩,Z1516,Z2387,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3906,(R u65 Z127 65),(R u65 Z127 65)⟩,Z883,Z1788,Z2661⟩,⟨⟨Z353,(R Z3978 u124 124),Z353,Z353⟩,(R u21 Z1078 21),Z1958,Z2910⟩,⟨⟨Z557,(R (R Z4047 u90 90) u124 124),Z557,Z557⟩,Z1223,(R (R Z2192 u41 41) u44 44),Z3436⟩,⟨⟨Z748,Z4126,Z748,Z748⟩,Z1561,Z2412,Z3689⟩⟩,⟨⟨⟨Z161,Z3924,Z161,Z161⟩,Z962,Z1825,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z411 1),Z3994,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1128,(R u101 Z2000 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z603,Z4064,Z603,Z603⟩,Z1341,(R u106 Z2260 106),Z3509⟩,⟨⟨Z779,(R Z4142 u114 114),Z779,Z779⟩,Z1595,Z2435,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z784,(R Z4147 u114 114),Z784,Z784⟩,Z1600,(R Z2457 u44 44)⟩,⟨⟨Z175,Z3930,Z175,Z175⟩,Z972,(R Z1842 u44 44),Z2766⟩,⟨⟨Z460,(R Z4001 u114 114),Z460,Z460⟩,(R u21 Z1141 21),Z2019,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z614,Z4070,Z614,Z614⟩,(R (R Z1389 u89 89) u123 123),(R u37 Z2278 37),Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z806,(R Z4163 u126 126),Z806,Z806⟩,Z1653,Z2560⟩,⟨⟨Z193,Z3947,Z193,Z193⟩,Z1022,(R u101 Z1889 101),Z2837⟩,⟨⟨(R Z506 u90 90),Z4018,(R Z506 u90 90),(R Z506 u90 90)⟩,Z1187,Z2047,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z660,(R Z4088 u114 114),Z660,Z660⟩,(R u85 Z1487 85),Z2359,Z3608⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,Z822,(R u106 Z1749 106),Z2648⟩,⟨⟨(R Z298 u69 69),Z3966,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1061 85),(R u37 Z1911 37),(R Z2884 u64 64)⟩,⟨⟨Z543,(R Z4035 u90 90),Z543,Z543⟩,Z1206,(R u106 Z2154 106),Z3375⟩,⟨⟨Z720,Z4105,Z720,Z720⟩,(R (R Z1548 u90 90) u126 126),Z2392,Z3653⟩⟩,⟨⟨⟨Z141,Z3913,Z141,Z141⟩,Z903,Z1799,Z2666⟩,⟨⟨Z378,(R Z3983 u90 90),Z378,Z378⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z566,Z4052,Z566,Z566⟩,Z1228,(R (R Z2217 u105 105) u123 123),Z3456⟩,⟨⟨Z760,(R Z4131 u126 126),Z760,Z760⟩,Z1580,Z2417,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,(R Z4151 u124 124),Z788,Z788⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z179,Z3935,Z179,Z179⟩,Z984,Z1848,Z2771⟩,⟨⟨Z471,Z4006,Z471,Z471⟩,(R u85 Z1156 85),Z2025,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z618,Z4074,Z618,Z618⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z2317 101),Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z810,(R Z4167 u126 126),Z810,Z810⟩,Z1657,(R Z2567 u58 58)⟩,⟨⟨(R Z270 u5 5),Z3952,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1035,(R u101 Z1894 101),Z2841⟩,⟨⟨Z516,Z4022,Z516,Z516⟩,Z1191,Z2051,Z3321⟩,⟨⟨(R Z670 u69 69),Z4092,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1504,Z2370,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3899,(R u1 Z104 1),(R u1 Z104 1)⟩,Z827,(R Z1761 u114 114),Z2652⟩,⟨⟨(R Z323 u5 5),Z3971,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1066 85),(R u101 Z1933 101),Z2894⟩,⟨⟨Z547,(R Z4040 u90 90),Z547,Z547⟩,Z1216,(R u122 (R u106 Z2159 106) 122),Z3399⟩,⟨⟨Z724,Z4109,Z724,Z724⟩,Z1553,Z2399,Z3660⟩⟩,⟨⟨⟨Z151,Z3917,Z151,Z151⟩,(R (R Z931 u90 90) u114 114),Z1809,Z2683⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z587 u44 44),(R Z4057 u114 114),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1305,(R (R Z2222 u105 105) u123 123),Z3467⟩,⟨⟨Z768,Z4135,Z768,Z768⟩,Z1585,Z2424,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z792,Z4155,Z792,Z792⟩,(R (R Z1632 u28 28) u64 64),Z2482⟩,⟨⟨Z183,Z3939,Z183,Z183⟩,Z995,Z1867,(R Z2803 u126 126)⟩,⟨⟨(R Z484 u42 42),Z4010,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1166 85),Z2030,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z645,Z4078,Z645,Z645⟩,Z1437,Z2333,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,Z814,(R u37 (R u1 Z1672 1) 37),Z2630⟩,⟨⟨Z286,Z3957,Z286,Z286⟩,Z1039,(R u101 Z1901 101),Z2858⟩,⟨⟨Z520,Z4027,Z520,Z520⟩,Z1196,Z2055,Z3327⟩,⟨⟨Z694,Z4096,Z694,Z694⟩,Z1513,Z2383,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R u1 Z842 1) 21),Z1773,Z2658⟩,⟨⟨Z335,Z3975,Z335,Z335⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),Z2907⟩,⟨⟨Z554,(R Z4044 u90 90),Z554,Z554⟩,Z1220,Z2170,Z3432⟩,⟨⟨Z745,Z4113,Z745,Z745⟩,Z1558,Z2408,Z3666⟩⟩,⟨⟨⟨Z158,Z3921,Z158,Z158⟩,Z936,Z1815,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z405,Z3991,Z405,Z405⟩,(R u85 Z1110 85),(R u101 Z1996 101),Z3178⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4061,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2254,Z3500⟩,⟨⟨Z775,(R Z4139 u126 126),Z775,Z775⟩,Z1589,Z2428,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,(R Z4159 u126 126),Z796,Z796⟩,Z1643,Z2486⟩,⟨⟨Z187,Z3943,Z187,Z187⟩,(R Z1015 u28 28),(R u37 Z1873 37),Z2813⟩,⟨⟨Z496,(R Z4014 u126 126),Z496,Z496⟩,(R u85 Z1170 85),Z2043,Z3310⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,(R (R Z1446 u90 90) u124 124),Z2349,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,Z818,Z1724,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z290,Z3962,Z290,Z290⟩,(R u21 Z1046 21),(R u37 Z1907 37),Z2878⟩,⟨⟨Z538,(R Z4031 u124 124),Z538,Z538⟩,Z1201,Z2059,Z3337⟩,⟨⟨Z705,(R Z4100 u126 126),Z705,Z705⟩,Z1518,Z2388,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,Z894,Z1791,Z2662⟩,⟨⟨Z369,(R Z3979 u126 126),Z369,Z369⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z2911⟩,⟨⟨Z558,(R (R Z4048 u90 90) u126 126),Z558,Z558⟩,Z1224,Z2201,Z3437⟩,⟨⟨Z749,Z4127,Z749,Z749⟩,Z1562,Z2413,Z3696⟩⟩,⟨⟨⟨Z164,Z3925,Z164,Z164⟩,Z967,Z1831,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,Z2009,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z606,Z4065,Z606,Z606⟩,(R (R Z1362 u25 25) u28 28),(R u106 Z2262 106),Z3510⟩,⟨⟨Z780,(R Z4143 u114 114),Z780,Z780⟩,Z1596,Z2437,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z4148,Z785,Z785⟩,Z1603,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z176,Z3931,Z176,Z176⟩,Z980,(R Z1843 u44 44),Z2767⟩,⟨⟨Z462,(R Z4002 u114 114),Z462,Z462⟩,(R u21 Z1142 21),Z2020,Z3245⟩,⟨⟨Z615,(R Z4071 u114 114),Z615,Z615⟩,(R (R Z1390 u89 89) u123 123),(R (R Z2299 u41 41) u61 61),Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z807,Z4164,Z807,Z807⟩,Z1654,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z247,Z3948,Z247,Z247⟩,Z1029,(R u101 Z1890 101),Z2838⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,Z1188,Z2048,Z3317⟩,⟨⟨(R Z665 u69 69),Z4089,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1496 u89 89) u125 125),(R u106 Z2362 106),Z3610⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3896,(R u1 Z99 1),(R u1 Z99 1)⟩,Z823,Z1751,Z2649⟩,⟨⟨Z300,Z3967,Z300,Z300⟩,(R u85 Z1062 85),(R u37 Z1913 37),(R Z2885 u64 64)⟩,⟨⟨Z544,(R Z4036 u90 90),Z544,Z544⟩,Z1213,(R u122 (R u106 Z2155 106) 122),Z3380⟩,⟨⟨Z721,(R Z4106 u114 114),Z721,Z721⟩,(R (R Z1549 u90 90) u126 126),Z2394,Z3654⟩⟩,⟨⟨⟨Z146,Z3914,Z146,Z146⟩,Z904,Z1800,Z2667⟩,⟨⟨Z379,(R Z3984 u90 90),Z379,Z379⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z570,Z4053,Z570,Z570⟩,Z1229,(R (R Z2219 u105 105) u123 123),Z3458⟩,⟨⟨Z761,Z4132,Z761,Z761⟩,Z1582,Z2418,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z789,(R Z4152 u126 126),Z789,Z789⟩,(R (R Z1629 u28 28) u64 64),Z2470⟩,⟨⟨Z180,Z3936,Z180,Z180⟩,Z985,Z1857,Z2776⟩,⟨⟨Z473,Z4007,Z473,Z473⟩,(R u85 Z1157 85),Z2026,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z621,Z4075,Z621,Z621⟩,Z1425,(R (R Z2325 u105 105) u125 125),Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,Z811,Z1658,Z2594⟩,⟨⟨(R Z272 u5 5),(R Z3953 u114 114),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1036,(R u101 Z1895 101),Z2849⟩,⟨⟨Z517,Z4024,Z517,Z517⟩,Z1193,Z2052,Z3322⟩,⟨⟨Z671,Z4093,Z671,Z671⟩,Z1507,(R u106 Z2373 106),Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3900,(R u65 Z115 65),(R u65 Z115 65)⟩,Z828,Z1765,Z2655⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z2896⟩,⟨⟨Z548,(R Z4041 u90 90),Z548,Z548⟩,Z1217,(R u122 (R u106 Z2160 106) 122),Z3412⟩,⟨⟨Z735,Z4110,Z735,Z735⟩,Z1554,Z2400,Z3661⟩⟩,⟨⟨⟨Z152,Z3918,Z152,Z152⟩,(R Z932 u114 114),Z1811,Z2692⟩,⟨⟨Z402,Z3988,Z402,Z402⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4058,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1309 u25 25) u28 28),(R u106 Z2250 106),Z3488⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,Z1586,Z2425,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3829,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z793,(R Z4156 u124 124),Z793,Z793⟩,Z1636,Z2483⟩,⟨⟨Z184,Z3940,Z184,Z184⟩,(R Z1011 u28 28),Z1868,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z486,(R Z4011 u124 124),Z486,Z486⟩,(R u85 Z1167 85),Z2031,Z3298⟩,⟨⟨Z647,Z4079,Z647,Z647⟩,(R (R Z1442 u90 90) u124 124),Z2339,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,Z815,(R u101 (R u65 Z1692 65) 101),Z2639⟩,⟨⟨Z287,(R Z3958 u124 124),Z287,Z287⟩,Z1040,(R u101 (R Z1904 u69 69) 101),Z2859⟩,⟨⟨Z521,Z4028,Z521,Z521⟩,Z1197,Z2056,Z3328⟩,⟨⟨Z695,(R Z4097 u124 124),Z695,Z695⟩,Z1514,Z2385,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3904,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R u65 Z862 65) 85),Z1774,Z2659⟩,⟨⟨Z343,Z3976,Z343,Z343⟩,Z1076,(R u101 Z1941 101),Z2908⟩,⟨⟨Z555,(R Z4045 u90 90),Z555,Z555⟩,Z1221,Z2188,Z3433⟩,⟨⟨Z746,Z4124,Z746,Z746⟩,Z1559,Z2409,Z3668⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,Z941,Z1817,Z2700⟩,⟨⟨Z406,Z3992,Z406,Z406⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z592,(R Z4062 u124 124),Z592,Z592⟩,(R (R Z1313 u25 25) u58 58),Z2256,Z3501⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,Z1591,Z2432,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,Z4160,Z797,Z797⟩,Z1645,Z2487⟩,⟨⟨Z190,(R Z3944 u90 90),Z190,Z190⟩,Z1017,(R u37 Z1875 37),Z2814⟩,⟨⟨(R u106 Z498 106),Z4015,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1171 85),Z2044,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z654,Z4085,Z654,Z654⟩,Z1447,(R Z2351 u42 42),Z3570⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,Z819,Z1728,(R Z2645 u123 123)⟩,⟨⟨Z291,Z3963,Z291,Z291⟩,(R u21 Z1052 21),(R u37 Z1908 37),(R Z2880 u64 64)⟩,⟨⟨Z539,(R Z4032 u126 126),Z539,Z539⟩,Z1202,Z2060,Z3339⟩,⟨⟨Z707,Z4101,Z707,Z707⟩,Z1519,Z2389,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3909,(R u65 Z129 65),(R u65 Z129 65)⟩,Z897,Z1796,Z2663⟩,⟨⟨Z371,Z3980,Z371,Z371⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z559,(R Z4049 u90 90),Z559,Z559⟩,Z1225,Z2203,Z3439⟩,⟨⟨Z751,Z4128,Z751,Z751⟩,Z1563,Z2414,Z3716⟩⟩,⟨⟨⟨Z172,Z3926,Z172,Z172⟩,Z969,Z1837,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3998,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1130 21),Z2011,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z607,Z4066,Z607,Z607⟩,Z1372,(R u106 Z2264 106),Z3512⟩,⟨⟨Z781,(R Z4144 u114 114),Z781,Z781⟩,Z1597,Z2439,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z786,Z4149,Z786,Z786⟩,Z1606,(R Z2459 u64 64)⟩,⟨⟨Z177,(R Z3932 u114 114),Z177,Z177⟩,Z982,(R Z1844 u44 44),Z2768⟩,⟨⟨Z465,Z4003,Z465,Z465⟩,(R u21 Z1144 21),Z2022,Z3247⟩,⟨⟨Z616,Z4072,Z616,Z616⟩,(R (R Z1391 u89 89) u123 123),(R u101 Z2304 101),Z3521⟩⟩,⟨⟨⟨Z61,Z3863,Z61,Z61⟩,⟨Z808,(R (R Z4165 u124 124) u126 126),Z808,Z808⟩,Z1655,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z258,Z3949,Z258,Z258⟩,Z1030,(R u101 Z1891 101),Z2839⟩,⟨⟨Z513,Z4020,Z513,Z513⟩,Z1189,Z2049,Z3318⟩,⟨⟨(R Z668 u69 69),Z4090,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1500,(R u106 Z2366 106),Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3897,(R u1 Z102 1),(R u1 Z102 1)⟩,Z824,(R u106 Z1753 106),Z2650⟩,⟨⟨Z308,Z3968,Z308,Z308⟩,(R u85 Z1064 85),(R u37 Z1915 37),Z2887⟩,⟨⟨Z545,(R Z4037 u90 90),Z545,Z545⟩,Z1214,(R u122 (R u106 Z2157 106) 122),Z3382⟩,⟨⟨Z722,Z4107,Z722,Z722⟩,(R (R Z1551 u90 90) u126 126),Z2395,Z3656⟩⟩,⟨⟨⟨Z149,(R Z3915 u124 124),Z149,Z149⟩,Z906,Z1801,Z2679⟩,⟨⟨Z382,Z3985,Z382,Z382⟩,(R u85 Z1104 85),(R u37 Z1974 37),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,Z1230,(R (R Z2220 u105 105) u123 123),Z3460⟩,⟨⟨Z764,(R Z4133 u114 114),Z764,Z764⟩,Z1583,Z2420,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,Z4153,Z790,Z790⟩,(R Z1630 u64 64),Z2472⟩,⟨⟨Z181,(R Z3937 u124 124),Z181,Z181⟩,Z988,Z1865,Z2795⟩,⟨⟨Z476,Z4008,Z476,Z476⟩,(R u85 Z1158 85),Z2028,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z622,(R Z4076 u124 124),Z622,Z622⟩,Z1426,Z2329,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,Z812,Z1659,Z2626⟩,⟨⟨Z284,Z3954,Z284,Z284⟩,Z1037,(R u101 Z1896 101),Z2850⟩,⟨⟨Z518,Z4025,Z518,Z518⟩,Z1194,Z2053,Z3323⟩,⟨⟨Z678,Z4094,Z678,Z678⟩,Z1511,(R Z2379 u126 126),Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3901 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,Z830,Z1770,Z2656⟩,⟨⟨Z333,(R Z3973 u114 114),Z333,Z333⟩,(R u85 Z1069 85),(R u101 Z1935 101),Z2903⟩,⟨⟨Z550,(R (R Z4042 u90 90) u114 114),Z550,Z550⟩,Z1218,(R u106 Z2161 106),Z3417⟩,⟨⟨Z741,(R Z4111 u124 124),Z741,Z741⟩,Z1556,Z2401,Z3663⟩⟩,⟨⟨⟨Z155,Z3919,Z155,Z155⟩,(R (R Z933 u90 90) u114 114),Z1813,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z403,Z3989,Z403,Z403⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4059,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u106 Z2251 106),Z3491⟩,⟨⟨Z773,Z4137,Z773,Z773⟩,Z1587,Z2426,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z794,(R Z4157 u124 124),Z794,Z794⟩,Z1639,Z2484⟩,⟨⟨Z185,Z3941,Z185,Z185⟩,(R Z1013 u28 28),Z1869,Z2806⟩,⟨⟨(R u106 Z489 106),(R Z4012 u124 124),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1168 85),Z2034,Z3299⟩,⟨⟨Z648,Z4080,Z648,Z648⟩,(R (R Z1443 u90 90) u124 124),Z2343,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,Z816,(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z288,(R Z3959 u126 126),Z288,Z288⟩,Z1041,Z1905,Z2872⟩,⟨⟨Z522,Z4029,Z522,Z522⟩,Z1199,Z2057,Z3331⟩,⟨⟨Z697,(R Z4098 u124 124),Z697,Z697⟩,Z1515,Z2386,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3905,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R u65 Z868 65) 85),Z1775,Z2660⟩,⟨⟨(R Z352 u69 69),Z3977,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1077 21),Z1957,Z2909⟩,⟨⟨Z556,(R Z4046 u90 90),Z556,Z556⟩,Z1222,(R u59 Z2190 59),Z3434⟩,⟨⟨Z747,(R Z4125 u114 114),Z747,Z747⟩,Z1560,Z2411,Z3670⟩⟩,⟨⟨⟨Z160,(R Z3923 u90 90),Z160,Z160⟩,Z944,Z1818,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3993,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z593,(R Z4063 u126 126),Z593,Z593⟩,(R (R Z1314 u28 28) u58 58),Z2258,Z3506⟩,⟨⟨Z778,(R Z4141 u114 114),Z778,Z778⟩,Z1592,Z2434,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,Z4161,Z804,Z804⟩,Z1650,Z2553⟩,⟨⟨Z191,Z3945,Z191,Z191⟩,Z1018,(R u37 Z1879 37),Z2815⟩,⟨⟨(R u106 Z500 106),Z4016,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1180,Z2045,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z656,Z4086,Z656,Z656⟩,(R u21 Z1449 21),(R Z2354 u42 42),Z3572⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,Z820,(R Z1734 u42 42),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z292,(R Z3964 u90 90),Z292,Z292⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1909 37),(R Z2881 u64 64)⟩,⟨⟨Z541,Z4033,Z541,Z541⟩,Z1203,Z2062,Z3341⟩,⟨⟨Z718,Z4102,Z718,Z718⟩,Z1529,Z2390,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3910 u114 114),(R u65 Z130 65),(R u65 Z130 65)⟩,Z898,Z1797,Z2664⟩,⟨⟨Z372,Z3981,Z372,Z372⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z564,Z4050,Z564,Z564⟩,Z1226,Z2205,Z3445⟩,⟨⟨Z752,Z4129,Z752,Z752⟩,Z1570,Z2415,Z3718⟩⟩,⟨⟨⟨Z173,Z3927,Z173,Z173⟩,Z970,(R Z1839 u44 44),Z2753⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3999,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1131 21),Z2016,Z3211⟩,⟨⟨Z612,Z4067,Z612,Z612⟩,Z1373,Z2267,Z3514⟩,⟨⟨Z782,(R (R Z4145 u114 114) u124 124),Z782,Z782⟩,Z1598,Z2444,Z3782⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
