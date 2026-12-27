import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s1090499 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 138554169589866) (lf 17314136068) (lf 17314136068)) (lf 106115288719529) (lf 15504007331) (lf 3424553)) (node (lf 99516339658901) (lf 141300197744801) (lf 1630363545496281162) (lf 3482023)) (node (lf 11476983971) (lf 129206509461699) (lf 111225898279995991998988336) (lf 15435874311)) (node (lf 12819226791) (lf 53332287234073) (lf 1153061709118554302) (lf 117659958689846))) (node (node (lf 1613957) (lf 172627486801962) (lf 1892455) (lf 3522875)) (node (lf 7896026205551422750854) (lf 1613893) (lf 139104396091627) (lf 57349)) (node (lf 1324114369164140550) (lf 13893198023) (lf 2056403) (lf 15435874321)) (node (lf 12282405043) (lf 8389369941) (lf 141304359002337) (lf 131954281152576))) (node (node (lf 1417349) (lf 1564735) (lf 1071983720075411622) (lf 3391829)) (node (lf 7969822190145161576584) (lf 118211393151171) (lf 9298240007367613317292) (lf 688133)) (node (lf 89464347826474012186542088) (lf 8855446076609906966672) (lf 140754200363224) (lf 16644243480)) (node (lf 103915996881045) (lf 140202833862815) (lf 3162371) (lf 15435874388))) (node (node (lf 401425) (lf 1144019320927797406) (lf 132506789404873) (lf 3473761)) (node (lf 1318945) (lf 99135754527527676485861384) (lf 140203773485263) (lf 11274616839)) (node (lf 1400875) (lf 122609976533143) (lf 141304224653501) (lf 100067638165556)) (node (lf 828762948696850582) (lf 123710025179345) (lf 3211535) (lf 128657893703776)))) (node (node (node (node (lf 1335443) (lf 139654083887216) (lf 1335443) (lf 1335443)) (lf 106115288703145) (lf 128108474425541) (lf 3178801)) (node (lf 1252047979033059334) (lf 9445602264933595545760) (lf 138004616011979) (lf 3449251)) (node (lf 99517145063587) (lf 14832738507) (lf 141303419363565) (lf 16912449543)) (node (lf 1450033) (lf 136903762043033) (lf 70927023841393) (lf 128655075131446))) (node (node (lf 581639) (lf 8389140541) (lf 1612349146718330918) (lf 3506497)) (node (lf 48930482233367) (lf 125907840344261) (lf 139104127639757) (lf 139269)) (node (lf 127005875298467) (lf 16040714439) (lf 1728691) (lf 92369177608216)) (node (lf 12282388627) (lf 139103322218653) (lf 141304358969537) (lf 117661166649416))) (node (node (lf 918828892453732484) (lf 8523341879) (lf 57731273498665) (lf 3408215)) (node (lf 14832378013) (lf 7896134315035445444742) (lf 69826572574823) (lf 15301640197)) (node (lf 101716168335525) (lf 117661905731730) (lf 1153058409375531192) (lf 100066832859176)) (node (lf 846776247694688404) (lf 1144037465621381278) (lf 3252619) (lf 16912449620))) (node (node (lf 1450129) (lf 70922862567473) (lf 128108608430249) (lf 3375461)) (node (lf 88521357631641) (lf 128106595147913) (lf 9372026984762366017742) (lf 12214255623)) (node (lf 11611234469) (lf 999917878962077846) (lf 1153060609606779068) (lf 117659824472116)) (node (lf 31339772813353) (lf 123709890961569) (lf 3375385) (lf 139653010145376)))) (node (node (node (lf 1089541) (lf 136901614280857) (lf 130307766132901) (lf 3408183)) (node (lf 118209782161559) (lf 13624713411) (lf 9224444023324234301610) (lf 3416479)) (node (lf 125905692598437) (lf 15906513101) (lf 132507057856689) (lf 12214255633)) (node (lf 11216124835161333661712) (lf 1008925627905540248) (lf 70927023743041) (lf 139650191573046))) (node (node (lf 1630343) (lf 106115557138589) (lf 128108608643271) (lf 3227975)) (node (lf 84628054252200188107210760) (lf 1630279) (lf 132507057823917) (lf 11274616837)) (node (lf 8486322021408760414342) (lf 53331750395977) (lf 1024053) (lf 109961363914776)) (node (lf 103916265447603) (lf 1826911) (lf 141304224686305) (lf 128656283091016))) (node (node (lf 1695879) (lf 140200686117039) (lf 62129454227529) (lf 3539287)) (node (lf 990895282853224596) (lf 44535120453701) (lf 140203907735783) (lf 16107044869)) (node (lf 128104447402121) (lf 1761367) (lf 17114816747) (lf 117659019165736)) (node (lf 31339772698647) (lf 53332689952801) (lf 3482023) (lf 126458199326806))) (node (node (lf 14161191059) (lf 96718788228421268288241696) (lf 136904835899593) (lf 3457383)) (node (lf 7084274890716363292816) (lf 8560226109437932765320) (lf 9372026984762097385646) (lf 13422362631)) (node (lf 15906250925) (lf 48934106603593) (lf 1720445434923434078) (lf 128654940913716)) (node (lf 35737953542185) (lf 9445746397716005126304) (lf 3490073) (lf 16644866148)))) (node (node (node (lf 565253) (lf 7084382990303170461848) (lf 1062977070778040484) (lf 3522871)) (node (lf 118209782210711) (lf 14161600707) (lf 62129722712165) (lf 3441023)) (node (lf 8412490009117514285188) (lf 8707854109071898132676) (lf 9445818464107209818288) (lf 688145)) (node (lf 132504104607913) (lf 1810525) (lf 70926889394241) (lf 123158187999296))) (node (node (lf 7379454313395251101828) (lf 139100905971885) (lf 1071984270166999238) (lf 3457353)) (node (lf 119307817394325) (lf 127007083520195) (lf 139104127590573) (lf 12214902838)) (node (lf 57727649128487) (lf 132506252353741) (lf 141303956185305) (lf 125354526933016)) (node (lf 99517816152213) (lf 8523604055) (lf 141303956250817) (lf 139651399532616))) (node (node (lf 927837191354318982) (lf 864796144030826654) (lf 136904835916005) (lf 3490139)) (node (lf 12819095703) (lf 99135164195684672269221896) (lf 140203907735727) (lf 17046741118)) (node (lf 8560118009301034123428) (lf 1540279456911376406) (lf 141304224768237) (lf 128654135607336)) (node (lf 1396146674501730326) (lf 106389051217826615441096736) (lf 3178765) (lf 138552827412566))) (node (node (lf 1220629) (lf 106115691421881) (lf 136904835670185) (lf 3391851)) (node (lf 8265006124671490523280) (lf 1663051) (lf 62129722499121) (lf 14362001415)) (node (lf 11879702695) (lf 48934106505241) (lf 1720444884026638398) (lf 139650057355316)) (node (lf 106115288719541) (lf 15369789635) (lf 3227943) (lf 131956831289446))))) (node (node (node (node (node (lf 1204359) (lf 139653681234026) (lf 1204359) (lf 1204359)) (lf 136902151184567) (lf 1876069) (lf 3457321)) (node (lf 702645114753925252) (lf 106115557171377) (lf 1630363545496281130) (lf 3506545)) (node (lf 8338730055520019054755) (lf 113263389532354) (lf 111225898279995991730552880) (lf 15436144742)) (node (lf 16040452263) (lf 123709622509769) (lf 1153061709118423230) (lf 123157516910646))) (node (node (lf 1105927) (lf 1548349) (lf 61029942616103) (lf 3375425)) (node (lf 1253401) (lf 55531042054213) (lf 139104127639781) (lf 1105925)) (node (lf 100617059377319) (lf 14966972619) (lf 2056371) (lf 16107044881)) (node (lf 12148170915) (lf 53332555767885) (lf 141304359002305) (lf 138551351017536))) (node (node (lf 1417373) (lf 4362592311) (lf 1908841) (lf 3424597)) (node (lf 7969822190145161560200) (lf 127007486173379) (lf 1957999) (lf 1089620)) (node (lf 89464347826477860678582280) (lf 8855446076609906933904) (lf 140754200363192) (lf 138548666662936)) (node (lf 846777897163571364) (lf 140202699579599) (lf 3187075) (lf 15704342612))) (node (node (lf 663569) (lf 1581121) (lf 132506789404841) (lf 3490145)) (node (lf 53330676293657) (lf 119310502125765) (lf 140203773485231) (lf 11275395112)) (node (lf 7181017131) (lf 999917878962176198) (lf 139104127525053) (lf 105565196386356)) (node (lf 855785096552431766) (lf 141302345490641) (lf 3244303) (lf 131956428636256)))) (node (node (node (node (lf 1597587) (lf 16913465468) (lf 1597587) (lf 1597587)) (lf 106115288703129) (lf 128108474425509) (lf 3375413)) (node (lf 100615582834835) (lf 9445602264933327044768) (lf 9224444023324234498250) (lf 3187075)) (node (lf 125905424130211) (lf 15906480331) (lf 132507192107217) (lf 17046757502)) (node (lf 62125695672361) (lf 136904298930377) (lf 70927023841377) (lf 131953610063926))) (node (node (lf 1122439) (lf 8389107765) (lf 1612345848116068390) (lf 3522881)) (node (lf 48932092846103) (lf 918844288368394372) (lf 139104127639725) (lf 1187845)) (node (lf 127005875364007) (lf 16040845519) (lf 137454121795762) (lf 98966247473176)) (node (lf 819754100241744018) (lf 138553499295948) (lf 141304224751857) (lf 123158724870216))) (node (node (lf 18119524358) (lf 106115691372719) (lf 62129454243913) (lf 3424599)) (node (lf 12684861589) (lf 8486430125394151096454) (lf 69826438324327) (lf 15301910628)) (node (lf 128104447402149) (lf 6241820693) (lf 1153058409375531192) (lf 105564391079976)) (node (lf 846777897163456660) (lf 1843297) (lf 3285391) (lf 17046683732))) (node (node (lf 1712273) (lf 35737953509409) (lf 136905372803301) (lf 3359079)) (node (lf 106113677910173) (lf 119311039013061) (lf 9372026984762366017710) (lf 12214919222)) (node (lf 15906218155) (lf 999917328870719638) (lf 1139548160517701820) (lf 123157382692916)) (node (lf 35737953558569) (lf 123709622460577) (lf 3408153) (lf 126459138850916)))) (node (node (node (lf 73733) (lf 136902151184553) (lf 128108474179749) (lf 3424567)) (node (lf 100615985488019) (lf 14161584323) (lf 9224435015574619766954) (lf 3359103)) (node (lf 125906229469349) (lf 14832738501) (lf 9445818464107210014928) (lf 12215001142)) (node (lf 106114751783081) (lf 1117015867454455960) (lf 70927023611969) (lf 109964048269376))) (node (node (lf 40134926082057) (lf 139101174472885) (lf 131407277777095) (lf 3375433)) (node (lf 84628054252200188107194376) (lf 56630687899719) (lf 139104396091597) (lf 12080021509)) (node (lf 8486322024707362447494) (lf 62128917192781) (lf 827477) (lf 10201235480)) (node (lf 101716973740197) (lf 6510338135) (lf 141304224686273) (lf 131954818023496))) (node (node (lf 1433759) (lf 140200686117023) (lf 57731139051561) (lf 3359067)) (node (lf 10805829783) (lf 48933166964805) (lf 132507192058063) (lf 2031621)) (node (lf 101716705222821) (lf 52232775720983) (lf 139654890217706) (lf 123156577386536)) (node (lf 34638307581975) (lf 70925010329633) (lf 3514795) (lf 128657222615126))) (node (node (lf 12013723795) (lf 96718788228421268288176160) (lf 136904835899561) (lf 3506535)) (node (lf 8264866511433774596240) (lf 8560262138234951729288) (lf 1974385) (lf 13422878792)) (node (lf 12684992677) (lf 48934106603545) (lf 1720445434923434046) (lf 131953475846196)) (node (lf 35737953542169) (lf 9445746397715736690848) (lf 3522841) (lf 138553766936676)))) (node (node (node (lf 1122437) (lf 516157) (lf 1044961022799544484) (lf 3359035)) (node (lf 6715326495144419672198) (lf 15235342531) (lf 62129722712141) (lf 3473791)) (node (lf 1368103) (lf 14027448519) (lf 9445818464106941382832) (lf 14362001425)) (node (lf 7084346957107568115856) (lf 6510321749) (lf 70926084087873) (lf 125357211287616))) (node (node (lf 368645) (lf 139100905971869) (lf 1071984270166999206) (lf 3490121)) (node (lf 119307280490633) (lf 118211393167559) (lf 8855504637150434525356) (lf 12885426181)) (node (lf 89462576903014139050622984) (lf 132506252353737) (lf 141303956185273) (lf 126454038577176)) (node (lf 103916265447589) (lf 123710025162959) (lf 141303956119745) (lf 14362001492))) (node (node (lf 1187857) (lf 1144019871287656622) (lf 128108608659657) (lf 3375457)) (node (lf 14966579351) (lf 99135754491495030974873608) (lf 140203773485287) (lf 1187847)) (node (lf 8560118005452542083208) (lf 119311441748119) (lf 141304224768221) (lf 131952670539816)) (node (lf 11437260579666835849238) (lf 106390194929471084095537184) (lf 3195149) (lf 139652339056726))) (node (node (lf 46732801155093) (lf 106115691421873) (lf 8855486620552901755048) (lf 3375473)) (node (lf 11208532131) (lf 7181279307) (lf 62129454063665) (lf 15033171975)) (node (lf 12819243183) (lf 53332287332425) (lf 141304358887615) (lf 105565330604086)) (node (lf 101717107974313) (lf 15369789603) (lf 3260711) (lf 138553901154406))))) (node (node (node (node (node (lf 1335431) (lf 16644964464) (lf 1335431) (lf 1335431)) (lf 136901614297257) (lf 13134568226422339960868) (lf 3506473)) (node (lf 1237015) (lf 141300197728441) (lf 13355938164705535279146) (lf 3539313)) (node (lf 1351717) (lf 1679437) (lf 111225898279994892218925104) (lf 16107044871)) (node (lf 16040583343) (lf 136904298930391) (lf 1153061708313116862) (lf 125356540198966))) (node (node (lf 188423) (lf 4362575925) (lf 61029808136231) (lf 3408193)) (node (lf 13745439023113) (lf 125907571876035) (lf 130307900350669) (lf 1089543)) (node (lf 127005338443943) (lf 16040714443) (lf 1859795) (lf 2031633)) (node (lf 12148170899) (lf 68725987057749) (lf 141304358969585) (lf 139650862661696))) (node (node (lf 1679517) (lf 8523358271) (lf 62129454243941) (lf 3473749)) (node (lf 10805813397) (lf 127008023044291) (lf 62129856929895) (lf 14362001413)) (node (lf 89464347826477860678565896) (lf 14430134467) (lf 140754200232120) (lf 139648178307096)) (node (lf 846777897163571348) (lf 140202699579551) (lf 3195139) (lf 16107044948))) (node (node (lf 1187977) (lf 35738356162593) (lf 136904835915977) (lf 3514795)) (node (lf 1297071879269580816) (lf 119311039013063) (lf 140203773452495) (lf 12080021511)) (node (lf 95669055742114) (lf 999917878962176150) (lf 1153060609606910172) (lf 109963242962996)) (node (lf 855784546461073558) (lf 141302345490593) (lf 3227927) (lf 16644833376)))) (node (node (node (node (lf 1597603) (lf 17047683198) (lf 1597603) (lf 1597603)) (lf 136902151184565) (lf 125909316706469) (lf 3391797)) (node (lf 100615985504407) (lf 9445602263833815416992) (lf 9224444023324234498218) (lf 3219847)) (node (lf 125906229436579) (lf 14027432133) (lf 132507192074449) (lf 11274616849)) (node (lf 62126769446957) (lf 136904298930329) (lf 70927023841345) (lf 16644489270))) (node (node (lf 1237127) (lf 68723839311925) (lf 13208364209916567142438) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 1026932878448541828) (lf 139104396091621) (lf 1089553)) (node (lf 6715398561535624495238) (lf 8781650092566125297862) (lf 1024101) (lf 100065759117336)) (node (lf 1482805) (lf 123160135041180) (lf 141304224751841) (lf 125357748158536))) (node (node (lf 1302663) (lf 106115691372703) (lf 62129454243881) (lf 3473751)) (node (lf 14832345237) (lf 8486466157489704943750) (lf 132507192090855) (lf 15435874309)) (node (lf 97318121824393) (lf 5704818709) (lf 17114833147) (lf 109962437656616)) (node (lf 1499191) (lf 70925010329693) (lf 3416479) (lf 123159664394326))) (node (node (lf 10134659219) (lf 70922862469153) (lf 132506789388489) (lf 3408231)) (node (lf 123705863954589) (lf 119310502109321) (lf 8855513644349823500462) (lf 12885426183)) (node (lf 11879686309) (lf 1777753) (lf 1153060608667254972) (lf 125356405981236)) (node (lf 35737953558553) (lf 9445746397716005191888) (lf 3424537) (lf 128658162139236)))) (node (node (node (lf 172037) (lf 136902151184537) (lf 130307497435301) (lf 3473719)) (node (lf 118208171532435) (lf 15235326147) (lf 9224444022773874507946) (lf 3383707)) (node (lf 125906229502117) (lf 15906480325) (lf 9445818464107210014896) (lf 12885426193)) (node (lf 106114751766697) (lf 761931) (lf 70926889525345) (lf 12885590080))) (node (node (lf 6198790635083801870468) (lf 139101174472877) (lf 131407277777063) (lf 3408201)) (node (lf 119307280507029) (lf 1468229559387742214) (lf 139104396091565) (lf 12080685108)) (node (lf 8486322024707295297670) (lf 62128917192777) (lf 827445) (lf 117657945423896)) (node (lf 103915996995749) (lf 8523620447) (lf 141304224555201) (lf 16644636744))) (node (node (lf 1695903) (lf 140200551833775) (lf 62129453998121) (lf 3391835)) (node (lf 12819112095) (lf 40136939708425) (lf 132507192058031) (lf 16912449541)) (node (lf 128104984289445) (lf 1540282755513507910) (lf 2072701) (lf 125355600674856)) (node (lf 1396149973103861798) (lf 70925010313297) (lf 3547567) (lf 131955757547606))) (node (node (lf 14161207443) (lf 96718788228421268019740704) (lf 136905372803273) (lf 3539303)) (node (lf 8265006124671624773776) (lf 8560262142083443769480) (lf 62129856946257) (lf 688135)) (node (lf 15906218149) (lf 53332287348809) (lf 1720445434923302974) (lf 16644472884)) (node (lf 31339638497305) (lf 15504023779) (lf 3178785) (lf 139653278580836)))) (node (node (node (lf 1220741) (lf 499755) (lf 1062975421309026468) (lf 3391803)) (node (lf 7895918115861830975622) (lf 14161633475) (lf 62129722712109) (lf 3506559)) (node (lf 56628540153895) (lf 14966989007) (lf 9445818463007429755056) (lf 15033171985)) (node (lf 8855234388183685070992) (lf 6510321741) (lf 141304359002361) (lf 126456722931776))) (node (node (lf 630789) (lf 864795044384964764) (lf 1044962122311188646) (lf 3178833)) (node (lf 119309428007061) (lf 127007486189767) (lf 9298240007368015970476) (lf 12885991488)) (node (lf 89464347826477860678582308) (lf 8265082710607389065360) (lf 141303956054201) (lf 128653061865496)) (node (lf 103916265447573) (lf 140202833862871) (lf 141303419248833) (lf 15033172052))) (node (node (lf 139273) (lf 1144019871287656606) (lf 128108608659625) (lf 3408225)) (node (lf 14966841503) (lf 99135754527523827993837576) (lf 131407411994831) (lf 1105937)) (node (lf 8560118009301034123400) (lf 122610110881991) (lf 141304224768189) (lf 138549740404776)) (node (lf 855785096552530086) (lf 106390194929471083827036192) (lf 3244301) (lf 125359358771296))) (node (node (lf 99516071190675) (lf 141300197744829) (lf 1925227) (lf 3408241)) (node (lf 11476967587) (lf 113813212455107) (lf 111225898279995991999184976) (lf 15301640199)) (node (lf 16040468655) (lf 53332287332377) (lf 141304358756543) (lf 109963377180726)) (node (lf 101717107974297) (lf 15772475619) (lf 3375401) (lf 139653412798566))))) (node (node (node (node (node (lf 1597575) (lf 138554572243056) (lf 1597575) (lf 1597575)) (lf 136901614297241) (lf 130307766132963) (lf 3522857)) (node (lf 47832447000599) (lf 7121298999747529801888) (lf 131407546245323) (lf 3252619)) (node (lf 10773348927599370608644) (lf 13758980293) (lf 132507192107241) (lf 2031623)) (node (lf 8781505959783715651750) (lf 136903762043081) (lf 2105473) (lf 126456051843126))) (node (node (lf 319495) (lf 4362575917) (lf 1612349146718330950) (lf 3440961)) (node (lf 31338296188951) (lf 125907840311491) (lf 130307900350637) (lf 1106053)) (node (lf 127005875314855) (lf 14966972615) (lf 1859763) (lf 16912449553)) (node (lf 12282388643) (lf 139103322218701) (lf 141304358969569) (lf 13422461000))) (node (node (lf 1679533) (lf 69823350956087) (lf 57731273498697) (lf 3359063)) (node (lf 12684894365) (lf 127008023109831) (lf 69826572574827) (lf 15033171973)) (node (lf 97318121824421) (lf 14430134419) (lf 136904768684216) (lf 98967321215016)) (node (lf 828761849185206420) (lf 1008928926440472734) (lf 3219847) (lf 2031700))) (node (node (lf 1319057) (lf 35738221944865) (lf 136904835915945) (lf 3539297)) (node (lf 1297089473536073744) (lf 128107132035271) (lf 140203773452463) (lf 12080701492)) (node (lf 128654538801323) (lf 972895731106496662) (lf 1153060609606910140) (lf 12080283700)) (node (lf 1515577) (lf 123709890961617) (lf 3277079) (lf 138553498501216)))) (node (node (node (node (lf 873787397950718084) (lf 139654889193596) (lf 873787397950718084) (lf 873787397950718084)) (lf 136901614280873) (lf 130307766132933) (lf 3359031)) (node (lf 118208171548823) (lf 13356277955) (lf 8781713157805590528170) (lf 3391869)) (node (lf 99517413531813) (lf 14832771277) (lf 132507057856721) (lf 12080021521)) (node (lf 62126769446953) (lf 136903761928345) (lf 70927023743073) (lf 138550679928886))) (node (node (lf 1368199) (lf 106115557138605) (lf 1612349146650951718) (lf 3211591)) (node (lf 84628054252196339615170568) (lf 1026932878649892996) (lf 132507057823949) (lf 10200743941)) (node (lf 8486285992611741450374) (lf 1712209) (lf 1024085) (lf 105563317338136)) (node (lf 11363464596172608667668) (lf 138553499295900) (lf 141304224751809) (lf 126457259802696))) (node (node (lf 1433735) (lf 140200686117047) (lf 57731273269289) (lf 3490135)) (node (lf 14832607389) (lf 1646665) (lf 140203907735787) (lf 15704342533)) (node (lf 128104984289447) (lf 12544200349672429617172) (lf 16980599019) (lf 11274977320)) (node (lf 34638441930775) (lf 53332690051105) (lf 3449251) (lf 125358687682646))) (node (node (lf 12013707411) (lf 96718788228421268288241712) (lf 132506789388457) (lf 3424615)) (node (lf 106113677893785) (lf 119311039013001) (lf 9372026984762365821102) (lf 12886007872)) (node (lf 12685025453) (lf 53332287348821) (lf 2089087) (lf 126455917625396)) (node (lf 31339772715033) (lf 9445746397716005191840) (lf 3473689) (lf 131956697071716)))) (node (node (node (lf 303109) (lf 136901614182553) (lf 1062977070778040516) (lf 3506487)) (node (lf 118209782145171) (lf 13624729795) (lf 1941613) (lf 3408255)) (node (lf 6641602578041397330052) (lf 15906611405) (lf 8892402629997261095088) (lf 13422362641)) (node (lf 132504104607917) (lf 190221820592202) (lf 70926889525313) (lf 117660629778496))) (node (node (lf 7379382255801213173892) (lf 139101174472861) (lf 131407143297191) (lf 3424585)) (node (lf 101715094462601) (lf 118210990497987) (lf 139104127590605) (lf 12214255621)) (node (lf 1384489) (lf 12396716473473078755344) (lf 696373) (lf 123155503644696)) (node (lf 103915996995733) (lf 69825498701911) (lf 141303956250849) (lf 138551887888456))) (node (node (lf 1695919) (lf 140200551833759) (lf 132506789404901) (lf 3440987)) (node (lf 14966595743) (lf 99135754527527676485877828) (lf 140203907735759) (lf 17046683653)) (node (lf 101716705222793) (lf 1540282755513507862) (lf 14020102025498287898684) (lf 126455112319016)) (node (lf 1396149973103861782) (lf 106390194929471084095537232) (lf 3383707) (lf 16644751446))) (node (node (lf 945853788350218387) (lf 96718788228420168508112928) (lf 136905372803241) (lf 3359083)) (node (lf 8265006124671624741008) (lf 8560262142083443753096) (lf 62129856913457) (lf 1106004)) (node (lf 15906349229) (lf 53332287348761) (lf 14093889002892771967038) (lf 138550545711156)) (node (lf 35737953443865) (lf 15772459235) (lf 3227941) (lf 128658296356966)))) (node (node (node (lf 1351813) (lf 516139) (lf 1062977070777794724) (lf 3440955)) (node (lf 7896026205551489900678) (lf 8338874188302428700867) (lf 132507057873125) (lf 3539327)) (node (lf 1324087979945549830) (lf 16040730831) (lf 2056419) (lf 15301640209)) (node (lf 8855301943827497320592) (lf 8389402717) (lf 141304359002353) (lf 128655746220096))) (node (node (lf 1207006484530069508) (lf 1135012671898615964) (lf 1071984270166769830) (lf 3375445)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 9298226494919463764140) (lf 13422362629)) (node (lf 89464347790445215167578120) (lf 8855378520966094717072) (lf 136904835801273) (lf 131951596797976)) (node (lf 101716973625493) (lf 123710025162911) (lf 9482770506746634698944) (lf 15301640276))) (node (node (lf 270353) (lf 1144019871287591070) (lf 136905372803303) (lf 3440993)) (node (lf 999903581619609750) (lf 99135754527527676485877768) (lf 131407411994799) (lf 10200743943)) (node (lf 8560118009301034107016) (lf 119311441649815) (lf 141304224653533) (lf 139649252048936)) (node (lf 855785096552530070) (lf 106390194929469984315408416) (lf 3162383) (lf 126458870415456))) (node (node (lf 99516339626131) (lf 141300197744817) (lf 61030211084363) (lf 3457393)) (node (lf 15235063971) (lf 129206375243971) (lf 111225898279995991999184944) (lf 15301927012)) (node (lf 16040452267) (lf 48933972287513) (lf 1153061709118554334) (lf 12214501430)) (node (lf 136901614297269) (lf 15504007363) (lf 3408169) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a408c1270879 0x12a409c345068e 0x1a342f048158bc2 0x15ca2e2c04b0b8a) (w 0x12a402445e18492 0x1a5430744ab8956 0x170434585d88d1b 0x22ecc001007e)) (q (w 0x10a22e0c5c30b82 0x171c2ed468b898a 0x138402c45c7807e 0x4740ea45db89c6) (w 0x206604381d6902f 0x240dc1050839 0x1a0433840018b8a 0x10a440ec6150b8b))) (q (q (w 0x15fa410c1d5103f 0x17f2411c4d70b3e 0x209e33588258d2a 0x13143ef413d827a) (w 0x20ae08d81029053 0x162416c5a50afd 0x1a5433b482f830a 0x126624c84829063)) (q (w 0xaaa417c329105d 0x20ce20d8419062a 0x106418a84b10091 0xe342a248358836) (w 0xc4c02448378b4e 0x20ee34a866a9073 0xe1c21e852506cd 0x1b5241ec2bf08ca)))) (q (q (q (w 0x161c2ca828d0466 0x21062db8540907f 0x1b441c2884388be 0x2116071818f0d8e) (w 0x211e0d081ff03c1 0x1b542d482330519 0xf5c2ba839f0dae 0x20fe41f8849841a)) (q (w 0x541e7834f0d81 0xcd441f83cf8032 0x1aec0738191041a 0x197c0d786b3108a) (w 0x173c349860d0c82 0x18d431b85d70b9a 0x18c415a82dd0c66 0x170c2e485f50c12))) (q (q (w 0x1afc02585df0bc6 0x5400986a1107a 0xec3548019002e 0x62410e821f01c2) (w 0x47436986c50d9a 0x2a40538085010e 0x12a09cc1390236 0x179441fc5c90bc6)) (q (w 0x20fc2fc484b8112 0x1b4a090c1210bf3 0x182c0d786b3108e 0xb7241fc017002a) (w 0x1b02426c6bf0566 0x211c427c6b30a6e 0x214e35b86d310a3 0x4e608d80850272))))) (q (q (q (q (w 0x18c242ac83d0da5 0x12c15a85e30d0e 0x18ec42a86bf05ba 0x1a840a286050ba6) (w 0x1aa400c80170026 0x1b1a42ac6c50d9a 0x161c1e98541070a 0x150a1e9c5730af2)) (q (w 0x1aec42bc20d0b72 0x170c31e833701c6 0xb64359804b0bbe 0x175c3058633035e) (w 0xac436b83d30d26 0x10ec21e84c309a2 0x115436486d107ea 0x1b4c41e86bf08a6))) (q (q (w 0x21c36288550886 0x5c00a80130d42 0x21401e86a90032 0x1b3408d80a9014e) (w 0x192c34486988c17 0x1b1a42dc57910b3 0x48242ec6bb01c6 0x87c35486a10c16)) (q (w 0x214a090c139043a 0x46c0428121023a 0x128c2a785668243 0x8762e9863a8273) (w 0x11642a0421f85ba 0x21242c3828c8ba7 0xf3c19a884f041a 0x99c35d80e70322)))) (q (q (q (w 0x190432f82210446 0x17342e7861b0d26 0x18cc31a86370bae 0x182431882b505ba) (w 0x178c2e185c90bea 0x4c350804b0bbe 0x38401d86a90032 0x1b4c41e86bf0312)) (q (w 0x74c08e86cd10aa 0x46c05480a7010a 0xa3201dc6c50242 0x1aec36a82030b5e) (w 0x38411182670456 0x80c35d40e78312 0x646120826503c6 0x99635486a10095))) (q (q (w 0x992133c2030a89 0x2242f285c90bc6 0xee350803b04cb 0x78c126824b00b1) (w 0xf3e35586a30406 0x20fc11085d70c35 0x64442386b301ce 0x672073c11b0d6e)) (q (w 0x148c23585670972 0x7842a18057051a 0x1b2410183cf0b5e 0x8ac29a86bb0daa) (w 0x540d78223044a 0x211c35986ab002e 0x5142ff85cd0c1a 0x21c35b86d301ce)))))) (q (q (q (q (q (w 0x21400b80130076 0x4dc08d80a701c2 0x834427403b8242 0x16e4090c54301cf) (w 0x18f419b80e30d76 0xb6402585df0b86 0xf4c34985d70c66 0xac426184d10dae)) (q (w 0x1b441fa843d0876 0x1afc22984550d92 0x74c08e86cd107a 0x1aa400c80130d42) (w 0x110c0548085007a 0x150a01ec11b0da6 0xf4425404b8406 0xec35486a10d8a))) (q (q (w 0x1b4c08d88508077 0x21401d80870d6e 0xf634a86928077 0x1b520acc11302b1) (w 0x16b435981918a62 0xe142a38541041e 0x8ae07186c7044b 0x18ca19bc20f0a8d)) (q (w 0xb841e983cf807a 0x1b5c36883350992 0x16a42dc86c70d7e 0x151c2a18385070e) (w 0x1622e1c0190026 0x9fc163835d01be 0xfd42a38543087a 0x190213fc6ab0d46)))) (q (q (q (w 0x14cc36045c98d22 0x64c13f85df8d92 0x1b3441e803702ba 0x8ac35d82130b86) (w 0x28c35586a30022 0x16b42a245e381c2 0x1acc36a820f0bcb 0x18261c285350a5a)) (q (w 0x177a305c5af0a89 0x1b4c2f185df88e6 0x46c054808503a6 0x178e362803b0d62) (w 0x179c2e585fb023d 0xec35085e30112 0x172e11a80488113 0x178e1e284d900b1))) (q (q (w 0xe1c368844b0d7d 0x84c2a185470b72 0x179e221822b0d76 0x84c0ae819304fd) (w 0xdc070822b0d76 0x1a8c3558011107a 0xe14420427f8146 0x84c0cc815c8bf7)) (q (w 0x17ec36380e30d76 0x9fc36484510da2 0x1b3441e80370d7e 0x1aac35180110bce) (w 0x1b4c221811b0146 0x1b1401d86b1010a 0x17e408f40898112 0x22404386a90d42))))) (q (q (q (q (w 0x664146403b8076 0x6840fc81de8113 0x5761d88364823f 0x217213fc3b50ae9) (w 0xe1c2a085b70b72 0x113422786d10d7e 0x8342a144518886 0x110c35d85a90bf3)) (q (w 0x4c09d8141108a 0x16e4368461b802e 0xf4c10684f70a86 0x50442284430d76) (w 0x173c2fe86990276 0x4c30786130bae 0x11642a34631802e 0x150422f833e8c77))) (q (q (w 0xfbc18d82bf061e 0x169c1de83f306d2 0xefc1b2463d870a 0x1b42354c25f1026) (w 0x16dc2b9883f8992 0xb9c16548418b0e 0xda41a2831b0a82 0x169c1de83f306ca)) (q (w 0x209434942e7870a 0x4ac09486a8904b 0x68442381ff03be 0x1aa61c286a30022) (w 0x1b1c23986090d91 0x1012115c0e30456 0x1b2436882e109ea 0x11e423984770d7e)))) (q (q (q (w 0x8ac35d82130b86 0x5c00985e70852 0x175c33486330032 0x18542e886710c1e) (w 0x11440a0422b83aa 0x175c2fe822b0d62 0x5c00981d50c1e 0x2a405386a104ca)) (q (w 0x2a636986c50076 0x1b54115c52f0d81 0x150c27ac5af08a3 0x1b1c07186bb0426) (w 0x1502112c467044a 0x213a2e1c3850b76 0x179e11286b10c36 0x145436484ad0da9))) (q (q (w 0x1b4429a85310b72 0x18c426184f70d66 0x1aec2f386d707a6 0x5040c488450886) (w 0x173c2fe86990276 0x4c30786130bae 0x4ee11286b1002e 0x1b1c31e86a9109d)) (q (w 0x384355826301c6 0xfd422c8438844b 0x1b0429986c907a7 0x164163836b0656) (w 0x4ac094824d1026 0x1a8c0088847023e 0x89435d884f0d56 0x1b3409d81d50d6e))))))) (q (q (q (q (q (q (w 0x29c04286d30152 0x1a3a01dc6c50076 0x18f417340a78d22 0x38c36382450dae) (w 0x38404286ab0d46 0x92436b40a98d8a 0x89610985428277 0x12e402444f788ce)) (q (w 0xa2411984508bcf 0x18262d4884f041a 0x92435b811f109d 0x2a435d86090dae) (w 0x21401d82410da6 0x1744301403b81c2 0x6840ff81de8153 0x18261dc8574823f))) (q (q (w 0x214369811f109d 0x186e01d80870d6e 0x1ac415981270d99 0x504358463185ba) (w 0x1a3e2d684508c7b 0x70c0e3823b0105 0x11cc097800901f6 0x1b0429986c908b2)) (q (w 0x211c0ff81810a86 0x213c35180110342 0x21160ff85448d53 0x1b4c34786a908a1) (w 0x1adc05180850c36 0x38c363803b010e 0x1aa612286d68c37 0x53c0ce845f025d)))) (q (q (q (w 0xa2c2a1823502f2 0x1aac35185af0512 0x78c35981a70322 0x1b4c101811f03be) (w 0x4620a7c6bb0d6e 0x52c0b6819d08d6 0x211c0e1828d01f6 0x1aac00882330342)) (q (w 0x52e10185af0a86 0x213a424c4770da1 0x92c36984510296 0x1aec35b80e1029e) (w 0x21401d80870c36 0x53e2ce86d28077 0xed436385ad0da5 0x1b5a30dc5870aea))) (q (q (w 0x1202425c61b029e 0xf741ed84f9072a 0x1364368859b04ea 0x1b1c2ed80590d9e) (w 0xec41de83c50786 0x15342c085830986 0x1b422edc6ab0d46 0x514366818f08be)) (q (w 0x110c00b8013023a 0x214629a86c88d9f 0x1ac410784730d66 0x180c2a285410d9e) (w 0x9fa367c5ef0ba2 0x1b3c1c286c70b26 0x212c2ed86d70da6 0x17a42eb86930cee))))) (q (q (q (q (w 0x17b42e7865f0c4e 0x2156114827090a7 0x21762f685cf0c4e 0x160c42fc52106c9) (w 0x1b1c1de838510c3 0x166436986d710c7 0x1b5442e85870b1a 0x214e04281d310a6)) (q (w 0x53c36b82470c35 0x176e12185da829f 0x1b5c30dc24703a9 0x53e0a785db10bb) (w 0x8a42edc24304e1 0x218c36948658b0e 0x189c11485db0b32 0x219442e85ed0b9e))) (q (q (w 0x214429814f0daa 0x175c34986770c1e 0x173c32f86270bd2 0xe6c1a7414f8bda) (w 0xe1436386c10bb7 0x5442586d30d9e 0x17a42eb86930032 0x19de2f585cd0c82)) (q (w 0x1b3a425c24110a9 0x166436986c7070a 0x19dc36a884b0b0e 0x9042f685cf0c4e) (w 0x19dc12081d48cef 0x17a42eb860f029e 0xec00a80130166 0xcda0a7c6b703da)))) (q (q (q (w 0x1b0219bc6b108f2 0x19de2d686c706fa 0x1ac2367c6d308a2 0x1b3423c884b823a) (w 0x11dc42586cc90a7 0x20f4429484b88be 0xdfc36048538236 0xdb42a088530d7e)) (q (w 0x214e429854090ab 0x1b3c42ac8550da5 0x1b140a786b7010a 0x183c34a86228d9f) (w 0x8a40ea827110bb 0x219615f836890c7 0x1b4c33b88630da9 0x19de35b858703da))) (q (q (w 0x1a642e7861303a9 0x1b3423a883e90c7 0xec41b482bf0a82 0x20fe43185750ae6) (w 0x1b44433c4750a81 0xdfc35f883f0b22 0x1b4c1b681ed0d82 0x1b1c1de8860907f)) (q (w 0x20fc36b86c106fa 0x20bc2bf486186da 0xd941b480d50a42 0x1afc23283bd05ce) (w 0xdf41bf85410d8e 0x20fc36b86d30d82 0xdb435586a310c2 0x90c35b86c50cee)))))) (q (q (q (q (q (w 0xec042814f0d9e 0x7520a7c6b70d8a 0x2cc2f485d70c1e 0x1b4a33bc0150026) (w 0x19942f844f589ea 0x75434685fc8be3 0x84c22186b10282 0x5c00985450a82)) (q (w 0x20fe25a80488d9f 0xdb405586cf0da5 0x177c2a146cf89ea 0x79c0f786b10da6) (w 0x13d401d86cf0cee 0x19de1c388528bbf 0xda422182b105b9 0x1b1c1d883850b86))) (q (q (w 0x64009827f0aea 0x39e07385448d9f 0xac4261843f0d99 0xb8416c85790846) (w 0x1b441ea83cd1096 0x1b1c360858f069e 0x1afc36780e7070a 0x6400a80130cee)) (q (w 0x1b42073c6d30236 0x110c42582e1066a 0xda21e6c0190026 0x1b1c15883bd070a) (w 0x48422183cd05ba 0x6400986770d7e 0x18e407386d70da6 0x17342e886930c82)))) (q (q (q (w 0x17a42f585ef0bae 0x177c0e888550166 0x21400a801309ea 0x16a409d40e78076) (w 0xf56348860c8277 0x151209dc13b0da5 0x11e431e4423841a 0x13d600b80130886)) (q (w 0x84c31e45df8a82 0x1b1c2e185450886 0x4c2ef86bf0702 0x6ba2e1c36d002e) (w 0x17fc2e6860d0436 0xdb421186b30b86 0x170e35d8017002a 0x1b441c283350d8d))) (q (q (w 0xb8410984770a8a 0x13d40a086bf0d62 0x180c31c81210886 0x170c05985ef0ba2) (w 0x6400b80150026 0x74c09d86d30d76 0x53c35d80e7039e 0x39e362803b0d6e)) (q (w 0x992090c45f0a81 0x39e35080e7039a 0x160a09dc18100b1 0x17aa0a7c5810bc6) (w 0x4c05981af07aa 0x196a0d7c017002a 0x74e2b881cf807a 0x1aca132c2bf0871))))) (q (q (q (q (w 0x9d4116818f066e 0x1a4c2eb862304e2 0x1b5436886d70aea 0x16b42db85a70d76) (w 0x2142116c5870b76 0x21142a086b308e2 0x8b435486ba866f 0x1afc19b85bb0b4e)) (q (w 0xd4c05586d30d8e 0x1adc1b6837706f2 0x8a436a40ab810e 0x9c430486d70b3a) (w 0xedc2ba422d8b0e 0x16a436386d7066f 0x161c11686bb0b76 0x50431886be845b))) (q (q (w 0x46c2a1844309ea 0x5c009884703fe 0x8b442783538032 0x1a4c2f685cf0c4e) (w 0x180c31c85e90bae 0x5405985ef0ba2 0x1114214422d8026 0x16ac36486d10992)) (q (w 0x8a40e186d50226 0x13ec21443d58446 0x1b441db84c907ba 0x1b542d685ab0d8e) (w 0x19bc1ea82730456 0x175c2e786230cb6 0x161c0f386930d32 0x1b3408d86b30342)))) (q (q (q (w 0xedc3634273824e 0x1b3413985751082 0x1acc3588847024e 0x161c11681f303ee) (w 0xf6c1d286c084e7 0x15d434985d70cb6 0x16bc36386d5076e 0x161c13986bb0b76)) (q (w 0xe961e7857284e7 0xacc2c884c905ba 0x11e423b86bf0da2 0x49c2a186cd0886) (w 0x7dc35986b1108e 0x79c00c801303e6 0x11e442686cc879f 0x110c00c801309ee))) (q (q (w 0x71c118808287ab 0x4bc00480fb0386 0x111635180110842 0x1b4417084f90809) (w 0x116422f86bf0d92 0x4fc22286cd08ca 0x150c22183d50d62 0x211c08f811b0496)) (q (w 0x6400b80130342 0x4fe33486330bfa 0x7d435883d50a85 0x28c319813f0d66) (w 0xacc215413f83ce 0x49c23c86cd0d7e 0x4621eac4430236 0xfa40e1856d02ea)))))))) (q (q (q (q (q (q (q (w 0x1b1c36a814b0466 0x1b44304858f0b12 0x1b3422c845f0252 0x92c2a183d5088a) (w 0x684423811f108a 0x109a0a5c0850022 0x1afc36882b30992 0x110c23c84770d9a)) (q (w 0x7d4358854309ee 0x19ac349814b0d66 0xf3c35d813f0bae 0x8b40f380a304e6) (w 0x39c04386b70156 0xd520a5c0850076 0x167422842738766 0xacc10f8672879f))) (q (q (w 0x110c23c86bf07aa 0x211c09385430d9a 0x7cc0fb86b30d62 0x87e0f380190026) (w 0x7d42a183d50d61 0x78c2eb86b30cd6 0x1aec127813f023e 0x52c36b83cf043e)) (q (w 0x2ac042822d03ce 0x39c04386b70076 0x7cc10d81ae8297 0x6462d7819083e7) (w 0x1ac42eb866b07a9 0x150c0d781f5027e 0x80c0f181910436 0x47c35981f30d76)))) (q (q (q (w 0x1adc042814b0482 0xec07380ab010e 0x2ae259883e8077 0x1b5201dc03b0da5) (w 0x60412f40e78b5a 0x1a24300413f81ba 0x6462ea86068297 0x1220d7c2330ad1)) (q (w 0x7fc2a341e3895e 0x7d61cf83d683e7 0x2122101c28f0595 0x50417086b1066a) (w 0x5c0098443079a 0x87e31a85ff0032 0x8b600c80150bb5 0xb821e6c3b507b5))) (q (q (w 0xcd422584c9074a 0x5021d2c0190026 0xcd41ee43cf8bfa 0x180c31c835287ab) (w 0xfa6259804886a7 0x14aa044c2090111 0xacc213444587ee 0x8ec11c83e888a3)) (q (w 0x1afc23886c887d3 0x1b1c360837b0a66 0x151411586d50b5a 0x1abc10883890a8e) (w 0x512257c6c50076 0x47c35b44f5831e 0xe9427bc241048e 0x116427cc6bf0d9a))))) (q (q (q (q (w 0x1b0429986c908e2 0x1b4436b86c70d76 0x16ac2ce85ad0b5e 0x161c257822b0daa) (w 0x1b141c485450a8e 0xec3578211010a 0x12be10885468457 0xdb42e1c2110a89)) (q (w 0x177e42386b68bb7 0x174410f83530d6d 0x87e32086450b9a 0x8b21a9c6950c8d) (w 0x1b0435f86c7043e 0x150c042838f071a 0x87e01d86af0422 0xdbc29780e70d8d))) (q (q (w 0x13e435d40e78d82 0x11c422c86d10dae 0x1b242d5859d0b5e 0x1b0429785330daa) (w 0xec3578085095e 0x8b611580e70b0e 0x8b6116868f0d8d 0x46c09381d50d6d)) (q (w 0x115415886b1087a 0x18cc30982e105b2 0x1b342eb85cf07ea 0x15d41d286930d32) (w 0x1aec19a83b709ee 0x16742d786d10dae 0x14cc36a86c90b56 0x1b0435f86c70a5e)))) (q (q (q (w 0x8b41c7838d0a72 0x64009858701ce 0x8ac01d86af010a 0x8b6413814081cf) (w 0xd52257c6890c95 0xedc19b84f990b2 0x176c10f85c28b9b 0xec357822b01ce)) (q (w 0x87e123857481cf 0x125c280422b876e 0x1b4c073884e8b9f 0x133e267882c81cf) (w 0x10622e8c3890a8d 0x10e408984c30b9e 0x1154158826b0d62 0x19ec17082d907ba))) (q (q (w 0xfd42eb86330cb6 0xedc19b86cd0d26 0x1aec19a84f7074a 0x16742d786d10dae) (w 0x1acc36a86c90b56 0x1b1429b852f0a66 0xe2436086bf0d8e 0x151c1b6838f071a)) (q (w 0x1abc04280190026 0x9ae2c381e70076 0x1b3427b837b0749 0x1b5c36386bb0d7e) (w 0x16bc23884590da2 0x1b242d5859d0b5a 0x1b0429785330daa 0x1aea16cc587010a)))))) (q (q (q (q (q (w 0x11cc2d786b103e2 0x14d429886c90daa 0x1b4c13582d90d66 0x46c0f041f181ce) (w 0x46c0e885de84d7 0x18cc2eb866b0856 0x1b3419a82b305c2 0x1b2423584590da2)) (q (w 0x1b1429b85330d66 0xe2436086bf0d8e 0x110c1b6838f071a 0x6400985430a8a) (w 0x79c01d86af010a 0x39e36980e703e2 0x1220e8c2110a85 0xecc1ed41f182e6))) (q (q (w 0xe96269843885b3 0x10ea27bc6810c71 0xaf421c446188c2 0x173e11981c4857b) (w 0x111e22384490e99 0x111c3d784530ead 0x11261fa841a888f 0x1f322ebc4d50a35)) (q (w 0x1ea22edc3870716 0x176e2ed87ab070a 0x177e3ee83850f9d 0x10e421e84d50259) (w 0x1622f1c00d058a 0xdac26a84d30132 0xd1416285e30872 0x17fe18982aa8bd7)))) (q (q (q (w 0x172a1d2c2c70749 0x179c2b285670752 0xe9c25b85648c03 0x105a300c6010c07) (w 0x172a303c311061a 0x1cc04d45cb846e 0x1644122857680e7 0xe5c17d85d88c1b)) (q (w 0xacc1aa462382c6 0x1aac02d80008c63 0xecc1ab405b8db6 0x183c34a85e88c6b) (w 0x117c2d585428c73 0x190612181d68c7b 0x752323c4cb0851 0xedc2b8464b8486))) (q (q (w 0x17543154677898e 0x18ae2a685648bab 0x1a3e2a6859f0ac9 0x1a862a6859f0acd) (w 0x150a1eac0e307a9 0x164c11546a9841e 0x1aae26385708457 0xd5a367c18f09fd)) (q (w 0x63c0a146d7810e 0x193c33286168db7 0x20fe1fe848a905b 0x19ba420c2490af1) (w 0x212634c866f8d12 0x1a64309c6890c25 0x91c431821e9097 0xcd41eb484d8b22))))) (q (q (q (q (w 0x10a2428c37b109f 0x38c1ed4853823a 0x21861c3854690ab 0xafc232838705e9) (w 0x21ae1c485c290d3 0x10a412084c30b01 0x183e307866b03aa 0x15d2335c2070181)) (q (w 0x1a5433d486d848a 0xd4c32d46938d26 0x38c36b83db10df 0x21ce11f81c490e3) (w 0xf6a331c6650cc5 0x341a44875839e 0x20b40eb48778012 0x7b436b824710f3))) (q (q (w 0x13e42b8487b810e 0x15ca27cc4c90566 0x117420d487d848a 0x19fa43fc3f50226) (w 0x15342bf48818d02 0x221622c843a9107 0x14aa427c375109d 0x2c006829b0356)) (q (w 0x171432641ab8596 0x22261aa8427110f 0x222e2cf84d11105 0xdaa446c1a10a55) (w 0x223e00582c50136 0x109a448c3f51119 0x18b430c48938b8a 0x18de34486368c33)))) (q (q (q (w 0x1a6a44ac5a90a89 0x1a242f648939126 0x190e34486428bdb 0x220a344c18f0a09) (w 0x20740ea48978b3a 0x1db429b87be9133 0x1a3c2b480ab0476 0x1fcc365859f0a9a)) (q (w 0x1d9c36183e89137 0x22762a6868f0ad2 0x167e2cf85a51015 0x1fce3f985330f91) (w 0xfa636583e90ed9 0x1a3c1f485331139 0x226a44fc54d0ad2 0x167c3f9889f0a6a))) (q (q (w 0x6ae0d5836a8b3f 0x1c6437a86c10001 0x1bd606c836a8d83 0x1242b2830f0a31) (w 0x9ec02c86a70156 0x15341288235046e 0xcf41878564846f 0x1efa287c50f04f7)) (q (w 0x1bda29ac5370a6a 0x1c6637f86a78a66 0x1bda44dc46b0a69 0x95444fc0590a6e) (w 0xcf2450c1ad0432 0x228e28a851b0966 0x2284102825902f6 0x150c2a08389070e))))))) (q (q (q (q (q (q (w 0xf0c1e282371136 0x16942bf8581077a 0x9ea11bc05b0a9a 0x12b429a427b8a16) (w 0x1a3c256859e9137 0x1bfa2aac05b0aaa 0x11ac38c459f8a66 0x9e4129854300b2)) (q (w 0x16c26b84d90b06 0x107a13cc5a50a9a 0xf1444f468f88d6 0x6b402d823d04f2) (w 0x33c11b84d909ae 0xb9c1d641ad8aaa 0xf142c180d501b2 0x17fc347427980b2))) (q (q (w 0x9e400386a70dfe 0x6b4023804102e6 0x8dc26b84d909a2 0x33c2d2854d00b6) (w 0x219a020c5550ac6 0x226c35041ad870e 0x1062d281ad0082 0x8de2a683c31045)) (q (w 0x10fc09dc02f0275 0x117c2c083c506ba 0x1694268888b0242 0x9e611b805b0a9a) (w 0x10fe08e8899084d 0x1fac3d68755089e 0x14cc3a745558f0a 0x1a9e299877e8ac7)))) (q (q (q (w 0x10fc37fc5330f81 0x155422385630d4e 0x141c2a181e7041e 0x10fa38cc4c3095a) (w 0x208e396872f03d6 0x1e543bf81f7087d 0x1bfc2b188230a66 0x1d540fb8554887f)) (q (w 0x11dc21f879b0e72 0x6c434785430886 0x14ac38c86a1036a 0xac410182cb0536) (w 0x6ac1b2836b0712 0x8dc1208279035a 0x3642a6825704a6 0x16941e288830986))) (q (q (w 0x147411c819a8357 0x47441041b18d42 0x1ccc3a7843f83ee 0x14cc3ca87c10efe) (w 0x95c1298241088e 0xda41c488830986 0x6b40d583450596 0xf1413c80d90b4a)) (q (w 0x155611b805b00b2 0x150c10785330ecd 0x1694020855508ee 0x12b408584188aab) (w 0x83c35a876d1026 0x1ad629284770a86 0x183c0828695079d 0x474019844f0206))))) (q (q (q (q (w 0x1ce43aa81671026 0x1b2c3c287eb0f5a 0x8640d884ad096a 0x133c0d6854303ce) (w 0x8dc02d8059078a 0x4cc29485250a9a 0x9e42d280410d6a 0x1ce421f87548267)) (q (w 0x11ac3cd87850fd6 0x155435a81330886 0xd1416583690712 0xb9c261827b0356) (w 0x95c06a80d91106 0x153402c83c504a6 0x10413c85a5035a 0x4ce02d82370482))) (q (q (w 0x88417d82270bb1 0x187432a8623072e 0x15a430883990d22 0x12841f481d50fda) (w 0x1d5428c81eb023a 0x1b2437e871f0fd6 0x11ac287879b0f0a 0xf5c136814282cf)) (q (w 0xb4c16882d507b2 0x14a403983668357 0x72c0e4853f0422 0x1ef40d58405020a) (w 0xe6406687670f4e 0xac422181ad0ad2 0x1b0c24b80ab019e 0x10ac299889d0f2a)))) (q (q (q (w 0x19a432d85fd0ce2 0x183c30a86950d02 0x14c120804103aa 0x110c1d8825504a2) (w 0x6b4451850f0a32 0x16c2bf83bd046e 0x5ec26c85a50a9a 0x1cba0d5c11d0266)) (q (w 0x7ac0f785450712 0x9442d281ab03ce 0x228c0b385630266 0x9542bf83b1077a) (w 0x4cc26c817b04a2 0x8dc13c80410482 0x16942a6805b035a 0xef445181670d4e))) (q (q (w 0x94412a857f0762 0x90409984d902f6 0x6b411b82790082 0x1bfc2d2854d00b6) (w 0x904020827902ce 0x228c1d8825504a2 0x15fc1de8237035a 0x13642d2854d00b6)) (q (w 0x228c23b813302f6 0x13640bd857f077a 0x6b402d854d0266 0x16940a782370b4a) (w 0x4ce11b805b0a9a 0x167a0a7c4770d51 0x6c40b3c6f7095a 0x9ec0278543041a)))))) (q (q (q (q (q (w 0x16c11b8583077a 0x10437381ad029e 0x15342d285810266 0x6c60f5864a8357) (w 0x141c35082330dde 0x19c434086150356 0x15342c084c30852 0x4740d686f3089e)) (q (w 0x1bac2d2814f0dc6 0xbc02086e7108e 0x9e40998703005a 0x8de11982588357) (w 0x6ac11b81670d41 0x13402786e7108e 0x104099802d005e 0x4ce188833c8083))) (q (q (w 0x59e41980210835 0x71c0e180cb0105 0x8de2d285408357 0x9b602280470479) (w 0x9e6142827d03b9 0x9ee1d383a90091 0xb2418d83290a2d 0x1d4c01987aa850b)) (q (w 0x2b605780ad01c6 0xd62168c8930ae5 0x96a169c08706f2 0xb4a12dc25d00a6) (w 0x12ea12ec08710f2 0x79216ac0450086 0x9143bd42e78252 0xf3e2f085730623)))) (q (q (q (w 0x78a1ecc12703b9 0xaa420b41e38962 0x1016239854287d3 0x12f221fc4cb0ae1) (w 0x216436b44b18616 0x13660438732899f 0x1982283c38f0a91 0xd52287c67f0d02)) (q (w 0xef42c145198772 0x158e154841e8aab 0x10f22cfc6910cf1 0x10f2307c11b0562) (w 0xc7c28e461d851e 0x11cc2a346698a2a 0x45e00f81168ce3 0xaba00fc01f0231))) (q (q (w 0x8415641198042 0x4be017812e855b 0x4c209ac02f0269 0x19c07a4131805e) (w 0x67e034819e81eb 0x282155c0210555 0xbc09640a1805a 0x27e016809e825b)) (q (w 0x26a04ec02d0139 0xc4417409b805a 0x3ce03380f2855f 0x3e201bc02b006d) (w 0xac01a40f980ce 0x3de03380f6806b 0x66a033c06701e1 0x1a40ce40f180d2))))) (q (q (q (q (w 0x7600e808280d3 0xd02041c06b067d 0x1ac19e419b80d6 0xae0158038833b) (w 0xb2201cc0310595 0xc416642c98062 0xb3603583428597 0x17fa039c02d00e5)) (q (w 0xc410140218042 0x1ae03581328407 0xad2099c47110c1 0x5c08342b58052) (w 0x39602f80e4802f 0x892083c1a705cd 0x1c44742e788e6 0xa160188284867b))) (q (q (w 0x178a19fc0270001 0x1c2f54341800e 0xfe2ee803e8687 0x19622eec6650c9d) (w 0x18b42f945e38cca 0x17ce31686208bd7 0x19522ffc6950ca5 0x1a1c2fb46218d22)) (q (w 0xb6016800e8bef 0x3a028c051001d 0x8c007462d8d46 0xbe017800e8047) (w 0x3a018c031001d 0x13c007404d809a 0x193e36e800e809f 0x3a329c70b001d)))) (q (q (q (w 0x1bbc00746558dd6 0xe0018058801f 0x162002c00500b1 0x6c01b4007800e) (w 0xd600d8034806f 0x18b200dc01b0055 0x1a94011402b8022 0x166356864e8047)) (q (w 0x1952316c6d90ca5 0x1af4007464f8d72 0xcf61a2833c801f 0x18021a0c3ff0681) (w 0xffc1a146018b6a 0x75442e826e8687 0x194e12181eb023a 0x9da32ac169022d))) (q (q (w 0x125213bc0e303ee 0x151a0b5c48b02d6 0x11942a3465988e2 0x7140b9801e8ccb) (w 0x3f432a4679838e 0xc401784408cab 0x7dc0f5872c8cff 0x1d240f687288d03)) (q (w 0x19400d46818d02 0x72c0d1801e8037 0x3fc0e14065838a 0x1f8207fc1a30a56) (w 0xffc21c46879052 0x1d041c087b48d23 0x20b40ec46958fca 0x1a8e0d1852a8d43))))))))) (q (q (q (q (q (q (q (q (w 0x1a9e19a803305bd 0x1e2235ac2490ae9 0x1ae635a878b0d56 0xc462ba86b50621) (w 0x1af612282490ef5 0x1b0e018802d06cd 0x1b2e1938323053d 0x5ae24a816b02c9)) (q (w 0x40a24ac0570646 0x3ca081c17f0306 0xccc2ec46d981ae 0x1b0c14d83668dbb) (w 0xc7419382f48dc7 0x1fa41d987da863b 0xed41dc87cc8dcf 0x17d407246e78dce))) (q (q (w 0x1b4c00040e58b82 0x1da22e0c7250e0e 0x8542a245f58766 0x1b9438780008da7) (w 0x188c24146b38d66 0x1bae2ff88310dcb 0x1b84358870d0001 0x1bce0c786528ddf)) (q (w 0x1bde3ee83b30f9d 0x1bfe031805f07b9 0xa2a381c4650a81 0x81c2a2470781c2) (w 0x1bf436480008e17 0x12742e346fd8e3e 0x12b420b470f902a 0x1c9636b878a8e33)))) (q (q (q (w 0x1ad23dac3290591 0x9240eb44cf899e 0x152e10a854a8d6b 0x204e22c84710f5d) (w 0x1e9a40ac2b31111 0x1eaa410c36f06ea 0x208641087bd06e2 0x2142411c0cf0759)) (q (w 0x8820e9c4c903a6 0x187e30f86570c46 0x1fe232bc66307ad 0x11642358813066a) (w 0x191e08e86469027 0x672414c09103bd 0x5d408b46078c0e 0xf5a417c41b082e))) (q (q (w 0xe041eb43318662 0x11643ce4831866a 0xe2436948338f36 0xcc61d183308da7) (w 0x11ac3ef84c90fc5 0x17cc34f485988b2 0x218626684388be7 0x45a433c11d1099)) (q (w 0x159a43cc56702e6 0x115c20c48838956 0xcc170488b87ea 0x1c001802e85c3) (w 0x224e1c382f6911f 0x107244dc4710a81 0x90c3c8489d8542 0xe3c44d489f8f4a))))) (q (q (q (q (w 0x576042815c9143 0x184434b81d70aea 0xf4c16281668c23 0xfdc20c48a387ea) (w 0x1f8c26387e0914b 0x22a61db8356914f 0x2ba455c6d30f01 0x4e00a80130076)) (q (w 0x30a00ac46b0095 0x3941ed403b8192 0x9c6071827081cb 0x128c20e42298452) (w 0x22be251856a915b 0xb7a132c45b04c9 0x105a15ac033056a 0x17fc32d48b1893e))) (q (q (w 0x2441c4866a8bff 0x19961c786648cd7 0x151a36ec0630db9 0xe3c32c48b386da) (w 0x22be2a788ae916b 0x199a44ec1051139 0x91413848b78baa 0x7dc071827484e3)) (q (w 0x62e0c585049173 0x992282c45f0a8d 0x153c441426587ea 0x179e25b85e69107) (w 0x18603180610a05 0x226e2dd838b1135 0x15c435584c90fed 0x1adc38880009177)))) (q (q (q (w 0xea42b448bd8dd2 0x14003802c917f 0x148c293816a9183 0x562dc801482d7) (w 0x772369c5a90da5 0xff443048c383fe 0x71c065804890c3 0x44c25384a50386)) (q (w 0x231e0898418918b 0x7c2165c28f0595 0x159c2b28419019e 0x8e411d883883e3) (w 0x12241cc5670aca 0x12fa464c2390476 0x12225fc0450086 0x109a253c4a7094a))) (q (q (w 0x166c42748cb898a 0x164c1db8310919b 0x234626e816a919f 0x187a469c4790a8d) (w 0xcac1e348d5895e 0x18c4437885091af 0x1a94008800090df 0xee443d40118d5a)) (q (w 0x1ab615988ca8d4b 0x56c0af8179033d 0x10f426a812c9197 0x179246dc43911b3) (w 0x16ec21148dd870a 0x2332470c38511bf 0xecc42748cd8766 0x238e34681d8909f)))))) (q (q (q (q (q (w 0x196a472c61903b1 0x18e40ec48e78d1a 0x119c2a34639815e 0x23ae263857291d3) (w 0x63c476c3350a05 0x8ae34c822a91df 0xd62478c3730dad 0xfdc45648f3905a)) (q (w 0x23d60c0812e915b 0x150a443c88706b1 0xee41ab48f78b5e 0x9ae042826a91f3) (w 0x150247dc24d0139 0x23fe2d688fd8716 0x1c0a480c3b90d55 0x11d447e49038716))) (q (q (w 0x18ae2d0862a91fb 0x2482c3b707ad 0x601180590056 0x712011c0c901e5) (w 0x5a40b2402b8a46 0x5a60b7819e80b3 0x12aa483c3070605 0x4402444ab8022)) (q (w 0x20d600888348093 0x18022e5c0110b95 0x4405546018022 0x6ae00881aa8157) (w 0x78a13dc01104f5 0x4437141e38022 0x19fe008867e8dc7 0x1b0a018c0110061)))) (q (q (q (w 0x4401746c38022 0x1460088050805f 0x132016c0110059 0x44027404d8022) (w 0x223e008888e809f 0x23120f8c01103e1 0x4444148c58022 0x129e00884a69107)) (q (w 0x23022f3c0110bcd 0x4446448c18022 0x4600888389193 0x1f420c6c18d0bb1) (w 0xe8c4824839902e 0x4a401843338666 0xe8e21d84390572 0x4b443f84630981))) (q (q (w 0xa4414b84390882 0x19fc0d0816b0616 0x24160d283fd0346 0x6662d981990a39) (w 0x1400180070c9d 0x94c2c1464f8e26 0x49421d43c5878a 0x126c17d8480824b)) (q (w 0x12ac11d85688903 0x33c02447138a9e 0x1542774909862e 0x1a72130c18504c2) (w 0x84401a45e38bc6 0x5dc024490b841e 0x106c0658315121b 0xfec0e381c30832))))) (q (q (q (q (w 0x32c486490f8346 0x72486c1c70386 0x244606680210016 0x77e0f088f503bd) (w 0x15cc34f85d504dd 0x1e243c884c5048a 0x150a137c18f0ca6 0xbda329c477040a)) (q (w 0x1062165c2f50596 0x38c43a42f7837e 0x244e1da857091eb 0x6aa14dc29b0071) (w 0x14aa48ac1c700da 0x117440842938526 0xcc0fb84f49023 0x245e10083d889eb))) (q (q (w 0x8aa48cc085023d 0xa5c01c422b895e 0x164c1da821e9237 0x22a61b788a8923b) (w 0x118248fc1a11185 0xddc31a446189a2 0x15342d181ae9243 0x239647286749247)) (q (w 0x77a492c46b10ad 0x6840d589150012 0x2440fe81e0924f 0x3ec21e49298342) (w 0xcc0fb81449257 0x7d61da81f4925b 0xaaa237c46f118d 0x4b421e461d8c3a)))) (q (q (q (w 0x2c41358140925f 0x6aa058c5ed0296 0x22d20a0c009021a 0x14447426b840e) (w 0x4ee02d813a911f 0xc00380050cfd 0xaf615e867f80b6 0x140018007001d)) (q (w 0x3f402c400f80b6 0x246e190891a80b3 0x1ab2498c4cb0ae5 0x149437146ad8896) (w 0x125619584948dc7 0x228a198c37b0661 0x166411448a384ca 0x9c62c982708453))) (q (q (w 0xeba15ac37f0569 0x13aa1d5c3ab008a 0x19da1d7c4e900ae 0x116445144e98b1e) (w 0x19de13188ce89d7 0x223e0c1805b111d 0xab2451c0d9055d 0xab617982f5061a)) (q (w 0x1602467c18509d9 0x13842bf44e389c6 0xe843de44e18786 0xc46043a1873e) (w 0x36412c48c180b6 0xdbc1d983d69267 0xc0e14b8302926b 0xce413d85cb0ad9))))))) (q (q (q (q (q (q (w 0x16c28a8513032e 0x1dc62658770832f 0x40a49bc4570875 0x25c0f241038216) (w 0xc0e19083028217 0x149c29280db00ed 0x474227842a9273 0x12b41f481f09277)) (q (w 0x1c4c2b2493d80b6 0x5fc0b2493f80b6 0x20b2c4930916 0x250602d8003000e) (w 0x10ea4a1c1830259 0x16c0f0843d1146 0x5dc0ba81ca9147 0x251e2db81ac928b))) (q (q (w 0x20a4a4c3470135 0x20e1f783f3061e 0xb46264844b05a1 0x1f7a1f7c24703ad) (w 0x1e824a5c783023a 0x24324a6c809048e 0x44c463841b062a 0xecc318494f80b6)) (q (w 0x1826304880e92a3 0x122255c05b0955 0x16c157404980b6 0xde02d8036855f) (w 0x20d201ac05b0069 0x16c2e5483580b6 0x180602d86008b97 0xd0a055c05b0155)))) (q (q (q (w 0x16c13d434380b6 0x78e02d81e284f7 0xa003c05b000d 0x16c002400380b6) (w 0x7c602d81f0800b 0x220a462c05b1189 0x16c253488380b6 0x179e02d85e6894f)) (q (w 0x42464c05b1191 0x16c487401180b6 0x1c4e02d8712921f 0x242a486c05b1219) (w 0x16c484490b80b6 0x24261cd87e480b7 0x1ed621d87b50879 0x15a42b284b31191))) (q (q (w 0x254e08481c28967 0x22e62cd818f1171 0x15524aac46511ed 0x11ea4abc54d0b42) (w 0x25660e885c3071e 0x8be118822f0091 0x7124adc12703c1 0x5e4034495d8102)) (q (w 0x258608681c692bf 0x1a218dc31b0591 0x10c00f496382da 0xb20d5c1ab003a) (w 0x724b2c40107fe 0x7ec4ad4967819a 0xc01849698342 0xf624b5c2c5058e))))) (q (q (q (q (w 0x145a4b6c1a103f6 0x17dc01f496f83c6 0x5c40784017802e 0x18b201fc51b0a26) (w 0x25aa2fbc347068a 0x23040f0462d800a 0x4ec0d081f90496 0x228c48b4971849a)) (q (w 0x245e093820108c6 0x18b2100c20112b5 0x18b6163824d0496 0xc2408c3f51021) (w 0x95c003495b858a 0x48c0f2497384aa 0x7960d3804c8247 0x1d0c40386a70fcd))) (q (q (w 0x117421d46a78eba 0x43c0e5497587ea 0xd1c04a836a821f 0x25e629381c692ef) (w 0x14ac0d181a50061 0x8e425a856692f7 0xd94193829a92fb 0x25fe29283f506ce)) (q (w 0x18062da88bf0c01 0x22fe08982090395 0x260606186710035 0x123e248851f091d) (w 0x1f343dd837d0e69 0xdbc1b987368923 0x1ccc1bb87bc9307 0x1efa1bbc4911306)))) (q (q (q (w 0x1e62248c52d0a5e 0x1e82296c5970b2a 0x1fa24c1c8090b1a 0x1f8a2cac5890b2a) (w 0x16562ca88090b16 0x26163fc82b30f65 0x26144c3c4cb1111 0x1f5440487f90ffe)) (q (w 0x262e200852a9313 0x20243ea83b70fc5 0x1f7c1db87d0931b 0x1f641db87e6931f) (w 0x83c0e14991901e 0x254e10789529327 0x1fb63f684cb0fd5 0x22e24cac94b0ea5))) (q (q (w 0x12443f949978baa 0x2634264898e8923 0x260a3f9c5750ae6 0x16443d1498f8b12) (w 0x1f9a4ccc80f100e 0x165440788070b1e 0x1e8c2cd87e68b2b 0x14cc3f8499b900e)) (q (w 0x267e0d085ce933b 0x1f324d0c11d0d15 0x16643f149a386f6 0xb22296c52d0f42) (w 0x1dc43b749a5851e 0x269e0d081c68ee3 0x1d9a4d4c05704b1 0x1ab43d049ab8a5e)))))) (q (q (q (q (q (w 0x26b63cb87930f3a 0x1aba353c6a70f6d 0x24540f040138026 0x1fc03b46af8342) (w 0xacc2628888935f 0x1ee440487db0ffa 0xdc43ed48899006 0x165c3d249b18f72)) (q (w 0x7222cbc983131e 0x26843a94983845e 0x1f8c3ef87e10f06 0x1e0441c8750931f) (w 0xc1c14882aa9073 0x26c64d887ca9367 0x26aa33fc4ef0cfd 0x14dc3bb45318a62))) (q (q (w 0x1f2a298c5310f92 0x1d723bbc80f0a5e 0x20043c787fb0c8e 0x24c642489309357) (w 0x16362c6858b0f31 0x16343f385930f45 0x26d611781c48b1b 0x22fa2bfc1850afd)) (q (w 0x1ab440349b7845e 0x20043db87d90ff6 0x26ee0fd89a69373 0x26f606680cf0391) (w 0x1b0a2cbc5971331 0x21424ccc1a3034a 0x14dc3bc49bf839e 0x1e924e1c7cb1383)))) (q (q (q (w 0x27163f488090b36 0x271e2c785930f41 0x271c3f185910f31 0x26743e349c5938a) (w 0x1fe426587fe933b 0x132426387f69393 0x9143cf49c99392 0x273612287a29397)) (q (w 0x17824e7c2450f35 0x1fec400878f0996 0x274e124878e93a3 0x1b0e1b3806d0d85) (w 0x792110c5f30441 0x5fc24941e58352 0x90c3ca417f8916 0x2756036802c8be7))) (q (q (w 0x1e2a2f9c5f30efd 0x1c724ebc7a10486 0x1a2c3ef46ff8dfe 0x90c41c49d98fc2) (w 0x1d024edc7810f2e 0x27763eb87c706e6 0x277e3e986d70e79 0x27863ef84510f55)) (q (w 0x7ee0d081fb0385 0xe24f1c2450f39 0x278a4f2c365064e 0x132e2ba89cb0996) (w 0x27424f3c2450f25 0x18fa424c9ab1092 0x4740d848e391c6 0x26ae264887c8363))))) (q (q (q (q (w 0x724ccc5291331 0x27460e481c30422 0x20843d489a30f75 0x14b6296899a9043) (w 0x266e3ce82430f0d 0x268e3d889a10e99 0x1e243fb86f30eb1 0xde431c49e98f3e)) (q (w 0x47401981e9010e 0x1ee43bc87910e8a 0x7a63ed87fd0ebe 0x1782168c9cd05a1) (w 0x7bc124837990c6 0x1e94379879090c7 0x27ae3fe88090ebe 0x7724f6c9d503bd))) (q (q (w 0xcc16d49ef8256 0x1e64379878285b7 0x14bc3c749f18ea6 0x2f40e149f38efe) (w 0x25343c540bd8392 0x144026867e929b 0x27242b8404d809e 0x19fe4d88888809f)) (q (w 0x22263cf821f0f11 0x25324fac65f07b5 0x22262ba88890d56 0x1e92265c4cb0ae1) (w 0x163440787e90b32 0x16664d6879e8b1b 0x1ebc3be81b10f25 0x14cc3b6494d8e9a)))) (q (q (q (w 0x1eda29ac5350ece 0x6c23b3c7e7066a 0x1e943c889a1103a 0x1db63fe875f1006) (w 0x26b63f0859b0f3d 0x27de3de83350f4d 0x1d443e888530f01 0x1af635e889e93f3)) (q (w 0x227e1fc83fb0059 0x72a4fdc3711029 0x129448649fd8102 0xfec4f649ff8822) (w 0x68420e81c707f2 0x28062f0878a93db 0x280e3aa88530f09 0xb7a138c1f704e1))) (q (q (w 0x18c02e871b0566 0x18c02f83de80bb 0x31406381c480bf 0x201c4d587a280c7) (w 0x135c12c8584818f 0x1f3a26bc05500ae 0x1c5a4d5c7eb0c62 0x96202ec72100ba)) (q (w 0x6541434a0581aa 0x26d610489b4832b 0x281e10481090395 0x282606a80d90181) (w 0x282e293840b0385 0x283602a805309d9 0x3e00782430c9d 0x26a2327c2431031)))))))) (q (q (q (q (q (q (q (w 0x13143ea49a980aa 0x44c4dd4a0f8fa2 0x1f84071873c9377 0x1e240d887589423) (w 0x1d6a509c7f70f3e 0x28563d0878b0362 0x1fb43fa4a178ff2 0x1dc63b887788fdb)) (q (w 0xba2e6c2b30b99 0xe343854a1981f6 0x76e42581da9437 0x1da425c38b1089) (w 0x68c0a04a1d813e 0x904498868a8283 0x24c6423811f0236 0x14c126812f1185))) (q (q (w 0x101c4f6424d8342 0x131440148c38816 0x83444a49ed9392 0x1a8e1fd86a2943f) (w 0x28863f784c90fe9 0x288e40384c9101d 0x20e2512c643069d 0x246241cc9f9103a)) (q (w 0x1bc00e49198482 0x7fc461888c80df 0x22a43f04a2788e6 0x212a3e1c7c30fa6) (w 0x1bc0e147e18b5a 0x1d92037c175128a 0x77a3b2c7a70a6e 0x166c3ce484b812e)))) (q (q (q (w 0x113c3aa4a298fbe 0x28b610b85469457 0x150a327c1ed0c9d 0xe342a54a2f83fe) (w 0x2174327454b8b76 0x1e543bf87330452 0x1ccc0f687bd0f76 0x8a62f9877f0f2a)) (q (w 0x17ce39782430e59 0x150a42ec2111169 0x1642494a31842e 0x28d64d98a3382fe) (w 0x152251bc10d02cd 0x20e251cc38d0422 0x1f443ea8751089a 0x28ee2d485429073))) (q (q (w 0x1d32487c10d121d 0x1d6a51ec7b3089a 0x28f651e844f0896 0x12c620b84b1053d) (w 0x67226cc4d90f75 0x77a0cec51d0cd2 0x193c3bf4a3f816a 0x29063dd87950e66)) (q (w 0x1f5439f898d0e49 0x158c464472586ee 0x11343af45638ac2 0x10624c6c7fd0eda) (w 0xfdc2518417146a 0x229625188a4946b 0x241a02dc17700b5 0x68c4b042918522))))) (q (q (q (q (w 0x7e60fc899e920f 0x2542270c55109c1 0xfec081495186ea 0x254e0d189528207) (w 0x18c2210c42113d9 0x16f40cb463186e2 0x16f61cd8934832f 0x25020fac58b03e9)) (q (w 0xdbc1994005800a 0x162e45a89808667 0x212a45ac3f51185 0xdec437484b8352) (w 0xdd61ba85cc90df 0x22222e6c891144d 0xfe425848898ade 0x180430185ca8963))) (q (q (w 0x9ec25946018b6a 0x42a259c5b112fa 0x153c49f410b8352 0x108627984208353) (w 0xcca301c44d1341 0x11b449e43338b1e 0x102620488b488db 0x1fca425c0091095)) (q (w 0xe3c11b47f38ade 0x11dc51848b588ea 0x85c20248c38b56 0x138e12884e2926b) (w 0x1ae28d806b0a29 0x146e36b882d0c9d 0x150a49ec7390f0a 0x1dea49fc20f08f2)))) (q (q (q (w 0x22c24a0c74b0c06 0x5e409a48b187ee 0x44c487815f02b6 0x56e1c58658826b) (w 0x1eca32cc473118d 0x11c42a4496186e2 0x11e451645498716 0x11ac458438f871e)) (q (w 0x1ee413587909163 0x260645b83de92fb 0x267e410826b06ed 0x141a476c44b11d9) (w 0x11c428349ed8422 0x11cc107894e8a0f 0x10c08a8834944f 0x28b62d2814e906b))) (q (q (w 0xe424c9c1131325 0xbc0f04a31842a 0x268c3d7402d805a 0xa541564a4390a2) (w 0x814202429585e6 0x1d5c22a87ae855b 0x4d2202ca3d0ff2 0x174251ec473041e)) (q (w 0x6c43aa45d18422 0x66a522c79b0f0a 0xbce17a82f3061a 0x38c1ee84fb04e9) (w 0xe0439943dd86fa 0xdf439844fb86f6 0x194a27dc4fb0f4e 0x26446046538b56)))))) (q (q (q (q (q (w 0x291e47a85749183 0x1474289817d01e1 0x1d740d8878e9493 0x6c43a94a4b8f46) (w 0x234a0d8c7990f06 0x11dc2a148d3870e 0x19c2109c2130b72 0x27242b94217842e)) (q (w 0x1f542c8879688ef 0x293e062828c949b 0x20ba528c1c50092 0x28ac3f54a53801a) (w 0x61e0b081869457 0x111e2238a2b0f59 0x1e5c3bd88f10e5d 0x1dec2c8878a91e3))) (q (q (w 0x1d6422686ce9457 0x120c3ff4a558f3e 0x20de108883694af 0x296621d83290879) (w 0xc8619283210871 0x296e21e888f0871 0x13ba453c8a70fd1 0x13be21e84390306)) (q (w 0xbe01780310879 0x1e8c3c7822b06a9 0xc64c887e70fb2 0x1f62115c2c3053d) (w 0x29763e487e706de 0xf861f083e30a81 0x5e60be81790875 0xc9e193832b0871)))) (q (q (q (w 0xc21f1c3550f01 0x28c42a1403194ba 0x151c05b80349463 0xafc1c3829506ce) (w 0x151a05bc3f50a4a 0xd841ae8077037a 0x1d344cb8730852b 0x18c07a43618f26)) (q (w 0x1996108866481eb 0x1e524cbc1d50f15 0x6ac33c48f191e2 0xc8414b8a5a8357) (w 0x1f6432787428cf3 0x27cc520852f0f46 0x297e2d6854094bb 0x49c10288a307b1))) (q (q (w 0x45c02382aa840b 0x296a1ecc167105e 0x137c092482f8592 0x137e0d2852a824b) (w 0x7bc04388e51275 0x1dec451c2b3023a 0x1cbc3cb87930e96 0x192c3cc48e58f3a)) (q (w 0x6c05f4a618f06 0x299619f842a94c7 0x1ca2533c6070a2d 0x268639d872d1342) (w 0x1f32091c2550245 0x1f7c3de87ab0c62 0x27de4fb87c484ab 0x13fc2418189030d))))) (q (q (q (q (w 0xcc40c688ec830f 0x1ca428d87488663 0x8a611487c889ff 0x29a61fe84670249) (w 0x29ae22c83f514b5 0x1e62536c5330f35 0x24da537c7830486 0x63413a493787ea)) (q (w 0x29c60718730831b 0xa401283590df1 0xa60938974804b 0x25d6089856303f5) (w 0x95c4b980030059 0x1e0c53781d6805b 0x6c60d887de84af 0x1d5a4b9c2a1069d))) (q (q (w 0x29ce3ce87af11de 0x115e1fa84570871 0x29022eec5dd06b1 0x1eec3bf84d911e6) (w 0x23ce23386a889b3 0x8a2417c007105d 0x1c0c4104a418a5e 0x15fc2aa470386da)) (q (w 0x15fe22e88c68aab 0xdaa53ac1150831 0xfd42954a7792b6 0x594184804894f3) (w 0x129c20e8115021a 0xac4169430987ee 0x25ea53dc353087a 0x3f432a895b068e)))) (q (q (q (w 0x246c4d9845d083a 0xfdc245848d052e 0x13c448d817e81fb 0x28d407e83290866) (w 0x3f61fb854f0946 0xd44373839f10e1 0x8442f242978796 0xdec40687450fd2)) (q (w 0x1ee43e5836d06fe 0x15941d388c88653 0x159a1cfc5ad0ace 0x238a219c2330b5e) (w 0x2143fe834f023a 0x30431d81eb00f2 0x19ac1c487910186 0x38407187450422))) (q (q (w 0xf2c42883df0dce 0xf22060c3350b36 0xd9c1b1832301a6 0xe242fb848b0186) (w 0x10843ed854f07ee 0xf4c48387fd0566 0x1d1415884c30422 0xb8416b88ef00f2)) (q (w 0x190c31b8881069e 0xcd4060865f0cc2 0xf2c2cd880d08aa 0x6c19487b90f96) (w 0xe6c3e540c1826e 0x1f6c373886e8647 0x4f442943298796 0x4209ec1eb023a))))))) (q (q (q (q (q (q (w 0xbac30344f18b56 0x105c334851d0bcb 0x5f42f285128bef 0x5f62fb841700ae) (w 0x263438585ad0eed 0xe3410888090c76 0xfd422d84168bcb 0x8bc087804888b7)) (q (w 0x19560a3843c821f 0x65611781950091 0xd9a117c1131339 0xe6c16c4669868a) (w 0xa2216cc7c90fb2 0xfa2385c5a304a6 0xbc21f4c0490bce 0xeb2178c2b9054a))) (q (q (w 0x163c40248e38626 0x29f626184cd0ae2 0x1a4e3678693079d 0x1cda174c2e90035) (w 0x13ee27d87ab06fe 0xe843f3839b0f91 0xd1450c81c28743 0xe6c3ee46cf8a52)) (q (w 0x24243e347bf8f7e 0x105c29c856c9213 0x54c14180f094ff 0x6742b6854302da) (w 0x67628f85ab02fa 0xa0633582811051 0xd8a490c0871241 0x2a0604d80db81b6)))) (q (q (q (w 0x4b2541c3b50f05 0x2a1621d851702f2 0x2a1e1a3809500ed 0xafc26a817914cd) (w 0xbc5438a5b0006 0x222c1d2810d037e 0x87a533c99907ea 0x2a2630986990dce)) (q (w 0x15cc34c86131031 0x91c0f385870986 0x8dc3f4820d0f32 0x151c10887370f9a) (w 0x15042db81f30f06 0x298454487e8846f 0x5e42eb85870b4a 0x181c3a9812d03d6))) (q (q (w 0xa3c15c82c310fe 0x117c42b8799001a 0x298608d83f5039a 0x2a260a78509118d) (w 0x163404381db0ae5 0x222c10884ad0e6e 0x7ac096810d121e 0x135426181cd048e)) (q (w 0x215c3cc843d0236 0x117c1fa8a890ea6 0x76e22b84d10fd2 0x1ef2545c2a50721) (w 0x2fa546c7e70a5e 0x2340748a8f8102 0x7fc31e8a8c81d3 0x76e3e681db0f06))))) (q (q (q (q (w 0x47a046c08d151d 0xd0c04c8a8d81ba 0x684031808d1516 0x12409681f303fe) (w 0xa9c003843d0036 0x231c41a828f054a 0x117c20b84d509a6 0x2a344bb400787ea)) (q (w 0x23604a8437025a 0x1e5439980e30799 0x1a743218663069e 0x37a04cc5730d32) (w 0xd74155804501f2 0x299c28240df812a 0xafc2e8885701be 0x37e1fa845f082e))) (q (q (w 0x3e61df838506c9 0x37a1a1c1a5135d 0x3e41a181e304b6 0x13544b58095108e) (w 0x215c21d843d09a2 0x117c1fa802f068e 0x994303896e81bf 0x3c404680f90686)) (q (w 0x20d442b8053012a 0xfd41d281a5144e 0x181a046c34708be 0x25628b85150b6e) (w 0x1ac1aec5a50aa5 0x254256849f0bf6 0xc44782bf02f2 0x137c06f808d14b6)))) (q (q (q (w 0xfd401783a5068e 0x127c142408d88be 0xb2402b80f10aa6 0x27c0c089ee812b) (w 0x1dc04a885d057a 0x289c22f883510ae 0x16942d583f5034a 0x25621b807f0a42)) (q (w 0x2540ff82111439 0x1fc290808d034a 0x25622f83f5005e 0x27e22b84d314d5) (w 0x10ec52c84d50005 0xa1402b80f08007 0x12420b82a9134a 0x27c001809503c6))) (q (q (w 0x694513883510ae 0x2341fa845f005e 0xb244308552812b 0x78c02484170552) (w 0x2341fa845f106a 0x25402a85a50b56 0x10ec2668552813f 0x27c1a18093025a)) (q (w 0x289c290809500a6 0xfd422f802f034a 0x1dda04ac5a50b56 0x12bc01e88f1043e) (w 0x27cc1ed865f0cb6 0x14140dd80d101c2 0x222c20b82e3046e 0x215c21d88470a12)))))) (q (q (q (q (q (w 0x1b9c2c383f508be 0x16ac1d083ab0b4a 0x27e2db885d06ee 0x29c1aa85570fb1) (w 0x15d434c8697095e 0x116c11184970eee 0x47c17181c50482 0x27c09681f303fe)) (q (w 0x14c164885d06ee 0x1c42c38a2700aa 0x2342d286e700ea 0x2540d2852b0742) (w 0x16ac22f83f5005e 0xc204fc2b10b6e 0xa5c3a240318a5e 0x1e943f487910fb6))) (q (q (w 0xc61148031101e 0x18ec1c882bd0256 0x3dc1bb80d10376 0x298a053c3ab07ea) (w 0x37e108866501ea 0x29c0e381ff0061 0xc21b80df06ee 0x289c42b82b1013e)) (q (w 0x169403a80710b0e 0x2540d2852b011a 0x16ac22f83f5005e 0x9c43d140038b6e) (w 0x1cca04fc7430eba 0x27c297879501c6 0x1a7c33185d507b6 0x88c3bb85770d3a)))) (q (q (q (w 0xaac0e2824110ba 0x105c0ff811f133e 0x130c26a8509025a 0xc22b843d03b6) (w 0x161c5138857008a 0x1694373807500e2 0x69429583a1011a 0x117c1fa802f012a)) (q (w 0x21ca001c5b70b56 0x24ba04fc1a503fe 0x2a1426984d50592 0x105c154830d013e) (w 0x1c400181e30092 0x215c2d580950a56 0xbc0d28a27106a 0xe04683f508be))) (q (q (w 0x1c61fa88d908ad 0xc204ac1790bad 0x25409684610b1a 0x23442b839105ca) (w 0xac42a0836d03a2 0x289c0018a2f00e2 0x117c1fa802f034a 0x2540968a588063)) (q (w 0xc204fc31b0592 0x27c1c582e30e32 0xc517854100e2 0xbc0d28a27011a) (w 0x752001c3f508be 0xfac06840318d7a 0x6fc096809507ce 0x112420b81e30376))))) (q (q (q (w 0xe441fa8543051e 0xae40e885410682 0x117c3548a2f00e2 0x13442a9408d8006) (w 0x12b4458808d0876 0x11240d9852b082e 0x1c414c8543051e 0xc22f86a9145e)) (q (w 0x21543cb408d87ea 0x1c204fc7350f9a 0x29e15282b910fe 0x1a641ed83110fd1) (w 0xc443bb41c78cbe 0x29841ed865b007a 0x1b9c0e384af07c6 0x28405f80e10742))) (q (w 0x20449b812d00a6 0x6c0f185090562 0x215c43f841700e2 0x16ac2c3800b07ea) (w 0xe4429e88210b4a 0x16dc22f8003014e 0xa1811a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,13020446866),(1,75264524642111615153905826),(2,13825851550),(3,41377110021326660521899410088745410722),(7,7600923349564026765375),(8,9445872513899807940789),(9,1261091464453488645),(10,1121528813735911607),(11,30225949629676305581735940),(13,13423149193),(14,85772108734610),(15,1026915284316102818),(16,121509458256066),(17,1008927823371681944),(18,188030850367495),(20,1071983720276615337),(21,1130506872912519316),(22,631411686762739092706796355746),(23,8560329705972988919954),(24,93701122830914393263759398),(26,11275534473),(27,13423018121),(28,1035941177416278210),(29,66801121355896757796634760),(30,3383679),(31,633898146676441610717519790248),(32,1148557009912471767),(36,13691617436),(37,1153058409375342775),(38,628946084140266739667064602770),(39,115461271264321232002080862),(40,113812473921682),(44,11678343333),(45,15906611389),(46,99140403674553777119756305),(47,12987084341976316444689),(48,13577380161132323209233),(49,828761849185181853),(50,68915708522567426532245652),(51,864779649745649816),(52,1080961229026328744),(53,633898146676441619514552549552),(55,71635791616700342242345112),(56,596757225156518136225857863842),(57,819753549076562071),(65,633897843965326329546490314912),(68,77380144655277889508679840),(70,77380440019379493696610466),(74,77380144830941917496344751),(76,261362115723663552627888293828966606159892),(77,819742003801809042),(78,963857191877664914),(79,58490575604183887243813445537062649942),(80,41377110001517503756572596636990480546),(84,3481897),(85,139104396091548),(86,46527523607450067371303857415751122964),(88,4694557342522450912009904935724221647464636424),(91,75264192600717190279798952),(94,8006733704237640089753),(96,23204159858160305531986246823908095217645207953449),(99,945862361195968168547245326439),(109,7969961829224420728983),(111,338959623455368173958872102564472126881940),(114,58488628203154346594303754532284317700),(115,188421),(116,55617340025842873998188680),(120,864788446912544936),(121,1008894837821505688),(122,67706930276905387436548254),(123,1008911880453079192),(124,9187491976835109216406),(126,628950013370559432145583538375),(127,9224317896142966136995),(129,8818575089416113823907),(131,1040435979809480854),(133,968378385771577491),(135,61662338072320388378099860),(139,810742502202319010),(140,125358017413317),(143,1121500773102297238),(144,1153058409979633880),(145,9408663734191960432790),(146,8671014676765800259753),(150,819750800968704162),(151,1035923583082487970),(152,1035927981128999074),(153,1121522215726686392),(154,574473699912481836888856273032),(156,1153060608600219836),(157,113262516822174),(158,272378244514415684236087730212),(159,1144036913785069735),(160,1031425481885638808),(165,3449129),(167,1153058409979224233),(172,70126146975196100158628006),(173,1121522216397775032),(174,972895731105652759),(178,75566571647587285130903714),(179,8560320698774137094308),(180,1080969476370210990),(181,8781708636060866953378),(188,1044962122311016623),(190,5192893616968946859784894762655919),(191,9224435015574619766959),(195,4103829884945323142692797059140223171925205096),(197,911162558709718157057434427433),(198,435582699598834263633028311355488324337668),(200,3547433),(202,505137873709823067874733064348),(203,76473450493255292561400001),(204,76473450484245892672528553),(205,1080987069898670284),(206,23112793722778603221150899209452720500285871030437),(207,1080969475564880044),(212,1153060608600146101),(213,564556275180358766082416378002),(214,1153058409979502793),(215,9445872513898734166197),(216,93700237531319549295919200),(231,3137889),(232,1153058409375244441),(233,2596462900193347171148377971400777),(239,69520023853916902279889046),(241,132507057823900),(242,106664910282911),(244,42207654350278708669442454279638990868),(248,633901773896640339969205616844),(249,1121523865061089461),(250,12987079853770187407440),(252,1139516820879220884),(253,846777347407683748),(256,8523265057399156056214),(257,1035941177416278213),(258,75264192600716638376313001),(265,136905372475561),(267,1121522215793533081),(270,3514697),(272,210560637960234),(274,1153058409375342761),(276,76170591740942545474224212),(277,69823804956935886315487427),(278,108504929485404421688164360),(279,136351589933221),(294,616563659920014688778083123359),(298,103371644088248678528843870),(299,93700016026269973375025174),(301,139650863194294),(302,26296830116539008679338009),(304,9372026984762365698230),(306,1071983720276877513),(307,1153058408301600951),(309,1121522214787014809),(310,112712828297396),(311,42207735400667197551109233175706402857),(313,1540284404780949574),(315,792320314347832161333032591385),(316,9482495752530923241638),(317,139103322218668),(319,1720445434923327550),(320,5213195827264927494593062068494472),(328,13826089157),(329,1126024164878606514),(330,41376927440019798764282070636529336467),(333,1035952722691031239),(341,112163609419970),(342,1153058409173934249),(343,131404995747998),(346,54504960150234700186596397130119979033),(350,71939646596776409353797790),(356,963883583378350274),(357,574473699433001613256558190728),(358,1080987069898670280),(360,5111642627785618792031607518208070),(361,12617964799721787023385),(362,1080994218402152605),(364,871585957879326427643212660768),(365,812120100794327293746164867097),(368,812120101089506725772176728089),(371,1153058409174016169),(372,128106460676233),(376,70126220964849223313416328),(377,594281344819634416248291901576),(379,71335183677961894438019221),(385,13691871431),(388,75566534727074790765928604),(392,14094177263506701672542),(397,963885232645791938),(398,8560293671679284551816),(400,1044962122311262411),(401,139646433239133),(403,1044962122311393487),(404,42207329618776995811969894821321678921),(408,275402446962762202715248378171712243311000712544043012),(409,106390158108042179646234701),(411,14093889002891899494462),(414,69823657405494696363671704),(415,2617376772),(416,72846340961481333518287016),(417,945855438087438483),(425,3383639),(430,9482761498998228263146),(432,8782778592431525577799358529208382),(442,38690312164586949588885566),(443,123159664853081),(444,38690312196092903446470694),(455,136902687924377),(463,9335178538108912935093),(464,16913268829),(465,71939646596776409353871506),(469,16913268957),(471,1144046262788374758),(482,9445881521097653362847),(487,14094177263506701672558),(489,1121527164602982598),(490,7139725127291178542430128850870297),(492,574473397570418532980345864354),(494,3925366737640988578984114310128683342558068761),(496,1121523865665396945),(500,76473118411324069504188572),(503,11437553318590484504598),(514,1080990367829262441),(516,70428378623756191166537896),(528,1144042955796766823),(529,1153058408301600949),(537,9335178538108912672949),(543,14093889002892570714206),(546,1126029114828538034),(547,1035953272043929705),(548,1044962122512498852),(552,13208364209916567281737),(555,1085498367584018630),(557,1062976521022021828),(566,77380587633869977577865417),(567,8892393618949312782505),(571,115461271264321232002080830),(576,1630365194897940557),(583,1071986469458493610),(584,2064612),(586,9224430507026988785826),(588,13355951676603929239594),(595,130307900350620),(597,139104127639708),(599,3449175),(600,41875550224955790930021937429591122092),(601,1139548160853287093),(607,1135037413930598557),(613,115461049885357058257051742),(615,38690312124049605140078617),(619,77380661380303428932599990),(620,64684615718845666286010438),(623,1126024165750907027),(624,1153061708111732943),(625,9445881521098995540143),(628,14093884491596361900119),(629,9187550532427633582244),(631,628946084140271246017618886854),(632,76473782584190964281680053),(634,732894659248600801855731433497),(635,3481929),(636,316951037621258197953403347017),(637,1008916277895045205),(639,450660954792535819645646020648),(642,1121528813870317752),(643,9445854487954077450393),(647,3023201),(652,1540300897455366214),(653,3468384250457722642457),(662,1135039062526656641),(664,2064564),(666,1867956),(676,9445854487955688202424),(677,1121523865665151129),(682,77380661420837475853197487),(689,636377653311096771622953459876),(703,8707903660214080413865),(709,75264081852675110420553876),(710,1144052858851164289),(714,1144052859925168257),(715,1144052859924906113),(716,886437612311621326649788203072),(719,3416427),(734,12987084341975980875856),(736,248),(737,1153058408301502617),(738,3481959),(739,1769956437951381508),(740,3416405),(741,139101912703165),(742,619045283872175326240882221237),(743,9334921797192333541524),(744,1121523864993964185),(745,1153058409308528856),(746,3547457),(748,342297762009759748),(749,1121515610670022728),(750,1932092624492609558),(751,9187505488726120464470),(752,1720445434923434039),(753,3137883),(754,345768261881400014419424264422755910492286),(755,139104127590556),(757,3547417),(758,3449113),(760,3514649),(761,864791194214326296),(762,963869282814124084),(763,5192893616968946859784894762655920),(764,1153058409375342773),(765,1121528813937500375),(767,2892123),(768,1139548160047980737),(769,13208377722364716572713),(772,115461787854164013800415294),(773,1139547609419489464),(774,14093884491596563202113),(775,1044962122310148135),(776,8438017250203577193968664561778743),(777,3449143),(780,3547447),(781,11437553318590484504614),(782,70126220951336225340956838),(783,8518876981115259890546185435398148),(784,3416411),(785,856686849419560082224304930820),(789,1148557009039925468),(790,8523364145388058042551),(792,12618036868861838139465),(794,1540284404780949526),(795,3449161),(796,217894373905014531829954412552),(797,1121523316177961144),(798,1139547611097522360),(800,1396151622371303446),(801,3449173),(803,108203546810446375008264233),(805,1396151622371303462),(807,1396163717603188761),(809,1139547611097129129),(810,70126220951332925262340261),(811,129662016957052695708631120),(812,9187541524128665608361),(817,3514721),(818,1121523314298626201),(820,972895730301165718),(821,9187446923243293974664),(823,3449191),(824,1121522215793655977),(827,14094132197271777501249),(828,8560329705973593170078),(831,5152326321277028183824546396962910),(832,819747501359243321),(835,8634112177563251892320),(836,911162558709718157057434591273),(837,13208377722364784074790),(838,3383607),(839,9187564045975294607524),(840,1071984270166769859),(841,31905163614336883174998258694912221225),(842,1117015866313211993),(848,1544765462204956694),(849,1126025815018348707),(850,4685869359322553049113),(851,446492340950471451380434478338919046512710),(852,1153058409375244457),(853,14093889002892973400158),(854,13208377722364716834889),(855,6789226077373867524248),(857,1474612),(858,1396185707231764502),(860,115461271264294843723014238),(862,139650863120447),(864,84),(865,65289927305006456960729237),(869,8338932739496235008195),(871,64987548177063320734720146),(873,1148554808607121561),(875,12617996333166656675865),(876,1008928922883293336),(877,732894659248564768110910160904),(878,4169401054355387367428),(881,8375794705192021311634),(882,60154584795369760314803831409580490756),(883,139653010866271),(885,8376907545761727824966397731061764),(887,1376296),(889,38689795655735291723309097),(890,8191322758108935610527),(891,1026943874704900191),(894,1867876),(895,12987516704583108460561),(897,9445854489055132827737),(899,9445602264933327044641),(901,77078355922232001445494943),(903,34156176276248285511991300),(905,9445872506752915439797),(914,846827762516191716340669808752),(946,13423247432),(947,9298167929425630208081),(950,5152311464786228842964236245016680),(952,9371999958213174616116),(955,17047715966),(986,70126220951341722899071142),(991,125359358771293),(993,103371791662201263306391574),(1008,9335174021312796876981),(1014,9371999958216395841636),(1017,945858734049718605652673159230),(1032,1040457421293019305),(1033,9187528013321461309521),(1034,33249297426092078463115337),(1035,11437445230550160171049),(1036,11437373172956122243097),(1037,1062975421309026341),(1038,2941239),(1039,1400679964231917606),(1040,123159665246297),(1041,123160135041213),(1042,3137833),(1043,2941225),(1044,7932955736791659724953),(1045,8338730055519884828711),(1046,2810167),(1047,574474002033391397288128397470),(1048,871548477452536443168008773657),(1049,9187527992980496220224),(1050,8892375604550803300525),(1051,1148554809278111897),(1052,4868347821978718897564501338996792),(1053,3383655),(1054,9187518998432269516950),(1055,9224444023324234539210),(1056,1720444884026638391),(1057,1121528813870391512),(1058,1153058408301519029),(1059,1121496924677259414),(1060,5111746645578556504162482602868840),(1061,8486470648993630453907),(1062,38387564160299237514862630),(1063,106390195001530327400898633),(1064,871548477452536443168008872009),(1065,13208364209916567019561),(1067,1121528813937238197),(1068,75264229485196483270402144),(1069,1544804498559189054),(1070,1121522214786998425),(1071,1130525566757953686),(1072,1085496718383702214),(1073,38690312196089054149001241),(1074,8523395679932774949014),(1075,314470925933343356385589911593),(1076,9187518998432739565704),(1077,1153058408234393753),(1078,1720445434923302977),(1079,2596428234849711257023324615254089),(1080,2596388618048186536256527084740633),(1082,115759370031484460199510048),(1083,14363025571),(1084,633901773896640311377809154210),(1085,38386863157014934019563545),(1086,1720445434923434049),(1087,1040457421158785193),(1088,3481969),(1089,1153060608599883932),(1090,9187550532427633672358),(1091,1616840650576674838),(1092,945858734197148425462087671902),(1093,1085497268072390820),(1094,1126024165750923445),(1095,131405465313438),(1096,9224412494276874133685),(1097,75264192528649149941842056),(1098,1148554808674230456),(1099,1148557009912447198),(1100,1616826354845016102),(1101,1121522216397775041),(1102,1062975421307985957),(1103,125909316329618),(1104,1153058409174081689),(1105,3800421132487614603289),(1106,1139539913912131748),(1107,9372026982012914884704),(1108,12618144956902162472982),(1109,77380439803179768446894134),(1110,1139539913710534820),(1111,1139539913710731452),(1113,136904768421977),(1114,1148554810352017561),(1115,2892097),(1116,96718234970215894479085593),(1117,115461049885321873817739358),(1118,1490998),(1119,8449478083853298245780),(1120,968387181864665239),(1121,1139547611097014425),(1122,71637525813306903976362153),(1124,139101912670389),(1125,594281343638898661648959307912),(1126,106389641527147772961693761),(1127,8855513644349823500479),(1128,71032915230477703380844706),(1129,1121514518205628585),(1130,6957131441634081267902247086374916),(1131,1076483471210889374),(1133,596757225156504625426975752354),(1134,1139547610023649464),(1135,1121520016770474165),(1136,1121520016703365301),(1137,123160134983836),(1138,569517102982186729793553367104),(1139,2892087),(1140,1121523315305283753),(1141,14093889002892973400126),(1142,911162558709727163708074434608),(1143,7464243680950084929600145395818537),(1144,103371053648305536340049984),(1145,1153058409308135593),(1146,948300759297920697954386583577),(1147,1139547610493231288),(1148,1540300897455366166),(1149,64684652652883257077194898),(1150,1153058409979584713),(1151,1139547610493493449),(1152,14093889002892973400151),(1153,1153058409308496073),(1154,5111756551216446610158013136617644),(1155,1031425481885638804),(1156,16644833373),(1157,136901614280841),(1158,8744675526429528965284),(1159,1044961019980849315),(1160,995405482033348757),(1161,1720445434923434081),(1162,6789217068525211025559),(1163,72846304045463092529086633),(1164,1121496924676415511),(1165,126457461932231),(1166,1720444883153985591),(1167,1121500773102297254),(1168,1540284404713578521),(1169,1148557007965921461),(1170,1121528813735911605),(1171,69520023853918551547347096),(1172,968374537346662553),(1173,8560329705973257380003),(1174,732891938021772498227228344345),(1176,41375933497942608462300287357655253095),(1177,864796144030826647),(1178,1153058409173819545),(1179,1085498367584018598),(1180,1022439721631121555),(1181,13208332667674530603049),(1182,564555669647186481034843316289),(1183,1153058407294869673),(1184,886423103283045288725422334016),(1185,1076460377775333538),(1186,1067454278904684692),(1187,1121528813467656393),(1188,7933050311282644942999),(1189,8486511180284925648935),(1190,93700237423233158239027272),(1191,70126147164348934111248553),(1192,1540287703919812681),(1193,1121499673456353443),(1194,9335174024611331842232),(1195,1148557008301646014),(1196,633900564601858820065830699161),(1197,1040449724778561682),(1198,6936804533563976556697),(1199,1080961228892078247),(1200,8855337936884683432021),(1201,1080961229026295973),(1202,127008827957394),(1203,121506236637330),(1204,1040432131384615062),(1206,1040435979809628329),(1208,927847638929694901),(1209,12544673229832528240660),(1210,636377653311096771622550806697),(1212,1022418282630906004),(1213,9224389965832638709941),(1214,76775977055486095714222134),(1215,8449631221636073586838),(1216,97021019827456608211435552),(1217,7527140876319328600212),(1218,8855473093253559672903),(1219,314469112581547970930959638598),(1220,42207857223901414881890676387338764376),(1221,1126026914529951907),(1222,628944270603787700557157744753),(1223,7261696920056801952941164018335840),(1224,9372081019710214209631),(1225,9187509976388265722025),(1226,8486511180289757937703),(1227,93700606277005850618298406),(1228,972895730032615603),(1229,1035933479626129471),(1230,2031844),(1231,9187509996181689655385),(1232,7261672145537692869783236364795928),(1233,7261682054498173165445933305495607),(1234,963883583378350277),(1235,828762948898160788),(1236,113812339941558),(1237,846820508518507072122249740361),(1238,8634085138374375383146),(1240,1144031966519083097),(1241,13624737989),(1242,7527140876319328641172),(1243,8449527626197978390676),(1244,886441239310459122617369034876),(1245,1031424932129874068),(1246,995395035397914781),(1247,948300759888230020211754573897),(1248,139650057355349),(1249,17047126142),(1250,1144046261781397633),(1251,1080969472343269473),(1252,1080992568865448047),(1253,1053947874444656703),(1254,1135012667737473087),(1255,1026926276680384575),(1256,75262569062031781012930706),(1257,1135007170179334207),(1258,106663500767381),(1259,1080969475899916351),(1260,886435798775290874986805067814),(1261,767592345487634866357978972216),(1262,136353804386393),(1263,846821716927538632809194913847),(1264,886434589628002243432791408727),(1265,1035933475935141951),(1266,569517707998579934010405306518),(1267,900825487113781311),(1268,4746653357707716867150254787346492),(1269,5152326320066700267527535168831548),(1270,9445854489603344867481),(1272,4543735175205383235987021033635900),(1273,16912924726),(1274,126941933862919780065542176),(1275,1080987069293690961),(1276,886434589258986329051547631702),(1277,33249297426092078395990089),(1278,6936804533563037032601),(1279,71637525831346041698820274),(1280,115461271030077976218566766),(1281,886433983615421818738525921380),(1282,864796144030826657),(1283,7121289988698977624212),(1284,7969853728537095381128),(1285,8597214187470506623157),(1286,1080995317913796767),(1287,8855473100950074122326),(1288,8634085116382598930465),(1289,93700385132293736736555114),(1290,93700606322080336912973927),(1291,93700606493222621251174512),(1292,106663836426386),(1293,1153058408905498777),(1295,1148554808674230453),(1296,9372026978706796634212),(1297,9372081028500267327591),(1298,15532572889613376978964),(1299,9187509997278986649769),(1300,8486511185784698970214),(1301,8855301946573256122422),(1302,1148554810351853737),(1303,1153058409375260853),(1304,633900564306683887243614552257),(1305,9224435015574619766949),(1306,9335178530412063137992),(1307,70126147164357731076710563),(1308,9445854489604955480217),(1309,1148554809747972280),(1310,75264118804708954893262984),(1311,4665491530434274064884197269643413),(1312,76170591740942545474224253),(1313,267919559761726742399020923493065265183513237116330039),(1314,93700163600222567883661412),(1315,2596462895357311828775236016783385),(1316,633898146602654634422681567400),(1317,93701049043938105942311015),(1318,8855401031262616412246),(1319,77378373745326615895974037),(1320,5192801996408463664622076828188844),(1321,70126147164355532120555688),(1322,61149234365373139337339618524224372839),(1323,109416642166183213734395946),(1324,1044962122311262374),(1326,11438116350466649931928),(1327,1139547610493493464),(1330,13208337187766832070660),(1332,1121525515335098537),(1334,125357211164736),(1335,1008911881861857343),(1336,7379382229958327279649),(1337,500933863469457575034460376672090383499361),(1338,8707908163813707784365),(1339,69823657405502941358637202),(1340,1126026915805282482),(1341,8377209640310173060249291330084889),(1342,945861152233448777179477057630),(1343,5132066195198509720618911250546876),(1344,534855084482612888824553070738),(1345,1008906380612722742),(1347,968371787091050643),(1348,616566986163339786563505004713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1090499,get4 s1090499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1090499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c22b8a8900e1 0xeac068407187ea 0x8440dd81bf01ee 0x16dc42b80a10a0a) (w 0x14c0f184490b56 0x105c2848937025a 0x21fc04683f508be 0xb140018071051e)) (q (w 0x1a038c00300e2 0x2342db80030a12 0x20bc07481e2800f 0x4ac1c8801b082e) (w 0xe8c162828f0586 0x81400383d3126e 0x1c40f981ff0342 0xc005808d0b6e))) (q (q (w 0x203a001c3f508be 0x264418840079482 0x297430986990a5e 0x13ac003c0070452) (w 0x215c2c385a50a12 0x117c487821103fe 0xc086888b095a 0xfe269803e80e3)) (q (w 0x342a082e302cd 0x117c001810d0836 0x16dc038408d87ea 0x7fc0034071811a) (w 0x12b42c6890f0422 0x1344001810d1116 0x117c42b807108ae 0x1c0d68166800f)))) (q (q (q (w 0x34086888b0a12 0x115c22f800307ea 0xe2c0b3400780e2 0x115c2848541000e) (w 0x34086888b00e2 0xe22f83f50006 0x12fc4e88177047d 0x1e12003c1a30012)) (q (w 0x184c01880718a66 0xc635e85790d32 0x1dfc3dd887b0e65 0x1d12018c0310f2a) (w 0x1e943c887db0a36 0x3b41f883b10062 0x142c00380ab0752 0x17ec51c800310ae))) (q (q (w 0x79c2a0836d145e 0x130c22f85b70a86 0x3342b6400789a2 0x2922018c1bd003a) (w 0x72411c88c90672 0x154c4c540318062 0x68c01885fb0692 0x28e435485430012)) (q (w 0x1c22f85b710ae 0x1344269888f0236 0x21842008439087a 0xc248400788be) (w 0x1c46d851f0966 0x117c2db8a2f0d52 0xc6c02b803e800f 0x12cc24840318592))))) (q (q (q (q (w 0xe2c01888db0a3e 0x1aa442b85fb0a82 0x117c00185b7145e 0xfc200892a807f) (w 0x17ec42b8031000e 0x16dc2a0838b0d52 0xf842c2400788be 0x10ec0968181012a)) (q (w 0xc62db845f09a2 0x1cb422982a305b5 0x7543c287490efa 0x193432884f70c32) (w 0x23629987ce807f 0x4b401f832f0129 0x15e4261843b0236 0xee428c84af0d32))) (q (q (w 0x1d1201fc8db0562 0xfc3dc879104ba 0xc435e84d9011a 0x341ff88db0562) (w 0xdb41c581e7000e 0x28bc35485410a86 0x215c2db8a390bf6 0x1242003c00308be)) (q (w 0xe6c43a40318c7a 0x146c3c885930cee 0xfe28d877f01c6 0x2363e785330f75) (w 0xdf41da88751239 0x1e3c3e4880f01c6 0x1fd204ac7430f46 0x7dc05640a18a66)))) (q (q (q (w 0x29e3cc87530e6e 0x1e643c1864f0e6d 0x47c04288f8815b 0xf42ba80e98482) (w 0x3b632f865b095e 0x203a07bca110f3d 0xc0184177876a 0x6f61dc84f88063)) (q (w 0x1b6c16f842511d9 0x19840a586371102 0xcc07183df0cbe 0x71e0c7844b066a) (w 0x1e442c784c91225 0xe6c3bf41db8f0e 0xe043a48681038e 0x87e3be872d0f06))) (q (q (w 0x76c1da86570d39 0xc8c0e341db8f22 0x20243fe875f03ee 0x224a0e3c7b90702) (w 0x19a114c1331216 0xc741f683f30192 0x146a033c2cb00aa 0x1d143d2823786e6)) (q (w 0x8fe3c887db0f96 0x1cec12ec8670e7d 0x1f52138c87b09fe 0xa163a887d110ce) (w 0x97639d825d0e51 0x1d3c3e088670f89 0xa14138825d06e6 0xc4c4de83ac84bb)))))) (q (q (q (q (q (w 0x41c08188c084e3 0xa4085802f034e 0x49c22e83f514b2 0x10f2017c811058a) (w 0x40e1fa83d31286 0x19ac41480d501e9 0x36a083c2110342 0x6840d1807312b6)) (q (w 0x171c24e818a80e7 0x18dc44082b50c5e 0xe5c32f866105f6 0x36e19a839b1062) (w 0xbd2085c1a1129d 0x21920c5c2f3063e 0xe8404a41a78706 0x1902142c58d0fce))) (q (q (w 0x1e8c3c7831102ba 0x150c0dd856682bb 0x6ee20b841f0a3e 0x15b214bc3b310e1) (w 0xfd421e42a384f6 0xba41b442b588ba 0x41c494809102a2 0xf7a0a8c5d10712)) (q (w 0xb82161c0e30702 0x10ca164c92d113a 0xf1400242cb8a9e 0xb6e2d484e309c2) (w 0xe641b683b507ad 0x15342b6860b0ffa 0x8342d784330466 0x9141da857685bf)))) (q (q (q (w 0x1832172c54d0ffa 0x1e7433d803d076a 0x1a0c331833505be 0x21ac3e842e98f5e) (w 0xe6413b88cd0e76 0x16742b385650446 0x63c17282e90ffa 0x19ec01e82df0f3a)) (q (w 0x1a142ea86830cc6 0xb7e3ab87af066a 0x17e439d88b90f39 0x5c403442e583a2) (w 0x94c1288023051a 0x160c06486d88047 0x27f2011c0230512 0x94e2f382518822))) (q (q (w 0x10cc106859d12b2 0x11ea174c2330a9a 0xba401186010716 0x10cc1198a1f1246) (w 0xba62ce854d041a 0x1cc43d382370ef9 0xe442e942378f52 0x139c0078a6d0782)) (q (w 0x16042c1879d09ca 0x90408e854d0b3a 0x1ad440c81d9047e 0x1dec3cb80870f2a) (w 0x23c432886190e5e 0x83c3a581ff03ce 0xc74179400f841a 0xa4e149841685eb))))) (q (q (q (q (w 0x1fe43ef83d50f5d 0xe6c04c42fb8e76 0x1f043ef89c906fa 0x295a04cc73b0ffa) (w 0x167c440848314aa 0x27242b986970d36 0xc6e4c68808861b 0x26a42c0832b0b05)) (q (w 0x1f3c49e879a863b 0x14341f385408647 0x11ac29a432b8b5a 0x15a41d488828703) (w 0xe1452f43838a9e 0x105c18981f0874b 0xfdc251854f0aca 0x524189861c8753))) (q (q (w 0x15021dfc419082e 0x183c16e43c18b4e 0x115405484f70db6 0xf361dc8986878b) (w 0x5a1eac40300e1 0x11f413782270936 0x1e2200bc6b70e22 0x13d400b839f0a9e)) (q (w 0x1a4c34c84970296 0x1dec515872d079e 0x14dc3b0820d10d6 0x11cc3c587490992) (w 0x1e1c1ea878508d6 0x79c2a084430efa 0x5e3c885ad0a8a 0x5a113ca2b079d)))) (q (q (q (w 0x28140414017870a 0xef42aa86011352 0x11ac00b854d12ae 0x16b416783850a82) (w 0x11443c0877f002f 0x19bc22184710efa 0x1e2c26482270d32 0x20e2041c7910f0e)) (q (w 0x28f435680170d02 0x28e447f80370efa 0x1e243bf85370ec2 0x1a6433780830752) (w 0x16b43bd86bd044e 0x1e443c3878b0992 0x89e1dc89fa8107 0x76a137c2e90bf1))) (q (q (w 0xcd42c7839b06f6 0x5c4f941db8f22 0x1e443c381bd0f02 0xef63bf81db0f06) (w 0xdfc1b888ab0e59 0x5c113878087ab 0xf541de85890f1e 0x1e1c3c884c90896)) (q (w 0x1dfc0ed87830b76 0x5e3be877f00e2 0xa22038c4731475 0x7920edc20b0466) (w 0xabc06c81e1058a 0xa401781271022 0xbe07d812c8053 0x20a207dc4ad08dd))))))) (q (q (q (q (q (q (w 0x21743e7412d83fa 0x188c42884990f52 0xe6c310859f0cc6 0x23ac3dd86970d3a) (w 0x1f5437387cd098e 0x170c2c385ab0b5a 0x153c38d87d30fae 0x1c3c24241e58a9a)) (q (w 0x131c072839d072a 0xf2c37f86970b3e 0x240434e86630772 0x7fc106832281cb) (w 0x1e1c327873a855f 0xdcc3e743958f3a 0x1b8a191c3230e72 0x210a1cec3fb113e))) (q (q (w 0x3ac06843bd871a 0x1304266890481d7 0x8244a289b7136a 0xf86243843887ab) (w 0x1e343eb83b9099d 0x25b21f1c80d0e82 0x16bc2fc43e792e2 0xf8a1f6c46707d7)) (q (w 0xf9c1f683f193ba 0x68c0d2804c87e7 0x161c1f9404d8a4e 0x8041f843f38b46) (w 0x8242e7801d00da 0x1141f685a30b0e 0x14a4115804c8403 0x12a41f982010a4e)))) (q (q (q (w 0x16cc2d183150616 0xb5403784ba8403 0x8ae0d083f080df 0x1bc11583f5129d) (w 0x161c1f682330412 0x80610085b30b46 0xa6421e812707c5 0x70c29581090002)) (q (w 0x15642c382330412 0xff41f685a313ba 0x8ae10084ab00fe 0xff4002867911a1) (w 0x8ac0d083e28533 0xfb42d189dd0b0e 0x407582988457 0x3ae0e28a07034a))) (q (q (w 0xff425581250456 0x157c11982090402 0x8cc10480ea8403 0x3ae1fe81250956) (w 0x1f1a115c0dd0de9 0xfc63218909069e 0xfce4068a7d0fc9 0x20342b982491505)) (q (w 0xdb41f8869907e6 0x8ac143814d05e6 0x121c14f82a10232 0x10e421e80550986) (w 0x684000895b0532 0x8cc10485290346 0x16cc2d1858707da 0x49425184a90b6a))))) (q (q (q (q (w 0x31403f807907fa 0x466255855f01d6 0x424092c3450001 0x1fc08c81c30a56) (w 0x8241fe84ab01d6 0x3ae2ac855f0466 0x253c2e782d50039 0x8242928529068e)) (q (w 0xfb453c899c8233 0xc9c19e414d8ab2 0x1344ad84ef00aa 0x53429381a1034a) (w 0x804075811901fe 0x16cc2d182330412 0x1a541f1404d8ab2 0x1342da858708d2))) (q (q (w 0x23ea075c5a307da 0x25a44b681f900da 0xd1429540eb81d6 0x25c084805112ca) (w 0x6844b481fb07ce 0x14a403940518466 0x34c14381550386 0x8cc104809b01b2)) (q (w 0x68c4ad836680e7 0x256c334409b8a52 0x26c0e181090002 0x1ce119820900e6) (w 0x173c29584310d85 0x2400581a5068e 0xe4c075805100e6 0x16d42ac804d08d2)))) (q (q (q (w 0x8ba026c3ed0412 0x1460d281c307da 0x22204dc2330412 0x253c00e82d500c6) (w 0x6bc28f85230056 0x34e11982090e26 0x32421e81470519 0x281c087852712b6)) (q (w 0xc5c4b381cb038a 0x134119820901a6 0x7401581ae81d7 0xe0c03782d5062e) (w 0x11a422e80730726 0x82404d80eb08c6 0x1be02683ed0466 0x110426e891705a9))) (q (q (w 0x25c0148965003a 0x25b40fc862d07ce 0x1bc0d0812712d2 0x117416a40298412) (w 0x31438980d30112 0x134119801d12ce 0x1f942c783e280df 0xa64385880d100a)) (q (w 0xa3416a819302aa 0x9ec08780c90112 0x7e40d78001062e 0x22fc0e2802b140e) (w 0x82403789450396 0xa44ee804d0466 0x8cc104805107da 0x2042f3899c8053)))))) (q (q (q (q (q (w 0x2672014c02907da 0xfb41198029117e 0x20445f84c08053 0x13602280430462) (w 0x1242028c1550ca9 0xa4026806f894e 0x1fd41da87dc80e7 0xa4118806e8113)) (q (w 0x7d4287850080df 0x1f243e589f70f7a 0x140204bc36d0f8a 0x1ddc500852f0ece) (w 0x18fc322803d1102 0x57c0c48097069e 0x21fc15282a1006e 0x7426180430982))) (q (q (w 0x6940b581b90002 0xdb453484970342 0x1e41d084670a8e 0x23140ba84c0803b) (w 0x8241ea801d0386 0x16ec2d48a690052 0x254c23385f90b0e 0x124200ec07300de)) (q (w 0x76014801d094a 0xff4185830307c1 0x6c200ec467003a 0xa609b8613039a) (w 0x1cdc4968105124d 0x1e0c037c10703fe 0x287c3cc818f0052 0x4dc00d84550296)))) (q (q (q (w 0x1ba014c459059e 0x116416781370036 0x214c3c1406f8f32 0x52c3cc818f00de) (w 0x11643ef84550cde 0x1be01487e910b2 0x1f7c22a866f10a5 0xd8c18083c880e7)) (q (w 0x9340008345053e 0xac4493810d0826 0x1fa442c89d9085a 0x83442584090fbe) (w 0x1b2c1b1409788b2 0x104c4ea83450582 0x25c40e181c5021a 0x46c0f081dd04f2))) (q (q (w 0x6842048281012e 0x83421180730f06 0xa43f4885900de 0x4dc00d84550cde) (w 0x2942014c459059e 0xbf44b185531192 0x6844b8824b0602 0x18e03180f280df)) (q (w 0x1ce48f895f0515 0x18c039824f00dd 0xd6c1af829f0b9a 0x77c00081150826) (w 0x10244258927049a 0x50422c85390342 0xb6a031c3890a7e 0x9243f4806f8aa2))))) (q (q (q (q (w 0x26540f789d903aa 0x184c27980630f06 0x1cdc22c81370cde 0x249c4ca40738712) (w 0x7dc27a86db020a 0x1cdc01980730f32 0x1164014853f0712 0xa622a81370296)) (q (w 0x112420c83151219 0x2d448a407387ea 0x6844d3807303be 0x4bc48f4073921e) (w 0x7fc0ef805301b2 0xd7425840538342 0x223414f85590912 0x274000835b06be))) (q (q (w 0x77c08a81f3145e 0x243c08980530342 0x6aa04bc41703fe 0xc54291890d082a) (w 0x288409c89c88137 0xcd416140c58af2 0x166c42840c98b36 0x1e4a069c7d50f2e)) (q (w 0x34a06cc7b30b36 0x1f6c3d4804f039e 0x13e23e86e70f9a 0x19fc1ab89c910b5) (w 0x25d405040d386a2 0x16bc23c838f047e 0x234c373820f11a6 0x150c3e585ad041e)))) (q (q (q (w 0x3ae4e18479041e 0x20fa079c39b0651 0xbe423f88030a9e 0x1ddc24b84c3072e) (w 0x188444085030d12 0xe6c2de865d0cc2 0xf2c4e283350766 0x1e940c787db09e6)) (q (w 0x1b9c11f40ff88aa 0x1a2424b82c88213 0x67a087c18f08aa 0x44c25c815f02f2) (w 0x43c3af857f041e 0x1e94279845907ea 0x18dc44080a10ef2 0x32432f86610296))) (q (q (w 0x27143d280370e8a 0xcd416784f30796 0x1164050411986f6 0x2863bc81190ba2) (w 0xd405b818b0871 0x11943328387057e 0xf2c05087b901d6 0x422050c77909e6)) (q (w 0x86c45c40b78796 0xf6c33385d504ee 0x13cc1e589c50dce 0x1e940c780e306fa) (w 0x1d7c3a280a101d7 0x4961a381248233 0x149424683250925 0x207442941278a42)))))))) (q (q (q (q (q (q (q (w 0x11c42fc89c2825f 0x28c42e941478b5e 0x24ec3c8414d88b2 0x193433f85c5002a) (w 0x1ff44a882b3089e 0x1ee4173875f029a 0xd442d78139028e 0x27020a3c3b30796)) (q (w 0x29ea0a3c1470466 0x2bc31c85e90236 0xcc03d808703d2 0x79c3bc87910e8a) (w 0x150c2fc804b0a96 0xd444d887b90a3e 0x9ec53f407b8ebe 0x70c2098411022a))) (q (q (w 0x1de4106823311be 0x148c173807b0a6e 0x1fa4300889b0a3e 0x286a03dc5af028e) (w 0x4fc0a841478b5a 0x68410388291252 0x286421a8418827f 0x294a0a8c00d0012)) (q (w 0x296421e87b5134a 0x5ae0a5892c82ab 0x15c18f8059091d 0x15e1d58319059a) (w 0x59202cc47107d1 0x1a20b2c00d053a 0xda034c28d02f6 0x4d4338841b05da)))) (q (q (q (w 0x8444ae417588e6 0x66c18f83d282f3 0x72a0bdc2f10572 0x11ac517418b8176) (w 0x15020c9c5310922 0x235a0cdc8450702 0x16742c18581141a 0xcfc34541ab8a9a)) (q (w 0x8441c6863a839f 0x78622a88ee83bb 0xbca0f4c1ff0d5d 0xe1c13282bf09ca) (w 0xfd40928345146e 0x15b4195851c83eb 0xa3c0b9816d08ae 0x55409483d9022e))) (q (q (w 0x17ec003863d0432 0x105c1de85ab1206 0xfd422f84ad0832 0x135401781548253) (w 0x84c0cb85fb1206 0x10642d5804b10ae 0x5561fa845f095a 0x20cbc4b914e9)) (q (w 0x12e413d420180fe 0xc22103c5670ad2 0x6a409c8011019e 0x72209cc54f0946) (w 0xd220d4c1a500fe 0x59c4bd81a9057e 0x12dc2f3828f1192 0x15341fa84190892))))) (q (q (q (q (w 0x82638784828353 0x71210cc2710ad5 0x4f20fec07d03fa 0x9ec315413d831e) (w 0x15b419c88c88437 0x8ae2d8827b1492 0x8be2a685a1040d 0x70c20881150545)) (q (w 0x8ec2f3821a8463 0x26f210dc22f0472 0x159c2b485e70822 0x12043118208845f) (w 0x12740b184828413 0x11ac27881ba82c7 0x8fe25685c10b56 0x8ac2fb817d01e1))) (q (q (w 0x16ac2358541106a 0x170407d84ad124a 0x244207dc23f0a3e 0x260c20e81c30416) (w 0x8cc1d3827b022a 0x1b44f286c28417 0x205a005c9670016 0x113c40f422b903a)) (q (w 0x1d1c124811d102e 0x79c02582130ec2 0x5b4078423f8a86 0xe942fb817d01e3) (w 0x4dc22782270ed2 0x16ac2a084ad0832 0x92e29b877508d6 0x17dc2fd86a50ed1)))) (q (q (q (w 0x1d1c32981530ec2 0x1de411f87630496 0x10642a085430ee2 0xea4256851f0a9a) (w 0xdfc3ba85ab08d6 0x1a3a0a9c5370ede 0x7c40b983f90042 0x33c235826d047a)) (q (w 0x159c25685ab0aca 0x45a0b9c4ad0b56 0x1a3c20b819907f6 0x172c11a8313061e) (w 0x12b42b2856702e6 0x15b20b9c46b0b56 0x17dc1a082830042 0x12c0aa8225029a))) (q (q (w 0x1504256851f082e 0x5362d5846b0a86 0x4a414781490569 0x15b4136819d0556) (w 0x12b428f84170832 0x16ac23585430a82 0xeb20a4c173029a 0x3409481170086)) (q (w 0x5241898021077e 0x106420b8543029a 0x1d940b9851f02a6 0x1dd423585ab095a) (w 0x45a010c6c10a6e 0x10f4028816d02a2 0xbac17185f70a26 0x222c22d81211206)))))) (q (q (q (q (q (w 0x205a021c46b07ea 0x1d8412486d7105a 0x29242a6804b0ef2 0x1da4206816d08da) (w 0x1d1c021876f035a 0xbac28e854303ce 0x11ac25685ab0a82 0x1594411856680a3)) (q (w 0x147c0288418822f 0x12b43b585f5022e 0x6b43b4837308d6 0x1b0429b87750b56) (w 0x19a028c0210552 0x16ac44d833b0716 0xfec43c412988d6 0x14434784170a3e))) (q (q (w 0x6b423580350252 0x16ac39580210086 0x12b436085370eea 0x159c067823c80a3) (w 0x44428f82130aca 0x11ac256868f082e 0x21ec3b140cf8b56 0x17d42a682251386)) (q (w 0xdcc3ba876b022e 0x1b0429b872b0ed2 0x4a40ab851c8223 0xaa408885490676) (w 0x1443298761019e 0x1cac01081ad0086 0x1dd423585ab095a 0x2282010c6c10a6e)))) (q (q (q (w 0x85407840438b56 0x230c1c685f702fa 0x147c20c85410a86 0x11ac010804302e6) (w 0x12b407d87750b56 0x135a010c6c10a6e 0x624261806b0786 0x2a42e2814310a6)) (q (w 0x18545254043823a 0x17ec49282850086 0x113c45181ef0fb2 0xdc51e875d0066) (w 0x64c4f981d10e86 0x202c00187fb08d6 0x1b0429787b70a62 0x17441ba87d88087))) (q (q (w 0x202c4f98095048e 0x1b0429787a30a62 0x27341ba40518eee 0x7dc05889f480d7) (w 0xe243a180e30066 0x1cc082806b0fb2 0x1e8c3fd875d089e 0x1ae0ff81a103e6)) (q (w 0x1a3c34c82a11449 0x32c40081e3087e 0x7ec4dd83f700f2 0x6840358a270226) (w 0x1ddc1bd817700a2 0x16e42d287e70742 0x1edc02185870b6e 0x202c00187fb08d6))))) (q (q (q (q (w 0x10e360852f0a62 0x1ddc07180ed05b1 0x16943a187d91322 0x1e8c1b683870b0e) (w 0x540f98a2f04d6 0x10c298880b08d6 0x56360852f0fce 0x14c4405885d0509)) (q (w 0x1b0429780150086 0x21c350892080a3 0x1a043ae87d9023a 0x22d451681ad0e86) (w 0x1fec3d180510b4a 0x10c298880b0006 0x27cc360852f0fce 0x202c2358857002a))) (q (q (w 0x56360852f0a62 0x28e4106890b00cd 0x251c2a4833b0716 0x11ac02180150b6e) (w 0x8440585310006 0x2912001c6c10a5e 0x280c2e288e10c2a 0x89c3e785df0336)) (q (w 0x1fb447e87ad088e 0x15342a7814f0fea 0xf2c00384b30fd6 0x124429a87f10b56) (w 0x1fd2003c6c10a66 0x1a643e7891d0082 0x291439c86131146 0x108c2e187550f36)))) (q (q (q (w 0x4843f58785029e 0x1fc42d5819b0b56 0x1f743d684910a6a 0x563608533000e) (w 0x8632685c514c9 0x110c3f589ab0566 0x1bdc10881d10062 0x1c7c364808d0722)) (q (w 0x1c3ee87ad06f6 0x12442d58535002a 0x10e36085330fe2 0x1e6c4e78593148d) (w 0x19e25082ca80a3 0x12d42888a4f00c9 0x7a032c2330156 0x259c1d68009008e))) (q (q (w 0x148c01581c3019a 0x8cc03285670ada 0x1ce40288857041a 0x1041c487f50112) (w 0xdec00a814f0086 0x1efc3ee85ab0f5a 0x14d424887f1000e 0x2102004c6c10a66)) (q (w 0xc434c87f50fda 0xabc2578a3b00ce 0x1e1405189210646 0x14cc3f885ab145e) (w 0x27b439c401586de 0x6b404686f7002a 0x1c3ee800908ea 0x1fc424885350b56))))))) (q (q (q (q (q (q (w 0xe36085330006 0x1fe44c280210c61 0x1ecc0e8844308b2 0x1fbc43585070faa) (w 0x84439186d10a66 0x14dc0018773100a 0x4fc3ea40078d82 0x1fe43d98a170c62)) (q (w 0x2622c847108e6 0x62a00ac54f1469 0x15fc089815f0ac2 0x15412f811f0206) (w 0x60c0cf801509de 0x18ec1e9843d032e 0x16742d7898507ea 0x17443ea8211121e))) (q (q (w 0xd54042885d0562 0x17443ea836f06ae 0x1a6430984af0012 0x16743d0880910da) (w 0x1fbc00385870b5e 0x14dc3b988050a66 0xc360852f100e 0x23d443640078796)) (q (w 0x1c92004c9c70f42 0x8342d78133145e 0x1cfc1e588090012 0x1e8428d87d4803f) (w 0x28bc2fc83870f16 0x1e2a010c59d0a82 0x1a6451780c50492 0x2425782330b5e)))) (q (q (q (w 0x1fbc3fc839b003e 0xdf401088090a66 0x14bc40380070e7e 0x1b0440285370ee6) (w 0x8344aa401f8006 0x1061cd80088063 0x84404801f0062 0x201c29b8773100a)) (q (w 0x1c39f837d0a5e 0x2ca00fc6c10006 0x21b41a586990bda 0xf2c40489c50012) (w 0x863d080e306fa 0x1a8c26f895b0205 0x1f54010854d03ea 0x1e2c3ad851b0066))) (q (q (w 0x8340ff820f0f42 0x201c29b877303ce 0x1cfc1be83cb0a5e 0x1c00f80370f66) (w 0xc3f783f5100a 0x2022010c6c10a66 0x23dc2a1859d0082 0x1c39f837d0042)) (q (w 0xc2978807100a 0x167440440218d82 0xc647b85430012 0x187c0a1826907b5) (w 0x185c30980a90cc6 0x47401980418c2a 0x1d6c2028a1501c6 0x83c3d0878b13ae))))) (q (q (q (q (w 0xc40f3820d03fe 0x1ffc01087f90736 0x1fbc00f87b3002a 0x1c1439186d10a66) (w 0x201c29b8773100a 0x1c39f837d0a5e 0x10200fc6c10006 0x1ffc0718021823a)) (q (w 0x1e843c589d7142a 0x14ec10681ff0272 0x1c1439186d103ce 0xcc22c87f90886) (w 0x11c43d984730eb6 0x275c0108a148063 0x1c1439186d10f16 0x2232010c7a10eb6))) (q (q (w 0x49401080418812 0x151409c83910ffe 0x7dc404854d0b3a 0xf2c3d0800901c6) (w 0x1d6c01987f90886 0x50423887b308e6 0x7c22c839b0062 0x14bc403873f06fa)) (q (w 0x1fbc29b8773100a 0x1c36085330006 0x191c40e89968013 0x1e2c08e824903de) (w 0x26243ff854500c6 0x16bc17481391012 0x1d6c1cd80310012 0x116423884730ff2)))) (q (q (q (w 0x1cfc1be801f0886 0x201429987ef000e 0x14bc40385370ee6 0x1e1e580030d82) (w 0x248c03880230865 0x16bc1da88090a9a 0x261e5820d0466 0x1164506804104b1)) (q (w 0x6140a08543024a 0x1a8c26f8a76803f 0x13b41fa845903ea 0x7c0ff831d1266) (w 0x7e2c18185006a 0x7c010c4730d51 0x15342ce88970272 0xed41d988090faa))) (q (q (w 0x2600483b10796 0x20243ea859d10d5 0x1c1da83b30012 0x1fbc29b8773100a) (w 0x14bc00188070a66 0x4bc3c540078d82 0x1fe450b89c90eb6 0x110c22c8473108a)) (q (w 0x4e41d288e1070a 0x2610d88090b5a 0x116423889611311 0x1e82011c7d50886) (w 0x1e2c1b9851b07d6 0x8c51c8a2f0e7e 0x202400487d50772 0x1f8c2d6821b0272)))))) (q (q (q (q (q (w 0x1dcc3f78807000e 0x14bc29b8003100a 0x179a001c6c10a66 0x16b41cf82070476) (w 0xbc0068166800f 0xf4c21e81030306 0x13e41ca83550562 0x1a6430984af0006)) (q (w 0x3c2c882370aea 0x147c2918a270006 0xe2c35e836d0772 0x28bc52f85f90a86) (w 0x1c2d6821b1472 0x3e2c8887c8013 0x70c208820b0ad9 0x147c2d6820d0466))) (q (q (w 0x8e23880070a46 0x84445e825d11c9 0xc27981e703fe 0x1c28f8523144e) (w 0x8c1dc847108b2 0x1a0412e40318012 0x13cc45e88e50083 0x147c2918a270006)) (q (w 0x8c1dc847108b2 0xc42a2838d0012 0xf32021c0070b5a 0x278c4f389cb0566) (w 0x10c0ef808501a6 0x15141b6838d0282 0x11c41dc80230062 0x13cc004844308b2)))) (q (q (q (w 0x16b409c821b0006 0x1c28f8523144e 0xc641284f48013 0x8c0828797001e) (w 0x7fc49385db0e6a 0xf2c4228147145e 0x16b409c87d3098e 0x1d4400187d1089a)) (q (w 0x1c28f8523144e 0x8cc11840238012 0x23ac0f38a4d0a86 0x9242e288390d36) (w 0x1134011878113f2 0x289c3a884f30fa2 0x131c003851f0a46 0x16b409c80090fa6))) (q (q (w 0xa840dd40238006 0x1a4c34d8497078a 0x79c22a8033001e 0xdb439a8797149a) (w 0x28bc2fc85430f52 0x116448185d303ba 0x1d443e984c70046 0x4e400184f30012)) (q (w 0x147c2918a270b5a 0xd340574009800e 0x185c1e285f10047 0xcc04388190c2a) (w 0x28bc3dc87910d7a 0xdcc00184591206 0x10e3d281f70d82 0x1ab401988270289))))) (q (q (q (q (w 0x1f8449387b9020a 0x1ff44c6844d03fe 0x1d140c781f70086 0x200c03d85e50f4a) (w 0x289c004875f0fb6 0x4e4003851f0a46 0x13cc36085ad0436 0x1b9c33f40098006)) (q (w 0xecc46a86348087 0x1c5c37887ab0f62 0x23342cc40478d7e 0x193425785c50cbe) (w 0x221a028c4f30c6a 0x1a1c3ef89e10566 0x15941cc804700a2 0x8ec0ef85e7010a))) (q (q (w 0x8bc12088770446 0x10c2a681ab111a 0x28bc22184710812 0x7fc00184f30272) (w 0x11e004899f0342 0xe6c4be80eb0e89 0x1fa43af87fd01e6 0x1b0402385870b3a)) (q (w 0x11e0e680090006 0x11c2d7826f00f5 0x11e00184f30d82 0x10c3dc844b0ff9) (w 0xab44ba88a50b3a 0x13cc02384730226 0x1ee2021c0090006 0x1ff407980b710ba)))) (q (q (q (w 0x161c2d7859d0fd2 0xc6c49a80b6808f 0xf1a028c7e900f6 0xc74467889701ba) (w 0x15340d5802104de 0x10c023813900a2 0x2400184f30d82 0x1d2c1d984fe8087)) (q (w 0x1cf41e886e4808f 0x22e428082750dbe 0x20643bd4051831e 0x17c02880658e5e) (w 0x18642ea865f0026 0x18842cf88810bd6 0x19243268651095e 0x17e43b86a280a3))) (q (q (w 0x14430c859b00c9 0x11e02382730ca2 0x1e0c30b80870bb9 0x21c2028c737015a) (w 0x1b943cf40658b36 0x76401380650e2a 0x1b943c44027810e 0x17ca032c6e90e22)) (q (w 0x160c1d88065004e 0x167c31080470482 0x17ac00986190c92 0xba009c2730ca2) (w 0x130c21d85810302 0xac40d480510026 0x125c1cc805f0206 0xc2a681170ad2))))))))) (q (q (q (q (q (q (q (w 0x17e447987030272 0x8ec022854303ce 0x240e8839100b2 0xfd422c81970ba6) (w 0x240e885f90212 0x27f2009c04308b2 0x44c2bf85e70ac2 0x3fc3af402787ea)) (q (w 0x84442e87b9004e 0x16bc2ce87e9016e 0x2400186c10026 0x3fc4be40138086) (w 0x1d7c0ff88f7039a 0xfd41028a2f0b3a 0x462017c1a108b2 0x16743f4802f0736))) (q (q (w 0x6841028a2f11ee 0xfd422c801303fe 0xc36085370086 0x58c2ec40138012) (w 0x19f4021c59f005f 0x166c0c783050a06 0x1ea43cb88c9066a 0x11c4174822f141e)) (q (w 0x684517844308b2 0x1c6c37c800309e6 0x153400487cd0d8a 0x843a881390fa6) (w 0x11e00987db0b3a 0x1e5c12081eb1071 0x116417481ab141e 0x167401087510fa6)))) (q (q (q (w 0x58c36e40658f02 0xfd408d88850986 0x198c4ed864b07be 0x189431486130b3e) (w 0x90c0c782750c4e 0x1e5c0f380e30b36 0x17e42a1873506ee 0x11c3c0806503a2)) (q (w 0x841cd87d30ea2 0x1f6c3e6859d0272 0x1b0400986f90d8a 0x4e004800309e6) (w 0x1d440c4820f02b1 0x46c2ea88b904ea 0x131c47583790d3e 0x860f680e30b1e))) (q (q (w 0x105c51983210521 0x1f4c2a784a3114a 0x9241fa84590042 0xe6c331809e8043) (w 0x843f986e70d3a 0x15bc27986c10f2e 0x1f342c7873506ee 0x4c12480030012)) (q (w 0x58c24085d88043 0x131c34b80478b3e 0x4e437387d30d56 0x1e042c780210b5e) (w 0x1be438d86c50f9a 0x4c2b780090006 0x277c31180e48043 0x1e22032c58f0dae))))) (q (q (q (q (w 0xf4c4e48065005e 0xf6c070828904c2 0x1bfc07382b10736 0x9445482730666) (w 0x12bc310859f0cc6 0x1ae434c86970d3a 0xc27986c10b1e 0x15bc373826306ee)) (q (w 0x92442d86d680cb 0x19445387370f06 0x8cc2d781390dce 0x15bc00184f3041a) (w 0x8400483770026 0x3c26183d280cb 0x184c15886990fe6 0x27143cc80ad00a2))) (q (q (w 0x1462b786bd09e6 0x158c0ba85271325 0x11c41078113127e 0xacc39687310082) (w 0x23c43098395007e 0xcdc34c84af06aa 0x15bc27989c50d7a 0xddc0328051076e)) (q (w 0x4c01080030012 0x57c1768390807f 0x1a0431d811310fe 0x632020c45903ce) (w 0x104426872d01c6 0x65c08d8183033e 0xfd422c83d3087a 0x1bfc07382b1007e)))) (q (q (q (w 0x22a447883550666 0x12bc33185d5004a 0xcdc34c869d0d3e 0x271435e8051076e) (w 0x1b041bb802100ca 0x15bc004800309e6 0x131c0f040218026 0x1f343d487d30ea2)) (q (w 0x1a6c257888106aa 0x13cc4e283110d32 0x40c15886e70ade 0x243c4108015004e) (w 0xc22c866503a2 0x844009856f0012 0x84445940278042 0x29cc40a89f8807f))) (q (q (w 0xc2798405129a 0x72c2b086588083 0x85c09a80bb12f2 0x27240208113126a) (w 0xfc42e801504aa 0x184c37380210422 0x220434c866f095e 0x271435e87f30d36)) (q (w 0x4c2b7800309e6 0xe6c428403f8012 0x11cc12a894d0083 0x12bc331803f08e2) (w 0x1b9c34c869d0c26 0x271436080270fe6 0x1af4004800309e6 0xa013c0130ade)))))) (q (q (q (q (q (w 0xcdc34e86630082 0x1b041db856f0d7a 0x27143cb87990f26 0x15bc004800309e6) (w 0x9c010885d0026 0x45403481da804f 0x148c01580bd0172 0x11cc30582530ace)) (q (w 0x9c11985af07d6 0xc27980210422 0x43451f83908043 0xb9c0e1845908e2) (w 0x16bc02581f904ce 0x9e0d081ff0466 0x1664362824503c9 0x12bc3378357004a))) (q (q (w 0x13cc2a784cb0d32 0x13c3e1403f8006 0x132c34c84af06ae 0x14ac2b581650732) (w 0x77c04280b5007e 0x94c08a810d0002 0x1b040e181c503fa 0xc27989c50342)) (q (w 0xfe2b786e70812 0x95408d842914e5 0x12bc3378881108e 0x211434c869b016a) (w 0x153c2ae84cb1392 0x1074153800100be 0x13cc4e281c100fa 0x1b9c20484430006)))) (q (q (q (w 0x8ec2f388c90ade 0x9ac22c8473007e 0x840ff899f004e 0x1ea201fc0090026) (w 0x166453986c50662 0x17412a802506ae 0x12bc33788810cc6 0x1a6434d869d0c6e)) (q (w 0x14e409c84cb1392 0x14c04280f50b16 0x1b9c01f890703be 0x1b04221845908e6) (w 0x27144cf81a103fe 0x2400184f3004e 0x8413580130ade 0x227c1498000804b))) (q (q (w 0x35406f403f8116 0xfc0ef811f017e 0x71400d85610aba 0x28bc13581a11376) (w 0x12201fc1ff121e 0xfe40cb8417054e 0x20403e85e70002 0x7fc012890f007e)) (q (w 0x960048021004e 0x105c02c82a50401 0x27c1cd87cc807f 0x1a74257866306ae) (w 0x1b9c2b880850d32 0xfd41fb89c903be 0x13cc4e2899f0d82 0x25a020c56f0006))))) (q (q (q (q (w 0x1fc20a800102f6 0x11411d81c5007e 0xd408a804100b2 0x7cc1c8897500e6) (w 0x4c00184f3145e 0x50400480270342 0x4e01081ff004a 0x1b4295855d0389)) (q (w 0xe4404e884500ea 0x11cc204805303be 0x504009845908e2 0x840ff81a1004a) (w 0x29c43c940098012 0x29cc1cd81d307b6 0x17b44408663014e 0x132c34c869b0d3a))) (q (q (w 0x13cc4e486c109f6 0xed405340138006 0x109c4f184768043 0x17bc2f485c5007a) (w 0xec41b182b10042 0xc27989c90026 0x1e92009c6c109f6 0x863a287e9038e)) (q (w 0x15740e280790026 0x13cc2c385af0a72 0x11c422180090006 0x153c2a6845908e6) (w 0x11c422c8020804b 0xe5a010c9c508e6 0xe6c1da84cb0bc6 0xa434c40278d82)))) (q (q (q (w 0x1e643d58753001e 0xbe401089c9004e 0x18c1af89c5053e 0x15342a78025108a) (w 0x223400080850826 0x68442581df124e 0x11cc238800309e6 0x96004812508b2)) (q (w 0x26844a0839b0191 0x6c44a68a731426 0x184c33788810cc6 0x272434c869b0d3a) (w 0x271435e802108ee 0x110c00184f30d82 0x153422c847308e2 0xed40e940278a9e))) (q (q (w 0xc36087570e9a 0x13cc4df86b8807f 0x1ebc33789a28083 0xed435c80410d32) (w 0xc27986c1002e 0x1d4c4a58862802f 0x272400b87370f06 0x226200bc00309e6)) (q (w 0x252c4c781ef0492 0x163c39b87830ea6 0x5e00184f3002e 0x1084429811d0459) (w 0x1d7c3c8803303de 0x5c3a287fd0f72 0x414208856d0732 0x9c11985af0386))))))) (q (q (q (q (q (q (w 0xc291854d0a9e 0x11cc23884590886 0x259c20881ca802f 0x8cc2d781af0866) (w 0x12e153841c808b 0x13e0e588c900b6 0x14620881b50acd 0x13c11d85e70ac9)) (q (w 0x259c2b4404f8396 0x694028804f036e 0x6c42138a72809f 0x184c33788810562) (w 0x21434c869b06ce 0x22bc00989c908ee 0x13cc03c81b70016 0x15aa005c1250006))) (q (q (w 0x12a009c1cb0822 0x12e46481b50ac2 0x214401f88531505 0x198c0d8894d14e6) (w 0x1a74309866f1102 0x272423b86990d36 0xfe00184f30d82 0xfc07e8a8106cd)) (q (w 0x2c02580130732 0x167429c80210d7a 0x4022804f0b0e 0x9400b852b034a) (w 0x11c4221800309e6 0x24092845908e6 0x271435e803e8017 0x4e00184f30ade)))) (q (q (q (w 0xd3c0308019067d 0x197c33086431102 0x10a400186c110a2 0x5c4d1877c802f) (w 0xb7c53940178006 0x36a00bc003002e 0x1fdc3ab8a430bfe 0x1c843c3873b0f5e)) (q (w 0x21444a640198d9a 0x19cc33a86630c32 0x27c400186c1002e 0x27a436084fb098a) (w 0x266c30f40178006 0x1c843ef80190cde 0x27a400b86cd0e02 0x19b200bc6c10006))) (q (q (w 0x1bb438a89410086 0x86262859b0d76 0x1eac3a980290c3d 0x1b1c38e86fb14de) (w 0x5c4d68a290042 0xc7414d836b0762 0x15941cc8013131a 0x1e44bf83050a72)) (q (w 0x275421982231192 0x102c2048a0b12f2 0x147c1fb83f9080e 0x110c1a880030016) (w 0x49422c847308e2 0x2e00488dd0012 0x20cc3a5822b1281 0xc36085330f3e))))) (q (q (q (q (w 0x125c40d84f4802f 0x1421381870eae 0x26841dd82b10406 0x284c07c885f06ce) (w 0x22044a681d7010a 0x167c0a586130cde 0x11dc30886990d36 0x147c4e480170b22)) (q (w 0x1af412d876d075e 0x13cc10d80070106 0x49423884430006 0x14fc10681e70012) (w 0x7fc098853b0272 0x1e22c84730016 0x38c45c839b1301 0x204c3ce87571336))) (q (q (w 0x11cc22c87df0e76 0x1a2c07b8274804b 0x185430985c50c4e 0x63c10f811d102e) (w 0xa400b877a8053 0x19ca01fc4430006 0x250419a839b0cae 0x87a021c7930f3e)) (q (w 0x160c1d880430486 0x90435e8a6f0a9a 0x11401f86ee808b 0x13ec2398003004a) (w 0x263a012c6c108e2 0x8201fc1b1103a 0x2504336859f0902 0x28a4262803f0b36)))) (q (q (q (w 0x4e40038025135a 0x79c29d820d03fe 0x110c00184f30016 0x1072003c45908e6) (w 0x8bc11d85e70022 0xd9c1dd80388017 0x184c0eb808510be 0x5c2c884770d32)) (q (w 0x9c35e876d0106 0x4e400585210a9a 0x14ec10681ff0a7e 0x68c086814103ce) (w 0x11cc003800d07f6 0x13cc221845908e2 0x28da003c0090006 0x4a005c00d07f6))) (q (q (w 0x1534006c76d0736 0x13cc202803f0d82 0x109427e40118006 0x19bc44082d70032) (w 0xf5c32f86610c6e 0xcd4042836b0762 0x1b044a681d703aa 0xc279840506a2)) (q (w 0x4e400f8896802f 0x17143318a428033 0x1b0400b86150c2e 0x5e00184f3080a) (w 0x7e3c3821f0ef5 0x7c00b80451335 0x13cc202803f0d82 0x18cc17040178006)))))) (q (q (q (q (q (w 0x1c543a583350dd6 0x131439786bb0dda 0x26b4514859b01b2 0x263400c83b1002e) (w 0x442b483990026 0x23240818405007e 0x125c25b82a1051e 0x13cc20c81670836)) (q (w 0x83c0f383a50006 0x2c092836d0272 0x240038541070e 0x1014006803e8023) (w 0x3600184f30d82 0x40c1af807712b5 0x6fc295854d001a 0x83c1d280110366))) (q (q (w 0xe1c00581250272 0x4600480070a82 0x1974310859f0411 0x1314071839b07b6) (w 0x1d2c3ab87290eb2 0x1b04370870d0d62 0xa402140138006 0x5e00186c1008a)) (q (w 0x266c17d88b705c9 0x79c00980170f3a 0x10141d2803f06da 0x13cc1078541070e) (w 0x11c33640138006 0x1aec37687151282 0x26b4514859b098a 0x3400c83b10026)))) (q (q (q (w 0x147c1fa8405007e 0x4e42a083870022 0x1c1d2800309e6 0x1a7a008c20f0012) (w 0xed4444804106c2 0x1b0429b839b0142 0x4e35e800309e6 0x95c01983c50c29)) (q (w 0x1e6439b87ab0ea6 0xf2442f80850026 0x6fc20b8a870542 0x25ec4cc81670ab2) (w 0x40c162895b058e 0x79c001800d07ea 0x14f42ce8587041e 0xe9427d80150022))) (q (q (w 0x1c00581250d82 0xc7c17940178012 0x11c443482bf04ca 0x1544a44019870e) (w 0xbd4179836306d2 0x584415842e803f 0x26434c830d0cde 0xa8403c89c908ee)) (q (w 0x106c0e4831b092e 0x43445285630832 0xc2798525024a 0x109a010c6bd0b0e) (w 0x2a0c3c3877b07ba 0x17540d886b50e5a 0x1a7c309866f0cc6 0x272423b86990d3a))))) (q (q (q (q (w 0xc27986c10636 0x153c22240258d7a 0x156417b80d0804f 0x25ec02c855d0ab6) (w 0x107a014c471032e 0xd0c0df85e70432 0x147c1ce8939052a 0xd941e480d70052)) (q (w 0x840138025010a 0xac415d82b71332 0x161c2ce8019003e 0x242c0ff820f0022) (w 0xe1c1d281e7041a 0x13cc238885d0266 0x32008c0090006 0xdc00a83a5147a))) (q (q (w 0xfac00b85430b3a 0x8600485d10022 0x59c34c810502d5 0xb140c784550bc2) (w 0x1eac3a98783114e 0x40c3cc87370fd2 0xe9400184f30026 0x232a009c3f5002a)) (q (w 0x65c00980258226 0x161c2ce802107ea 0xc27980170a86 0x4400585d1006e) (w 0xf12009c00907d6 0x1eac3a981f70066 0xd3c1cd87990e6e 0x5e34c869b0c86)))) (q (q (q (w 0x14dc1cd827f0141 0x15ca010c0030d82 0x13cc01087e9114e 0x3c3f440218006) (w 0x244c050400f8f32 0x1a44261800f0736 0x90408f835f13aa 0x1e415080170042)) (q (w 0x15742ac802b082e 0x14dc1fa8891040a 0xe9427d80150006 0x2c09285d10d82) (w 0x7fc00483eb0022 0x16742c381f30342 0x22ea00bc013145e 0x3043d24021876a))) (q (q (w 0x1b041cd80210ebe 0x229c00740218006 0x3e00184f30042 0x17b41a7839b014d) (w 0x1e400786990c86 0xa8404d855d0056 0x227c04b8085111a 0x54039884b03be)) (q (w 0x174436083a509f6 0xfac008800b024a 0x7cc0d081ff0012 0x4c517859d0b0e) (w 0xf802e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13020446866),(1,112),(2,13825851550),(3,9335174025712722419864),(4,1139547610292076725),(5,1044961021054591139),(6,628944270603931825642449322152),(7,9335174025162966605992),(8,1139547610291970229),(9,9335174025162966614197),(12,616566683636723464178459287688),(13,13423149193),(14,616566683858111418507552268457),(15,39881545947237950901767404785025351816),(17,693273021504101747478268919816),(18,4868352778272716869618567004627080),(19,1139539913710649522),(21,1130506872912519316),(22,631411686762739092706796355746),(23,896302744655785055459897032708),(24,948296226084256969688179048473),(26,11275534473),(27,13423018121),(29,66801121355896757796634760),(30,3383679),(36,13691617436),(38,623994324093634521483195949209),(41,75264118597542821405933727),(43,41875550229908457597038212965127979173),(49,338961119019496738982392889886721665573032),(55,1148554809949479105),(57,574473397238305076012289163428),(78,963857191877664914),(99,945862361195968168547245326439),(100,106389641527147772022104089),(116,846826249255794671032271036479),(129,616564265785084220624243851426),(131,616561847342982539574571638920),(133,70126147164348934245490857),(135,33618195383755702310791964198504595020494275944473),(143,1121500773102297238),(145,9408663734191960432790),(146,14430134434),(147,1062978718837366954),(150,7932955736241769693337),(153,1121522215726686392),(154,574473699912481836888856273032),(157,113262516822174),(158,279807698175922018260531617828),(160,1031425481885638808),(165,3449129),(173,1121522216397775032),(174,4259864324929394383804948114483283497545859128),(179,8560320698774137094308),(180,1080969476370210990),(187,1144052852139499615),(188,9187325324955051335833),(191,9224435015574619766959),(200,3547433),(202,505137873709823067874733064348),(211,8523409194030191943830),(222,38690312209626244464697417),(231,108203030301612311140499460),(232,1153058409375244441),(233,2596462900193347171148377971400777),(238,9187519006130461647001),(239,69520023853916902279889046),(244,9187302806956109234328),(249,1121523865061089461),(253,846777347407683748),(270,3514697),(272,210560637960234),(276,616564265711234199433455894709),(296,586854006999718366107749556377),(304,9372026984762365698230),(306,1071983720276877513),(313,1540284404780949574),(320,5213195827264927494593062068494472),(322,76776087713453984070172796),(331,316941969902780279294546862105),(350,71939646596776409353797790),(360,5111642627785618792031607518208070),(361,12617964799721787023385),(364,871585957879326427643212660768),(368,812120101089506725772176728089),(388,75566534727074790765928604),(409,106390158108042179646234701),(411,14093889002891899494462),(425,3383639),(455,136902687924377),(464,16913268829),(465,71939646596776409353871506),(480,1148554809748234456),(482,4739224175110302531131353192245093688494333960),(487,14094177263506701672558),(489,1121527164602982598),(501,1139547610493231285),(503,11437553318590484504598),(516,70428378623756191166537896),(552,13208364209916567281737),(586,9224430507026988785826),(595,130307900350620),(599,3449175),(628,14093884491596361900119),(629,9187550532427633582244),(634,732894659248600801855731433497),(635,3481929),(652,1540300897455366214),(662,1135039062526656641),(676,9445854487955688202424),(703,8707903660214080413865),(714,1144052859925168257),(715,1144052859924906113),(719,3416427),(736,248),(738,3481959),(740,3416405),(744,1121523864993964185),(746,3547457),(757,3547417),(760,3514649),(764,1153058409375342773),(769,13208377722364716572713),(772,115461787854164013800415294),(777,3449143),(780,3547447),(781,11437553318590484504614),(784,3416411),(794,1540284404780949526),(795,3449161),(817,3514721),(821,9187446923243293974664),(824,1121522215793655977),(838,3383607),(840,1071984270166769859),(850,4685869359322553049113),(851,446492340950471451380434478338919046512710),(857,1474612),(858,1396185707231764502),(862,139650863120447),(864,84),(871,64987548177063320734720146),(873,1148554808607121561),(875,12617996333166656675865),(877,732894659248564768110910160904),(889,38689795655735291723309097),(894,1867876),(899,9445602264933327044641),(955,17047715966),(1035,11437445230550160171049),(1048,871548477452536443168008773657),(1051,1148554809278111897),(1053,3383655),(1054,9187518998432269516950),(1060,5111746645578556504162482602868840),(1061,8486470648993630453907),(1063,106390195001530327400898633),(1064,871548477452536443168008872009),(1065,13208364209916567019561),(1070,1121522214786998425),(1077,1153058408234393753),(1079,2596428234849711257023324615254089),(1080,2596388618048186536256527084740633),(1087,1040457421158785193),(1088,3481969),(1094,1126024165750923445),(1098,1148554808674230456),(1105,3800421132487614603289),(1110,1139539913710534820),(1111,1139539913710731452),(1116,96718234970215894479085593),(1124,139101912670389),(1126,106389641527147772961693761),(1136,1121520016703365301),(1137,123160134983836),(1139,2892087),(1140,1121523315305283753),(1145,1153058409308135593),(1164,1121496924676415511),(1165,126457461932231),(1167,1121500773102297254),(1171,69520023853918551547347096),(1172,968374537346662553),(1176,41375933497942608462300287357655253095),(1181,13208332667674530603049),(1183,1153058407294869673),(1186,1067454278904684692),(1208,927847638929694901),(1209,12544673229832528240660),(1224,9372081019710214209631),(1228,972895730032615603),(1241,13624737989),(1243,8449527626197978390676),(1244,886441239310459122617369034876),(1257,1135007170179334207),(1269,5152326320066700267527535168831548),(1273,16912924726),(1279,71637525831346041698820274),(1284,7969853728537095381128),(1285,8597214187470506623157),(1297,9372081028500267327591),(1303,1153058409375260853),(1305,9224435015574619766949),(1309,1148554809747972280),(1310,75264118804708954893262984),(1317,93701049043938105942311015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1090499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x44c0fd82390049 0xfac00981ff001e 0xc27985d1006e 0xf3a007c0110012) (w 0x124c26181610442 0x49401340138916 0xbfc4568999021a 0x23244f58013060e)) (q (w 0x153c35e84f30446 0xea009c3f70946 0x238c18440158102 0x153c00988af002a) (w 0x16b42ce8107001a 0x21ac1c485870b5e 0x11cc003801b0422 0x24008800f08b2))) (q (q (w 0x125400240078006 0xa3c1b38363011e 0x148c0d1899902fe 0x104c4d981c30a52) (w 0x2142002ca0b081e 0x1f9c1d08a4b11ce 0x30c02483e501de 0x26640dc83b105fe)) (q (w 0x246c295888d06c6 0x4540868a33024a 0x11643fd87b7083a 0xe2410884730036) (w 0x129a004c86b0b0e 0xac4168400d84a2 0xbfc02b829f0b76 0x1ddc03e80490002)))) (q (q (q (w 0x148c2a8802b02f2 0x2408a810d0a42 0x13cc002800d083a 0x14bc3fd87b70006) (w 0xe2422c80070d82 0x844505886b0b0e 0x1e8c09e89f28003 0x20dc3698105020e)) (q (w 0x84429185530386 0x1b042978801098a 0x186452540058006 0x180c3bb86750da6) (w 0x1fec00189f31092 0x1b0429788010eba 0x24a4367888c8013 0x400280091096))) (q (q (w 0x1d7422c87fb0886 0x6c360852f000e 0x282c435858708e6 0x24449840018422) (w 0x22002c86b0b0e 0x1dda004c86b0b0e 0xa0400281070b4e 0xc40080090342)) (q (w 0x844360852f0ff6 0x49c1b2400590d6 0x41c504813b07ca 0x4b44ff81df0202) (w 0x19ac04889290502 0x84423984590342 0x1e8a004c38910d6 0x1d7422c87fb0de6))))) (q (q (q (q (w 0x88c435858708e6 0x3e0bb81d2801b 0x1b4c3f383a10eee 0x244f9800d11c2) (w 0x21ac2c38001000a 0x1fec22187b70006 0x116400386c10a5e 0x1f9a000c4730036)) (q (w 0x14641398777106e 0x1e8a002c6c10a5e 0x1f9c1d0824f119a 0x46c4f98837123e) (w 0x1144215893b1446 0x193425785c50cbe 0x1f641b882b3000a 0x1edc00184f30002))) (q (q (w 0x11cc3ae87fb0886 0x1b04297800708b2 0x11442a88a228003 0x193429585c51372) (w 0x21404e835900ea 0x10240a081df00a6 0xacc4f981ff0342 0xc27987d91146)) (q (w 0x1d7422c87fb0886 0x43a1837f08e6 0x1b04003852f0f6e 0xe842ca800e800b) (w 0x13cc360852f0fce 0x31a004c7770006 0x165c3bb85c50d36 0x14bc3fd800911c2)))) (q (q (q (w 0x3600184f30d82 0x90408280310ae5 0x27cc48f81ff124e 0x3421488530236) (w 0x2447087a30b2e 0xc27987771446 0x14bc3a1875d0ff6 0x7a44f9400d8d82)) (q (w 0x1b6c082811b023a 0x7dc019800309ea 0x3e360852f0e86 0x1b0429780071495) (w 0x15440e788008023 0x10240a081250a56 0xc00881ff0342 0x1a3400687270daa))) (q (q (w 0x1d743d1800f0bfa 0x14bc22c87fb08e6 0x20ec00384430d82 0x110c3d1800f0bfa) (w 0x11cc3ae84590ff6 0x46360852f000e 0x62412087070165 0xb840a181d5069a)) (q (w 0x17c410e81910c32 0xcc1bf86730cea 0x1bc400401383de 0x27cc08e80130c06) (w 0x22543f38063066a 0x4410688e10b52 0x43a18005001a 0x116423987fb0eba)))))) (q (q (q (q (q (w 0x1edc00184f30886 0x600386c10a5e 0x44c35384550eb9 0x130c1e984eb0562) (w 0x196c31b803d0ae2 0xe840bb88310cbe 0x16543bb80090ff6 0x8344708a3b0fce)) (q (w 0x1d0c1bf800309e6 0x14bc3db80010ba2 0x16fa002c6c1000e 0x262a38543070a) (w 0x17f401e868d02b9 0xe140b3810509ea 0x7fc0818285058a 0x13cc3bb85970012))) (q (q (w 0x4dc1fa800b024a 0x7dc3db800308aa 0x1e8c00085d10e86 0x1b042978007000a) (w 0x461c283c08013 0x52c31b8881021d 0xcd4064865f0cc2 0x443f3852d0742)) (q (w 0xdfc00184f30012 0x1edc00085d10e86 0x14bc00380050f46 0x92004c3f50d82) (w 0x44c2bf815f02e2 0x1d72009c3f5041e 0xc27980130012 0x14bc00085d1006e)))) (q (q (q (w 0x2600286c1000e 0x198c3f383a10191 0x3c00686050022 0x112c2e88743026e) (w 0xc360852f0ff6 0x940b781fa801b 0x83c089813502be 0x1e8c004800d0eba)) (q (w 0x13cc2e88037000a 0x1b0429787b70006 0x21ba002c001000e 0x169c3f383a10766) (w 0xc2c381bd0eee 0x1b0429787fb06e2 0x228c51e875c8013 0x27cc0e88743006e))) (q (q (w 0x1edc3fd8009145e 0x1c00287d90002 0x8a004c6c10a5e 0x193432883c50bd6) (w 0xac404382d30066 0x40c0f387430f46 0x150c0e885f913e6 0x40058003145e)) (q (w 0x1edc00287d906e2 0x1c3ae800907ea 0xb72006c6c10a5e 0x194427b85eb0046) (w 0x7bc15883590c9a 0xdc44f98103010e 0x1d74019800308aa 0x1822007c6c10a5e))))) (q (q (q (q (w 0x17f401e835301d2 0x16ec3bb87a309ea 0x1cc1c881050b4e 0x1d0c00781ff03e6) (w 0x1f641b880010016 0x1d7422a8009000a 0x342c387b70006 0x3e360852f000e)) (q (w 0x47c120857b0c11 0xac4042810307a6 0x12bc01e83550c6a 0xecc427865f0cb6) (w 0x3c0ee87e70742 0xdc4000800b0006 0x14bc3db80050fb2 0x161c00486c1000e))) (q (q (w 0x16ec009400b801a 0x3647980370722 0x13413080b90329 0x23a451d801d136e) (w 0x21fc18a820f0216 0x12f2007c3f50afe 0x16fc05d84db128a 0x340ee800f0026)) (q (w 0x59c18a828f0d22 0x44c474857f10fe 0xfd400588f3041e 0x13cc00080050012) (w 0xcb2000c0070006 0x15f4016815f05de 0x47c09181690af6 0x21417c81a103f6)))) (q (q (q (w 0x18d41cb89f30562 0x12bc310887106aa 0xe8432f865d0766 0x1e8c2df80e305b2) (w 0x161c107800309e6 0xdb41c78743127e 0x1b0429787d90fce 0x7ec13e811e800b)) (q (w 0x26042808713e6 0x274c40083f70215 0x12bc34c833709d2 0x1ddc4c8800906ae) (w 0x1f9c3ec80051476 0x5042c3874306da 0xe3c338815b0266 0x14bc1078113127e))) (q (q (w 0x11c400380030d82 0x186435a40058002 0x21c36b81ef0ca2 0xaf2004c6c106e6) (w 0x1fec09583a30126 0x132448f811f07ee 0x15c412088010986 0x1b04297833709d2)) (q (w 0x423880070006 0x137401788008017 0x47c1e989710986 0xccc158808503be) (w 0x167c331835506ae 0x1a6434b869d095e 0x244f981a10016 0x1c2439386d50006))))))) (q (q (q (q (w 0xdcc29780050eba 0x83451d87770d82 0x2644003800108e2 0xc27987e70b2a) (w 0x28ec360852f0fb2 0x1c0008471041a 0x242dd85488013 0x1d0c000820d0282)) (q (w 0x2600386c10a5e 0xf044f986a50eed 0x4238838b03e6 0x14bc00387a306e6) (w 0xe8414b400b8d82 0x1d0c3ec837313e6 0x1b0429787e70f46 0x3600184f30a5a))) (q (q (w 0x17541ab89191171 0xecc32f8667095e 0x14b4071800d05b2 0x243d1800b0fce) (w 0xc27987d906e6 0x14bc3a180050eba 0x8a2004c0070d82 0x76419780a512e6)) (q (w 0x64430c83df0db6 0x19cc33a85c90cc6 0x4741d0842b0cda 0x38c3fd82b1089a) (w 0x1f9c00c801f06fa 0x1d0c3ae800309e6 0x1e8c0f38005006a 0x27cc360852f041a)))) (q (q (q (w 0x161c003813303fe 0x11c400483870a82 0x20f43fd400b8002 0x91c30d88170236) (w 0x13240d387fa801b 0x1a642ba85730762 0x1b04297800d0c26 0x1fea006c2470006)) (q (w 0x15cc26184c904ca 0x2141f786130d32 0x443bb8247001a 0x1e8c4f985870016) (w 0x79c10681ff0a82 0xc0048133070e 0x143ae800108e2 0x2174360852f000e))) (q (w 0x1b0429b86b30002 0x1b0429986fc8003 0x5c10002 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h17 h23 h29 h33 h39 h45 h58 h60 h106 h122 h123
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1090499 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4160,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1406,(R u121 Z2529 121),Z3510⟩,⟨Z459,Z1623,(R (R Z2721 u49 49) u61 61),Z3830⟩,⟨(R u65 Z830 65),Z1890,Z2883,Z3967⟩,⟨(R u71 Z1153 71),Z2241,(R Z3259 u123 123),Z4067⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u29 (R Z1450 u25 25) 29) u61 61),Z2594,Z3596⟩,⟨Z526,Z1693,Z2781,Z3895⟩,⟨(R (R Z924 u17 17) u23 23),(R u71 Z1997 71),(R u121 Z2940 121),Z4003⟩,⟨(R u121 Z1246 121),(R u45 Z2335 45),Z3293,Z4098⟩⟩,⟨⟨(R u70 Z275 70),Z1534,(R Z2646 u123 123),Z3708⟩,⟨Z578,Z1783,Z2805,(R Z3917 u106 106)⟩,⟨Z975,Z2061,(R (R Z3099 u122 122) u123 123),(R Z4029 u60 60)⟩,⟨Z1312,Z2418,Z3317,(R Z4117 u106 106)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1586 u93 93),Z2679,Z3761⟩,⟨Z739,Z1825,Z2846,Z3945⟩,⟨Z1004,Z2214,Z3199,Z4048⟩,⟨(R Z1372 u123 123),Z2466,Z3384,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1412,Z2570,Z3545⟩,⟨(R (R Z500 u9 9) u15 15),Z1636,Z2734,Z3861⟩,⟨Z873,(R u70 Z1940 70),Z2887,Z3975⟩,⟨Z1163,Z2259,Z3266,Z4072⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u29 Z1485 29),(R (R Z2616 u49 49) u59 59),Z3618⟩,⟨Z534,Z1731,Z2787,Z3899⟩,⟨Z939,(R u71 Z2003 71),(R u121 Z2944 121),Z4015⟩,⟨(R u121 Z1258 121),Z2371,Z3297,Z4103⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u29 Z1547 29),Z2651,Z3718⟩,⟨(R u70 Z674 70),Z1794,Z2811,Z3925⟩,⟨Z979,(R (R Z2112 u106 106) u109 109),(R Z3103 u123 123),Z4033⟩,⟨(R Z1320 u122 122),(R Z2432 u109 109),Z3322,(R Z4121 u106 106)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1602,Z2683,Z3775⟩,⟨Z766,Z1835,Z2853,Z3949⟩,⟨(R u70 Z1089 70),(R Z2221 u123 123),(R Z3207 u122 122),Z4053⟩,⟨Z1377,Z2474,Z3432,Z4146⟩⟩⟩,⟨⟨⟨Z35,Z1417,Z2580,Z3574⟩,⟨Z510,(R u65 Z1673 65),Z2750,Z3875⟩,⟨Z884,(R u70 Z1947 70),Z2898,Z3985⟩,⟨(R Z1187 u23 23),(R Z2271 u106 106),Z3273,Z4076⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1519,Z2623,Z3645⟩,⟨Z552,Z1746,Z2792,Z3905⟩,⟨Z948,Z2022,(R u58 (R u57 Z2953 57) 58),Z4020⟩,⟨Z1296,Z2382,Z3304,Z4108⟩⟩,⟨⟨(R u71 Z310 71),Z1569,Z2659,Z3724⟩,⟨(R Z682 u77 77),Z1800,Z2837,Z3931⟩,⟨Z987,Z2170,(R u121 Z3142 121),Z4038⟩,⟨Z1330,Z2444,Z3335,Z4126⟩⟩,⟨⟨(R u65 Z403 65),Z1610,Z2687,Z3789⟩,⟨Z786,Z1848,Z2857,Z3955⟩,⟨(R u70 Z1099 70),Z2225,(R (R Z3232 u59 59) u61 61),Z4058⟩,⟨Z1386,Z2485,Z3437,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1422,(R Z2589 u122 122),Z3579⟩,⟨Z519,(R u65 Z1681 65),Z2754,Z3883⟩,⟨Z894,Z1952,Z2909,(R Z3993 u106 106)⟩,⟨Z1207,Z2329,Z3280,Z4094⟩⟩,⟨⟨Z190,Z1525,(R Z2641 u123 123),Z3656⟩,⟨Z566,Z1775,Z2797,Z3910⟩,⟨Z958,Z2051,Z3095,Z4025⟩,⟨Z1303,(R u45 Z2394 45),Z3308,Z4112⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1581 u93 93),Z2675,Z3739⟩,⟨(R u71 Z729 71),Z1821,Z2841,Z3938⟩,⟨Z999,(R (R Z2194 u41 41) u59 59),Z3186,Z4043⟩,⟨(R (R Z1346 u25 25) u59 59),Z2457,Z3372,Z4130⟩⟩,⟨⟨Z421,Z1614,Z2693,Z3803⟩,⟨Z791,Z1852,Z2875,Z3959⟩,⟨(R u71 Z1142 71),Z2232,(R (R Z3237 u59 59) u61 61),Z4062⟩,⟨Z1402,(R u121 Z2522 121),Z3501,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1408,Z2541,Z3512⟩,⟨(R Z469 u106 106),Z1624,(R (R Z2722 u49 49) u61 61),Z3831⟩,⟨Z840,(R (R Z1900 u69 69) u109 109),Z2884,Z3968⟩,⟨(R u71 Z1155 71),Z2254,(R Z3260 u123 123),Z4069⟩⟩,⟨⟨Z88,Z1481,Z2601,Z3614⟩,⟨Z527,Z1707,Z2784,Z3896⟩,⟨Z929,(R u71 Z1999 71),(R u121 Z2941 121),Z4007⟩,⟨(R u121 Z1251 121),Z2340,Z3294,Z4100⟩⟩,⟨⟨(R u70 Z277 70),(R u29 Z1535 29),Z2647,Z3710⟩,⟨Z579,Z1784,Z2806,(R Z3918 u106 106)⟩,⟨Z976,Z2062,(R (R Z3100 u122 122) u123 123),Z4030⟩,⟨(R Z1317 u122 122),Z2425,Z3318,(R Z4118 u106 106)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1587,Z2680,Z3762⟩,⟨Z758,Z1827,Z2847,Z3946⟩,⟨(R u29 Z1013 29),(R Z2217 u123 123),Z3204,Z4050⟩,⟨(R Z1373 u123 123),Z2469,Z3385,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4165 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1413,Z2571,Z3563⟩,⟨Z503,Z1638,Z2747,Z3866⟩,⟨Z875,(R u70 Z1941 70),Z2888,Z3978⟩,⟨Z1176,Z2266,Z3267,Z4073⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u29 Z1488 29),(R (R Z2618 u49 49) u59 59),Z3619⟩,⟨Z537,(R Z1741 u106 106),Z2788,Z3900⟩,⟨Z942,(R u71 Z2004 71),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4016⟩,⟨(R Z1263 u93 93),(R (R Z2376 u106 106) u109 109),Z3301,Z4105⟩⟩,⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),Z1565,Z2653,Z3719⟩,⟨(R u70 Z676 70),Z1795,Z2817,Z3926⟩,⟨Z981,(R u58 Z2136 58),(R Z3104 u122 122),Z4035⟩,⟨(R Z1321 u122 122),Z2435,Z3324,(R Z4122 u106 106)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1604,Z2684,Z3784⟩,⟨Z768,Z1836,Z2854,Z3950⟩,⟨(R u70 Z1093 70),(R Z2222 u123 123),(R Z3209 u122 122),Z4055⟩,⟨Z1380,Z2479,Z3433,Z4147⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1419,Z2583,Z3575⟩,⟨Z512,(R u65 Z1675 65),Z2751,Z3880⟩,⟨Z886,(R u70 Z1949 70),Z2906,Z3986⟩,⟨Z1194,(R Z2275 u106 106),Z3274,Z4090⟩⟩,⟨⟨Z161,Z1520,Z2626,Z3652⟩,⟨Z553,Z1754,Z2793,Z3907⟩,⟨Z949,Z2025,(R u58 (R u57 Z2954 57) 58),(R Z4021 u106 106)⟩,⟨Z1297,(R u45 Z2383 45),Z3305,Z4109⟩⟩,⟨⟨(R u71 Z311 71),Z1570,Z2663,Z3733⟩,⟨(R u71 Z717 71),Z1801,Z2838,(R Z3933 u60 60)⟩,⟨Z988,Z2177,(R (R Z3155 u93 93) u109 109),Z4040⟩,⟨Z1339,Z2445,Z3337,Z4127⟩⟩,⟨⟨(R u65 Z408 65),Z1611,Z2688,Z3791⟩,⟨Z787,Z1849,Z2859,Z3956⟩,⟨(R u70 Z1100 70),Z2227,(R (R Z3233 u59 59) u61 61),Z4059⟩,⟨Z1387,Z2486,Z3439,Z4151⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u29 (R u13 Z1431 13) 29),(R Z2591 u122 122),Z3589⟩,⟨Z521,(R u65 Z1682 65),Z2756,Z3884⟩,⟨Z898,(R u71 Z1991 71),Z2910,Z3995⟩,⟨Z1210,(R u45 Z2330 45),Z3284,Z4095⟩⟩,⟨⟨(R u6 Z259 6),Z1526,(R Z2642 u123 123),Z3658⟩,⟨Z568,Z1777,Z2802,Z3913⟩,⟨Z972,Z2054,Z3096,Z4026⟩,⟨Z1306,Z2413,Z3309,(R Z4113 u106 106)⟩⟩,⟨⟨Z315,(R Z1582 u93 93),Z2676,Z3758⟩,⟨(R u71 Z730 71),Z1822,Z2843,Z3940⟩,⟨Z1001,Z2200,Z3187,Z4044⟩,⟨(R Z1347 u59 59),Z2458,Z3373,Z4131⟩⟩,⟨⟨Z437,Z1615,Z2696,Z3826⟩,⟨(R u65 Z821 65),(R u45 Z1860 45),Z2878,Z3963⟩,⟨(R u71 Z1144 71),Z2234,Z3246,Z4064⟩,⟨Z1403,(R u121 Z2523 121),Z3503,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1410,(R Z2564 u49 49),Z3514⟩,⟨Z474,Z1626,(R Z2724 u61 61),Z3832⟩,⟨Z845,Z1905,Z2885,Z3971⟩,⟨(R u71 Z1156 71),Z2255,(R Z3262 u123 123),Z4070⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u29 Z1482 29),Z2613,Z3615⟩,⟨Z529,Z1722,Z2785,Z3897⟩,⟨Z931,(R u71 Z2000 71),(R u121 Z2942 121),(R Z4009 u60 60)⟩,⟨(R u121 Z1252 121),Z2341,Z3295,Z4101⟩⟩,⟨⟨(R u70 Z278 70),(R u29 Z1538 29),Z2648,Z3712⟩,⟨(R u70 Z670 70),Z1786,Z2807,Z3919⟩,⟨Z977,(R u121 Z2104 121),(R (R Z3101 u122 122) u123 123),Z4031⟩,⟨(R Z1318 u122 122),Z2427,Z3319,(R Z4119 u106 106)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1595,Z2681,Z3763⟩,⟨(R (R Z760 u14 14) u15 15),Z1830,Z2849,Z3947⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z2219 u123 123),(R Z3205 u122 122),Z4051⟩,⟨(R Z1374 u123 123),Z2471,Z3425,(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4166 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1414,Z2577,Z3564⟩,⟨Z506,Z1639,Z2748,Z3868⟩,⟨Z880,(R u70 Z1944 70),Z2891,Z3981⟩,⟨Z1178,Z2268,Z3268,(R Z4074 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1494,(R Z2619 u59 59),Z3620⟩,⟨Z550,(R Z1744 u106 106),Z2790,Z3901⟩,⟨Z945,Z2005,(R u58 (R u57 Z2951 57) 58),Z4017⟩,⟨Z1269,(R (R Z2377 u106 106) u109 109),Z3302,Z4106⟩⟩,⟨⟨(R u71 Z308 71),Z1566,Z2654,Z3721⟩,⟨(R u70 Z677 70),Z1798,Z2833,Z3927⟩,⟨Z983,(R u58 Z2137 58),(R u121 Z3132 121),Z4036⟩,⟨Z1322,Z2438,Z3331,Z4124⟩⟩,⟨⟨(R u65 Z396 65),Z1607,Z2685,Z3786⟩,⟨Z769,Z1840,Z2855,Z3953⟩,⟨(R u70 Z1095 70),Z2223,(R Z3210 u122 122),Z4056⟩,⟨Z1381,Z2482,Z3434,Z4148⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1420,Z2586,Z3577⟩,⟨Z513,(R u65 Z1676 65),Z2752,Z3881⟩,⟨Z889,(R u70 Z1950 70),Z2907,Z3989⟩,⟨Z1200,(R u45 (R u13 Z2285 13) 45),Z3278,(R Z4091 u106 106)⟩⟩,⟨⟨Z188,Z1522,Z2627,Z3653⟩,⟨Z557,(R (R Z1772 u33 33) u39 39),Z2794,Z3908⟩,⟨Z950,Z2028,(R u58 (R u57 Z2955 57) 58),Z4022⟩,⟨Z1300,(R u45 Z2385 45),Z3306,(R Z4110 u60 60)⟩⟩,⟨⟨(R u71 Z312 71),Z1578,Z2666,Z3735⟩,⟨(R u71 Z720 71),Z1803,Z2839,Z3935⟩,⟨Z990,(R (R Z2191 u41 41) u59 59),Z3158,Z4041⟩,⟨(R (R Z1344 u25 25) u59 59),Z2449,Z3339,Z4128⟩⟩,⟨⟨(R u65 Z409 65),Z1612,Z2690,Z3792⟩,⟨Z789,Z1850,Z2862,(R Z3957 u106 106)⟩,⟨(R u70 Z1102 70),Z2228,(R (R Z3234 u59 59) u61 61),(R Z4060 u60 60)⟩,⟨Z1389,(R u121 Z2516 121),Z3469,Z4152⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u29 (R u13 Z1436 13) 29),(R Z2592 u122 122),Z3591⟩,⟨Z522,(R u65 Z1684 65),Z2757,Z3885⟩,⟨Z907,(R u71 Z1993 71),Z2911,Z3999⟩,⟨Z1212,(R u45 Z2331 45),Z3291,Z4096⟩⟩,⟨⟨(R u6 Z260 6),(R Z1528 u93 93),(R Z2644 u123 123),Z3689⟩,⟨Z569,Z1778,Z2803,Z3914⟩,⟨Z973,Z2059,Z3097,Z4027⟩,⟨Z1307,Z2414,Z3310,(R Z4115 u106 106)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1583 u93 93),Z2677,Z3759⟩,⟨(R u71 Z732 71),Z1823,Z2844,Z3941⟩,⟨Z1002,Z2201,Z3188,Z4046⟩,⟨(R Z1370 u123 123),Z2460,Z3375,Z4140⟩⟩,⟨⟨Z450,Z1617,Z2700,Z3827⟩,⟨(R u65 Z824 65),Z1879,Z2880,Z3965⟩,⟨(R u71 Z1146 71),Z2236,Z3247,Z4065⟩,⟨Z1404,(R u121 Z2525 121),Z3508,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4163,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1411,Z2568,Z3515⟩,⟨Z484,Z1634,Z2729,Z3854⟩,⟨(R Z870 u17 17),(R u70 Z1938 70),Z2886,(R Z3973 u60 60)⟩,⟨Z1158,Z2257,Z3264,Z4071⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u29 Z1483 29),(R (R Z2615 u49 49) u59 59),Z3616⟩,⟨Z533,Z1725,Z2786,Z3898⟩,⟨Z933,(R u71 Z2002 71),(R u121 Z2943 121),Z4011⟩,⟨(R u121 Z1257 121),Z2369,Z3296,(R Z4102 u106 106)⟩⟩,⟨⟨(R u70 Z279 70),Z1541,Z2650,Z3716⟩,⟨(R u70 Z673 70),Z1789,Z2808,Z3923⟩,⟨Z978,(R u121 Z2106 121),(R (R Z3102 u122 122) u123 123),Z4032⟩,⟨(R Z1319 u122 122),(R Z2430 u109 109),Z3320,(R (R Z4120 u60 60) u106 106)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1601,Z2682,Z3764⟩,⟨(R (R Z763 u14 14) u15 15),Z1831,Z2850,Z3948⟩,⟨(R (R Z1054 u69 69) u93 93),(R Z2220 u123 123),(R Z3206 u122 122),(R Z4052 u106 106)⟩,⟨Z1375,Z2472,Z3427,Z4145⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4167,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1416,Z2579,Z3572⟩,⟨Z507,(R u65 Z1670 65),Z2749,Z3874⟩,⟨Z882,(R u70 Z1946 70),Z2897,Z3983⟩,⟨Z1181,Z2269,Z3272,Z4075⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1518,(R (R Z2620 u49 49) u59 59),Z3644⟩,⟨Z551,(R Z1745 u106 106),Z2791,Z3903⟩,⟨Z947,Z2011,(R u58 (R u57 Z2952 57) 58),Z4019⟩,⟨(R Z1290 u25 25),(R (R Z2378 u106 106) u109 109),Z3303,Z4107⟩⟩,⟨⟨(R u71 Z309 71),Z1567,Z2657,Z3722⟩,⟨(R u70 Z679 70),Z1799,Z2834,Z3929⟩,⟨Z984,(R Z2139 u41 41),(R u121 Z3136 121),(R Z4037 u106 106)⟩,⟨Z1328,Z2439,Z3333,Z4125⟩⟩,⟨⟨(R u65 Z402 65),Z1609,Z2686,Z3787⟩,⟨Z777,Z1843,Z2856,Z3954⟩,⟨(R u70 Z1097 70),Z2224,Z3211,Z4057⟩,⟨Z1383,Z2484,Z3436,Z4149⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1421,(R Z2588 u122 122),Z3578⟩,⟨Z516,(R u65 Z1679 65),Z2753,Z3882⟩,⟨Z892,(R u70 Z1951 70),Z2908,Z3991⟩,⟨Z1204,(R (R u45 (R Z2297 u41 41) 45) u61 61),Z3279,Z4092⟩⟩,⟨⟨Z189,Z1523,Z2639,Z3654⟩,⟨Z561,Z1774,Z2796,Z3909⟩,⟨Z951,(R Z2035 u39 39),(R u58 (R u57 Z2956 57) 58),Z4024⟩,⟨Z1301,Z2388,Z3307,Z4111⟩⟩,⟨⟨(R u71 Z313 71),Z1579,Z2674,Z3737⟩,⟨(R u71 Z721 71),Z1820,Z2840,Z3937⟩,⟨Z994,(R (R Z2193 u41 41) u59 59),(R Z3182 u61 61),Z4042⟩,⟨(R (R Z1345 u25 25) u59 59),Z2456,Z3341,(R Z4129 u60 60)⟩⟩,⟨⟨(R Z417 u77 77),Z1613,Z2691,Z3801⟩,⟨Z790,Z1851,Z2866,(R Z3958 u106 106)⟩,⟨(R u70 Z1103 70),Z2230,(R Z3235 u61 61),Z4061⟩,⟨Z1392,(R u121 Z2519 121),Z3491,Z4153⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u29 (R u13 Z1442 13) 29),(R Z2593 u122 122),Z3593⟩,⟨Z525,Z1687,Z2780,Z3886⟩,⟨(R (R Z919 u17 17) u23 23),(R u71 Z1994 71),(R u121 Z2939 121),Z4001⟩,⟨Z1213,(R u45 Z2332 45),Z3292,Z4097⟩⟩,⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),(R Z1531 u93 93),(R Z2645 u123 123),Z3707⟩,⟨Z574,Z1780,Z2804,Z3915⟩,⟨Z974,Z2060,Z3098,Z4028⟩,⟨Z1309,Z2415,Z3314,(R Z4116 u106 106)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1584 u93 93),Z2678,Z3760⟩,⟨(R Z735 u77 77),Z1824,Z2845,Z3943⟩,⟨Z1003,Z2205,Z3198,Z4047⟩,⟨(R Z1371 u123 123),Z2461,Z3382,Z4141⟩⟩,⟨⟨Z453,Z1622,Z2703,Z3829⟩,⟨(R u65 Z828 65),Z1884,Z2881,Z3966⟩,⟨(R u71 Z1152 71),Z2238,(R Z3258 u123 123),(R Z4066 u106 106)⟩,⟨Z1405,(R u121 Z2528 121),Z3509,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
