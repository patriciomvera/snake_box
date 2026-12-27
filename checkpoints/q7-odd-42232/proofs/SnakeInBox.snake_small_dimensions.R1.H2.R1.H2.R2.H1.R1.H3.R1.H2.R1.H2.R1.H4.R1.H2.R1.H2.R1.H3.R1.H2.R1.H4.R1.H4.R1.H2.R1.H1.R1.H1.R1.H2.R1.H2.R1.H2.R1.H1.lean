import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3490139) (lf 548899) (lf 548899)) (node (lf 6789194545579406164104) (lf 139652607492186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56629748359235) (lf 136905372803241)) (node (node (lf 139273) (lf 11274616837) (lf 139273) (lf 139273)) (lf 1450033) (lf 7449731147) (lf 140203907735783)) (node (node (lf 119307280507029) (lf 11274616849) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297241) (lf 136903762043093) (lf 17114718431)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 69823216672815) (lf 140202699579599) (lf 3227943))) (node (node (node (lf 565253) (lf 3424615) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 136355548954736) (lf 129205167038635) (lf 129205167038635)) (lf 57729259986953) (lf 15772246187)) (node (node (lf 1220629) (lf 1089636) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 62127843418185) (lf 62129856913489)) (node (node (lf 120407060603027) (lf 819217) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272302936090) (lf 122610245001371) (lf 138555110064320)) (node (node (lf 1368227) (lf 131953878499386) (lf 1368227) (lf 1368227)) (lf 7084410014100092207262) (lf 1892547) (lf 3473719))) (node (node (node (lf 79790579942186610048679940) (lf 3506545) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 120410282221763) (lf 110016824881924623227781164)) (node (node (lf 47830836387863) (lf 10201653272) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973103861782) (lf 120960574849172) (lf 8892402629997261095088)) (node (node (lf 6241361941) (lf 102264782405656) (lf 6241361941) (lf 6241361941)) (lf 11658900734477227884572) (lf 105181121517887267174711324) (lf 3178765)) (node (node (lf 56628540153895) (lf 14362001480) (lf 56628540153895) (lf 56628540153895)) (lf 12953575613) (lf 16040927463) (lf 3473729))) (node (node (node (lf 1679533) (lf 3506557) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 7315628109) (lf 62129856929871)) (node (node (lf 118209782145171) (lf 819207) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 122060220711062) (lf 8389501021)) (node (node (lf 6375612447) (lf 11274879016) (lf 6375612447) (lf 6375612447)) (lf 16980091053) (lf 6376054863) (lf 3227927)) (node (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 1630403) (lf 62129454243881) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034107016) (lf 16643981412) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 136355549880488)) (node (node (lf 1187977) (lf 12482723845) (lf 1187977) (lf 1187977)) (lf 35737416605737) (lf 14966989007) (lf 140203907735727)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416524441) (lf 136354006220952) (lf 17114833145)) (node (node (lf 4362346525) (lf 131953610063926) (lf 4362346525) (lf 4362346525)) (lf 106115691405471) (lf 1144036915530088606) (lf 3506473))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 837765199746654370) (lf 139654620758136) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754527527676485877768) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 15704563818) (lf 117108257235091) (lf 117108257235091)) (lf 12685090965) (lf 132505178595533) (lf 13577312605488510992432)) (node (node (lf 120409073901723) (lf 15704342545) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 120960977551514) (lf 3219847)) (node (node (lf 55528088969251) (lf 12885491776) (lf 55528088969251) (lf 55528088969251)) (lf 9371810785588483047582) (lf 128658297077922) (lf 3359035))) (node (node (node (lf 237585) (lf 3408249) (lf 237585) (lf 237585)) (lf 11611234469) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 47832446984211) (lf 12214919222) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091751) (lf 12617996333166656798742) (lf 1024101)) (node (node (lf 14832345243) (lf 117657945423896) (lf 14832345243) (lf 14832345243)) (lf 106115557187741) (lf 139103053766861) (lf 3293453)) (node (node (lf 56628540203047) (lf 15704342600) (lf 56628540203047) (lf 56628540203047)) (lf 12953559217) (lf 16040911047) (lf 3424579))) (node (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (lf 7449600047) (lf 15906480331) (lf 62129856897071)) (node (node (lf 7896026205551489900678) (lf 15704342535) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524816023593) (lf 5973401673) (lf 16980484317)) (node (node (lf 6375858207) (lf 11275108392) (lf 6375858207) (lf 6375858207)) (lf 35738356244535) (lf 8523603999) (lf 3473689)) (node (node (lf 89464347826477860678582308) (lf 126458199326806) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55530505183301) (lf 62129454227529) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 131956831289446) (lf 58827831877675) (lf 58827831877675)) (lf 127008023044291) (lf 61030076604459)) (node (node (lf 1204243) (lf 1089608) (lf 1204243) (lf 1204243)) (lf 91880723694654925561987088) (lf 14966972615) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 589841) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 52233044189211) (lf 17114800321)) (node (node (lf 864779649745649808) (lf 105565599039546) (lf 864779649745649808) (lf 864779649745649808)) (lf 140200686117047) (lf 6241853521) (lf 3326251))) (node (node (node (lf 319495) (lf 3342701) (lf 319495) (lf 319495)) (lf 1417261) (lf 58829979639883) (lf 59930565189709)) (node (node (lf 117108525703317) (lf 16644087928) (lf 117108525703317) (lf 117108525703317)) (lf 12349374612) (lf 12544200349672429617172) (lf 13577312604388730732592)) (node (node (lf 981886983952629915) (lf 16643981329) (lf 981886983952629915) (lf 981886983952629915)) (lf 855787295844155546) (lf 6241869901) (lf 3416479)) (node (node (lf 11611185315) (lf 12885721152) (lf 11611185315) (lf 11611185315)) (lf 35738222010401) (lf 13134568226422339960868) (lf 3506491))) (node (node (node (lf 368669) (lf 3506553) (lf 368669) (lf 368669)) (lf 12685025453) (lf 1679437) (lf 1135039063399416012)) (node (node (lf 87421443301523) (lf 589831) (lf 87421443301523) (lf 87421443301523)) (lf 104465954168982) (lf 122610110881991) (lf 8121032793)) (node (node (lf 12684861589) (lf 128653061865496) (lf 12684861589) (lf 12684861589)) (lf 16980091067) (lf 995415378645057692) (lf 3244303)) (node (node (lf 100617059377319) (lf 17046683720) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 1071984270166769830) (lf 3342663))) (node (node (node (lf 1695889) (lf 3539327) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 15906480325) (lf 61030076833871)) (node (node (lf 48932092846103) (lf 16643981319) (lf 48932092846103) (lf 48932092846103)) (lf 12953526455) (lf 66526426882073) (lf 2089087)) (node (node (lf 12819112095) (lf 136350717116456) (lf 12819112095) (lf 12819112095)) (lf 35738356211759) (lf 69825364418639) (lf 3195163)) (node (node (lf 89464347826477860678565896) (lf 138552827412566) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747289283) (lf 57731139051561) (lf 3408215)))) (node (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 10994736874783114616866) (lf 131957099724906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1035945575395639430) (lf 15906726091)) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 10404368998033204142098) (lf 14362001425) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064422427) (lf 12765570287955624935450) (lf 16712081601)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 1585318752055590944) (lf 3309873))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 12175328519692063703115) (lf 62129722662957)) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (lf 34638441930775) (lf 121510330671253) (lf 16175177905)) (node (node (lf 6241361947) (lf 17046683665) (lf 6241361947) (lf 6241361947)) (lf 35738222026797) (lf 8389369941) (lf 3547567)) (node (node (lf 30239321546787) (lf 136352327729216) (lf 30239321546787) (lf 30239321546787)) (lf 11806208975238779568160) (lf 1612349146718330918) (lf 3350935))) (node (node (node (lf 1417361) (lf 3375485) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 7315497035) (lf 1135039063399170220)) (node (node (lf 118208171548823) (lf 14362001415) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 122060287959238) (lf 16711884985)) (node (node (lf 1302559) (lf 139648178307096) (lf 1302559) (lf 1302559)) (lf 12953559197) (lf 6376087639) (lf 3424531)) (node (node (lf 127005875298467) (lf 126458065109076) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 57731273498697) (lf 3457353))) (node (node (node (lf 1433759) (lf 1089553) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 5436465227) (lf 69826438291503)) (node (node (lf 84628054252196339615170568) (lf 17046683655) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719529) (lf 8120901705) (lf 210015244501054)) (node (node (lf 14966579355) (lf 105565330604086) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 140202699612375) (lf 3277089)) (node (node (lf 128104447402121) (lf 128657491050586) (lf 128104447402121) (lf 128104447402121)) (lf 116561924366468) (lf 66527500509225) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 15435874404) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 136355549880550)) (node (node (lf 270353) (lf 11275378728) (lf 270353) (lf 270353)) (lf 35737416622121) (lf 6375989319) (lf 132507192058063)) (node (node (lf 119309428007063) (lf 11275477032) (lf 119309428007063) (lf 119309428007063)) (lf 12953526441) (lf 119311441764505) (lf 17114718399)) (node (node (lf 2214846489) (lf 12214632502) (lf 2214846489) (lf 2214846489)) (lf 69823216672799) (lf 140202699579551) (lf 3375401))) (node (node (node (lf 1122437) (lf 3457383) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 138554572243056) (lf 102816082649251) (lf 102816082649251)) (lf 99135754527527676485877828) (lf 1071986469458493610)) (node (node (lf 10182981046450943836164) (lf 15435874309) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8855234388183685070992) (lf 7583965261) (lf 62129722499121)) (node (node (lf 120409073885339) (lf 1187940) (lf 120409073885339) (lf 120409073885339)) (lf 1414164371814563866) (lf 122060556427466) (lf 3162371)) (node (node (lf 1400995) (lf 136351925076026) (lf 1400995) (lf 1400995)) (lf 9371810785588751548590) (lf 1892515) (lf 3506487))) (node (node (node (lf 79791760605864921497911300) (lf 3539313) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 129207314784459) (lf 139104396091627)) (node (node (lf 47832447000599) (lf 11274616839) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501730326) (lf 990910679573102740) (lf 1024121)) (node (node (lf 6241624093) (lf 105563317338136) (lf 6241624093) (lf 6241624093)) (lf 11658900736126696652828) (lf 121510733455565) (lf 3195149)) (node (node (lf 30239724199971) (lf 14630469704) (lf 30239724199971) (lf 30239724199971)) (lf 12953575609) (lf 15638257863) (lf 3506497))) (node (node (node (lf 918828892453732484) (lf 3539325) (lf 918828892453732484) (lf 918828892453732484)) (lf 3154468903) (lf 100344827939109294114947140) (lf 62129856929839)) (node (node (lf 118209782210711) (lf 1106020) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136297) (lf 1777753) (lf 8389500989)) (node (node (lf 2080595991) (lf 116559507521576) (lf 2080595991) (lf 2080595991)) (lf 16980091037) (lf 8523604055) (lf 3375385)) (node (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (lf 1663171) (lf 66527500755017) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 16912449636) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 1925227)) (node (node (lf 1319057) (lf 12885426181) (lf 1319057) (lf 1319057)) (lf 62125695672361) (lf 13893198023) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622825) (lf 136354006204568) (lf 17114833137)) (node (node (lf 4362346521) (lf 136351656640566) (lf 4362346521) (lf 4362346521)) (lf 140200686117051) (lf 1144036915530023070) (lf 3522857))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438178) (lf 139654889193596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527527676485861384) (lf 62129722712141)) (node (node (lf 10537312403) (lf 16107044869) (lf 10537312403) (lf 10537312403)) (lf 12684927125) (lf 131955422773392) (lf 111225344864161882050265136)) (node (node (lf 120409073868947) (lf 15704662122) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 122060489179290) (lf 3227907)) (node (node (lf 55528357437477) (lf 116561118134336) (lf 55528357437477) (lf 55528357437477)) (lf 9371806279240076607646) (lf 7315693605) (lf 3391803))) (node (node (node (lf 368657) (lf 3424633) (lf 368657) (lf 368657)) (lf 12684992683) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 47832447049751) (lf 12482723847) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091735) (lf 1540282755513507862) (lf 1024085)) (node (node (lf 10805813397) (lf 119856968712216) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 139103053766813) (lf 3326221)) (node (node (lf 88858040197222780681601030) (lf 16107044936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953559201) (lf 16040911015) (lf 3178821))) (node (node (node (lf 9961593105864873607174) (lf 3441023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 14027432133) (lf 69826572574799)) (node (node (lf 7896026205551422750854) (lf 15704580202) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023577) (lf 8120901719) (lf 16980484285)) (node (node (lf 86441664369572614550798358) (lf 126455112319016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244527) (lf 69825364451415) (lf 3490073)) (node (node (lf 89464347790445215167578120) (lf 128657222615126) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55531042054213) (lf 62129454227497) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 136354877866086) (lf 58827831894059) (lf 58827831894059)) (lf 127008023109831) (lf 1630363545496281162)) (node (node (lf 1543675923) (lf 14227767301) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 16040714439) (lf 9372026984762366017742)) (node (node (lf 50031738740763) (lf 1187912) (lf 50031738740763) (lf 50031738740763)) (lf 9150449853405433495704) (lf 51133398212635) (lf 16980582641)) (node (node (lf 1335331) (lf 12482838586) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 6241787937) (lf 3457325))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (lf 3288703019) (lf 58829979607107) (lf 59930565189677)) (node (node (lf 14295441557) (lf 16912449541) (lf 14295441557) (lf 14295441557)) (lf 12617810068) (lf 121510599237829) (lf 16175194349)) (node (node (lf 981886983818403986) (lf 16644186232) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366643761306) (lf 8389369947) (lf 3449251)) (node (node (lf 11611218085) (lf 126456722931776) (lf 11611218085) (lf 11611218085)) (lf 35738221944865) (lf 1892455) (lf 3522875))) (node (node (node (lf 630829) (lf 3539321) (lf 630829) (lf 630829)) (lf 12684992677) (lf 5436448843) (lf 1135039063399415980)) (node (node (lf 100615582834835) (lf 1105992) (lf 100615582834835) (lf 100615582834835)) (lf 101167352037526) (lf 122610110881943) (lf 1693419987324829752)) (node (node (lf 14832345237) (lf 131951596797976) (lf 14832345237) (lf 14832345237)) (lf 139100906021037) (lf 1135028616763637916) (lf 3260687)) (node (node (lf 127005338443943) (lf 117661971955796) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 1908841) (lf 3375433))) (node (node (node (lf 1302663) (lf 1105925) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 15906611405) (lf 69826438324303)) (node (node (lf 84626873552489231146975240) (lf 16644104312) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12416639145) (lf 5973385289) (lf 69826438225983)) (node (node (lf 14966595743) (lf 138549740404776) (lf 14966595743) (lf 14966595743)) (lf 35738356211743) (lf 69825364418591) (lf 3244315)) (node (node (lf 97318121824421) (lf 139652339056726) (lf 97318121824421) (lf 97318121824421)) (lf 112163408068740) (lf 66528037642313) (lf 3424599)))) (node (node (node (node (lf 73733) (lf 3424613) (lf 73733) (lf 73733)) (node (lf 102816082665643) (lf 136355146301546) (lf 102816082665643) (lf 102816082665643)) (lf 40136939708425) (lf 15906726059)) (node (node (lf 10403094675) (lf 14630469637) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 5436465225) (lf 9372026984762097385646)) (node (node (lf 102815008792731) (lf 14362484822) (lf 102815008792731) (lf 102815008792731)) (lf 1414164371881812010) (lf 1558296054712582170) (lf 139654890193088)) (node (node (lf 11476967587) (lf 12483067962) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 1585318751787155488) (lf 3359031))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (lf 4094042157) (lf 12175328519692063694914) (lf 68727060930637)) (node (node (lf 30238247673875) (lf 1105937) (lf 30238247673875) (lf 30238247673875)) (lf 31339772698647) (lf 120960776315076) (lf 16175145169)) (node (node (lf 4093911069) (lf 17046839422) (lf 4093911069) (lf 4093911069)) (lf 35738222026781) (lf 6241820701) (lf 3383707)) (node (node (lf 56627600613411) (lf 138551351017536) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779502624) (lf 1612345848116068390) (lf 3375425))) (node (node (node (lf 1679505) (lf 3391869) (lf 1679505) (lf 1679505)) (lf 3288719403) (lf 6241787981) (lf 1957999)) (node (node (lf 118209782161559) (lf 14362402902) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558569) (lf 122060287959190) (lf 136904835801273)) (node (node (lf 2214846491) (lf 100066832859176) (lf 2214846491) (lf 2214846491)) (lf 16980123837) (lf 6376087631) (lf 3490067)) (node (node (lf 127005875364007) (lf 128657088397396) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 57731273498665) (lf 3490121))) (node (node (node (lf 1695903) (lf 1187973) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 5436465223) (lf 110621361574202983892762670)) (node (node (lf 84628054252200188107210760) (lf 17046757502) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184567) (lf 5973286937) (lf 1720444884026638398)) (node (node (lf 12819095703) (lf 12214403126) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 122610245099679) (lf 3457315)) (node (node (lf 128104984289445) (lf 131956025983066) (lf 128104984289445) (lf 128104984289445)) (lf 1630279) (lf 136905372803303) (lf 3359067))))) (node (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 15704342628) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 131957033582760)) (node (node (lf 401425) (lf 12214255621) (lf 401425) (lf 401425)) (lf 62125695688745) (lf 7449731143) (lf 132507192058031)) (node (node (lf 6789122479188201341064) (lf 12214255633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526425) (lf 136903762043033) (lf 17114587327)) (node (node (lf 4362346527) (lf 126456051843126) (lf 4362346527) (lf 4362346527)) (lf 106115691405495) (lf 1144036915530088654) (lf 3424553))) (node (node (node (lf 1220741) (lf 3506535) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 139654083887216) (lf 129205167055019) (lf 129205167055019)) (lf 99135164195684672269221896) (lf 1941613)) (node (node (lf 10182981046451145187332) (lf 15436128358) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 8855301943827497320592) (lf 7583965257) (lf 62129454063665)) (node (node (lf 102815008776339) (lf 15435874321) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559979) (lf 122060556427418) (lf 3187075)) (node (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (lf 9371810785588751548574) (lf 1925315) (lf 3522871))) (node (node (node (lf 684626317392527492) (lf 3252619) (lf 684626317392527492) (lf 684626317392527492)) (lf 90673421238059478307651620) (lf 120410416439491) (lf 132507057873101)) (node (node (lf 30238650327059) (lf 11275395112) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579666835849238) (lf 1761367) (lf 991333)) (node (node (lf 10537361557) (lf 10201137176) (lf 10537361557) (lf 10537361557)) (lf 12953559227) (lf 139103053766869) (lf 3244301)) (node (node (lf 56628003266595) (lf 819272) (lf 56628003266595) (lf 56628003266595)) (lf 12953575601) (lf 15638257831) (lf 3522881))) (node (node (node (lf 253969) (lf 3359103) (lf 253969) (lf 253969)) (lf 4228243495) (lf 13758980293) (lf 69826572574823)) (node (node (lf 6715326495144419672198) (lf 15435874311) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136281) (lf 5973401685) (lf 68726792364093)) (node (node (lf 4228112411) (lf 117659019165736) (lf 4228112411) (lf 4228112411)) (lf 9298023808194401632412) (lf 6376054815) (lf 3408153)) (node (node (lf 26940786663433) (lf 119861129461846) (lf 26940786663433) (lf 26940786663433)) (lf 1613893) (lf 57731273269289) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 32438613270563) (lf 17046683748) (lf 32438613270563) (lf 32438613270563)) (lf 98531217785703672605851654) (lf 61030211084363)) (node (node (lf 1450129) (lf 12885991488) (lf 1450129) (lf 1450129)) (lf 62126769446957) (lf 14966972619) (lf 140203773485231)) (node (node (lf 1269787) (lf 12885426193) (lf 1269787) (lf 1269787)) (lf 16711622809) (lf 1794139) (lf 17114833089)) (node (node (lf 87045020344130017658339344) (lf 138550679928886) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691372719) (lf 1144036915261587614) (lf 3260715))) (node (node (node (lf 73735) (lf 3506539) (lf 73735) (lf 73735)) (lf 1053944578930204834) (lf 1663051) (lf 62129722712109)) (node (node (lf 14295408787) (lf 16107217008) (lf 14295408787) (lf 14295408787)) (lf 12617973924) (lf 131955422757008) (lf 13577312605488510795824)) (node (node (lf 837756402579759250) (lf 16107044881) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637226) (lf 1810525) (lf 3326211)) (node (node (lf 10773096719422698307588) (lf 117660629778496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1581121) (lf 59930162274341) (lf 3440955))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (lf 15906218155) (lf 1053955576194228418) (lf 139104396091597)) (node (node (lf 84022336846697872777953286) (lf 12885426183) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642742935) (lf 1540279456911376406) (lf 827477)) (node (node (lf 12684894365) (lf 10201366552) (lf 12684894365) (lf 12684894365)) (lf 12685107373) (lf 139103053717709) (lf 3162383)) (node (node (lf 100616656707747) (lf 16643981384) (lf 100616656707747) (lf 100616656707747)) (lf 7121298999747529801888) (lf 15503777959) (lf 3342661))) (node (node (node (lf 1302673) (lf 3473791) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 14832771277) (lf 69826572574767)) (node (node (lf 1253401) (lf 16107044871) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 5973401625) (lf 16980353213)) (node (node (lf 10805829787) (lf 128654135607336) (lf 10805829787) (lf 10805829787)) (lf 35738356244511) (lf 69825364451407) (lf 3522841)) (node (node (lf 89464347826474012186542088) (lf 131955757547606) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 97926090784102505085681668) (lf 66527500738633) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 138553901154406) (lf 58827831861283) (lf 58827831861283)) (lf 963883583311200390) (lf 1630363545496281130)) (node (node (lf 1812127763) (lf 14228168788) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645491191824) (lf 16040845519) (lf 9372026984762366017710)) (node (node (lf 50031738707987) (lf 14227767313) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 1558297154291458122) (lf 16980582593)) (node (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 1585318752055656528) (lf 3178801))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (lf 4094009387) (lf 12175256455500821782594) (lf 68727060930661)) (node (node (lf 14295474325) (lf 16912523388) (lf 14295474325) (lf 14295474325)) (lf 103366442385556) (lf 121510599237781) (lf 16175194289)) (node (node (lf 981886983952621714) (lf 16912449553) (lf 981886983952621714) (lf 981886983952621714)) (lf 104466155389082) (lf 6241869853) (lf 3482023)) (node (node (lf 774711505958748292) (lf 128655746220096) (lf 774711505958748292) (lf 774711505958748292)) (lf 35737953509409) (lf 61029808136231) (lf 3277117))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 5167996997) (lf 1080994218401956012)) (node (node (lf 118207768879251) (lf 14227767303) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552431766) (lf 119311441649815) (lf 16712016089)) (node (node (lf 14832607389) (lf 136349643374616) (lf 14832607389) (lf 14832607389)) (lf 139100906021021) (lf 1135028616360984732) (lf 3293455)) (node (node (lf 127005875314855) (lf 119860995244116) (lf 127005875314855) (lf 127005875314855)) (lf 5033746499) (lf 62129454243941) (lf 3408201))) (node (node (node (lf 1433735) (lf 1089543) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 8707854109071898132676) (lf 69826438324271)) (node (node (lf 84628054144109948558278664) (lf 16912449543) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12416639129) (lf 8120901717) (lf 210015244632158)) (node (node (lf 10671579287) (lf 139649252048936) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 105785658223678075989245982) (lf 3277083)) (node (node (lf 92919941079177) (lf 14630551642) (lf 92919941079177) (lf 92919941079177)) (lf 116561454579844) (lf 66528037642281) (lf 3473751)))) (node (node (node (node (lf 172037) (lf 3359079) (lf 172037) (lf 172037)) (node (lf 129204361732267) (lf 138554169589866) (lf 129204361732267) (lf 129204361732267)) (lf 48933703852103) (lf 130307900137643)) (node (node (lf 10403111059) (lf 14630821978) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 7583965263) (lf 1974385)) (node (node (lf 120407194837147) (lf 14630469649) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371881811994) (lf 1558297154224209946) (lf 139654890127552)) (node (node (lf 1351843) (lf 126456320278586) (lf 1351843) (lf 1351843)) (lf 140200551833775) (lf 1585317652275527712) (lf 3408183))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 120410416455883) (lf 68727060930605)) (node (node (lf 47830433718291) (lf 1187975) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 120960776315028) (lf 16175145137)) (node (node (lf 6241394717) (lf 92369177608216) (lf 6241394717) (lf 6241394717)) (lf 68723839311931) (lf 8389369933) (lf 3178761)) (node (node (lf 30239724216359) (lf 139650862661696) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238511067168) (lf 13208364209916567142438) (lf 3408193))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 7315529805) (lf 62129856929895)) (node (node (lf 100615985488019) (lf 14630469639) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558553) (lf 118761685827734) (lf 136904768684216)) (node (node (lf 2214846487) (lf 102265856147496) (lf 2214846487) (lf 2214846487)) (lf 139101174472877) (lf 8523604059) (lf 3227925)) (node (node (lf 8486285992611741450374) (lf 131955623329876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1614019) (lf 66528037642343) (lf 3539273))) (node (node (node (lf 1695919) (lf 10200743941) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 7449747535) (lf 132507192090831)) (node (node (lf 84628054252200188107194376) (lf 10200743953) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107875993) (lf 8120901657) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 140202699612367) (lf 3522851)) (node (node (lf 128105521160357) (lf 136354072559706) (lf 128105521160357) (lf 128105521160357)) (lf 43435608825923) (lf 132506789404841) (lf 3391835))))) (node (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123400) (lf 16107044964) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 136355080093864)) (node (node (lf 663569) (lf 12214902838) (lf 663569) (lf 663569)) (lf 62126769446959) (lf 7449862223) (lf 140203907735759)) (node (node (lf 7969822186296669536392) (lf 12215001142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711688377) (lf 136903762026649) (lf 140203706269886)) (node (node (lf 2214830105) (lf 128655075131446) (lf 2214830105) (lf 2214830105)) (lf 106115691405487) (lf 1004422578034032798) (lf 3457321))) (node (node (node (lf 1351813) (lf 3539303) (lf 1351813) (lf 1351813)) (node (lf 129205167022243) (lf 138555109113976) (lf 129205167022243) (lf 129205167022243)) (lf 99135754527523827993837576) (lf 62129722712165)) (node (node (lf 10268876947) (lf 15704342533) (lf 10268876947) (lf 10268876947)) (lf 12685090981) (lf 101553901283135817486237712) (lf 13577312605488510992464)) (node (node (lf 120407194820755) (lf 15436226662) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 999920078253801626) (lf 3195139)) (node (node (lf 24741763391523) (lf 139650460008506) (lf 24741763391523) (lf 24741763391523)) (lf 9371810785588751483038) (lf 1925283) (lf 3178809))) (node (node (node (lf 756683911430455428) (lf 3375481) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686315) (lf 129207314800843) (lf 132507057873069)) (node (node (lf 47830836371475) (lf 12214255623) (lf 47830836371475) (lf 47830836371475)) (lf 1396149973036613654) (lf 1540282755513507910) (lf 991317)) (node (node (lf 12684861595) (lf 116558433779736) (lf 12684861595) (lf 12684861595)) (lf 106115557187757) (lf 121510733455517) (lf 3260685)) (node (node (lf 56628540137507) (lf 15435874376) (lf 56628540137507) (lf 56628540137507)) (lf 12953559225) (lf 131407277777095) (lf 3547567))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (lf 7449468967) (lf 14832738507) (lf 62129856897103)) (node (node (lf 7895918115861830975622) (lf 15436144742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953443865) (lf 48934106603593) (lf 1711436585126035516)) (node (node (lf 4228112407) (lf 119858042454056) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 8523604047) (lf 3424537)) (node (node (lf 57727112241161) (lf 14362116182) (lf 57727112241161) (lf 57727112241161)) (lf 55530236715075) (lf 66528037642341) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 58826892337187) (lf 128658296356966) (lf 58826892337187) (lf 58826892337187)) (lf 98531217821735768159698950) (lf 59930564976683)) (node (node (lf 1712273) (lf 589829) (lf 1712273) (lf 1712273)) (lf 62126769446953) (lf 16040714443) (lf 140203773452495)) (node (node (lf 50029859676187) (lf 12886089792) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184553) (lf 52233044189259) (lf 17114800369)) (node (node (lf 725166411895472272) (lf 139650191573046) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115691372703) (lf 6376104025) (lf 3309867))) (node (node (node (lf 188423) (lf 3539307) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 58829979623499) (lf 68726792478821)) (node (node (lf 10537345173) (lf 16643981317) (lf 10537345173) (lf 10537345173)) (lf 12617973908) (lf 1744981) (lf 13577312605488242360368)) (node (node (lf 981871590655615122) (lf 16107315312) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637210) (lf 6241869909) (lf 3350935)) (node (node (lf 11342749859) (lf 119859653066816) (lf 11342749859) (lf 11342749859)) (lf 35738356162593) (lf 6778560549) (lf 3473723))) (node (node (node (lf 630789) (lf 3473785) (lf 630789) (lf 630789)) (lf 11879686309) (lf 1053962173263995074) (lf 139104396091565)) (node (node (lf 84023517546408279781031942) (lf 12886007872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 104465954168998) (lf 12617996333166656798742) (lf 2039929)) (node (node (lf 14832378013) (lf 126454038577176) (lf 14832378013) (lf 14832378013)) (lf 12685107357) (lf 139103053717661) (lf 3211535)) (node (node (lf 127004935774371) (lf 16912449608) (lf 127004935774371) (lf 127004935774371)) (lf 1597507) (lf 131407143297191) (lf 3227975))) (node (node (node (lf 1433745) (lf 3506559) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 14832738501) (lf 69826438324327)) (node (node (lf 31338296188951) (lf 16107233392) (lf 31338296188951) (lf 31338296188951)) (lf 11511308765289750265880) (lf 48934106505241) (lf 139104060407996)) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 69825364451359) (lf 3162395)) (node (node (lf 89464347826477860678582280) (lf 136353804124246) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97926681115943859833552900) (lf 66527500738601) (lf 3359063)))) (node (node (node (node (lf 873787397950718084) (lf 3539297) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994520702001000833058) (lf 139653412798566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1035941177349128326) (lf 1630363545428901930)) (node (node (lf 1234000593027235859) (lf 14362001413) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 91882494649641645356941328) (lf 8781650092566125297862) (lf 8855513644349823500462)) (node (node (lf 10404224882845128286226) (lf 14228267092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399019) (lf 1558297154291458074) (lf 16980517057)) (node (node (lf 1306066984232058915) (lf 117660227125306) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200551866551) (lf 1585318752055656480) (lf 3211569))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (lf 7315234859) (lf 12175328513094859710530) (lf 62129722662989)) (node (node (lf 7822122132367603810436) (lf 17046683653) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499191) (lf 119311307415701) (lf 16175177961)) (node (node (lf 1286173) (lf 16912621692) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 6241820749) (lf 3514795)) (node (node (lf 1368103) (lf 131954281152576) (lf 1368103) (lf 1368103)) (lf 11806208975238779568176) (lf 1612349146718330950) (lf 3309885))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 6241755211) (lf 1135037413930401964)) (node (node (lf 100615985504407) (lf 14228185172) (lf 100615985504407) (lf 100615985504407)) (lf 104465886920854) (lf 122609976533143) (lf 16712016057)) (node (node (lf 8117414157133615939732) (lf 138548666662936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953559213) (lf 1826911) (lf 3326223)) (node (node (lf 100617059360931) (lf 14227898452) (lf 100617059360931) (lf 100617059360931)) (lf 1450199766641705027) (lf 66527500755045) (lf 3424585))) (node (node (node (lf 1695879) (lf 1187845) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 1695823) (lf 69826438291535)) (node (node (lf 84628054252200188107210772) (lf 16912539772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16711622839) (lf 5973385241) (lf 210015244632126)) (node (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 122610245099727) (lf 3522847)) (node (node (lf 128104447402149) (lf 126458467762266) (lf 128104447402149) (lf 128104447402149)) (lf 954875284410613892) (lf 62129453998121) (lf 3490135)))) (node (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (node (lf 102815948431523) (lf 139653681234026) (lf 102815948431523) (lf 102815948431523)) (lf 44535120453641) (lf 16040943787)) (node (node (lf 84672462880915) (lf 819205) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766697) (lf 5436448841) (lf 62129856946225)) (node (node (lf 102814874558611) (lf 14630920282) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455803985946) (lf 122610379350171) (lf 139654621692096)) (node (node (lf 11476983971) (lf 128655343566906) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 1925351) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 129206509478091) (lf 110016824868412175078228012)) (node (node (lf 30238650343447) (lf 10200743943) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973103861798) (lf 118761551593620) (lf 16174948529)) (node (node (lf 4093878293) (lf 100065759117336) (lf 4093878293) (lf 4093878293)) (lf 68723839311917) (lf 8389369885) (lf 3227913)) (node (node (lf 56628003282983) (lf 14227767368) (lf 56628003282983) (lf 56628003282983)) (lf 11806208974138999439392) (lf 1612349146650951718) (lf 3440961))) (node (node (node (lf 1679517) (lf 3473789) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 7315497029) (lf 69826572574827)) (node (node (lf 118208171532435) (lf 14630838362) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023607) (lf 999917878962077846) (lf 2072701)) (node (node (lf 4228128799) (lf 105564391079976) (lf 4228128799) (lf 4228128799)) (lf 139101174472861) (lf 6376087583) (lf 3162391)) (node (node (lf 8486322024707295297670) (lf 136353669906516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624729795) (lf 62129454243913) (lf 3195211))) (node (node (node (lf 927837191354318982) (lf 10201636888) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 5302214727) (lf 132507192090799)) (node (node (lf 101715094462613) (lf 10201735192) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297257) (lf 66526426767385) (lf 1720444884026638398)) (node (node (lf 14966841503) (lf 117659958689846) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 140202699612319) (lf 3227941)) (node (node (lf 128104447385737) (lf 138553095848026) (lf 128104447385737) (lf 128104447385737)) (lf 47833655337027) (lf 136904835915945) (lf 3440987))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28b636286c713ad 0x28be4ef84e513dd 0x28bc27a84eb13a5 0x28be27589e689eb) (w 0x28c62eb85e71421 0x28c450185dd140d 0x284c2ea8a209463 0x2702518ca311412)) (q (w 0x256a519c4eb09f2 0x28de4bc8a3585d2 0xb7c51cc6c51305 0x28f636289b09477) (w 0x130251fc0b3097d 0x173416b4a418dd2 0x291606d84dc9487 0x1d3a523c74f00d5))) (q (q (w 0xc035872710ae 0x292e0e381c91493 0xcba526c37b0ded 0x15f42914a4f868a) (w 0x192c324806294a3 0x295640e85b694a7 0x1d0252bc8670f35 0xc02a872310aa)) (q (w 0x1c8e391800294b3 0x9fa52dc65d0b71 0x1ca43a14a5d83a6 0x1d3c3a1c0550e53) (w 0x297e2a480628e9f 0xb02530c1c1057d 0x4ac2924a638186 0xcbc0bf852494cb)))) (q (q (q (w 0xe6c2c1870694cf 0x29ae41f882294d3 0x3245254a6d8f42 0x219c3c14a4b8196) (w 0x14a20f4c1e9103a 0x9340314a6f88d2 0x189c30a4a7188d2 0x29d612d821694e7)) (q (w 0x18a53bc50109b5 0x2b425e4a7986ae 0x42c0b7819094f7 0x18c0d98047020e) (w 0x1bb42a7854d056a 0x29f6059830d0e2a 0x1e3253fc8671039 0x10aa3c6c7751066))) (q (q (w 0xb4a540c42708f6 0x14b428a4a8385ee 0x2a1e362889e950b 0x21aa3e7c8450f9d) (w 0x2a2e3f98a89909a 0x1b4a3edc7370fb5 0x1ea2546c73b108e 0x21143c047a98e76)) (q (w 0x2a3e20285b68f03 0x20ea548c57909c1 0x2a564258a93909a 0x211c54bc86710c9) (w 0x2a6633286d30dee 0x1f4a54dc30b0db9 0x199421586f7152e 0x2a7e1fd84dc953b))))) (q (q (q (q (w 0x18a550c2f305a5 0x2e4550435d86ba 0x2a9617882d09547 0x1be2553c55709b5) (w 0x7541694aa98aba 0x1b72556c2ff1557 0x1b2c4494aaf8a02 0x224c366889e9563)) (q (w 0x216e42e885a9567 0x14aa55ac3f10975 0x1e1a55bc577088e 0xbdc1684ab98e6a) (w 0x2af6364889e9577 0xd441974abf9166 0x1cec43286f89583 0x131c24286f49587))) (q (q (w 0x2a1e54388ae958b 0xafa3b8c8570ee1 0x121c37b4ac786ea 0x21343df44878df2) (w 0x21543b74ac99096 0x2b2e399884a8edf 0x1eea566c4fb111d 0x16fa567c79b10ce)) (q (w 0x29fc4054ad18cde 0x2a2654486f695a7 0x1e0a3b5c8150ed5 0x193c031478394ae) (w 0x206642e881895ab 0x159c2cd847d0de9 0x2b5e0db8a8288fb 0x167456cc733101d)))) (q (q (q (w 0x12c42528adb8fda 0x2b7e13c807e95bb 0x1bd4570ca971015 0x2b961b38aba95c7) (w 0xcba573c5630df1 0xe141684ae9872e 0x2bb620384c695d7 0x2bbe33285d50b71)) (q (w 0x2afe4458715157d 0x16da578c4070b75 0x193456a4af38cca 0x219455386f895ab) (w 0x21343c24af58e76 0x2bde33b86f48f0b 0x7b43c5c7390f15 0x4ac19a4af990a6))) (q (q (w 0x2bf6561876295f7 0x62c07e8af50ec5 0x1b7257ac01d0036 0x1b2c4594aff85ee) (w 0x2b3405c8af49603 0x12942154af5912e 0x2a6c2e9888f1607 0x1f641de828f1102)) (q (w 0x1da439987350f7e 0x22ac0c580fd0ece 0x6c57a88b70e1e 0x2bd65668021003a) (w 0x2c162ab83fb09c1 0x22ac252859b084a 0x12c429c88b30e26 0x1cd43f5880f0fb2)))))) (q (q (q (q (q (w 0x1d9c3b487310e66 0x223c0c580fd0eca 0x6c57a85011126 0x2b3405c8021003a) (w 0x2b0c3e94af5912e 0x13742ab83fb084a 0x1294010801b14ee 0xfec2ab84de960f)) (q (w 0x1f5440684250b2a 0x14e425887eb0e62 0x223c2528b071126 0x137e010801d0036) (w 0x20342128b050b29 0x12c43f587310faa 0x223c3eac539094a 0x22ac26f85011126))) (q (q (w 0x1c4438c88b3116e 0x6c57a888b0e2a 0x2b3405c8021003a 0x2aec44244df912e) (w 0x137c1b380b906ea 0x165c299889a95eb 0x12c2582c5570af2 0x2c1453b88930a72)) (q (w 0x1cc439987eb101e 0x62c07e87650ece 0x2bd445b87091166 0x2e4010801d0036) (w 0x229a57ac897159a 0x105c37a865f0b3e 0x165429684bb07b2 0x1cec3998865101e)))) (q (q (q (w 0x129421287d30fae 0x155c1fd8491111e 0x8400d8a7709ba 0x22ac38888b710e6) (w 0x1c544598ab10e32 0x2b3405c8af51116 0xb444424425912e 0x22cc38488b706ea)) (q (w 0x1cc43f584b10a72 0x6c0c580fd0eca 0x1d961b38021003a 0x1c6445987d51155) (w 0x223c3b2888b0e2a 0x109428086d91126 0x8400e801b09be 0x109644b8acd0172))) (q (q (w 0x1fa26fc3d9082d 0x137426d849102fe 0x220455d8a8303a2 0x21cc16e82e7110a) (w 0x2b643eb476590ee 0x223c25284270b36 0x155c36e83fb0ba6 0x8400d8a7709ba)) (q (w 0x2a9c2cb47d585b2 0x12c43f58731101a 0x22ac3ea88930a72 0x222c38a87191166) (w 0x1cc6010801d0eca 0x6c25285df1539 0x1c4c58047658042 0x12c23eac7651156))))) (q (q (q (q (w 0x14e456e47eb95b6 0x1c3c54ec8b31156 0x2a9e010801d0e12 0x220455687d51145) (w 0x22dc16e82e7110a 0x1404449888f154e 0x1c6454e47d58e62 0x2a76010801d0e2a)) (q (w 0xb743ea8ae51109 0x224c4478a9d1116 0x109407787310a02 0x109644b8acd0172) (w 0xe5c459833d1111 0xee457388b70e12 0x1cec4328abb06ce 0x1d9c39987bf0ec6))) (q (q (w 0x1cc600d801d01fa 0x1c4445b8ae515cd 0x1cec43287311116 0x7400d80fd0ec6) (w 0x1cc40c58abe8e63 0x156428b4731910a 0x2e456687308fab 0x1f4a398c4250186)) (q (w 0x223a54ec81d10ce 0x1c2445588b70eca 0xd9c55e88b30e26 0xb9c44081d51146) (w 0x166c252888e8ecb 0x2b9c432873b1016 0x1c6445b88ab0ac6 0xd9c3b2888b0e22)))) (q (q (q (w 0x166a3b2cabb1506 0x3bc3b24aa7894a 0x30c4428731159a 0x1d5a212c0b9084a) (w 0xef2397c06b0e5e 0xd1415642bd857a 0x6c2f98b028e63 0xa6c1e647578042)) (q (w 0x1d9632680628537 0x27a212c425150d 0x16da543c0ad0256 0xd843b24aad880e) (w 0xa3c0f8476586c6 0x2af643387ee9563 0x12f43648a7d1165 0x21cc00c80b3113e))) (q (q (w 0x2acc212887d10ee 0x21dc2838ab290ef 0x1fca43bc42510fa 0x2a2c2634a7d909a) (w 0x101c2b18ae71567 0x2b361ba86f8957f 0x18943564adb8ac6 0x21de43b88ae95bb)) (q (w 0x2b9639d87ef098d 0x2b9a57ac1b705a5 0x20fc3ec4b0186f6 0x2c160e682d29607) (w 0x1372583c3690771 0xd6c1574b098a06 0x297e2a58a5e9617 0x2c362ec85db12c1))))))) (q (q (q (q (q (q (w 0x2c344e385f112d5 0x272c2f8896e961b 0x27cc28089e2961f 0x2c4e01f80fc9623) (w 0x2832587cb0f140d 0x25a258ac9d10be2 0x271258bc5f70bd2 0x2c3c58b89610bd6)) (q (w 0x2c5e23783f6961f 0x2c6650485e91399 0xd7258dc2f9059d 0x754103435d86be) (w 0xf6c23283f6963b 0x1bee1b786fa963f 0x454219842f14b1 0x85428b85150222))) (q (q (w 0x1c943914b218422 0x1c963a080548e47 0x18043a0c30b0411 0x23404486c51266) (w 0x185422c84349647 0x6945914b258c2e 0x29564338a549647 0x101c25286a7106e)) (q (w 0x16e454e8422964f 0x246c0db8407094a 0xc2c28082011226 0x1b342d78933122e) (w 0x138c04680890d8a 0x24bc32e85d5034a 0x1b02591c92b1646 0x164340870b0cae)))) (q (q (q (w 0x195e047808d00b6 0x1aa340c0c30999 0x2ca60c4874f8e9e 0x1c9a595c18b077d) (w 0x2a243cf472790ae 0x2cbe1ba8b2d857e 0x1b1449985ff0e81 0x2340448b23124e)) (q (w 0x2a4c3b34741834a 0x2c8e1a883a69527 0x24ec4938657125d 0x10ac2b18407094a) (w 0x1fbc3ec84cb099a 0x1d8c3b4873b0e6a 0x17c401f818b01f6 0xb6427180c31226))) (q (q (w 0x243c17b89070db6 0x195e18688ff060e 0x195c48b85011235 0x219c3b146578d9a) (w 0x1c4c497479b8f36 0x1cd43ec842b094a 0xb9c0c580fd0ed2 0x284156835b121e)) (q (w 0xfc36489370562 0x141c48988ff0be2 0x1f6627186cd122e 0x1404598c6cd122d) (w 0x195c3ec4b339236 0x1d0448181a50b5e 0x195e0e085ba8b5f 0x1d0629683e50981))))) (q (q (q (q (w 0x30c3ecc3690581 0x2cde3628932966b 0xbb436945af8b5e 0x2cee33785b89673) (w 0x1a9a59ec4a50d61 0xbdc1564b3f894a 0x2d0e36489369683 0x16da5a2c5630de9)) (q (w 0x2d262038b478cde 0x30c0db8a83120d 0x1fbc3c384cb03da 0x1d8c3b4873b0e6a) (w 0x17c401f82e701fa 0x22436a82088e6b 0x149448f4787811a 0x240c39a85570ab2))) (q (q (w 0x244c2d784e30f0e 0x1ce43e245af8316 0x1ce643883b90e6b 0x4b407385af121d) (w 0x2b41a8835b096a 0x1b3448b82ab0552 0x28403688bd00ae 0x2ccc0768b43098a)) (q (w 0xdbc55445af966e 0x1f16226852a8f0f 0x1bea481c713166d 0x242c2ab859715c2) (w 0x8ac22683330a56 0x2dc00880130136 0x1bbc0c5852d096a 0x24bc32a890f0cbe)))) (q (q (q (w 0x1b1449987130e2a 0x16c02c805710f6 0x3b4271807100de 0x1be495893b0b5e) (w 0x195437784b50aa1 0x16402b806f1206 0x2a9a02cc5af00b6 0x1c24499406f8316)) (q (w 0x2d0c02c86c50b5f 0x240e19b86ee80b3 0x23fc5988507166d 0xbfc169405980b2) (w 0x2d0e1b386f89667 0x1bd25a5c5450a45 0x15642ca4b4d8cbe 0x2d4614786a8969f))) (q (q (w 0x248a5a9c0c30995 0x165a48bc9170d9a 0x202c2cb4b558316 0x132c39dc7ef0e76) (w 0x7ba3f7c0c30316 0x2b644254b57851e 0x2b6636289229097 0x2d6600880130b51)) (q (w 0x2d6e3fb88150f45 0x1cde59e87371081 0x21ac5aec84d1041 0x1e7e426879e96bf) (w 0x12942ca4b6190d6 0x16e25b2c4f316c7 0x21ac37a4b678382 0x242a399c8210e66)))))) (q (q (q (q (q (w 0x187c19a4b69865e 0x2db6059831296d7 0xaca584c0db1611 0x1cdc4094b6f815a) (w 0x154c56c85ae8e6f 0x16be02b805b0af2 0x165254fc0b9153d 0x16da5b8c4a509f2)) (q (w 0x15142c54b738cba 0x2dd648b807100da 0x1c725bbc3010211 0x248a5bcc6dd05f6) (w 0x2dd449bc9370d92 0x2cc08545af8b5e 0x2dee433883696eb 0x2dfe3538b7d90ca))) (q (q (w 0x22f407f809901c9 0x15142c34b8180da 0x16bc48b807100da 0x16be55e880a80e3) (w 0x132a038c071126d 0x4ac3e24b838172 0x20544094b858026 0x212e42586d2970f)) (q (w 0x165a5c4c18b0b2e 0x208c2db4b8b95c2 0x131c3fa8823907e 0x249a5c7c407171b) (w 0x2d34203892b0b3e 0x20543f9886f098e 0x16544078813109a 0x24ec2ac892f094a)))) (q (q (q (w 0x244c48d87090e26 0x14b456c89330a02 0x2a34432492b89c6 0x1544495855290cb) (w 0x24ae48f805700b6 0xb023a8c75100d5 0xb745a9837516b6 0x2acc37a49338186)) (q (w 0x2b663328407151b 0x108a5c8c36f0ded 0x2e4e2748407094a 0x20fc41e4b958bbe) (w 0x197c5bf8b4c972f 0x4bc04e84da9733 0x15c1b7890b065e 0x2da202bc36700da))) (q (q (w 0x1b4a036c36706de 0x170c493490b89fe 0x21ac426882115e6 0xfec48f855d0df2) (w 0x15c26c86dd0ba6 0x2b9c086806c96d3 0x20543fe886f0a2e 0x1654406881310ba)) (q (w 0x1b648984e9094a 0x1b2409c4e916c5 0x1c4c49786ed0a5a 0x24ec2ae8715121e) (w 0x1b649b891f0e12 0x17545798b5f0df1 0x12fc17b8b809227 0x244c493841107e6))))) (q (q (q (q (w 0x15c5b484d907f6 0x1574036891b14ee 0x1c5449d892f121e 0x16c37687090e26) (w 0x24ac48f807110f6 0x1f0202bc9371246 0x29ac3fa406d972e 0x248c02b8b3680e3)) (q (w 0xcd202bc9231662 0x1f1c3d2490f8c42 0x246e05682ae8f4b 0x14aa3ebc84d0fad) (w 0x208c43649278c42 0x1d9e42687669047 0x151448b492b90d6 0x131a02bc057126e))) (q (q (w 0x21bc37a491794fa 0x206a497c7f7102a 0x21343f6481b909a 0x24de14786b08fdb) (w 0x1c8249dc39705ad 0x1d9259bc7070716 0x54456a47659142 0xf6c2264b63804a)) (q (w 0x1d3642a874c96d3 0x12f25c0c8f300fd 0xa425f4b9b8a02 0xe456f4b9d804a) (w 0x2e7e36689d895bf 0xb6c5d0c369057d 0xab40a880b69747 0x18a43534ba58562)))) (q (q (q (w 0x2e9e252865d0bbe 0xb3a5d4c17f074d 0x18a5d5c3c70782 0x8aa5d6c54f0a9a) (w 0x62c07b4baf84ee 0x208654488209763 0x1332544c8230ded 0x29325d9c0c309de)) (q (w 0x15cc37c4bb596fe 0xe9403c83a2976f 0x5ec0bf8a768747 0x17c02e8654874b) (w 0x2eee0ec82d69773 0x1bdc5dec36f12f1 0xdec18e4bbf949a 0x2f0e2f58b509783))) (q (q (w 0x194a5e2c1d5059d 0x1cf2328c65100c2 0x20e2329c06b0e9a 0x1b144eb4bc790b6) (w 0x20765bd881c9793 0x1fcc2654b7b8d4e 0x2f244ef47f3909a 0x2f2e3b180fa9793)) (q (w 0x1bd25e6c5790e0d 0x71c2dc4bcf8cde 0x2f46124832c838f 0x251a5e9ca8b16a5) (w 0x14b42cb4bd58186 0x2f665be86a897af 0x276a5edc19f0659 0x1ca43cb4bdd8c4e)))))))) (q (q (q (q (q (q (q (w 0xa394c29100aa 0x1b244eb47278e4e 0x20425f0c9e117bf 0x2d1241ec83d107e) (w 0x27525bfc4a516fe 0x15ac2634be38a66 0x154404874897cb 0x9a413382be8e93)) (q (w 0x10ac1e883ee97cf 0x93411543ef8852 0x1d363a6806a97d3 0x18a5f5c2210659) (w 0xcba5f6c6450c8e 0x21744144bef82f2 0x187630e85289053 0x166a415c83f1055))) (q (q (w 0xd9c37b4bf195c2 0x2fd65be86f697e7 0x8aa5fbc2470549 0x2c7a5fcc1af0366) (w 0x11945b44b1f8052 0x6d601381b496d3 0xfca1fcc02907f1 0xa41fb43f38052)) (q (w 0x77601c81dc87ef 0x6420efc03903bd 0x23415241918116 0x3ae01b80ea854b) (w 0x39a074c03701d1 0xdc07240e7806e 0x22e045818e81cb 0x1120c7c23314e9)))) (q (q (q (w 0x2341514045806a 0x2de01280b68547 0x11a256c08f0959 0xa41fa4047806a) (w 0x105e01d841687eb 0x105220cc03b0831 0x23c25544158076 0xa60148b16811f)) (q (w 0x2fda255c03b09bd 0xc1c398408d811a 0x10e00d804289bf 0x292253c087094d) (w 0x6c02040a5803a 0xfb601083ec8083 0x103a206c0330819 0xc40e5440f8066))) (q (q (w 0x33601780cc8397 0x6b2067c02f019d 0x21414841ad803e 0x28e00e80a28523) (w 0xa5a0c6c0830319 0x2141494297810a 0xa5604282948527 0x292a3abc4f90ead)) (q (w 0x1cac0014a4b805e 0xe39680028e57 0x152396c74700a9 0x1d2c02a47458e8a) (w 0x1d1e3a9806a80ab 0x25a035c75500d5 0x1d6404b474b8eb6 0x5ae3bb816a812f))))) (q (q (q (q (w 0x65a3a9c77d032d 0x1e4c12241978ef6 0xf5e3e483d6848b 0x65a231c7e308c5) (w 0x20fc1224197907e 0x118e41f8462848b 0x20023aac8150fed 0x20543a54759902a)) (q (w 0x1d6e3e3876c8e97 0x5aa3b6c7c70f65 0x1f1c3a9416b8f8e 0x1dde43387fa8ea7) (w 0x1ff23bdc85d0f55 0x213404b477d90ba 0xf5e42683d6812f 0x1f7a3afc8550ebd))) (q (q (w 0x211439f479390ae 0x1d76422875c8e7f 0x1dfa3b0c8450ec1 0x2114395477f908a) (w 0x1cb6419872c8e57 0x1aa3a3c8330e8d 0x1ee43c8406b9012 0xe3dc80028f23)) (q (w 0x5a02ac7b900a9 0x1dc00b4037806e 0x1eae439801680ef 0x5a015c02b002d) (w 0xe400b4035806a 0xee01d80168073 0x5a039c073002d 0x22ec00b407580ea)))) (q (q (q (w 0x1ee645e80168f67 0x5a3e3c8df002d 0x238c00b47c9918a 0x1f8e47380168fbf) (w 0x5a3fbc8c1002d 0x23ac00b47fb91a6 0x200647d80168ffb 0x5a404c8f3002d)) (q (w 0x232400b481591ee 0x20fe46780169067 0x5a422c8d7002d 0x23bc00b484d91b6) (w 0x2e005807e802f 0x1fa006c00d00fd 0xb4021400f801e 0x10601680408087))) (q (q (w 0x102021c0810085 0x8c02240418102 0x11e0118046808b 0x1eaa03fc26b0119) (w 0x21d401540198032 0x8e01180348057 0x1ee201ac8790f65 0x22743e3408d90f6)) (q (w 0x1eae44187c884d7 0x1f8a3d9c8a10fbd 0x21fc3fb47b9914a 0x1f2644887fa8f8f) (w 0x20023efc8a90ff9 0x22c440447e39172 0x1fee45a88148fef 0x20fa3fec8871065)))))) (q (q (q (q (q (w 0x22544224801911a 0x205644c884c9013 0x2bca00bc8ad002d 0x177454c48338baa) (w 0xafc56783b68bbb 0x20fe1b482db0382 0x21160c582e7077d 0x21361b482db076d)) (q (w 0xabc42ac2530369 0x217605688578562 0x254c4c4818b160d 0x219e16c830d05ee) (w 0x2552439c05f0259 0x217243ac9ef09da 0x14cc135485d8022 0x13ac27e894890f3))) (q (q (w 0x21fe07082d090f7 0x220e25f81530975 0x221e4a580c31301 0x2532446c53313e9) (w 0x18d4502489189fa 0xb6c49f48998c52 0xb7449e489d85ce 0x1e82452c89d12b6)) (q (w 0x6a410a82c3032e 0x22402341a98372 0x2260ce82ac808f 0x22a62f585f51411) (w 0x273243ac87b10e9 0x251243dc95509f6 0x21ec456c4f909fa 0x22c60be80e690f7)))) (q (q (q (w 0x22d603b80730b19 0x16162c4807b0b09 0x1a6c2c4c0790b19 0x195c4c7469b892a) (w 0x10a232bc975142e 0x1be245cc4a5007e 0x18bc50348bb86f6 0x25da44cc8991432)) (q (w 0x248a45ec991159a 0x5e4096405980b2 0x231632e86129183 0x22ec4c48b4d130d) (w 0x287c3178a0c9193 0x1be445d8bbc919f 0xdbc1bd897891a7 0x22f646988bc91af))) (q (q (w 0x23a46dc18b0b31 0x5f407444898912 0x253c5d3894491bf 0xdc26e48e392a6) (w 0x5cc04548e78076 0x23be2998a0091d7 0x23ce4c3862f1305 0x23de17282e31279)) (q (w 0x23dc4ad82ed127d 0x23ee06184ce91ef 0x29d605a8359055d 0x2a66251849d0e9d) (w 0x2bce4af85eb136d 0x2c1e47383e109b9 0x2c5e2c08583001d 0x280210ec21d0c45))))) (q (q (q (q (w 0x27925dec9f30ab2 0x2ef45fbc55d0ac6 0x1dc63b88a46977b 0x1de2001c0030fa1) (w 0x9123e8c18d0e5a 0x1dc408b42458c66 0x20fe147883e8ee3 0x3c005800d04d5)) (q (w 0x15644fa426b923e 0x20c2cd491f93ce 0x12942144bfb810e 0x296608a8a5897fb) (w 0xce414482110489 0xdf43a742458356 0xa3c59e4bff86fe 0x300e43486f49803))) (q (q (w 0x21c2602c37b0581 0x13a44df4c078e6a 0x16bc4094c0989ca 0x19945718b649817) (w 0x1ffc590831a981b 0x2e1c2ca4c0f8f5a 0x286425289c89823 0x30560e08b3a9827)) (q (w 0xb4260bc28f1089 0x127c2ca4c1981b6 0x1c9460dc531093f 0x307e06d84da983b) (w 0x62c07d4c218a06 0x17e44e24c23807e 0x23943a745ef8bde 0x197c3534c25924a)))) (q (q (q (w 0x12945cc4c27894a 0xf442074b998c4e 0x30a602a8830881f 0x30ae2ab80b914ed) (w 0x30b625284fb0b29 0x127a617cb6512a5 0x1db44384c318a6e 0x2da2619c31d0edb)) (q (w 0x20142a04c35891a 0x128c3534c3780aa 0xfc2154c398c6e 0x3c00580389877) (w 0x30fe061893c987b 0x1aa435382851531 0x310e1b789b09883 0x31164da865f136d))) (q (q (w 0x311e503865f1409 0x86608c878d0431 0x1eb23c6c6651365 0x2140f84c499596) (w 0x104c61e4c4b8102 0x15dc61e4c4d83b2 0x313662681d909c2 0x313e4de8369131d)) (q (w 0x132a628c19f0451 0x15c45624c538ac6 0x31562828c1e958b 0x3e262bc0950995) (w 0x7600e801b084a 0x316628085071291 0x166a62dc0a11735 0x19bc5094c5d8936))))))) (q (q (q (q (q (q (w 0x318604984ca98bf 0x1fda24fc53d093d 0x343d54c63801a 0x2f8e29c8be298cb) (w 0xcf4633c18b0771 0x10a2635c36f18d3 0x291a24dc49b0806 0x10a21bfc37f06fa)) (q (w 0x2ff44684c6d8082 0x10aa5fec033005a 0x103e01f8429081e 0x30ea637c77b0f79) (w 0x116c2cb4c7187ca 0x1d1c3bc445b8b36 0x5e4294418d831a 0x31ce2f389688ef3))) (q (q (w 0x147263ac03f084d 0x145a63bc51708ae 0x18ac3534c798222 0x4f42cd4c7b8942) (w 0x31f627484a51026 0x148a63cc53518f1 0xf641f947798ef2 0x32060c1874e98ff)) (q (w 0x202a641c36f0df1 0x14145bb47778eee 0x2af43e94b7781b6 0x2a660438a98990b) (w 0x19dc202882315ed 0x2bde23285289047 0x12f2643c5450979 0x5042cb4c898a06)))) (q (q (q (w 0xffc2634c8b8312 0x128c22f86a687ff 0x3236642842288bf 0x1d12647c735102d) (w 0xdbc6334c918e7e 0xf6c23283f29927 0x325e0dd85b8992b 0x3266173818b0779)) (q (w 0x31aa207c4fb081d 0x17ec36e4c9b85ce 0x327e33686f6993b 0x328604380850d5d) (w 0x283a651cb970d4d 0x329637a8b4d0cca 0x3ec653c75b0ff1 0x19ac2018a8c9953))) (q (q (w 0x15b62b686f4951b 0x21c040842b1221 0x137424884aa9957 0x340078036995b) (w 0x29e653a8a78995f 0x32c60ea82ff0409 0x99616082650585 0x5a62418169148d)) (q (w 0x120e2d085a30fbd 0x1c1a659c17501c9 0x5a265ac5810d1e 0xb3a0b4c0330e86) (w 0xe7c0734cb785ee 0xfb622a83ec9973 0x39a22ac3970659 0x2a0c1678099072a))))) (q (q (q (q (w 0xdcc3a64cbb85ee 0x1aba132c2c104ca 0x2fa21b9c28f0bea 0x17d6197833304ea) (w 0x85e1318195042d 0xcd241fc33d107d 0x256265ec32f0496 0x48c2944cbf8186)) (q (w 0xd841b180629983 0x2a7654e84289987 0x1334662c0710b75 0x332605982ae998f) (w 0x158c45e4ccb861a 0x225436688a0999b 0x5ce0b98190912b 0x14a2667cc8f0771))) (q (q (w 0x6042cb4cd1891a 0x335638487fa99a7 0x2d9657685af16c9 0x42c083816f0321) (w 0x33662038b7299af 0x64266dc28f1099 0x1f6c3e140d981b2 0x337e36187fa99bb)) (q (w 0x204a670c6c50fed 0x15c45464ce38ab2 0x337e66f87f6951b 0xeda481c6251205) (w 0x21e209dc3bd0276 0xd141964ce58a46 0x33a636487fa99cf 0xcb2675c35b0565)))) (q (q (q (w 0x32c2654ced8696 0x33c63d282c299df 0xcba3dac72d0f69 0x1be428b8367021a) (w 0x15142604cf38aba 0xe0c05f82c099eb 0xe0e339874c817f 0x317267bca571015)) (q (w 0x17fc36e4cf98ac2 0x5be0b780ea99f7 0x131a67ec65f0ded 0xee22b8c5710806) (w 0xe6419a4ac99592 0x9f41d44cff844a 0x324664880409a03 0x12fa681c2250669))) (q (q (w 0x8e41db4d058a06 0x342625286ae9a0f 0x2e7444a4d0b851e 0x2e761a882b2912b) (w 0x9401386d90561 0x1c0028ce1112a 0x1ef2002c8a10012 0x9e40ee400790b6)) (q (w 0x9613782a48013 0x9e0af81610df1 0x586345857d0e0d 0x331a44ac5ff1961) (w 0x156426548a1880e 0x331e2b586f89963 0x2bd2670c56b0995 0x38c16b4af58172)))))) (q (q (q (q (q (w 0x44c1b6816a9a1b 0x343e2ac84c682d7 0x3da688c17501cd 0x158c2ca4d138186) (w 0x345e17981b49a2b 0x1fda68cc6c50f65 0x20223fbcd190e2a 0x13944994d198d9a)) (q (w 0x12945da49338ac6 0xacc18581b49a37 0x6d41564d1d855e 0x34860a4812e9a3f) (w 0x348e40486cd0f65 0x239a692c1470259 0x11942254d278a02 0x349e0028d269a53))) (q (q (w 0x12f2695c56b0de9 0x11c41f94d2d816a 0x5540a483309a5f 0x294e0028a529a63) (w 0x29c2031c00500c5 0x1452f4a71800a 0xd76002835c94bf 0x2e9256ac00515a9)) (q (w 0x145f64ba5800a 0x2eb60028bac97db 0xea583c005160d 0x14473403b800a) (w 0xe6002803891cf 0xda03bc00500ed 0x140394037800a 0x22d600288b480e7)))) (q (q (q (w 0x313203ac00500e9 0x1461e4c4d800a 0x32be0028cae987b 0x29e2661c0051985) (w 0xa343a74005800a 0x34ce53089e894f3 0xb040e080c3129d 0x2eb269acd33057e)) (q (w 0x5ec0734bad80ae 0x62429d85969a6f 0x3c00587c69a73 0x149247fc8ff001a) (w 0x2d40974cd199a2 0x7c2d84d3b815a 0x984523401f8042 0x8637b8487004e))) (q (q (w 0x34005800f0ff9 0x4e43b84027920e 0x59628e851502ca 0x986239815500c5) (w 0x1492243c5010975 0x2e3a3b8c57b024e 0x17fc54d490789de 0x327e12f8c9e971f)) (q (w 0x18a41ac72f1069 0xd3c0314d3d84ae 0x35061568d3f869a 0xac415681511a79) (w 0x2134637831a9a7b 0x4c05b484d86d2 0xb4c00482d098df 0x351631386129a87))))) (q (q (q (q (w 0xaba6a3c3510659 0x5145274d4985e2 0x12f26a4c3851a92 0x12ec5984d4b8166) (w 0x353e55e85709a9b 0xe061c0866d0df9 0x241a6a8c3dd1a5d 0xf741f949078bbe)) (q (w 0x16c4918d4d1aa7 0x4ac2944d4d80ae 0x355e2ef8b3e9aab 0x136a5c5c18b1715) (w 0x2b40464d598b16 0x356e6a984c0811b 0x1642d385a50119 0x15c02d8b311ab6))) (q (q (w 0x129a02bc9231a9a 0x2a428440598fce 0x236095833280b7 0x1a7c3778337076d) (w 0xf8420b469f8c4a 0x2cc60c185969247 0x353615880991749 0xe0a6adc3b51679)) (q (w 0x148a6aec37706f2 0xdd45314d5f8892 0xcfe19f83b69ac3 0x2ac601f82e71561) (w 0x2a5c5624d638bee 0xbe45e24ac5957a 0x3042b984ca9acb 0x359e54183a88ae7)))) (q (q (q (w 0x2b962038ae50fa5 0x4b253cc28714f1 0x15ac5764d698022 0x35b6405859a9ad7) (w 0x2b326b7c3df082d 0x2fd45e14d718aba 0x1fcc4354bf58cbe 0x209c3d28ac68fe7)) (q (w 0xb6c2ed81c10b72 0x35d631c87249ae7 0x314a0ccc1990369 0x157437a4c5389ca) (w 0x31762b38c5c9aef 0x1186230845d0b39 0x90e11e8243077d 0x2cf26bcc5071939))) (q (q (w 0x2e5c0f88c3b0b5a 0x203c40887850fae 0x62c14784a50b36 0x16b62f8803f05ce) (w 0x19ea6bdcb5f0df9 0x734167467b906a 0x194e3298040906b 0x1bba1a0c7b50681)) (q (w 0x66c0da47b586a2 0x35fe2758cb09afb 0x31c63eb8c71090d 0xac2678ccf1104d) (w 0x360e0598d818612 0x309a6c2c33d19b5 0xbd41694c278bee 0x2a2c5734d8781b6))))))))) (q (q (q (q (q (q (q (q (w 0x158c5a64d89899e 0x2a5654a86d29b17 0x36362ae85330b29 0x166a594c1851651) (w 0x2bd40f643b5876a 0x363e3b3878501f6 0xb3a6c8c0a1055d 0x30f26c9c2f10722)) (q (w 0x15c56f4c3d801a 0x25c40ea8a1295bf 0x344604e8d109b2b 0x34005800f1001) (w 0x3c3dc4d9780ae 0x366602b800d0016 0x32ca241c59f0905 0x122c6b74cb3813a))) (q (q (w 0x31461398c509adf 0x1bda1e9c3d307d9 0x177c66c43ed8cde 0x126e274849a99b3) (w 0x33e2618c4f31861 0xbac5c44cf989d2 0x228e4518c249713 0x241a0c6c0830319)) (q (w 0x1f434a4c258cba 0x51403146938d26 0x13f45c4469580ae 0x2e2616e8d6089fb) (w 0x30f2666c3ad1999 0x358613d8c3d80ae 0x1fea6cdc26f040d 0x15c006800f0016)))) (q (q (q (w 0x367e6468aec9b3b 0x175420383eb094a 0x67c0ee4da189ca 0xb3a6d1c2ff066a) (w 0x17544b74da583a2 0x32ba6d3c5b70bb6 0x272a6d4c0570016 0x31a26d5c5d90baa)) (q (w 0x4b26d6c2dd06d2 0x18d44cd4daf813a 0x1742aa4db19342 0x148c0a4812c9b67) (w 0x13945a74db58a56 0x36de233844c969f 0x8126dcc66f1ae5 0x82c30a4dbb839e))) (q (q (w 0x36fe0c28a989b7b 0x1ca58dc1d11635 0xdec16340d181a2 0x370e06f80729b83) (w 0x128625083e90845 0xcca6e2cae115cd 0x5dc2924dc78246 0x5d46d74dc982fe)) (q (w 0x372e34887069b5f 0xb5a6e6c01301cd 0x1c42674dcf81c2 0x1c620384ef19b2) (w 0x37460e085e50b75 0x2bb26e9c56315b1 0x20943aa84e90ac6 0x375e13a82289bab))))) (q (q (q (q (w 0x1bf26ecc6230b4e 0x150c2944ddb86ea 0x19946bd8aee9bbb 0x1bf45af85b89af7) (w 0x37862748aec9bbf 0x2a0c17b809910ad 0x1b344f04de38022 0xedc19b8cc91bcb)) (q (w 0xa3c64c8957061a 0x323664684cc9bcf 0xdec4dd84df1349 0x5fc5f74de986ea) (w 0x37ae04c80e497df 0x1a9a6f6c1491b5d 0x3c6324bc7978e 0x11042914c6580ae))) (q (q (w 0x37be02b806314be 0x37c62d085a30f55 0x37ce12b82550569 0x2a2269fc0571a7d) (w 0xb02544c6650bbe 0xdd44db4df586ea 0x11cc2604df7944a 0x15fc5c04df988e2)) (q (w 0x318a5c0c0570afa 0xaca631c057001e 0x13c43694dfb84aa 0x53c25e4dfd85d6) (w 0x1564576414f8166 0x151c2a180629bff 0x190c3114e0180ae 0x3401d85d09c07)))) (q (q (q (w 0x15c61e800b001e 0x27fc6638a2a9c0b 0xcb40bb8d209c0f 0x15c5294d218666) (w 0x18e02b806294a7 0x29c2022c0570089 0x15c52f4a7180ae 0xd7602b835c94bf)) (q (w 0x2d8a56ac05715a9 0x15c3b24b6380ae 0x2fb602b8bec8ecb 0x3a58bc057162d) (w 0x15c005400f80ae 0x3602b800c8017 0x32ba626c0571899 0x15c6614caf80ae))) (q (q (w 0x1602b80049987 0x34f26a0c0571a81 0x15c1304d3d80ae 0x19f433f800a80af) (w 0xd4c10f832c84c3 0x3826097806302ee 0x382e434877b1781 0x383616d81b9158d)) (q (w 0xaca11fc23f1a0d 0x1d3a5b6c2ad16da 0xd4c0314d07885e 0x18a708c3551c1f) (w 0x4ba1a4c349068e 0x279a709c33302ee 0xda418d4e158d8a 0x386636489e69c2f)))))) (q (q (q (q (q (w 0x6bc1564e1b93e2 0x387e1478c989c3b 0x1cce33787331675 0x25e2710c39d1b95) (w 0x24fa711c2eb05ca 0x388e711894305be 0x13625f5c35317d5 0x110c0314e258a02)) (q (w 0x389e29285230246 0x121c0a8847100c5 0xd5c0314e299736 0x1adc12c435986b2) (w 0x19d41c14e2b8d7a 0x188c0d182288707 0x38be57185989c5b 0x38c633f829d0d81))) (q (q (w 0x1382719c3970e0d 0xe741674e35962e 0x93c1514e3783b6 0x38e669784c08547) (w 0xbb401f8af90da5 0x2dc02e81b495f3 0x168401b4ba5974a 0xbcc6d24e3b8b46)) (q (w 0x81412782a49c7b 0x1a1c65742a5840e 0x1cf402146878d12 0x33e04980ce995f) (w 0x205271fc2f31555 0x3906007800b001a 0x1044209800b0075 0x39161798bc49c87)))) (q (q (q (w 0x25a26decdbd0659 0x173c2704e478bda 0x1d122e7c58301c6 0x1a146d4477f8efe) (w 0x36a41694e498d06 0xe3c56f82f1071a 0x392e07084e0871f 0x7c611f828903e1)) (q (w 0x12540bf827d0019 0x2c00787e2847f 0x5fc24a827d1c9b 0x394636689e29c9f) (w 0x3f422d8141186d 0x31a427e850d095e 0x1cd42c5850b0316 0x214c122876b170e))) (q (q (w 0xfc485884f10a2 0x22dc4ac86cf13a2 0x28342e985571272 0x5064de84e312ea) (w 0xcba122c0e11c75 0x2e1c2cd4e53870a 0x395e3628a0c9cab 0x283211fc23f1c9d)) (q (w 0xe7c6864e4f8bda 0xb5c6e78e3a9a1b 0x3966208803a9b9f 0x12ea72dc1a317d1) (w 0x3a72ec4c10202 0x280a72fc39d073e 0x1b245014e618bda 0x373e0ed8dce9cc7))))) (q (q (q (q (w 0x17be2f78e4712c1 0x25cc4ab88b91445 0x2fbc125822a9c8f 0x1ff2732c179066a) (w 0x29623fec5a30b42 0x2a5459e4a598222 0x36fc1de4a9589f2 0x399e0598d049b7f)) (q (w 0x32460c4818b1921 0x330c734c1b30569 0x2cc25e846f175a 0x352a735c5031cce) (w 0xa3c54a4e6d8a06 0x138254ac5f305d2 0x13ac26340df81be 0x6bc6dd4e6f8ab2))) (q (q (w 0x19f433f8da89b77 0x33445b485289ce3 0x39360068e4c9ce7 0x3aa73ac6c51415) (w 0x371a075c175013a 0x1b243d94dc79a7e 0x39e60078d9d1cef 0x1ee273dc6c318c5)) (q (w 0x1ee6332865f0906 0x282473ec6c9144d 0x3a062d186029cff 0x2522741c3270ddd) (w 0x251a742c9d309ee 0x3a1674284e509da 0x1b24743c6cb13ad 0x3a246f28a0a9d13)))) (q (q (q (w 0x3a2e70a89ee9d13 0x3a36377834b0e3d 0x3a22747c56313dd 0x2c7c29483270dde) (w 0x285c61289589d23 0x3a4e4e88a25143e 0x3a5650884071395 0x2e32471c8e312a1)) (q (w 0x284450c8e950cde 0x336274bc9ed144a 0x287450a8e999baa 0x387a74dca2b13e2) (w 0x253c6c58e9d980e 0x26cc4f4896b141e 0x3a4c4f94e9f942e 0x28942b189ec9d27))) (q (q (w 0x3a8e2b189e89d43 0x1b24752c56313cd 0x28ac2b189f09d4f 0x3aae3648a069d53) (w 0xab2756c6c91419 0x3a6c5114eaf8616 0xc2c70e4e9b939e 0x3ace0e087329d63)) (q (w 0x280a75ace571451 0x286a75bca050cde 0xc146644c5f98be 0x39d63618e749d73) (w 0xc9c3778ebb9cfe 0x271275fccd11d7b 0x28144f38a031692 0x3b0636b82ac9693))))))) (q (q (q (q (q (q (w 0x3b02761c86b0df1 0x28aa760ccd1064e 0x1b245a44ec59d5a 0x3b02761cec316ba) (w 0xab275fcebf033a 0xe443904ec185e2 0x285c57889d08723 0x4b46684af193e6)) (q (w 0x5400883f300be 0x27ba75fc07b1d7e 0x28ce51989cd09d2 0x149a763c1450259) (w 0x24fa764c17f02ee 0x19947514ecb9c3e 0x3b3637c86f71d42 0x27644b1865f1ae5))) (q (q (w 0x25f44d589d713ba 0x2d7c60a4ecf93b6 0x28144c183ed182b 0x3a22768c9691406) (w 0x189c5114ed38f6a 0xe6c0064ed5943a 0x17c1f94ed78732 0x540088e73025a)) (q (w 0x28aa76cc5a700f2 0x3b545054edb8d92 0x301c64d4ed59132 0x26c276ec3ed1937) (w 0x134420a4edf851e 0x1c606180709dc3 0x27c45118957131a 0x3b8e4e78a1d142a)))) (q (q (q (w 0x3afc6e48ed90019 0x3afc75e8e729d7f 0x3af436b80889d7b 0x169c75f8e73064e) (w 0x17c03083649d7b 0xfe4009887286cb 0x26c76343f987ea 0x1b343638a089d7f)) (q (w 0x1e41fc4bc99792 0x215a1fccb1f0a52 0x21cc1fb4ec785e2 0x149a1fbc00f0016) (w 0x3b2452883f70e0a 0x1c545e443f7963e 0x3a241fb83a710e7 0xfde58f8ec907f2))) (q (q (w 0x22d21fcc1c114b5 0x3a441fb4a5b91ce 0x2c7e64a852287ef 0x268a76cc309055d) (w 0x3b9e4cd8ee58d8a 0x280c4f380711299 0x1b244e28983140a 0x2c7a038cee31d56)) (q (w 0x1b5438d4ee38e0a 0x28743378a149dd3 0x3bb61ec84149dd7 0x3bbe03e8b690a45) (w 0x25a44a68c9b1905 0x326e4cd89b1141a 0x24ac5d84ef18d92 0x273c1f682e709f6))))) (q (q (q (q (w 0x28ac50a897312ae 0x36c7788a1d1376 0x28425584dd0172 0x1c6c5cd86010bf6) (w 0xd9c2ab858d1dd2 0xe9c777807d0746 0x1c6e1fb8dc91dc6 0x24ae7398ebf0979)) (q (w 0x1c6e771871b0e39 0x15dc007800b11cd 0x3ba638c8eba9763 0x14040058e7b1b39) (w 0x1c6a73dc38d0aee 0x39ec5d84ee99dd2 0x309c5034e7b871a 0x16c44e28a0512d2))) (q (q (w 0x3bce75f8e729de3 0xac2495cdc91255 0x2e5c7788ef5834a 0x1be4435886d1036) (w 0x3ab2778ced51d8a 0x3bc42ff8e9b1d86 0x24ac25b8ebb05f6 0xd9c1f285d31cf6)) (q (w 0xbee58f85571b92 0x163475d8ef31735 0x372417d83ab00fa 0x3ba417d83ab1dde) (w 0x372475e8ee30e36 0x50451442fb87ee 0x25520a0c9a7143e 0x1cd436989b918ce)))) (q (q (q (w 0x1be443588711596 0x2a8416982d90282 0x1f413c858d0a06 0x155c38283a70746) (w 0x138c36a8c950a46 0x51c1e08c871b5e 0x1bbc73983371d7e 0x37241b385d305f6)) (q (w 0xf6c03b414187ee 0x349c45a42fb96d2 0xeae1cb8ebb07ba 0x1c6e1cc8a511cf1) (w 0xea4495c3dd00e9 0x1bbc6e483ab0e36 0x4ac17d8523064e 0xfdc0a08ebd1ce6))) (q (q (w 0xfde2bb8e788757 0xe2c1fb83dd1169 0xbec29183ab070e 0x39cc09583270dde) (w 0x50675e8dc90282 0x26ca1c5c07d0741 0x26da1d5c9b507da 0x26b44d489b319b2)) (q (w 0x287c3148a2487ef 0x391e72389ce8e37 0x2d1a00ec01d10f9 0xfb42038e7996be) (w 0x286c4e689ef1426 0x35341694e7b9452 0x31d62038c749a9b 0x285c203865d1719)))))) (q (q (q (q (q (w 0x287c4e88a2513e6 0x274427389f29d87 0x3ba618e89a29dc7 0x2592777c3590565) (w 0x149a699c97f1a66 0x19944d04ef19d7e 0x3b8c4f14ef3933a 0x13642828cb29dc7)) (q (w 0x31d44a84ef789c2 0x27244b68a0f13d6 0xbc400282ac98eb 0x2c2468d54800b) (w 0x299417d85229df3 0x3bee5af83ec85f7 0x3bf613e821d1bb1 0x253277fc0611bb1))) (q (q (w 0x3bf2780c98305ca 0xfca781c141192a 0x354a77fcc951dfe 0x3254294812d00be) (w 0x125477f4f059b92 0x2c7c78280130016 0x3bfe78181411b92 0x14a266fc00b19bd)) (q (w 0x3bfa781c6230656 0x1b246ce4e919d22 0x1ecc03b83270dde 0x357c532852500ea) (w 0x372477f81411d7a 0x110c69f83329e0b 0x9d44958f030256 0x3bfc0a08ebd04fa)))) (q (q (q (w 0x3c1e3828f049257 0x2d745568d271c81 0x167c6cc86ff10d6 0x8fc00787c919be) (w 0x3254781865b092a 0x372477c855706ce 0x337e67487b2847f 0x50475e85d3047d)) (q (w 0x3a4477f8f051256 0x2bdc03141419e0e 0x1bbc1a98355064e 0xaca0a0ceff0282) (w 0x11bc1f9423f9a7e 0x36740068e7686ab 0x3aea495c00f0016 0x11bc6a94af78a8a))) (q (q (w 0xaba0a0c14119d3 0x27c0394e9186b2 0xac275ec17b02ee 0x30c4a04eff85ea) (w 0xbcc1584f03932e 0x54c0aa82b29e0b 0x3c261f689d89e0f 0x278a785c26f0401)) (q (w 0x2a22784c9db1e12 0x274c4f189d9080e 0x387a786c9bf13ba 0x2d144cb4f0f959e) (w 0x261c31489889e23 0x3c562bc84d89e27 0x27aa78bc5771b51 0x3c5c26e4f198ac6))))) (q (q (q (q (w 0xc1c1574f179c4a 0x28443378a189e37 0x199432f8a0e9e3b 0xda44d84f1d9e3a) (w 0x3c863858eba9e3f 0x68434486bd04fd 0x1a262d481a3001a 0xa235ec00b0259)) (q (w 0xdbc4da4f238a8a 0x11bc2914f25933e 0x266a793cc9507e6 0x5bc0834c439886) (w 0x26320b7c10b10ba 0xb5a794c9a506f6 0x7dc16a4f2b8b8a 0x3cac30382f31e0a))) (q (q (w 0x268c5e0898a9e57 0x21a4565877b0da6 0xb6475a88bd10d6 0x17f45ac4f2d90ba) (w 0x321c2718f2b1e5a 0x23046d783370136 0x17c3778717021a 0x32541f983f50a52)) (q (w 0x155c79081410ba6 0x3cb675d8f23163e 0x321c797c1791d7d 0xdec4be4f319ce6) (w 0xdc0eb8da89e67 0xb5a79ac2d1059e 0x3cbc2944c5198a2 0x169c01b4f378a46)))) (q (q (q (w 0x3cee26e8f3981c2 0x3cf64de8b451359 0x3cfe4c8837512ed 0x235c469876d063d) (w 0x82c75a8ee7063f 0xcdc1308f2b0c46 0x155c08688c1013a 0x3cdc3bc86ef0e2e)) (q (w 0x17c2328f270a52 0x3aec791870b07e6 0x12f2130c1411e5a 0x3cae58f8e731e5e) (w 0x7f615781fd0565 0xab2796c6c91305 0x49c0394f418366 0x3d0e346821c824f))) (q (q (w 0x3d164ce88bb1309 0x19944c488bb1341 0x29344c14f479e8a 0x7ec1584f499336) (w 0x184116830904fe 0xfcc3048e8103a6 0x51c28487010d7a 0x3cdc1fa86ef190e)) (q (w 0x15f42bc8b690a52 0x3c8c58f82610282 0x1b144c541fb9d76 0x382c4644e819306) (w 0x359475a8e811dce 0xcdc086871f0c12 0x5040fd86ef1ce6 0x3c8c58f855704c2)))))))) (q (q (q (q (q (q (q (w 0x7ee13086031d76 0x7ea6b2c31310ad 0xda44d541fb8b3e 0x3d2e04c80369c17) (w 0x7ee13081fb0c05 0x1bba130c5a71e95 0x2da42218f4d9986 0x3c8c0fd877900f6)) (q (w 0x3b7c4b441fb9d76 0x382e705897c9dbf 0x3d3e4db83691311 0x26fa0d6c77f0359) (w 0x1dfe4ec89d31bc2 0x3d464bd8aed1309 0x25fc4d683691a65 0x8f43534f53932e))) (q (q (w 0x2d4c4a7423d8d5e 0x101c6cf4f5593d2 0x15f45b44d9f894a 0xab27abc5250a52) (w 0x1e344db4f5985e6 0xdbc2b189968f1b 0x3cf45c88f109eb7 0x3cf65a689a09e23)) (q (w 0x149a7aecf470de9 0x5d42704f5f82ea 0x3a3e7478a289ec3 0x3d7a7b1c3751321) (w 0xdbc4d94f5f82fa 0xdbc4dc4f65933a 0x269a73dc9a31cf6 0x27401b4c4f989e)))) (q (q (q (w 0x232479e899e9ecf 0x3cf63378f649193 0x3da661e8da905a9 0x1be479ecf3d1e49) (w 0x264c1b789a89ed7 0x320c3c686f49edb 0x2f3424984169edf 0x7045d144939e2a)) (q (w 0x2b9c5458aec9747 0x28a451989ef1d1e 0x371468a4bcd939a 0x2da6e2ca3313de) (w 0x3c5615982ad061a 0x30244e084f313a5 0x3dc636689949813 0xda44c24f739336))) (q (q (w 0x1b244cd4f759366 0xac40ce88569eef 0x20fc4c14f7985ee 0x12f27bdc9691362) (w 0xfcc2378f370daa 0x3df60fd8e89192a 0x2da47bfc07b1d7d 0x27b27c0cf371ce6)) (q (w 0x325479b4f839d2a 0x3e1e0ed82ce9f0b 0x188a7c4cf370979 0x1f42c442298452) (w 0x3e2e7af80e68b13 0x321a7c6ce511419 0x330c23283f51e6e 0x3df479186d50dde))))) (q (q (q (q (w 0x3d7c79a41fb83f6 0x32321facabb05ee 0x25fa646c4a5080e 0x25944d689eb1b72) (w 0x3b4c0fd4db993d2 0x1ed475d40298052 0x18bc4da4ed383f6 0xd1475c4f239362)) (q (w 0x3d7e2d18cde9e6b 0x1ed42d3868900e1 0x124c2be83f519be 0x12f40568d4b0f6a) (w 0x1c72038c5570ef2 0x181418581af0e62 0x26c41ba8ed08d13 0x2b9463a4ed19306))) (q (q (w 0x254427d89c9141e 0x3acc4c64c759392 0x31d43648973142a 0x67426f8ed11b72) (w 0x174c7c58abb1d8a 0x169c3448601015a 0x3c9c2ab8c9500e2 0x1ed46a58141097a)) (q (w 0x3b4c1f281fb0052 0xfd465984dc8d13 0x22d21fac577082e 0x377403883f50d12) (w 0x50464a83f31e4e 0x2b46a581fb1da6 0x2b47af8029097a 0x7ec01487b5097a)))) (q (q (q (w 0x35540ce8cde80e3 0x12dc36d8c950562 0x7ec3da8ed300e2 0x2f4411f40718052) (w 0x12e470083f59a7e 0x504014807108de 0x89c19a402983f6 0x26cc1ba898480e3)) (q (w 0x7ee6fb89888283 0x89e511865f1455 0x1a264e48dd31431 0x285c50881411d3d) (w 0x2d3432f8bd88db7 0xd4e1a986ee97a3 0x2f664c383751369 0x1494232812300c5))) (q (q (w 0x3c7437a4c758a46 0x1486290890e9ba7 0x2d22487cdd51559 0x279c4e28a0d1baa) (w 0x3a7e7718ec29bef 0x3b0e4da8acd130d 0x28dc16f82e312bd 0x26c45668982946f)) (q (w 0x262c1ba89b89da7 0x3b0c5a681fa9dc7 0xfc47074f7d8df2 0x3dac37a4e0f8dde) (w 0x3c7e78f899a9ed7 0x3b0e37a866f1d85 0x2712014c3dd0051 0xfdc4da4f8f8d92)))))) (q (q (q (q (q (w 0x3e4624a869887ef 0x3a78bc5011e2d 0xab27c9c5770af6 0x141c6a54f95860e) (w 0x349402e8d1c9f2f 0x26a27ccc12d1d7e 0x25844e3897b1746 0x37dc5014f9b9326)) (q (w 0x1b5c1e64f9d8d92 0x3e863668a069f3f 0xd241984fa393ba 0xd267558a228663) (w 0x269c1fc8a6d1745 0x25d450f89bd131e 0x18bc4d84fa5942e 0x3ea60d982b09f4f))) (q (q (w 0x3eae4b181c112f9 0x26fa7d6cd3f1e29 0x2d9c4bf4faf894a 0x313a7d8c96513d2) (w 0x342451248d791ae 0x15145e44fb393a2 0x3c094852a9f6b 0x3ee67528a0c9f6f)) (q (w 0x3eee5098b471435 0xcbc19982750455 0x36ce0308db29f7b 0x1da7dfc445001d) (w 0x1e5414a4fc1888a 0x32f470042958e9a 0x130405985089f87 0x2c6314fc58976)))) (q (q (q (w 0x554233855498c7 0x32f4197852b1c02 0x18a7e3c12b14ca 0x149429181230882) (w 0x3f2e70084c09f93 0x2b0c75183ed1e31 0xe4c0064f19952e 0x101c4f84fcd872a)) (q (w 0x3f045284fcf939e 0x3f06700852494a3 0xcb2771cee31451 0x328a1a3c347049a) (w 0x2d47e54ca3894a 0x31b639f8c6c9f97 0x21b2069c0d3006d 0x29344c44fd19056))) (q (q (w 0x3ebc3534a4d9342 0x286460986a69fa7 0x3f5e05684c09fab 0x3f664ce866f133d) (w 0x3f6e17482eb1279 0x35f27eec0b901f5 0xa2419f4d7d8492 0x3f7e2218474867f)) (q (w 0x3f8601980310b75 0x16e27f1c22100c5 0x3da7f2c1bf0cf2 0x48c7f14fe78172) (w 0x16da7f1c32f065a 0x2c6324fe988f6 0x20c04283bc98cb 0x3f8e69f8fe29fd7))))) (q (q (q (q (w 0x1662713ce011c4d 0x166652384a7030a 0x2a7f6cc071905 0x2adc19a857b044a) (w 0x16627f7c12b1f8e 0x15143da45998fce 0x371e6e380629fe3 0x11327f9c0410855)) (q (w 0xd347a04ff580ee 0x3fe60e88c3c9fef 0x1aec7efcfdf1e99 0x3aec32180291f6a) (w 0x3ff635b87b49ff7 0x1bbc3bd83370639 0x4345c886b710d2 0x1c5c29289b11886))) (q (q (w 0x1b1475b8ffd1336 0x3ed67fd8ebb1f6a 0xbac7fece6d1299 0x1c5c4d884f90da6) (w 0x2b2c5a48a2d0a8a 0x28145e7886b16ba 0x155c3628a03138a 0x3fec75d85d31f6a)) (q (w 0x39ec6d784e09f6b 0x1adc26081451fe2 0x14942918c951ade 0x15147fd8fb50ba6) (w 0x39ee75d8bc90e2e 0x3f407a82bb1315 0x62c2cd841f1542 0x134c28180a112aa)))) (q (q (q (w 0x155c25d84c109c6 0x1adc01442bb836e 0x3eec55689ef0576 0x21bc3b38b5d170e) (w 0x155c5e7873310d6 0x151438b89b91cf6 0x273450d866f1792 0x3aec7fd8fb51426)) (q (w 0x2da15dc5d30c0e 0x19fc10e441f8022 0x86c196421d97da 0x39ee13a832e8c0f) (w 0x38ae10f81b11c55 0x16ea7dac6b70ddd 0xaec75a4fbb87f6 0x52c0a682ae8577))) (q (q (w 0x3fc67fb8e008297 0x2b7a7fdcdf31c01 0x361c60c85770af6 0x2bc5294fff983e) (w 0x371a800c6ef1db2 0x351230ec1230c3a 0x158c6ed4dc79052 0x94c1288200a007)) (q (w 0x4016095807684a3 0x401e139819f03bd 0xfb2804c2210119 0x1e7c5c447398e72) (w 0x3cdc260500b90d6 0xaee15d8602a01b 0x26b2807c0d5006d 0x40464f8899718d2))))))) (q (q (q (q (q (q (w 0x2327e5c05d1f95 0x1d2493c12b124e 0x62c68950138b4e 0x26c45d18982a02b) (w 0x3c8415d501792d2 0x1af400787c48577 0x274c55689be8d7b 0x2bb44f347c593b2)) (q (w 0x40544ab50199406 0x40564dd898d13e2 0x215c15881b11c01 0x147c7e1501b8982) (w 0x406680c89c49f87 0x4076006800f0f65 0x38aa80fcba31315 0x3afc2604e2b869a))) (q (q (w 0x5dc75f50218a4a 0x14aa811c5250982 0x3f1c039502588ce 0x407c50950278736) (w 0x2c7e58f9020a03f 0x3a4214fc29f0799 0x5ec0844e918606 0xcf44d8502982e2)) (q (w 0x1024525502b9336 0xe461c88706a05b 0x1a5e03d80790d2d 0x1bb4817c1b31eb1) (w 0x56c10c503194be 0x56e1db83b904b6 0x4c222812d0a55 0x1ec1c5421980f6)))) (q (q (q (w 0xe2e5dc86ee84b7 0x11164f4865d13d9 0x26c215dc2bb0c05 0x151481050339a8a) (w 0x40de0c58950a06b 0x26d44c38ba312d9 0x2e8c4b75039941e 0x284481dc9b71312)) (q (w 0x25745a88990a07b 0x49c292503f9342 0x37b429550419abe 0x1b2450a4ded8a46) (w 0x1c3c15d50439406 0x276c33789e2a08b 0x3ade75b8a0ca08f 0x41264e4866f13a1))) (q (q (w 0x412e26c8d6f1bd9 0x392799cf331329 0x310c1f6504d8026 0x13a45c6504f940a) (w 0x39e48275051880e 0xfec3648e79940a 0x101c4f3504f9c4a 0x413c36489c51cf2)) (q (w 0x41142e98e891d5a 0x27c273cc2bb0e32 0x2d1c55683fb09b2 0x26ec5c8886b16ba) (w 0x28ac50e89cf1dd6 0x41142e98e79134a 0x410c15d87190daa 0x350c2d28f4a9cf3))))) (q (q (q (q (w 0x411617b85a71ef2 0x3742825d04b09b5 0x412a827cb0116be 0x1c6415d50538a02) (w 0xc34283816ea0ab 0x326c822816f8166 0x414c82a86c91d4a 0x1c3c30080471d12)) (q (w 0x263264dce790576 0x101c4b99045209e 0x273c744905313e2 0xaec3008c9b134a) (w 0xaec3878ec51cf2 0x2841584c9ba086 0x2c80e4e79834a 0x413e7a58856a03b))) (q (q (w 0x412a82acc9b0c09 0x274a82bc2bb0daa 0x16da82ccb5d155a 0x30545264a9d953a) (w 0x293650c896f1312 0x30564be8faf1769 0x3f5c0568fa91c01 0x16947938cdf1f53)) (q (w 0x416e17b85a7208a 0x1282ec6c91bed 0x150c700871d0366 0x417682e8005890e) (w 0x181482e80051d35 0x416c32880290ba6 0x3d2c01c8a82800b 0x3c9c36a84bf015a)))) (q (q (q (w 0x2aea82dc5a70b4a 0x8641f18e5f1bda 0xe7c05980e68433 0x6745418cb70562) (w 0x3f2c10c85a90342 0x416c3288b590052 0x3a2464d800520ae 0x337a002c2bb05ee)) (q (w 0x197450f4e5f8b4e 0x3d24506505b9e3a 0x1b247bd899aa0bb 0x16947d48e5e9ef7) (w 0x37ca72fc2bb0616 0x148c1f886590972 0x37ce64a8f270052 0x417e04481a104a1))) (q (q (w 0x1cc03b80750d79 0x77c03c812ca0c3 0x3d041f182510a56 0x11482f906120be) (w 0x150c70086d5147e 0x37cc72f8fa91f96 0x1482a82bb0616 0x12ea002cc9b1d12)) (q (w 0xc2c6f980050daa 0x3a2415d8c9b20aa 0x4b62398658800b 0x94650386651419) (w 0x326e51186651455 0x169c2708e4b006d 0x37ce6af85231ade 0x14942918d6f1ded)))))) (q (q (q (q (q (w 0x3bde00587b29cbf 0x34ce7d88a6d1a65 0x26aa002c0052085 0x41564d88fb18d9a) (w 0x2f425fac62717e9 0x2932831c28f0c4e 0x1b344ee4a4d9e3a 0xaec002871320cb)) (q (w 0xaec0028713140e 0x26a448789aca0cf 0x1b343e250698cca 0x2e44835c86b16ba) (w 0x1c54332906920db 0x36862b18da0a0df 0x41c64cb89951326 0xaec2e98e5120de))) (q (q (w 0x2afc4f3506f800a 0x41bc4e28a0d1886 0xaec00287151812 0x41c282bd06720ae) (w 0x37dc728906920da 0x1c4c7d14df7a0b6 0x19948358bbea0cf 0x265c4878992a0d3)) (q (w 0x41ae728866520d2 0x28347528ad913cd 0x1c54604906b138a 0x1b345015067a0ce) (w 0x415c836c9d920d7 0x274c6ea87c4a0af 0x1c2415d47c5937e 0x3e0282bd057000a)))) (q (q (q (w 0x12ec0a2802914a6 0x151436a84bd0a4a 0x1615d800520ae 0x260a82bc5e512d1) (w 0x1ec1d3506f8d9a 0x21fc20b8a8304f2 0x2dc0098e4b01c2 0x256a725c2af02a6)) (q (w 0x1b72838c975180a 0xbdc72550738622 0x26c0a280b69c97 0x41de2ef89c4a0eb) (w 0x2b3c59ac2dd1669 0x1c1a634cc6920f3 0xa34648507b84b6 0x1784699507d926e))) (q (q (w 0x34ce4f489ed12ca 0x416633285df20b1 0x258283fca8b1601 0x25ba840c9cb0bc2) (w 0x420684085e50bbe 0x274a1e4c3c90411 0x1dbc08c4bd597aa 0x420e3898e888edf)) (q (w 0x25da842c7091d11 0x26444d389411266 0x278a843c995132e 0x17547d24ecf9d9e) (w 0x29345084fa5941a 0x36ac3e24a4d944a 0x27644f1904713ae 0x42263668a0c8f8b))))) (q (q (q (q (w 0x2e42845c5050db9 0x26dc4a98ea11716 0x158c5c58d8aa11b 0x274c4d5894713b6) (w 0x40b42dc508f9d0a 0x253c49f894d0baa 0x62c5a98978a05b 0x131c43b849d205a)) (q (w 0x314c68a8bfb0b2e 0x21ac5ae8a7d0ac6 0x42465df886f170e 0x4244849c6cd13cd) (w 0xabc5ac80b6a123 0x4244847509585ee 0x421c78e8e85211a 0x1c543678f8d212a))) (q (q (w 0x421e376854b0a5a 0x175460ac6271829 0x3c744ec89db13ae 0x423e366894ca11b) (w 0x1147cd81b30409 0x6dc1fd84d90db2 0x2714848caef1066 0x423c0c5859d094a)) (q (w 0x2e1c4358b5d0f3e 0x26c284acbbf10de 0x425684a90978d9a 0x13cc27b90911299) (w 0x3e8c846906b212a 0x2efc435879f16ba 0x266a846cf8d1e3a 0x42347b950918d9a)))) (q (q (q (w 0x421400290871c96 0x297c29687152106 0x41da725ce890dda 0x41de7d190670baa) (w 0x350a843c7c520d6 0xab415781b10202 0x1bb452f90310dba 0x422c8434101861a)) (q (w 0x14725830d0202 0x392e7449083210a 0x25f2843c4690ca9 0x274c4d58947166a) (w 0x42667aa8984a11b 0x267c2b18bd31b15 0x265c4d0894112ee 0x2cd44f3509b9d0a))) (q (q (w 0x1b344d88983129a 0x2efc435879f211a 0x420c7c68f1d2136 0x426e74490850e2a) (w 0xf8c2d4819d0561 0xbdc292852320ea 0x16a284dce4b2136 0x3de415881af07c6)) (q (w 0x148c83a8e5f05ee 0x392e725909b0a4a 0x285a84dc0c318a5 0x421483b4fa59f4a) (w 0x41de8368e892106 0x3ecc14782870ca5 0x2d742b085651076 0x33642528e9f153a)))))))))) (q (q (q (q (q (q (w 0x274432e85df080e 0x24e450f89bd144a 0x194e4f98a1711f2 0x26b41fb8dd51351) (w 0x267c74c89929d3f 0xdbc55f4e99932e 0x26844f689b71396 0x27142ea8df69f67)) (q (w 0x21ac5ae868919b2 0x3ecc74f8f1d1722 0x3ecc74c87c52126 0x1b74271865320da) (w 0x421400290770602 0x3b474487152106 0xc3484546899c96 0x1472586891bef))) (q (q (w 0x392e8428f8c8d13 0x102c8168b3520dd 0x314c5fd84c710ee 0x2d743cf86650ac6) (w 0x426c4bc440b94fa 0x21ac53e840b1286 0x19945df886f170e 0x21ac3cf908d2126)) (q (w 0x102e3328e85177e 0x41d42218cc3055d 0x411481885250a46 0x2efe744868905ee) (w 0x26144358a7d1ea9 0x235c2058ecd1d46 0x3ecc508440b9d0a 0x36844cd4e999812)))) (q (q (q (w 0x36864ca89971326 0x3a643678bbf0815 0x3a2438a90851c96 0x36ac834440ba106) (w 0x177c8334bbf938a 0x1c5474c8da1177e 0x330c22185229d3f 0x3a7c08090452002)) (q (w 0x3a640028da10816 0x1a2438a90851c96 0x40683690831d12 0x102e82290311be5) (w 0x2e426d0d0831f45 0x19940c5859d15c2 0x27644d589471f5e 0x1433290949be7))) (q (q (w 0x62c6c887ea9d33 0x253c3f5c3eb094a 0x3a644d989c71406 0x412c36c850509c6) (w 0x138c6f98e5f0a5a 0x36842968e4b0a0a 0x102c72f8a5f0dda 0x1a2438a81012096)) (q (w 0x1fac4cd4d919d12 0x26544c889411326 0x14b43768da11b22 0x141436c840b1cbe) (w 0x1c54080904b09c6 0x2f3a080ce890d12 0x7242dc440b8ac6 0x19a40e285b88393))))) (q (q (q (q (w 0x15940c28596838b 0x7341ce82a48d13 0x2141df47eb906a 0x7143914d918106) (w 0x7163a18725148e 0x34a202bc25700ad 0x124477043db87b6 0x36861788b0a9a53)) (q (w 0x235a6f9c5450975 0x13a46ff48d7862a 0x95e12b8e289bff 0x416a714cef914c9) (w 0x17410e4e4b8b66 0x3a6617a8ffe843b 0x3332626c1db1899 0x14bc5a74ccd862a))) (q (q (w 0x12862f484a0969f 0xfd225cc4b91f01 0x176c7f243f580c2 0x399603c8e649d3f) (w 0x324257cc4ff15f1 0x3cc46f94c918036 0xa5604282949dc3 0x4ca5b2c4f316c9)) (q (w 0x13a455f4e099c12 0x860428020957f 0x3df277cc6f11e21 0x18740314f118de2) (w 0x3cae79584ba8c3b 0x41f2620cca11881 0xd3c6a44f318036 0x95e02b8256869f)))) (q (q (q (w 0x39aa6a4c69d1c95 0x17841fc4e4b8612 0x39ae2ec8aac87f3 0x2be2732c17f1cc9) (w 0xe746e74af98bf2 0x32460418c909eab 0x3b825d8c57b1761 0x13ec2d64ee18a8a)) (q (w 0x38260088e088b5b 0x379a766c6f11d99 0x344044de785b6 0x3c00687c89efb) (w 0x3c7be4f818016 0x3ddc4d24f7d8016 0x2ab62ef8aac9f47 0x17545e1881d16cd))) (q (q (w 0x2f7c38489e09f67 0x21ac82c89be97bf 0x278c4ee85571906 0x6dc65b4fe59356) (w 0x2f843898fe49fff 0x2a0a5efc10117be 0x2cd27f2cda9187a 0x260c800cb5316b6)) (q (w 0x2efc4e8502d929a 0x3a247d090670bbe 0x2efe5ef9083210a 0x412e4af83f912f1) (w 0x2e44358a7d18a5 0x289455d836f15ce 0x177c5784c53936e 0x29ac4358f6f13a2)))))) (q (q (q (q (q (w 0x139426587f514fa 0x2aec0db80b90aae 0x16245d48c53196e 0x2bc684190850202) (w 0x6dc629cd7b13cd 0x26b44f68cb706de 0x2ea45df8af113e6 0x2f7c84190850b12)) (q (w 0x3eca578c1010aae 0x2bc47b94bbf8c4e 0x1c547444af1a0da 0x344a578caf117bf) (w 0x62c16e8b350f36 0x2bc65788bc88f37 0x824102826d03bd 0x4166796898c9a27))) (q (q (w 0xb5a82dc6c91361 0x404a6d1c2d11b46 0x11247db50678b4a 0xe641cd8d969f6f) (w 0x15fc7db9026a0d3 0x3c77b4fb780f2 0x3b5e1cc8ed70736 0x3bde09480711f6d)) (q (w 0x33fe833812b19fd 0x3674833c39b1ded 0x33642ef8b7aa0ef 0x2cf25bdc65d094a) (w 0x166a83ec28d0c72 0x61c2cb508d830a 0x4256063872a830f 0x1a8c523815f0b35)))) (q (q (q (w 0x1b41df425f84be 0x15942cd46a38d52 0x32be65780faa137 0x16da45cc4071171) (w 0x29e435744098812 0xa1c1de509d894a 0x32f4115437186e2 0x58477b8d96a13f)) (q (w 0x31b43a84ef799fe 0x24ec0134c6d9606 0x1bba49dcc3d1b52 0xef419b859315ba) (w 0x34222c9c52d076e 0x20745a84add8bbe 0x42862038dd09a13 0x34fc03181231f79))) (q (q (w 0x42965bd89a8a147 0x288c4e78b7b1439 0x42a62bf9026a14f 0x297c3da86490c39) (w 0x19640968a6e8c3b 0x29be2218d3e825b 0x1d403980371acd 0x18748048beb0072)) (q (w 0x94c046461d86a2 0x3a226b3cd7d036a 0x2bc42d285a70c3a 0x62c4ac5009a10a) (w 0x25cc6b9898ca157 0x28544dd8a0b1456 0xe5406e8abaa15b 0x249c537852aa15f))))) (q (q (q (q (w 0x35f47d649278256 0x3ef4199806100ba 0x3eb678e86fc94df 0x28344b485e11da1) (w 0x1b34858ca03140e 0x1f12767cecf2167 0x21ac53e90190d9a 0x351c78e83670dfa)) (q (w 0x3b45fc8c090ca6 0x3f2483a85570b12 0xabc0d98a5f1f7a 0x2bc41a8830b1d5e) (w 0x1652329d0090b52 0x1f162658a7d101e 0x13943e286cd1f71 0x276c5fa896289cb))) (q (q (w 0x26ac4eb89dd13c6 0x125c24c84e48f8b 0x350c1c980b91b52 0xf841f1869305ee) (w 0x147c29681290b52 0x1f140da82550f6a 0x3c546be8d4706ce 0x2d641a88a6f0246)) (q (w 0x42cc804865315e2 0x35f46a383670f8a 0x194c53781231e2a 0x4024578835116b2) (w 0xbdc04444e59d12 0x194e2728af106a2 0x3ac432990091d9d 0x3a242728af106a2)))) (q (q (w 0x29947e487de89cb 0x139684284e48ca7 0x13923efc3971069 0x3bac85644e5a106) (w 0x424c4e94a6f9456 0x2d12272c4e513a7 0x1392578ca0d04a2 0x2fe46be44e597be)) (q (w 0x15dc49184dc97f3 0x30262828c5501b6 0x3b3e01b803905a5 0x350a7dccadf05a5) (w 0xc0460c85771f9a 0x81a62acc5501b6 0x35bc291427184e2 0x100989b2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12064467880474358890500),(2,1049465171914481850),(3,3121473),(4,1035932928931324066),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,106663500726277),(14,1261091464453488645),(15,1603340847951945733),(16,118488824206697214043758598),(17,106663500726409),(18,1080969476504428716),(19,927841590474686518),(20,129758010237125),(21,106663500726279),(26,106663500726289),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,145140367032329),(34,1245321),(35,1376393),(42,15089778950057228369924),(43,15906611389),(44,14462751801482010001480),(45,9150562459341116579987),(49,13691617436),(53,14942214005766452543494),(54,3023169),(55,106389641513634774116737049),(56,1058450378587398298),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,131954281685163),(68,12617973923),(69,88521290514584),(70,986391685037899923),(71,16107839694),(75,1896029738250698771),(81,1243039678521843730),(82,1243039678521868309),(91,954848893111279762),(95,11437553313642614874137),(102,10256632915856673923090),(103,10256777044239291965461),(104,873787398823288983),(105,873798943896707223),(108,7932964731344718602391),(111,999917328065093779),(114,819742003801809042),(115,963857191877664914),(116,963870386419859607),(117,117659959255191),(128,9187514498682141180090),(147,986394981894971547),(150,9298240007367009075354),(157,11806208975238511067165),(160,8486367065098930667583),(165,12349350045),(167,972894628306198681),(173,29231214808626033813761762493379106538569716686866),(176,1148547112294277310),(178,470966416093421721140699818178605127696390),(180,1927017100693637863179502787624964),(181,1072084487135500449676905406486),(183,75263528436841001277137032),(185,122608432717980),(195,12986931216839937859609),(198,193137990638882247014594314246),(199,1342104578082299938),(200,105563922088092),(203,1914052933927075875),(204,94569275646117),(212,264949695960984680731255267350),(214,188180185631299740482142339076),(218,94569275629730),(226,267897727131297790417200844082690896016707963490189316),(227,13208364209916567019555),(228,13208364209916567019567),(229,10846928735012546469922),(238,1035923583082487970),(239,1035927981531652258),(244,108504929485408270180204580),(248,6491103965106261146749767719919624),(253,9372026958920352137279),(254,128105722486932),(267,1342104577746755623),(268,631424683859155715124981325980),(270,1085496716369977517),(275,9372081028500267327595),(276,589330793994077818007768629410),(286,13577312605488242360365),(287,112162736734356),(289,11806407135271382786080),(290,127008022913175),(296,1144046254197366884),(299,1121526613773295805),(301,932350688801276086),(303,533621239656028231563185861985799621443590),(304,129205636620437),(306,7890624882221308542132586534797318),(309,981897980142665818),(312,72241877839982844467003528),(328,11215908654132681343016),(329,11216124826914795126824),(330,277322145214811609954594832390),(331,11216124835161333661736),(333,58337681405931764070031520),(335,58337681405931763935813792),(337,1080961229026295973),(338,594281343638898662748470952072),(349,136355080093915),(350,792301272253495174285400211479),(381,70730351792736861527957666),(399,475423985896274857265220370458),(408,7527140881267734954138),(415,96718677547956825762406441),(416,307032101584110996091390001156),(419,1067459227311104173),(420,16913399920),(423,106115422937245),(425,1139540462862295213),(426,14832672962),(428,13691789501),(430,139101912703165),(434,1135019818925662394),(440,96718234826095758131191840),(441,111225640025578958186094633),(447,118479416146543790858043398),(448,14093884491595489140783),(449,117572721930475793989894150),(453,9335133493865227976861),(455,113262651236535),(456,77078319276470424458477751),(465,1144019871287689398),(466,1121514519010992287),(469,115461049885357058189426750),(474,106388940510333976806105137),(484,70124818832142440005402760),(489,1459212463790161989),(491,1896056129751384131),(493,119860593516741),(502,1720444883825385534),(503,446504301243718766543898334137896784691204),(505,13691822274),(506,104466155413652),(507,108207716346633462725738560),(508,13208377722364716572713),(511,12617996333166656823363),(516,13208364209916567281731),(517,1720444883825385559),(518,12027736546106405347394),(519,54504960150234700186573878032471498777),(522,117661570228418),(523,126457663250626),(524,126458200121538),(527,954852741670437013),(530,1677910021),(546,8855473100950074122326),(554,1148521271623344298),(557,1585318751787130912),(559,13577312605488242335813),(560,1585326998124339232),(561,128452353245149422426865732),(574,14094897809207826440224),(577,15503343722),(579,1121517267924459716),(580,16107954385),(585,77077507489113596361195710),(589,12101532534548770398216),(591,12987070829527898366025),(592,99136086627472196728594502),(595,12396716465226540220488),(597,126457663250629),(598,16107839692),(604,8634062631925674623125),(623,136902151200932),(626,1121522765751042260),(634,136353804877913),(638,4464580491882179076121),(656,8670974137770540777659),(694,1720444884026613839),(696,12618144951954360098889),(697,12618144951954359705625),(706,139652943790294),(708,139652943757487),(713,61150978803611114779619886986185605168),(716,4371425195095725532393666776781342634942791686),(726,34155881069794665024528409),(727,2892119),(743,77077839584549566758051999),(750,38387859393793702656196664),(759,11275280489),(762,8744810636617775857818),(771,855787295844196525),(782,5152358512251705917221994306691234),(808,138554573168874),(809,579423041886100364138464428138),(811,886441843404199827186375262278),(829,2555858464789129534723152861593606),(832,12617969311017995788313),(835,9408924976504311570578),(836,12986922207441593049119),(841,1144046262788374758),(842,112161730027669),(843,1080995317913796767),(845,9372026984762097524950),(847,6490997537323502481006968720310328),(849,2292184664666115886695801392857120),(862,4746633558828223189341617905713308),(877,42207857223901414881854686077522215014),(893,14093884489946221781051),(909,9372026982006338330733),(913,14351864145614343290884),(914,14315015698961427202052),(915,14499438098204019703812),(916,1541621601013594069809542570573828),(917,14647012050793696116740),(918,14794631044877875544068),(919,15089787958356128956422),(920,106115422945444),(921,4685954937063872380966),(922,3547457),(923,13023910282177444126768),(924,314469112544483328403635109920),(925,1544786355409322016),(927,3252489),(928,117107921231941),(929,14499483139698522718212),(930,14610163604140780027908),(931,14794640053176776130566),(932,14942204997467551956996),(933,1932058535269662739),(934,14351918195407746891782),(935,1582216129875072045039775274549252),(936,14610172612439680614406),(937,1950081730946039843),(938,3514711),(939,1477247205814902789),(940,3514715),(941,3547417),(942,3252501),(943,3186967),(944,3252503),(946,1139543212782231652),(947,3449113),(949,3514649),(950,3137851),(951,14351972229807048187922),(952,990912328974459027),(955,2892123),(956,120960977551519),(957,3416379),(958,3416411),(959,12618608891993600540756),(960,3252519),(961,2548009),(962,3449129),(963,1720444882751332411),(965,3547433),(966,8855473088856519991360),(968,3350827),(969,3219787),(973,26599578057757082368811028),(975,3449143),(978,3547447),(980,3383611),(981,873790697559441448),(985,106663500726372),(986,139104060407995),(988,7158066364011812626543),(994,628946084140181152580701421630),(995,873787398353469464),(996,106663500726344),(999,3252551),(1000,1541621599501957116888347532460036),(1002,1558296054712688666),(1003,3449161),(1004,11437274092115052650518),(1005,3514697),(1007,9408681751889541669027),(1009,1144020968852832382),(1013,5172608730274814856774245351186568),(1014,3449173),(1015,28413151358217948490031129),(1017,1724930340235698198),(1019,1139517371305967762),(1021,1135013769598091388),(1022,127005808017462),(1024,873803891698974784),(1028,954869784503271508),(1033,12987016786332638437449),(1034,963876983758012502),(1036,3416421),(1037,3449189),(1038,3023207),(1040,197370860912702),(1041,4685941425714630352969),(1044,3416427),(1045,3481963),(1049,13208440776058035019846),(1050,855785096552456355),(1054,3023201),(1055,37783101291024319775170601),(1058,11806208974138462511129),(1061,1589837195895308344),(1062,19647258443769187041361961),(1066,103915124465826),(1067,101166345371796),(1069,3416445),(1070,117110337765523),(1074,1724945184716423224),(1075,792356889630184769490227003451),(1081,16980279489),(1082,136353804386393),(1083,8053252101),(1084,8043654203535315148893),(1085,16644243545),(1087,968378385838825619),(1089,118761551593629),(1091,8043600154838470156311),(1094,119855156854877),(1096,83571004702809),(1098,9187518980837935972488),(1100,131957099831405),(1102,819738699427684393),(1104,31435871735624143573663766),(1105,569483248557709473859642834972),(1106,819747501359243321),(1108,136347026006057),(1110,10201538649),(1112,1004420374849577106),(1114,9371950409822120460434),(1116,6652910155882498130620969197576217),(1117,1720444882952609847),(1118,14094177265709348806750),(1120,1004404981955256466),(1122,13355951675504417628234),(1124,115461271264297046370148446),(1127,1144042956669296749),(1129,14094177263506634293307),(1131,1144019870682701883),(1133,12986931216839401283609),(1135,1004420376862851223),(1137,111230030895670031501205528),(1139,972895730032459922),(1141,122606352302232),(1143,1144034160576274525),(1145,1053942376752324662),(1147,819747501359702073),(1149,103366625961301252495564825),(1151,927837191354384408),(1153,139102985756733),(1155,34156213151731934791540761),(1157,13872496536163998695449),(1159,4685968447862754435145),(1161,38387564200851427920756798),(1163,1896067126075777094),(1165,117110606332051),(1167,119861129543775),(1169,15436726471),(1171,1058467972921122963),(1173,138552290951326),(1175,188574767890526),(1177,4685864854623414050841),(1179,111225344855152482161532969),(1181,9408767321931125080118),(1257,14363033686),(1302,1736825),(1303,117655865163865),(1304,136355549855849),(1305,16644751449),(1306,6715371514092491055158),(1307,864791195288543289),(1308,12214804534),(1309,100063678832697),(1310,12885893184),(1311,118761551593625),(1312,1139541012148420756),(1313,1040440928081731734),(1314,972895730301067417),(1315,14462598659850004201478),(1316,1582191371073917402547305542893572),(1317,2089303614319446410256819423412228),(1318,5152326321277028057713864044576872),(1319,106115624296602),(1320,9408830389920308936850),(1321,139104127639708),(1322,1860047126223708230),(1323,3383607),(1324,15121510078609214046209153087049875460),(1325,9371950410921632088210),(1326,71939609518613187676946601),(1327,139103053766828),(1328,11437445230550160171049),(1329,11437373172956122243097),(1330,999920078253678739),(1331,8117553784117240520858),(1332,1148548761293119647),(1333,3481959),(1334,2941239),(1335,628949710917721061262458421372),(1336,130305752391836),(1337,13355951676603929239594),(1338,117110941876381),(1339,1121518367436087446),(1340,18776927656597554358921924727409786884),(1341,120960776315027),(1342,3449175),(1343,3383655),(1344,99135754527527126730047496),(1345,136901479940246),(1346,1558366973414039626),(1347,986405428933083283),(1348,4685981958109867327550),(1349,3137879),(1350,4685981949864469717065),(1351,13208364209916567216201),(1352,1148538315932745878),(1353,3023129),(1354,4464621031974131736617),(1355,3383679),(1356,279798931323641768027426439172),(1357,136904768684201),(1358,272378244514519280773090557960),(1359,118761684787223),(1360,100616656699542),(1361,100616656699415),(1362,106115624263830),(1363,12987016786332369887264),(1364,210015244476478),(1365,1040432681274646678),(1366,13208377724013984276553),(1367,1121523864994226360),(1368,732894659248600801855731433497),(1369,1724930340235698246),(1370,990910679573176515),(1371,1058466323385409690),(1372,3481897),(1373,136901949841558),(1374,3383639),(1375,572013783363952702),(1376,139100973129882),(1377,227057674731582),(1378,1860056470998671439),(1379,11437553318590484504614),(1380,13909137799641668452384),(1381,3449209),(1382,1720444882952658999),(1383,2629943),(1384,13208440772759499882534),(1385,2941281),(1386,139104396091548),(1387,136901479809063),(1388,38387564200847579227545673),(1389,1720444882482896951),(1390,13577312605488175194160),(1391,113262516822174),(1392,3137889),(1393,194072326029406),(1394,12138421522945456922697),(1395,210015244443710),(1396,1148521271623344282),(1397,869297544769233046),(1398,12618036868861905264713),(1399,13208440776058035019814),(1400,14094456518567757906007),(1401,8855301938875063902272),(1402,101167350997015),(1403,136354274697429),(1404,4464440851153048338457),(1405,986392784549527699),(1406,154489907298366),(1407,136904768684215),(1408,1720444882482847799),(1409,3481929),(1410,828762948092846230),(1411,972895727884877970),(1412,968391031162069145),(1413,139101174431892),(1414,126455112343653),(1415,16107503721),(1416,9372067505057135509588),(1417,693273021061321334668216442900),(1418,139646433304617),(1419,1148540514955976878),(1420,136347495833705),(1421,869299193969500329),(1422,70126220762173494508462216),(1423,8191345281055881379998),(1424,57491281268285738268900803298793144324),(1425,76776124462826394127548574),(1426,896368328881499156793367478314),(1427,34156213174255431560388681),(1428,1582216135617543538238702254866436),(1429,11806208974138999439385),(1430,4685968424769855873062),(1431,4685968426419123314726),(1432,12986931216839937875993),(1433,1121496923871953046),(1434,11437373174605591011353),(1435,77078319276470424458477755),(1436,13872496536165005205529),(1437,13208440772759567261734),(1438,13577312604388730675248),(1439,13577312605488510992457),(1440,136901815623844),(1441,210019539738718),(1442,210015244632151),(1443,13208440772759567261766),(1444,108207494967681377769422948),(1445,1139532766214004938),(1446,1720444884228071518),(1447,1585317102452645968),(1448,111225344864161882050142249),(1449,12617996333166656675865),(1450,12986931216839938154521),(1451,732894659248564768110910160904),(1452,15705358483),(1453,2810167),(1454,3449191),(1455,3137895),(1456,3137847),(1457,1139543212782231701),(1458,34155954856781406699954249),(1459,13208364209916567019561),(1460,128656686538949),(1461,1076489516310028442),(1462,74961259993876903864107172),(1463,117110606168211),(1464,12987052825575152123977),(1465,13208377722364784074822),(1466,7969952807728964640904),(1467,9187446923243293974664),(1468,76776087826070366389469367),(1469,4169450608248899690569),(1470,3137905),(1471,38387564232380474274275401),(1472,9408956492909703970936),(1473,1540314091997560919),(1474,70730351788226115544768659),(1475,3514721),(1476,11437553330685716389913),(1477,14130629349409930354713),(1478,33249297426092078463115334),(1479,136904701575337),(1480,1720444884026400827),(1481,99136086640991242619002948),(1482,12101573075742046625860),(1483,3481969),(1484,38387564218867476167639113),(1485,1121517267924459668),(1486,139100771614868),(1487,126458065109093),(1488,11437274092115052650534),(1489,11437445232199628939305),(1490,64079857598088279416283282),(1491,13577366650333239763017),(1492,9371950397727291424942),(1493,106115557154982),(1494,139103053717676),(1495,1076488965346123938),(1496,8228234263954539790498),(1497,12617964799721787023385),(1498,314470926191660845254394208311),(1499,1720444882482872351),(1500,131957302050973),(1501,1040435979809480854),(1502,139652608213087),(1503,279807698286602502494669430825),(1504,11585127268431583174682),(1505,111225344864161881848815657),(1506,1040435979876753577),(1507,14056927951404959334480),(1508,2031828),(1509,124522606299482950872514568),(1510,9372062999807838183486),(1511,1720444883825385566),(1512,38387564223372725263777840),(1513,14130629347210839908377),(1514,7896161310237211942935),(1515,1585388571178237984),(1516,8633941017688607113279),(1517,855787295844130979),(1518,8634031051746795364436),(1519,16711844033),(1520,16913170516),(1521,119860995530845),(1522,12618144953603694714950),(1523,1396176911138742319),(1524,1067481766225600674),(1525,1139539911093215405),(1526,132507057873052),(1527,122608164495519),(1528,1724930340235640864),(1529,210019539738734),(1530,38387564218865824484016169),(1531,119861129764959),(1532,128654538793125),(1533,193520355442705),(1534,1477242807164534791),(1535,21103076649220553042591711637287256068),(1536,111225344855152481691770921),(1537,228706942304350),(1538,11437553315291949621270),(1539,3137857),(1540,9187514497032605065369),(1541,12654975393005866508361),(1542,38387564200847579495964745),(1543,571692156758394553084105021472792922603524),(1544,1932095923363184720),(1545,131957099675729),(1546,35228233601319061427624387153339514939),(1547,11806425149670160670745),(1548,968378385838825625),(1549,12986931216290182438985),(1550,64474697436509138918827340287623430148),(1551,999917878961954969),(1552,999917329071923353),(1553,693273021061361875311803965462),(1554,34156102471267492534231065),(1555,111225861386506745001091113),(1556,13466465471570787827716),(1557,1121514519010205719),(1558,12987016786332638322713),(1559,871582328814318178635382071320),(1560,1585318751585804361),(1561,1724912746170376218),(1562,128657827389637),(1563,2515249074904044549931892847280132),(1564,13577312605488242532429),(1565,812120101089506725772176728089),(1566,113261375971486),(1567,6198790603742216781847),(1568,500914421684394363038656385310789378031620),(1569,864793391560163391),(1570,8855491103255029473344),(1571,1080992561953103972),(1572,3088699),(1573,10920940896786378424337),(1574,69823546725023656029962390),(1575,9371810782839703584831),(1576,7010600518157178593430),(1577,529876724378343605235918290982),(1578,616563660879389499098597228697),(1579,12617996333166656446483),(1580,1121515618521759768),(1581,1121517267924459541),(1582,12987079833428014211104),(1583,9150639029325103300719),(1584,12617996333166656397331),(1585,1117005968963780728),(1586,927837192025522216),(1587,11806208975238779568153),(1588,309511306356277672107821162521),(1589,96718751605150747711701017),(1590,38822297000145119375525636012678427770286321565702),(1591,954870333856481429),(1592,573076882578891669378264390303538512994329),(1593,756671265435885608),(1594,8191345281054807646380),(1595,1558297154224234522),(1596,1558297154224087069),(1597,111225344864161332294426697),(1598,12987016786332302778397),(1599,13691838661),(1600,12961514535936590303646308439838212100),(1601,1720444882952659003),(1602,2810185),(1603,1139531116745236628),(1604,990910129816936596),(1605,12986931214639371100181),(1606,279805884750231566270775984150),(1607,2892097),(1608,2804197857371571363849),(1609,96718751334932021290401817),(1610,1663173),(1611,13208364209916566904867),(1612,11806208975237974138905),(1613,9372081028500267327591),(1614,1121528813870317752),(1615,1720444884227596335),(1616,1657386792662138897),(1617,15680241429891399876681),(1618,14094366441079263076446),(1619,2810137),(1620,103668635911130597608833032),(1621,1477237858288304145),(1622,8486506695384983183510),(1623,7870268199237872552337504540499990),(1624,1540281106246066198),(1625,100065961246871),(1626,1148544913002586302),(1627,136901949841574),(1628,77076917067184301919101074),(1629,75263528319747960587092117),(1630,104466155413658),(1631,9371630605862884007959),(1632,990912328102273181),(1633,16980213949),(1634,1544791853705510950),(1635,1720444882751512638),(1636,117110606332057),(1637,136903493386393),(1638,14094132197271106232379),(1639,13023694084103609974816),(1640,120960977592474),(1641,1585355585829437528),(1642,9408960980562587304060),(1643,65289078637662383513960584),(1644,13208377722364716834889),(1645,96718234826097957422948393),(1646,2695489),(1647,138551485546642),(1648,12618144953603694714902),(1649,12987016785233059700809),(1650,549711875816146039836429492317),(1651,106115624296618),(1652,1810629),(1653,139101174268052),(1654,1139516821349032106),(1655,12617996333166656675871),(1656,1616823056242884630),(1657,115465181766875636000587867),(1658,1139531116543770772),(1659,2892087),(1660,1585314902892421152),(1661,1121523315305283753),(1662,1720444884228071486),(1663,1148547112294113455),(1664,9372022455321329320094),(1665,1058450378587496602),(1666,968391031027605652),(1667,145655974592827369775372087065332959723524),(1668,108505261770028966407053353),(1669,111225344864159680946511913),(1670,1148536114761744543),(1671,1540281106246066246),(1672,117658147291287),(1673,574473698252265855907775398024),(1674,12987079835627641561168),(1675,833266547921559714),(1676,954869784503271525),(1677,314470926191660845253924446263),(1678,1121499672852316308),(1679,846777896559509666),(1680,8154442768665032343698),(1681,116561252991122),(1682,851282594758877330),(1683,9187446939738250166418),(1684,122610110750914),(1685,1720444884026613847),(1686,120960776315037),(1687,15906414786),(1688,995399983804268701),(1689,4868347821978718897564501338996792),(1690,767592345487454656394670039081),(1691,963875333819523218),(1692,12986931214640713572381),(1693,981901827359596693),(1694,130305819607204),(1695,13691756731),(1696,112162736898212),(1697,8486331036854419472534),(1698,13355951676603929239626),(1699,139100973129898),(1700,1144042955796766823),(1701,120960776315033),(1702,7822248250200741413016),(1703,15237582610421116428361),(1704,1941701),(1705,1671365),(1706,990912328102273171),(1707,13577312605488510984265),(1708,76774833298840820796080278),(1709,911158025053409130018987515937),(1710,963155738054457723609820561414),(1711,1058467972988494019),(1712,131405465313438),(1713,89464679944441726964629529),(1714,74960485185578815330648212),(1715,8080516169785152913555),(1716,837759151493054619),(1717,103367843513966311968006217),(1718,1855534729429385248),(1719,15436701895),(1720,1720444882751332407),(1721,38387453520386983717167145),(1722,960675626661704320010273554436),(1723,210015244632155),(1724,9187564043225441697945),(1725,38387564200851427920691238),(1726,11476992165),(1727,1540297599121809430),(1728,92919739654292),(1729,117109331099801),(1730,96718677764131257345040425),(1731,118209782268057),(1732,38386863157014934355165206),(1733,1720444884228071511),(1734,12987079853769784754256),(1735,573066081850701901132260924682485511692296),(1736,1441187618913452049),(1737,140200686051494),(1738,9150409311109021220904),(1739,927847088032825408),(1740,1035941175671111782),(1741,70124745022643199228035208),(1742,1135020367473262716),(1743,279805884750258588419235586116),(1744,139101174423700),(1745,616563659809352239834249511062),(1746,855785096552505513),(1747,108207716049329909171789894),(1748,113261375897751),(1749,131948442607717),(1750,11806479192865622122521),(1751,102265051635863),(1752,1080966173539803194),(1753,138553297895597),(1754,8191340768108593004690),(1755,1053963822665654466),(1756,4746653364357177872984575394488406),(1757,8560329682881567023240),(1758,109414797284651491606233195),(1759,3568273052854499934299202544631279802908721156),(1760,11437553315291882373142),(1761,968380583385489559),(1762,74961296594593686068265022),(1763,15385093524711979917386),(1764,120960977461407),(1765,1148544913472209071),(1766,963877533245440151),(1767,1040449724174753967),(1768,13208332667674530603049),(1769,14094393464882962882654),(1770,1616862092127297609),(1771,860289794953273506),(1772,71939794188730202729169068),(1773,14093884489946221781047),(1774,986405430141468826),(1775,38387453524891684802379814),(1776,1540287703718486089),(1777,1121496923804844179),(1778,138552693194853),(1779,53174231615148375571045607481729802281),(1780,76171513852930511562334263),(1781,819742003801809045),(1782,999919527357005975),(1783,9335052420823920246940),(1784,127004868493352),(1785,1139531116745236676),(1786,11437553318590484504598),(1787,136904768675993),(1788,130306423758996),(1789,130304745775252),(1790,13872496536164938293273),(1791,1540287703517159497),(1792,121510733455532),(1793,9335137999664885350570),(1794,8781695141206715383966),(1795,115461787854213491823665214),(1796,9335034398176925941915),(1797,7822284278442500808763),(1798,11437553318590417281059),(1799,626468994619286449688080244892),(1800,139101912670395),(1801,65893504672012992762839186),(1802,14362288214),(1803,11584848045254686203946),(1804,14362320982),(1805,16913186902),(1806,103366442426531),(1807,11806425149670294888473),(1808,1148544913472151727),(1809,864791194214801465),(1810,1121518367436087494),(1811,8670969634171584471212),(1812,8117553783566612283539),(1813,1085495615851700387),(1814,71939794188730202393526444),(1815,4685968442364458041376),(1816,72846488553457668425375913),(1817,1148548761762881719),(1818,9408807860376494784662),(1819,1148544910922014895),(1820,1067474072261640340),(1821,15503384722),(1822,104465886994601),(1823,127005875314838),(1824,963883581633183830),(1825,8523364145386782736542),(1826,127006345191593),(1827,6653254344319295698215084533416006),(1828,1085498917339250839),(1829,1139528917520294041),(1830,1144027566728003710),(1831,1143983582705688649),(1832,139652204839013),(1833,869298094726373530),(1834,1932095923094683680),(1835,17046683769),(1836,1040449724778561682),(1837,130307832791211),(1838,990909029164458135),(1839,75264118773204650773110966),(1840,1035894441795960905),(1841,15436062822),(1842,1053964920901877919),(1843,118211795779737),(1844,846777896626626708),(1845,13208364209366677250121),(1846,120960709206169),(1847,1540297599121809478),(1848,1085498917607686295),(1849,1053963273782206618),(1850,2064505),(1851,106663500726397),(1852,12348334101),(1853,846779546028302490),(1854,138555109081189),(1855,16913465464),(1856,16644489270),(1857,9335115471768190935195),(1858,117661972496473),(1859,14228103268),(1860,2064596),(1861,16644751446),(1862,76776124715054914449670331),(1863,1144050659156230239),(1864,112163139428500),(1865,628946084140262229467548598366),(1866,1080990361923018823),(1867,5152326321277028183776166408863832),(1868,986407080079843481),(1869,76776087785534671074017404),(1870,14130714902957698392089),(1871,13208440770560342220841),(1872,1144046261109653599),(1873,1035945570563047519),(1874,117656267817055),(1875,117656268021855),(1876,1144052858179518559),(1877,16107151472),(1878,17046683773),(1879,136901815509156),(1880,136901815509155),(1881,38387342844427242545012777),(1882,17047683198),(1883,1144042963648503908),(1884,117110941909145),(1885,2064632),(1886,873803341943267476),(1887,102265185853589),(1888,106115490046116),(1889,115461049714214774791528542),(1890,17047715966),(1891,869295344672063636),(1892,990912328102305951),(1893,792336636875754982466774286377),(1894,14094393462682865885246),(1895,873799495061880978),(1896,579425458704555281634485403748),(1897,14094177263506634342494),(1898,138554573144173),(1899,1148531167496462436),(1900,103365435662484),(1901,139654889193573),(1902,2576175537016149485648604884705305),(1903,864783495015989297),(1904,76473192171274919294443706),(1905,9372062987717371166783),(1906,136351924920378),(1907,16644522042),(1908,94909827262544455701856282),(1909,9298212981914779746415),(1910,117661570228421),(1911,112163139387540),(1912,67103500542403732950990997),(1913,8855473085557985108026),(1914,12349243429),(1915,631425591033135770364311724096),(1916,14094276348199954276462),(1917,1616862092395864126),(1918,8707921659766834151599),(1919,100616321048724),(1920,819738703186133049),(1921,7896044216645155479575),(1922,100616656683156),(1923,14832402589),(1924,115461787773155301506318398),(1925,57732997076640522871013512),(1926,76775645018629909445771326),(1927,11474383756343522959385),(1928,115461271264300344905031774),(1929,8855491097757337100342),(1930,9187433415193459392658),(1931,75263712913305982071062686),(1932,15238064573655093862462),(1933,136902151209108),(1934,1080992568865448047),(1935,864793389747920951),(1936,17114792177),(1937,1053947874310463552),(1938,8633941019887630368831),(1939,122060489138370),(1940,9297996782744386895935),(1941,8634067138825112166586),(1942,12214837302),(1943,122608030015637),(1944,500914421643819633058664543450474798514185),(1945,7822257256847622438975),(1946,117110941900953),(1947,990912328102264981),(1948,1058464122952671383),(1949,8670942610373790417079),(1950,70730646814523104674308159),(1951,7084387493899240202298),(1952,103366442459305),(1953,9408902456310104449197),(1954,115460902113240587350884446),(1955,945858734049547451274579796062),(1956,14094150241908870201444),(1957,106663500767381),(1958,139104060408012),(1959,8855301946572114747451),(1960,103371643899031515965349942),(1961,6288116494234704843226664334442552),(1962,1148544913002389679),(1963,9408893440865653530778),(1964,103366375317668),(1965,7896044202903743242303),(1966,115461271246282647860666462),(1967,138553968836754),(1968,999917328065093787),(1969,7084387463658375430199),(1970,8486367067297953923135),(1971,106663500800151),(1972,7600914343464887763102),(1973,115461049885357062149365854),(1974,864793391559934015),(1975,115461271246285942704291899),(1976,116560715620410),(1977,14228602938),(1978,8486367065097252626491),(1979,12483272762),(1980,136901479956628),(1981,58035302350045119886794855),(1982,954876382378442836),(1983,113811936993429),(1984,113261375897672),(1985,1080990368768327751),(1986,990912327766720661),(1987,1040435979876753583),(1988,8117553799512148492474),(1989,66499000716590270525923474),(1990,17047388286),(1991,1024072),(1992,9372026984762365960366),(1993,1004423127856865454),(1994,136902151209124),(1995,136903963353241),(1996,9187316307309093937298),(1997,93700237387201062685179976),(1998,9371999958215456432232),(1999,75264229323048209081565344),(2000,16107044949),(2001,16912957498),(2002,5152311464786228860986334154571889),(2003,864759855247614016),(2004,8080633278769902461075),(2005,7822239234750920949799),(2006,115461271264321231934701630),(2007,116555816534097),(2008,116561118273600),(2009,279807698323495990642088534057),(2010,1139543212514050236),(2011,631425591033135778060691587231),(2012,7600918847064515002518),(2013,1612398074985766950),(2014,8633923006041897058458),(2015,986399931912011934),(2016,999919528095088794),(2017,8228243272802927886523),(2018,1117013668229980356),(2019,9298158932676165722259),(2020,8191345281054673428652),(2021,120410819035293),(2022,927846539149631651),(2023,1135024762163880007),(2024,3137899),(2025,111228997333000375203856468),(2026,111230030895604057850593384),(2027,120960574849171),(2028,8634112156673470488634),(2029,756688308402659385),(2030,84630378686081858195890184),(2031,76473266012294959618195652),(2032,196819561537543),(2033,1058466322647072955),(2034,1121509569195262110),(2035,84630378686081858195890196),(2036,13208364209916567232591),(2037,1441187619047669777),(2038,1445725305683058747),(2039,76170997591842810142089363),(2040,8154447286008555176105),(2041,6653284013773808877105283510632472),(2042,8633995072433504403602),(2043,102816686645417),(2044,927842139895029918),(2045,8744752106866795282580),(2046,990910129816502296),(2047,136901949841447),(2048,28413003779749664155688985),(2049,14093884489945752018999),(2050,8080606256072827879579),(2051,126456052408487),(2052,8486502193984647659735),(2053,14130777965447310925849),(2054,8117553797862142804154),(2055,968380583385440407),(2056,6490995059632950104145448736849945),(2057,129205636817042),(2058,46528091549588547741363799823611265044),(2059,93698835389605563578744891),(2061,8080633278769902452884),(2062,113261375897700),(2063,767597786244073872459924201513),(2064,67103500542409780936261790),(2065,67103500542409780936302778),(2066,999920628009640090),(2067,631425590553520425547173478559),(2068,7969853728537095381128),(2069,864793391425945661),(2070,450656117170795977463153827899),(2071,103366375350441),(2072,1139532216457945257),(2073,109414870733815482992377920),(2074,76472749431399451878441118),(2075,1053925882802479137),(2076,767593555003750291345859493947),(2077,767595366990482119991082410043),(2078,767595368392479713289621602363),(2079,7464521003397973985507378178359354),(2080,8670969634721742733471),(2081,16913317990),(2082,1121525515268055208),(2083,9371999948312939389012),(2084,1144042955662483528),(2085,886423103283045288725422334016),(2086,878301993499820183),(2087,873799494055248023),(2088,4058752127208505663561),(2089,75264118773204100748845242),(2090,14228652096),(2091,756662468671733833),(2092,16912924726),(2093,12885925952),(2094,14094456488886245638244),(2095,828757450534707336),(2096,4746633558828149357329325988479122),(2097,314470926080962364765299548201),(2098,131955623329893),(2099,77078319217912082282799263),(2100,9408767324681045237824),(2101,15435874389),(2102,15436775526),(2103,12214509622),(2104,767599597861852779397077336086),(2105,1121523865060974745),(2106,116558635663509),(2107,631425591033135778060691685500),(2108,11843201544227201146905),(2109,77077802650524625250238646),(2110,111225344837136433914847277),(2111,1544804497015398455),(2112,131952670482535),(2113,16712081620),(2114,17114800340),(2115,1080994218401947820),(2116,17046683733),(2117,1121523864993988761),(2118,12986931214640378028063),(2119,10201243672),(2120,12482945082),(2122,982950687764291913615419686916),(2123,12885598272),(2124,846820508001854151458145681496),(2125,12986904192492857720863),(2126,33615797800456007090266513786885581535891198885892),(2127,70729171052472615656767642),(2128,13208332675371313324073),(2129,8634062626977201094818),(2130,58032608792110449285587008),(2131,76171182126787508365484119),(2132,77078319145840743074250911),(2133,1143997876692066337),(2135,1121499123834675347),(2136,628946084140262217374934302820),(2137,628946084140262217374934302805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40661c983951255 0xd34221812d0c45 0x3404112808d1a7e 0x2adc2bd90190016) (w 0x337c7f7812b124e 0x13942d385a50c3a 0x2ade659852a825b 0x3fbe26c84db07be)) (q (w 0x26d280ccb970f41 0x3ace4d9895f1d66 0x5047d68bcf17b1 0x2b845e750939f5a) (w 0x184c7ea50ad8b36 0x21b485ac829172e 0x42de78e909310d2 0x260c4c386271311))) (q (q (w 0x1e4410b82c6a173 0xa3423c84350fc2 0xdd47d086a90d4e 0x2e5c7ea861520de) (w 0x21a4436879f1052 0x189484990b710d6 0x37bc3da84510aae 0xf3c05c8a5f2146)) (q (w 0x239c58380af0366 0xd440448ed91d5e 0x30248448f1d212e 0x1434188908b0ba6) (w 0x85e096831509ca 0x28444b586271785 0x10d662a90b2879f 0x25d450f8d49177d)))) (q (q (q (w 0x285c4de8a25131e 0x139410b84348f23 0x2e5c7e94217825a 0x25f41ba8f0910da) (w 0x411c31385d51812 0x275c4ee89e313b6 0x139410b89d91356 0x20845a34217825a)) (q (w 0x2d1a21aca03140a 0x1b3421a4b079df6 0xf84473883506ce 0x2efe78e84d907f6) (w 0x2ec2604c3931b49 0x2ec62bb857b001a 0x276a5dfcbbf2111 0x2efc4ec89e3160e))) (q (q (w 0xf84473883506ce 0x30245d884d907f6 0x4b417f86dd0ba6 0xb2c1964bbf89ca) (w 0x181480486dd0dda 0xf8447381a309b6 0x16b44b64c5589b2 0x37be50c89c912a2)) (q (w 0x36f631286eb1b79 0xe4c16782731a8d 0x2efc62a8bb105ee 0x1ec6db4bbf89ca) (w 0x32cc072852b0a4a 0x41b262ac4db1fde 0x2a6c757c5d30b6e 0x3c74849886b16ba))))) (q (q (q (q (w 0xf3c5074efb9f1a 0x2d745cb8da71366 0x3c74849886b10da 0xfec77d90b10f22) (w 0x155c2bd80e509ba 0x139410b8bbf18aa 0x15242564217825a 0xa921e7c523092e)) (q (w 0xf8c03b81cd0daa 0x13840718da9079e 0xbfc6048505008a 0x2ccc0e68076879f) (w 0x135626a892307c2 0x15ec2698c3d1665 0x302426a83cf0aee 0x5ec1fa43cf85fe))) (q (q (w 0x135628284e101ca 0x27141ba85df0869 0x280c4d88a071306 0x304c2ce44359e3a) (w 0x41bc4be4791a06e 0x1e441ba8b069667 0x2e7c6d585b715a6 0x2ccc78e84351f62)) (q (w 0x2dc1fd84d48f23 0x14b42a58a5f0f22 0x14142718b591cbe 0x129485644d589ca) (w 0x28144a689c50316 0x166a3c8c9b1140e 0x42b2569d0371826 0x27744a38faf0316)))) (q (q (q (w 0x1e447d88ad30d9a 0x1d9c7ee84e0973f 0x342c54e883b07f6 0xfc0c582e7094a) (w 0x281c4b4894d138a 0xcba54ecb0f1362 0xd9c1a88f7920ea 0x1b3454e47c58f8a)) (q (w 0x2a762728f1d20da 0x3f341c98f930b51 0x37bc39981b705ae 0x155c2bb84d30f22) (w 0x2c3c3e28a9d212e 0x14142718693079e 0x2d6410b8f8d20da 0x2e7a1e7c12d09ca))) (q (q (w 0x155c849886f170e 0x41b428284e309aa 0x85c7c683cf09ca 0x1492096c12d16b2) (w 0x3a2210bc52b1b6e 0x17dc4e3412d825a 0xf3e8408a1112d6 0x2a842d280e11d9d)) (q (w 0x4045d881d10b4e 0x135617f84e5025a 0x13542698ff905a5 0x4042bd857705fe) (w 0x135682284e5025a 0x16a47cc83e30a51 0x36c8188d4d035e 0x16dc1fd84dd01c2)))))) (q (q (q (q (q (w 0x41b46e9886b16ba 0x7447c685d31e3a 0x15ec2ab8bb10dba 0x4b426a84e50202) (w 0x30f415244d585fe 0x1f1656f8aba8d27 0x13542698a9d9542 0x4b4080857b0aee)) (q (w 0x342c4ae44d589ca 0x181436e4aa19326 0x2a0a26ac4d505ee 0x135426987c58f8a) (w 0x4b4080857b0aee 0xde454c44d589ca 0x135626a8e88973f 0x2ed411e8c290c7d))) (q (q (w 0x13cc2528c311a72 0x328444f8983138a 0x21bc5cb8b870d9a 0x199484888d310da) (w 0x2ec67d0860b0ba6 0x13742d280d51011 0x275c4ee891307f6 0x3242489cbb11e66)) (q (w 0x166c2158c3120fa 0x12943eb8b97170e 0x21b443784f307d6 0x3d1450889c710d6) (w 0x174c48989d91406 0x7842d38f8d20aa 0xed456e49138dbe 0x1b344e284f3094a)))) (q (q (q (w 0x2e5c3cf9091180a 0x21ac4378b8710da 0x425c7d08f1d2126 0x276c60a8994876b) (w 0x2e41da89d713ba 0x2d7475783fb09ba 0x2ccc78e886b20da 0x174c4898f8d2126)) (q (w 0x139428283112116 0x4b408084d50aae 0x62c2528bf0876b 0x1b344d889c51e92) (w 0x3e84332908f09ee 0x13cc2528e549227 0x271c4a7818b10de 0x244c4d98f451422))) (q (q (w 0x22ec27d8bf09227 0x3ebc4df89950316 0x26ac4ee894712fa 0x13542ab8f8d1226) (w 0xed609683b50202 0x3a22489cad31369 0xc4484543b5876a 0x234c79f86fc9763)) (q (w 0x30147b14bbf9e8e 0x18146fb4c158582 0x13961da84e51853 0x25744cd8d7312ed) (w 0x3eac6bd4c319322 0x405a62acf3313ae 0x19946188c550d9a 0x353681e89a098ab))))) (q (q (q (q (w 0x3d944b58e1f129d 0x1cd46a68c551366 0x2efc43588710f3e 0x139409681010aae) (w 0x2e8a080c3b509aa 0x263c4ba89591e1e 0x313c50b89bd144a 0xed42728101134e)) (q (w 0x81a080c12d09aa 0x35bc55b412d8d6a 0x251a1dac4d909b6 0x251226ac4f309f6) (w 0x135626a89bf09ee 0x50676181410df1 0x26ea272c6c91299 0x35cc4bd44f7a0b6))) (q (q (w 0x27144e3904912c2 0x2efe73d8332956f 0x2632080d0830201 0x26944dd89731746) (w 0x35ce5b088bc98ab 0x81a6d3ca2b18aa 0x30626dbc29d03a2 0x397e06d83011f72)) (q (w 0x39ee01d803709c1 0x227c47089210e9d 0x23a4494874e9d5f 0xf1c5df48a7914e) (w 0x17c02e8658878f 0x42145ef81008cb3 0x23a678e86f68203 0x1d277dc6c91349)))) (q (q (q (w 0x2994111821b1f92 0x2f641ba8fa69e13 0x415c5014f0f91e6 0x260c85089689e67) (w 0x3d164f389c51406 0x2c365868f331389 0x2d42799c44108e9 0x13944ab4f478bc2)) (q (w 0x3d8e83a83329e93 0x39c67388bed0c45 0x2a72604c2ff1811 0x407254ecc091b52) (w 0x2acc8014f938d9a 0x168c2d08d229f33 0x2e142a48a649a47 0x3e86080859f1a46))) (q (q (w 0x3e625e2c2ff1789 0x279c50689830ac6 0x3e9e32f89da9f33 0x297a7d0cfa11d11) (w 0x4ac7e38a65197a 0x3e842d085a300ee 0x168c73d4fab8202 0x16847af4fb98b42)) (q (w 0x184c7e886f69ebf 0x9f613e86989f8f 0xcca5c2d0251709 0xb241564fcd843e) (w 0x17146f14fd18ba2 0xea47e88de38bfe 0x384404682490e2a 0x1f403d8fab14be))))))) (q (q (q (q (q (q (w 0x122c2478a6508ce 0x168403b812b0a56 0x297e7d081010b46 0x155411581550119) (w 0x14ac2338a5f1b66 0x167c03b812b14ca 0x3e8403e85a10b46 0x3e644d845558202)) (q (w 0x4ac5c28a6494bf 0x3e666238a0c970b 0x3e864e5865f1391 0x2327d3cfa713b9) (w 0x427c19a408d8456 0x1d27e9c0791f57 0x9de7c8827715f6 0x174403a827315f5))) (q (q (w 0x174213bc2771c0a 0x9de13b8adf04fa 0x359c38e86ed1fa1 0x38a47d583a903aa) (w 0x125403b85d10256 0x16842aa827700fa 0x9f6080859f0b46 0x2efc04f82a90db9)) (q (w 0x163409584d709a2 0x1724248803b1c0a 0x168c2d0855504fa 0x418c400427d8202) (w 0x37c400b87e30f66 0x17262d185a10906 0x3a2257dc3a91f55 0x168c57d8bbf06a2)))) (q (q (q (w 0x404691812b0b3e 0x4046f18d2295f7 0x23213ec27d15f6 0x3eac38a83c11b66) (w 0x162445a812b1c52 0x167c2d185a10aaa 0x1b72046c27d0202 0x1344721812b078e)) (q (w 0x2342bb82770076 0x167c2d185a10aaa 0x137a046c27d0202 0x2342ff8d231ace) (w 0x420c13e81010b46 0x4a40bf8fd2811b 0x15542d1859f011a 0x9de842808d8202))) (q (q (w 0x3df213ec3991b95 0x52c0c843c19f26 0x273c2d68956878f 0x26d2268c9bb12e6) (w 0xafc4c445559bde 0x17442cf869895f7 0x1a6601d803900ea 0x25725d2cba510ad)) (q (w 0x348e4c989a10bee 0x37426d9c00d0b51 0x70417080c319e2 0x178445c4cf1880e) (w 0x194401448b989da 0x26cc85289ac9bc7 0x3d5e7ab84c09efb 0x40aa7c8cd510051))))) (q (q (q (q (w 0x279a7e8c6e70d92 0x25344c1899b0f36 0x20746854fdd8d92 0x3fbe678896e903b) (w 0x25827fccb7b1312 0x272c4bd89c51f66 0x254c7fc8a189f67 0x26d27d9cfb3164e)) (q (w 0x38627bec9b71efa 0x3fda7d9c3cf1f66 0x33c447f4ff98616 0x188a801cc6502de) (w 0x166a812cc951aa2 0x2b3c6d6502b8b5e 0x254c4c489a11a9a 0x261483c8d84959f))) (q (q (w 0x253c4b589e9133a 0x36b2567cacf1ef6 0x27b44d08f7ba0f2 0x3df2818c9531312) (w 0x26dc4da90378c52 0x1e7c59a8e18a07b 0x13947968dad0f7e 0x13b480050479eee)) (q (w 0x26944c6895713e2 0x1c2438884f7208e 0x261a823c5790aae 0x3c4e4c48f1316f6) (w 0xc3451f80290db9 0x2cc1868ffb0a0e 0x411c51fc5071a96 0xe8456f8d9a9ff7)))) (q (q (q (w 0x417c0ef425b84b6 0x1e40bb82a51f82 0x96e002830b04b6 0x9c63498d6104e1) (w 0x5842478b591b69 0xe86383800504e2 0x1a5c15285a703bd 0x1418583a100f2)) (q (w 0x177c59343a18e0e 0x96e12d83a095bf 0x1147fd8711159e 0xe86388905b0e1e) (w 0x379c01e825b12e5 0x1dac3df8a0b01f6 0x2cd406187a30f3e 0xda40c582dd09da))) (q (q (w 0x26ec4c6895713e2 0x1c441d089a51446 0x414c7fd870f0e12 0x272a12dca3f1ff6) (w 0x254c4c489ed1fde 0x33c44b643a19422 0x25444c389eb1392 0x2b3c32e8fb2959f)) (q (w 0x3ea567ced50742 0xfc0618b3d1526 0x26140c584ef051e 0x253c4b589e9138e) (w 0x22943848ed5159e 0xe8638783a1079e 0x24ec72090031f01 0x15f44938076959f)))))) (q (q (q (q (q (w 0x249c5678d98924f 0x33fc2d385a52152 0x11412d87090742 0x25ec789897e8743) (w 0x2b4c2d788fa924f 0x1c1c1938eb0959f 0x2b3c2ab86531f82 0x101c5bd8b270cb6)) (q (w 0x177c7fc8e010e1e 0x38645bd895109f6 0x3e3c384870f1daa 0x249c1d0825b1d56) (w 0x12ea329ce630e1e 0x380415286d51f22 0x24ea493cff90616 0x77c493493b9f6e))) (q (q (w 0xe843298cff0b4e 0x96c3878711008a 0xe8603d8fb683bf 0x40120efca3f03bd) (w 0x111e223852b0b4a 0x111c83446538afa 0x40f42d38ef70e0a 0x1c3c384871103be)) (q (w 0x28fc1da41df84b6 0x77e0ef85790a02 0x28544f88ed5214d 0x111e38481df0e1e) (w 0x169c1d086531b39 0x77c22383a199fe 0x1a9a223c70904b6 0x2dcc5ae883b1daa)))) (q (q (q (w 0x19744e785df094a 0xfec5118a15143a 0xe8422385791c4a 0x1c3c384825b03be) (w 0x2a0c65c82ce83bf 0x22c4383425b85ee 0x77413d80091a86 0x15f42bf800e84f7)) (q (w 0x8647f885228743 0x7441ee8fcb0742 0x68401c83e304f6 0x77c17b8b5904b6) (w 0x1c146d28f6884b7 0x96a13dc57d0afe 0x39cc7eb425b947e 0x169c0b0893a888f))) (q (q (w 0x58615b839719fe 0x249e302827b0009 0x24ee79384b31abd 0x169c7d485a51d9d) (w 0x58449386dd1276 0x411438781df0e12 0x41120b0c1df04b6 0x96c0ef816104f6)) (q (w 0x58417b81de82c3 0x96e68882d682c3 0x124a13dc18b1281 0x77c829839707c2) (w 0x5842bc8e250a02 0x38dc6888faa82c3 0x77e1cb85a305a2 0x124e04c85c505a5))))) (q (q (q (q (w 0x124c10c85a31d9d 0x58436e8883097e 0x24ee0ea82a4924f 0x15f42bf88b10f89) (w 0x1b7425f89270926 0x864767449382c2 0x1c3c49d8fcb10ba 0x168c3888e210daa)) (q (w 0x16b400b421982c2 0x1c147c38f689163 0x124c10c857d0afe 0x58451f81df008a) (w 0x1b746438de28433 0x1c141684493993a 0x12cc73985231a22 0x86464a84b90926))) (q (q (w 0xbdc0b08a3f03be 0x3d7a0efc1610b3e 0x33ec6f9821990ba 0x168401c449382c2) (w 0x299425a809e924f 0x4c095902701d2 0x1c3c15281cf124e 0x9f438885ff0e12)) (q (w 0x168403b41cf82c2 0x1ac454980f8854b 0x129401f80c30c4e 0x1ecc14782db0142) (w 0x1f2440a87c71002 0x37c43fe901b002e 0x2c3c42e85a10906 0x138c0b085a30e22)))) (q (q (q (w 0x28fc0228493039e 0x34a20e7c70f03be 0x1a4c0e985d10b42 0x17fc67d870f0e02) (w 0x31944588f808927 0xe8480e88ff1b2e 0x1d42bf857d0aae 0x124c2d1885d0b42)) (q (w 0x1f26022857d0afe 0x28fc0e7871102c2 0x28fc3e441cf8e1e 0x26da3e4c71102c2) (w 0x1052458ca232062 0x9e436a85d10b42 0x9e635e86911b96 0x9e235ec68f20f5))) (q (q (w 0x1af481085470a86 0x9e6388816103be 0x151e1b490791c3d 0x416a549c4b52035) (w 0x1e6c4ab4acf9fba 0x26ec4c689f1134a 0x13040508709159e 0x77c38884e31526)) (q (w 0x4182549ca3f039e 0x85a569c5a30b42 0x2c9e38381770b42 0x150c0b0885d15a5) (w 0x73c54984bb1106 0x264a549c70f0f92 0x2b4e4bd89451b5a 0x17a45b9c18b1299)))))))) (q (q (q (q (q (q (q (w 0x2b4c25286a70b3a 0x26a42f48b3e95a7 0x2e1c39a8ad31362 0x217c4308863172e) (w 0x406435348619fa2 0x255c25285e9166a 0x27c44e78a0b134a 0x2b3a569c9bb131a)) (q (w 0x218429684c10142 0x22c4593865b15a6 0x138c13c87091daa 0x1f2435e8a9319f6) (w 0x1c3c0ef8711147e 0x378a0e7c1cf02c2 0x215a0efc6dd0e12 0x11424982798b46))) (q (q (w 0x12dc3bc85230afa 0x32540ef85070966 0x73c0b0870f0e22 0xd341248332839f) (w 0x1b640e741df847e 0x2b42d08cde8927 0x12fc6f981610b46 0x150c6a944938926)) (q (w 0x168401c85d08967 0x3bb42598d550e02 0xe62d18c950afa 0x73c24986d702c2) (w 0x1c062d08f268d7b 0x1af624981610d7a 0x325425986d91f11 0x73e0e784930d7a)))) (q (q (q (w 0x73a249c59f02c1 0x239a0e7c1610b3e 0x14042d18493170a 0x15e471284110826) (w 0x17c6d7449382c2 0x167c6f6844d042e 0x389420984110926 0x5840e7857914ee)) (q (w 0x73e362901c82c3 0x28f44dc444d9702 0x12ce2a28fc48927 0x289a35ec1611d75) (w 0x1f2650d8a090c5e 0x1af2430c5a314a1 0x2182259c1610966 0xe4259486194ca))) (q (q (w 0x1c8201cc4b30e02 0x151428f821b0662 0xe647e28e010a86 0x15fc2be844d02c2) (w 0xcc601c8f9102c2 0x3fd438384691d05 0x3aec226c5a30b82 0xe4291852514ca)) (q (w 0x168457b81610662 0x1c2c35e403982c2 0x318a01cc0390663 0xe2259d01d0d8a) (w 0x16c26040398b3e 0x16847c88f2b00ea 0x16e2d1803902c2 0x2e042be857f039d))))) (q (q (q (q (w 0x16e02d81cf82c2 0x273c5b88917101d 0x16a28fca2313e2 0x258202dc16115ee) (w 0x1c064d4897b19b6 0x245e35886c51dbd 0x1541068241032d 0x200c40289170e46)) (q (w 0x1d5c1ff8c7d0a82 0x2ff43808b71094a 0x65e5818cab172e 0x3a2c0cb8f4f15f5) (w 0x295c55e8b870e6a 0x213c423885110a6 0x3b9c5878a330da6 0x24dc0368cda832f))) (q (q (w 0x262c4dc84a50c4e 0x286c5108a0912e2 0xb647738197139a 0x1bbc0b98337020a) (w 0xfcc697812108a2 0x11c58780eb07ca 0x74c0ed8cf51eae 0x174404880a9036e)) (q (w 0x143434880750e1a 0x16c2d18557095e 0x1b7c2be85a1082a 0x58401c8ee10a12) (w 0x2bdc0b081cf1d76 0x3f1201cc33102c2 0xe402dc523192a 0x42d4427403982c2)))) (q (q (q (w 0x408c38341219092 0x28746a28a0a832f 0x2bdc01c41cf9446 0x168c039403982c2) (w 0x17cc4e241d38b42 0xe62cf803883b7 0x1134006868f166d 0x29940948fbf1cf6)) (q (w 0x1494291816104fa 0x15e40cb42418af2 0x171c7b08b1e832f 0x149464a8241032e) (w 0x2bdc01c85790a46 0x1514430419782c2 0x5845348b371c0a 0x3ee2120c57904fa))) (q (q (w 0x15e4120868f170a 0x3ee20cbc039032e 0x148c64a90210ee2 0xe601c8579032e) (w 0xcc401c85450d79 0x1b145c040398b3e 0x65e2be83991dae 0x15fc2be83a11b65)) (q (w 0x5842bc8fc48483 0x16a41118d4684fb 0x65c120827d07ba 0x58475d81610072) (w 0x23020cbc16115ee 0x3aec5ac8d250716 0xe40b0827d1ce6 0x58457b81970afe)))))) (q (q (q (q (q (w 0x273c203851e832f 0x65a111ca1513e2 0x2cc15a41978662 0x9f60c28a788483) (w 0x40841cc8f091a8d 0x65c2918b6900f2 0x1bba198ce7500fa 0x16a1c5c32914e2)) (q (w 0x40d202dc161032e 0xe4471983a1992a 0x5d46d48cb3091e 0x16c80484e10a06) (w 0x148c6b7852502c2 0xcc61988039032e 0xe462eb85e31389 0x1a1c7198c952041))) (q (q (w 0x140c04e81751966 0xcc402d900909c2 0xe429185251ade 0x39ac502405b832e) (w 0x822198c9eb1392 0x39d2150c2a10366 0x3f1202dc05b0a8a 0x1f6c211841587ca)) (q (w 0x27bc2038cd9104a 0x286c25285451466 0x27345098a210bbe 0xe2c1cb8d46889b) (w 0x151429185250246 0x140c65981750742 0x35bc226900909c2 0x151438585250a46)))) (q (q (q (w 0x16c0cb803902c2 0x16e02d81611cfe 0x283a0cbc4071765 0x6cc10143318662) (w 0x11363628a028743 0x281c4e28d9f13cd 0xf94518844d0d8a 0x28cc01c85571f8a)) (q (w 0x1514247c1610af2 0x14b436182228a3f 0x155c01c851f091e 0x88e0b085791466) (w 0x169428480a92025 0xf943908cf51be6 0x177c2528ae50846 0x284c4f78a21080e))) (q (q (w 0x16c11189cd1702 0x15e451980390aae 0x88e0b08f2102c2 0x584111870d1d75) (w 0x40d46af8f268447 0x192c1a9448f8a8a 0x39ac4cd43538a8a 0x5d4548451f932e)) (q (w 0x105e6af8525082e 0x123a2bcc5a70ca5 0x41da2bec5452082 0x389c67f857906a6) (w 0x39d22bfc22300b6 0x1b0c2bf85a70afa 0x264a2bec22300b6 0x419c631451f8a3e))))) (q (q (q (q (w 0x389c67f857906a6 0x15f4111805b02c2 0x16c2478e7c86a7 0x15f450483530446) (w 0x3c9c7e2435382c2 0x88c02d8d5f082e 0xe40b0835300f6 0x37ea01cc16115ee)) (q (w 0x2a6202dcf4d1986 0xe6430341618306 0x1a5c0bb87068447 0x122c1ef821686a7) (w 0x105e2db8a1487bf 0x123e4a08b2b1321 0x25a476f88451361 0xb5a2bcca07129a))) (q (q (w 0x11520ebc39d03ae 0xf7c295457d8456 0x15fe01c8bc887bf 0x166a2e3cfaf13b9) (w 0x12942018b3d04fa 0x175e17b8e3684fb 0xe601c90850afd 0x271a2bfcaf31361)) (q (w 0x1d0a1c8c3911cc2 0xce41db45e38672 0x181e7f58a790e86 0x28d2329cc7b2139) (w 0x1594677468785be 0x2c642f381da8d1f 0x281c2f689ca83b7 0x25c22f3c1db1442)))) (q (q (q (w 0x2512348c8a918e6 0x3c7c4c146978316 0xa3431686a88d7b 0x4ee09d8dbe8e03) (w 0x85a390c6690391 0x20745b342178252 0x173e2e78d0c8eaf 0x1b9a3b8cf071e29)) (q (w 0x258c19e8d85000e 0x27844ca897d13ba 0x257c1768942800f 0x207616e8954900b) (w 0x281a430c0390e3d 0xf421548a98d8a 0x10ae01c8eb4807b 0x28bc460c8650de9))) (q (q (w 0x245e01c86c51f32 0x346a51acd4b10e9 0x1bbc4cd89c50c4a 0x3e644a6835b1e6a) (w 0xe448b82e50d8a 0x230248bca390a8a 0x1b147368f991122 0x230648b85450072)) (q (w 0x230417286c51ff9 0x218421589170a8a 0x22a40ed8e810aae 0x2732215cebb1792) (w 0x189c460c6a7094a 0x197c5a6886d172e 0x28a4510855703b6 0x10ac5048a1b0072))))))) (q (q (q (q (q (q (w 0x18ac3168c368857 0x2dc4353859b027a 0xb0209ec4f9094a 0x395a0aec15f02ba) (w 0x4f44e2415f8072 0x2e1c3628ca1113e 0x2d34436886f172e 0x4f632f84af0a1a)) (q (w 0x242c37786250241 0x140c4a6835b05ca 0x37cc3628ea5138a 0x1514291842d192a) (w 0x21840ed813d0cbe 0x2812090c15f0856 0x22a451c81210d8a 0x1acc37741219d76))) (q (q (w 0x168c2d087e2827b 0x57e500808d015a 0x57c07b8ca71961 0x14cc3f746b38142) (w 0x1f8e2628a01177a 0x11c415686d90975 0x9342c4865517f2 0xe2c377852314a6)) (q (w 0xd4404681230a8a 0xd9c6278d471582 0x1acc749438b8e26 0x192429184c10aae) (w 0x2564262846908e2 0xd442a286ef0e26 0x9540314861811a 0x245e1578d41016a)))) (q (q (q (w 0x2843df876701ed 0x1b644ba8c871c3e 0x1bbc43089170616 0x62c1a8808d0a8a) (w 0x21863898a2512b2 0x106c0d285b11419 0x10c15a84610842 0x4fc39f830b0c0e)) (q (w 0x1d445238975066e 0x13341b88e1f0772 0x1d545c387bf01f6 0x15842b288190ed6) (w 0x1e743d1879f0142 0x269c59a879b2002 0x1c4c512838b10c2 0x131449c88f9116e))) (q (q (w 0x256416e818b0186 0x2d9209fc98f137a 0x2d9a1c5c9f3177a 0x7a616d81c103d2) (w 0xc34283814f0215 0x1b64157414f816a 0x106e05a805f1986 0x1086141836b1931)) (q (w 0x15864fa8cb113cd 0x15962c380390b19 0x41722c3c6c913e9 0x141c832458d9f32) (w 0x218681483c68f37 0x32c405c8abb0212 0xbdc02389cb09d2 0x1be46ae86f48213))))) (q (q (q (q (w 0x1c940848a7d10d6 0x22ac476892d03c2 0x294651289b70ab2 0x2efc1998bf90559) (w 0x145c4d0810d06a2 0x294429a8a6998f2 0x1df43cd87150e12 0x3b5431886330ab2)) (q (w 0x29a2548c2f70c16 0x2aaa534c5350ab2 0x13a45088cb10172 0x2a4e18089cb1bfe) (w 0x272c05c84e90995 0x156437c83671576 0xd22567c8690fe2 0x2b3c569ca250e12))) (q (q (w 0x29442288cc2959f 0x29a40d281ab055a 0x1c2438a877d0c16 0x1e6c18086c91446) (w 0x1bb42614a51959e 0xf944ee8ccb0166 0x2a4452885b10d9a 0x1b742e986c91446)) (q (w 0x2b3c3cd83011032 0x272c2748e968987 0x1c24261896f19f6 0x1b742e986c91446) (w 0x1564262860b0f36 0x3ffc2dd44c38602 0x2afc535836714a3 0x3a545128a930fea)))) (q (q (q (w 0x33ec2e987091422 0x1e6c4e583010dba 0x2fac1a88d1e94d3 0x320c1b389a10b4e) (w 0x29f40844a918df2 0x28944db8a9110d6 0x29a43cd87090e2a 0x130c50c83010ab2)) (q (w 0x218408541098692 0x7dc0ff82cf1756 0x2cc2838d830dba 0x2782261c3011996) (w 0x1e6e5f189ff0a5e 0x21864eb852f13e9 0x2c420c3c535030d 0x29a62578507197e))) (q (q (w 0x37fa548d001131d 0x65a549c7d3157a 0x18dc6ba419794fa 0x30c2768cb08c6f) (w 0x4c2a683f2959f 0x2bce6f580e5097a 0x1ec0be84ab1c49 0x2c662808af315ef)) (q (w 0x2c7e2808cad14ed 0x1f441a87b5074d 0x12ac01d854d08e2 0x2ea2593cc7f07b2) (w 0x3b3c2c5883500fa 0x11c41f880290f6a 0x2cde7a080629657 0x2e6c05a8b2b1986)))))) (q (q (q (q (q (w 0x3840718b2709b2 0x1c5436b85ff163e 0x3d02593c5010e12 0x2c9c595cbad0dda) (w 0x17fc36b8b1f1632 0x2c9e2ae89f69633 0x1b5c58c8b2b090d 0x2f441d78e2e9633)) (q (w 0x25ec85c855d094a 0xdd40fd8bd91302 0x129431386a683f7 0x16dc50889c7141e) (w 0x21ac4368b5d172e 0x7ec2ae89ae9657 0x10d459586f50dee 0x14b424341fb9e3a))) (q (q (w 0x2c667258b18886b 0x26844cd88331339 0x2d6657b8dea9657 0x137426c817d15e5) (w 0x22f46158c1495e7 0x1eec54b87bf0f3e 0x140458c8a9a96cb 0x2e062ae89809633)) (q (w 0x5360a6816d0321 0x1d3402a84850479 0x1bd20b6c7cb0f9a 0x37aa3e6ca2b1936) (w 0x12ae58f84ab00f6 0x3af25c2c6011535 0xcf43734bab896e 0x2f8e46b82be9767)))) (q (q (q (w 0x30de4a48b551359 0x37a47548afd2029 0xdd44d74afd931a 0x1b344ea4c639302) (w 0x221c4f24c6593ea 0x27fc31789f8910f 0x233c5154c7393ea 0x23ce479898c919f)) (q (w 0x313e62788d71e7d 0xccc19681771a01 0x329e29787ee98f7 0x2bf2656c6cd13e9) (w 0x26ec4c68a2b05ba 0x168c73b4afd92ae 0xac40508afd0b42 0x141c27187190e26))) (q (q (w 0x420c36c885d0a02 0x2bf4155827895fb 0x3fd46724afd8db2 0x130405687fb116a) (w 0x168c0da806107e6 0x1c4c2d0852d0b3e 0x2f2a65cd0830a02 0xb7401f80c31586)) (q (w 0x27c44e78de90316 0x26ec4c68a2b1d52 0x25a5e5c95712e6 0x1cac05280c918ae) (w 0xcfc1ff87450eba 0x24f445f89451c1a 0x1cd400e8bfb1712 0x1d9c3cf8a7d170e))))) (q (q (q (q (w 0x158c435886f10e2 0xa19fc37515b6 0x30ec20780bb07a2 0x1f5c07d8e0d0852) (w 0xfc0c587670f3e 0x12bc19f8e188007 0x14fc280850709c6 0x141c45287fd0a7a)) (q (w 0x168440040bb96de 0x2dbc05d83d18b46 0x269c35982b28177 0x3ec3b18a57166a) (w 0x29a4452818b007e 0x25d4588895913a2 0x12bc05d89bd131e 0x32e45e5850709c6))) (q (q (w 0x138c283850115fa 0x2ee38c90830e26 0x2e6c05685a311cd 0x420c05d840f8b42) (w 0x13b419f46b38a5a 0x26044f2894b135e 0xbec25c433f9402 0x2b42d0859f14b6)) (q (w 0xcfc25e84bb0b46 0xc3416c8719095e 0x14f429986b3193a 0x14b484180bb0a7e) (w 0x1e7c0f282c4867f 0x1d8c43583bd01f6 0x13b40618ae70f76 0xdd475489f11586)))) (q (q (q (w 0x26342078a2b0316 0xcfc4ab89731376 0x2ec64e82d9061a 0x14b484187130e32) (w 0xfc0618ca88177 0x273c4f8818b159e 0x25cc4dd898d13fe 0x14cc2c3433f92ae)) (q (w 0x2ee38780ba881f 0xa92359d00b1599 0x3ac45f785651c52 0x2e241dc9011066e) (w 0xdd429682dd0316 0x21c439a886b0f3e 0x168454388b4854b 0xa947a448018b0a))) (q (q (w 0x16242c287130e32 0xa962ab8acd0e1e 0x20046278c69134d 0xb744f180451b76) (w 0x28ac4f989590a72 0x1c3c1858713054a 0x237c2fd87190176 0xfec09685d0854b)) (q (w 0xb1c096c8fb036e 0x22f4435879f14fa 0x1146dd8801189e 0x26b429c80c31356) (w 0xa944dd8943137a 0x2a6c271855711be 0x2ec387830b0e26 0x3702152c5fb0e32))))))))) (q (q (q (q (q (q (q (q (w 0x21ac3cf8a7d025a 0x26442b180c31602 0x4b64a189bd135a 0xb1e56d8b611669) (w 0x402c56d45399c36 0x14e445ac9971003 0x3dec4d345399e92 0x28ac4f9895911bf)) (q (w 0x1c64022812d0a72 0x138c18587130e1e 0x4b605d85fb1536 0x14e65158ea90d65) (w 0x57c5008c750981 0x14e4299880102bf 0x299440a46b38a5a 0x27c429989e51f92))) (q (q (w 0x29943e348158a5a 0x255c299894b1f92 0x29941e847c78a5a 0x1acc4dd8533135e) (w 0x1146dd88150f8e 0x1ace185852d1ff2 0x4b435982770f35 0x2ec3878713054a)) (q (w 0x3552096c5fb0e32 0xa963fe8fd7192a 0x4162359c6c91319 0x3a22096c713025a) (w 0x17ec54d812d0a0e 0x3a22096c0bb0e26 0x2a6c389812d0a02 0x133a05dc5fb0176)))) (q (q (q (w 0x4b64f88e071516 0x21ac53e86c90ac1 0x158437c88ee8ac3 0x17445de83fb025a) (w 0x2e41d38e491c52 0x36dc1b3817b1c76 0x1c6472281d51556 0x1c4c38784e30a5a)) (q (w 0x1142fd8aff0a02 0x2ec17b90831af2 0xb4c0ec89268ac3 0x2bfc2808d7901ce) (w 0x420c2b0885d0bf6 0x21740e980bb05ee 0x2ec17b90830ac2 0x3e2c7648aba8177))) (q (q (w 0x26ec29c898c83a7 0x86638982188a73 0x3f22b0c18b127d 0x1d9c6c787c79cf2) (w 0x1ff601f8597101e 0x4b47568d891c35 0xfec69483df177a 0x2e468886b50ba2)) (q (w 0xd9c2cf85a1040e 0x1c3c72281d51556 0x14042fd84e30e26 0x8646bc8045193a) (w 0x30dc5708acc825b 0xf7e4f989ad12fe 0x202c54b86c91da5 0x35c42b046b58e32))))) (q (q (q (q (w 0x4ac22344f789ee 0xa941ba83d10b3e 0x2b9c27b8c631c02 0x30c4c142a5917a) (w 0x111e36484cb129a 0xa9443584f794fa 0x86415086b50b2e 0x140409683df008a)) (q (w 0x1c4c64e84e31af2 0x17ec38c80bb0e1e 0x14e629c8956854b 0xf7c29c82a51d59) (w 0x1c4c38780bb0e32 0x32742808d7909c6 0x57c46f42a5825a 0x158c4de898f12b2))) (q (q (w 0x14347008e190aae 0x1c641528bbd1d52 0x327428087130e1e 0x1142fd82190542) (w 0x27fa096c12d1af2 0x178a0afca2b0aba 0x4b474442198676 0x359c5b7412d8e26)) (q (w 0xa9602e85528543 0x12fc25e8d1d08de 0xa8600880ad0542 0xf7e467803918e5) (w 0x352c2b0c46f0aa5 0x141c0a78a3f1cce 0x1ad62b58ad88bc7 0x199440ac5df121d)))) (q (q (q (w 0x10a42da8adc91bf 0x1e143eb8b9716ae 0x62c2ce880f1022 0xa3c2ef84a5007e) (w 0x22e654988b891df 0x1b4a493cc1110dd 0x260252dc68709f2 0x158c2ac898f0072)) (q (w 0x247401c893894d3 0x2a4e1818ff6950f 0xccc5df861b1cb5 0x2b0e69f823f0d2a) (w 0x27fa570c2451c7d 0x5c41e34afd8d92 0x5c61868b771832 0x41c085871501b1))) (q (q (w 0xc340a780b30bc6 0xd9c7ff40d98a02 0x2a5c37c8eb48217 0x292c2dd43c78f76) (w 0x14e629c89f09497 0x2b42d085a30ff5 0xd561aa84be9797 0x14e42808bcb0b42)) (q (w 0x169c15087fa9823 0x3eea150c5011a7e 0x155c3d08e2514d6 0x26340e08da718aa) (w 0x2e6a61bc9730bb6 0x318e25f8c5588de 0x169415087fb015a 0x282c5378c370b4e)))))) (q (q (q (q (q (w 0xa8629c8a150a02 0x20ca3fdc4910769 0x1c72537c4071baa 0x2f2c25e4c37970a) (w 0x3a2461b82a11822 0x2f2e185812c8543 0x24aa608c4e91f01 0x304472047f78fee)) (q (w 0x3400784e311ce 0x2c3fb492b8016 0x5ba3fbc00f001a 0x239c608cfe50046) (w 0x3400783c10a0e 0x180483948e78016 0x239e1e0850711ce 0x365c7f28801004d))) (q (q (w 0x23fc3878e4d0fee 0xf046938e4111ce 0xf06005800d001e 0x34623fbc5590fdd) (w 0x3c005800d1a4e 0x2c60848e7a03a 0x784473800f001a 0x2c7c9880911fe)) (q (w 0x126a404c00d001e 0x97a24dcd4f0fa6 0x30e435786a70e86 0x20ec37e8c7d047a) (w 0x2c0c3eb8a971022 0x158c2f484a50fa6 0x166c1428c8084bf 0x2e1c11e86af18fa)))) (q (q (q (w 0x2d14436886f172e 0x126c12f8c3b07d2 0x6401585630f72 0x239c720892b006a) (w 0x5c3d985e9094a 0x34005800f0782 0x365a00cc809007e 0x9ac2ac85ad0e22)) (q (w 0x202400c8e4d0072 0x5c3d988e71c82 0x34005800f0782 0x9c56788fe8033) (w 0x20ec17f831114fa 0x189c13586a70d26 0x120c01c865b0e22 0x1eac2ff86990ba2))) (q (q (w 0x30f43d985e90032 0x239c720803b0046 0x3c1e08017094a 0x335200cc00d0016) (w 0x29f4407859510f2 0xe413585591bfe 0x12944738e411256 0xf0400b80191b32)) (q (w 0x8e006800b001e 0x8c7268665121d 0x5c00c8d990bbe 0x34005800f0782) (w 0x2e7c088e71c82 0x36670856b125d 0x1bba007c1c11659 0x2c259401794a6))))) (q (q (q (q (w 0x131c1ea84368033 0x3d1a011c56b02ca 0x2f744eb40278cba 0x271431389c88057) (w 0x361c0fc8046806b 0x167201dcdf702e2 0x25e20b2c18b09f6 0x2a5c67941f985ee)) (q (w 0x97e406880b0efa 0x157412f8c2d1351 0x26f438989b71286 0x97e1a887150e12) (w 0x15143da8d51090d 0x245c75981f884d7 0x2d423883d114a6 0xd446438df3015a))) (q (q (w 0x1ed438a8709137a 0xf447be41f98a8a 0x106c42e8a53050b 0x26b42b181f90db2) (w 0x1ed4312857f04d6 0x26f438990550a8a 0xa120fcc7150e12 0xabc48b80ad0c92)) (q (w 0x18940fc830b1632 0x1c4c82a85450f6a 0x351a0fcc3510e2a 0x4bc03c81770456) (w 0x2b405a86490bea 0x3ac47a082af122e 0x351a135c3510616 0x35f405a82859c26)))) (q (q (q (w 0xd4415682af10ba 0x294c2e48eb28783 0x1c244de855d0e26 0x169c0da43d18e2a) (w 0x1745dc80b5047e 0x29ec1e8441b80be 0xbdc36c89790836 0x1ed4135857f0782)) (q (w 0x7e44d7825f0a5a 0x7e638a871320aa 0x7e41868cc91f61 0x7e638a83511362) (w 0x351c1998395025d 0x1694115425f86a2 0x3b3c6be8c0904d7 0x29c12f82490336))) (q (q (w 0x2bc1568cc904ee 0x97e1a8830d055e 0x2a142c3510509 0xf0603b807500e6) (w 0x4bc5df83a9065d 0xf4403c826a87a3 0x92438a870904be 0x2bc142819b0782)) (q (w 0x29c1568cc904ee 0x97e1a8830d055e 0x9ae02e81531a39 0x347213bc5450119) (w 0x66c124826b016e 0x101c55b426b8ee2 0x42c458681fb1b72 0x27443138b7a83f7))))))) (q (q (q (q (q (q (w 0x37bc0fd8a2513e6 0x38948588bbd0db6 0x2fbc0fc83e10b42 0xab41e082f707a2) (w 0x3fe41108249043e 0x34841358bad0a9e 0x97c1a8852d04ee 0x7ee38987090e2a)) (q (w 0xa1436c8d531be5 0x18402e824d122e 0x9ae0fd87b506a2 0x12ec25e84710d29) (w 0xf4619986d90783 0x271a20dcdab0b71 0x120e4a78a1100de 0x2d74241841b0f21))) (q (q (w 0x3eb478c886b1016 0x2dec4e8441b9e3a 0x289450f8a1713e6 0x32ec2d081b70836) (w 0x138c1d480891d9e 0x121c6f985570b12 0x192423484710a46 0xf4415789171a76)) (q (w 0x351c199836702ee 0x1c2438a825f06a2 0x7ec3da86250e26 0x81a1e8c1f904d6) (w 0x35f4324822b04e6 0xab448b80450336 0x97c1a886d90daa 0x1fe389871500fe)))) (q (q (q (w 0x12ea0cdcd2d14a5 0x66c32a841b88e2 0xf4403f87b50e26 0x1fe13581fb0f6a) (w 0x9540cdc19d0369 0x2764499898484d7 0x17456143d193d2 0xc2c1358f1500be)) (q (w 0x1fc0fd87b506a2 0x253c1e88a168937 0x41bc499908e87a3 0x2f54332800c8967) (w 0x12cc4ea89dd12fa 0x280465389588967 0x3a14259898f13c6 0x27ca1e8c3d1177a))) (q (q (w 0x2d3a259c9ed18a6 0x27d42e4c86f170e 0x19946bd86fd13ae 0x27742e48cc68d27) (w 0x12cc7c6869313f6 0x186c19944b3977a 0xabc05b90751772 0x7ec3da807f0936)) (q (w 0x1fe389825f06a2 0x254c3e78ce30819 0x45c1ea818b0ee6 0x145c28a859708f6) (w 0x34e42978b4f0d12 0x25f471f8962816f 0x27745ea89d91c3e 0x132c05c80b7128e))))) (q (q (q (q (w 0x1df45c38735098e 0x21a4437887114fa 0x3d8a05bccc710d6 0x38fc15682af1afa) (w 0x24cc4c082f7059a 0x2dc4a589d513ee 0x1fba08bce85062a 0x25444c381fb89da)) (q (w 0x2fd470f894c881b 0x11ec28b896688f7 0x21a4438877d0e6a 0x7ec4c4447b9b16) (w 0x188c206847b12a6 0x14b41d4807d0896 0x12f463d810d024a 0x18412a824903be))) (q (q (w 0x347418582f70db2 0x440568b6f055e 0x24cc4c041fb8026 0x3a1405b894b13aa) (w 0xabc08b8cba816f 0xc540fd80b705ee 0x347205bcbbd0122 0xd44560809b07ea)) (q (w 0x30d208bc07f0022 0x29946aa8fd70c3a 0x1c2438a808d04ee 0x23603f80130022) (w 0x263c25e852d0fdd 0x2b415782f70db2 0x25645068e5109da 0x7e408b8367016e)))) (q (q (q (w 0x1c4c38a825f06a2 0x1c240468bbd00fe 0x7ee17b82ae816f 0xc2c4f58bf512c9) (w 0x274c05682af0b3e 0x27a408b89e706ce 0x2dc4f689ad13e6 0x1c4c384871506a2)) (q (w 0x2746ac40b780fe 0x35f41d4833300fa 0x140458c83a51ef2 0x1c541a880ad16de) (w 0x45c03f808d0e12 0x1742a8805a813b 0x441a88d1d00c2 0x1ed213bc08d00fe))) (q (q (w 0xc56030824d0aa2 0xc547de859f20d9 0x9dc83a80ab0666 0x4412f8351013a) (w 0x27605b807f011a 0xccc7de805d0629 0x33cc51240b786a2 0x16fc2dd86a118ca)) (q (w 0x29f43be8a6b10d6 0x12cc26387f10fea 0x1f140db849707f6 0x274c1e890af1506) (w 0x16cc5de85851d0a 0x25341f58944874b 0x165c2e3818b0962 0x21bc3f68b870b2a)))))) (q (q (q (q (q (w 0x31921e8c6f910d6 0x2c421e8c3d10aba 0x138c1e88a0d0d9a 0x411415681f71536) (w 0xe9426282f71506 0x119c23685b30c3e 0x14b4199831500c6 0x2dc0558a530f6a)) (q (w 0x28404c801120ea 0x7e408b836704ee 0x1c4c03f808d013a 0x7de1a8825f0e12) (w 0x1ec5f7892301bd 0x187c1d281f70752 0x1ed4296846708da 0x2dc18a806314a6))) (q (q (w 0x2ac04c8333177e 0x97c1a8827720ea 0x4438987090e2a 0x2742d9808d00fe) (w 0x26608b836703f2 0x12fa04ec07d0751 0x1b6403080ab87e6 0x26405682af1a3a)) (q (w 0xd4403f80110026 0x2667d28a2480ff 0x279c4d8902d1335 0x37e1cf8018816f) (w 0x1be208bc4eb0b2d 0x40320fbc6f504d2 0x160400c41f99c02 0xe44d7425f8b06)))) (q (q (q (w 0x2eb43da4277937a 0x331a18ac2f31fee 0x33821d2c56b1566 0x30621e8ccc71516) (w 0x3764383446d85ea 0x27d42f5896688f7 0x25342f5893c8937 0x261459a894e8963)) (q (w 0x62259c99d1366 0x14a2275c6850d06 0x11c4260411d823a 0xc0c1578e9100ae) (w 0x15ac5e988ba8aa3 0x27f44c589a313de 0x622c1ca2912aa 0x2cda03ac07700ea))) (q (q (w 0x1de1818a7506b2 0x111c4c1907f1335 0x1cc03a45bf8d92 0x1d60d785a100e7) (w 0xc0c15782ad015a 0xc0c2ff83c88b93 0x2cc15580451d76 0x27d21e4c5c90aa2)) (q (w 0x197c51045518d8a 0xd6c03a82ac8c3b 0x11c42398fd70792 0x1d6439830300ee) (w 0x27f21e4c50b09b5 0x187e51489ef001a 0x62341c07917f1 0xe2419646858712))))) (q (q (q (q (w 0x7e00f889e8d13 0x1a4e506855d13e9 0x254234cc2550369 0x22a350c9590cbe) (w 0x77465b414b8296 0xbdc6a1807902f6 0x25d45d189a68ee3 0x1e4650b89bd131e)) (q (w 0x1ca3d5c7cd1429 0x5923d9cd5f14ca 0x33dc16047b9894a 0x20f42ca47c58f72) (w 0xe6c1cc80188f9b 0x1f3e4358d708733 0xccc19681770751 0x1fb661c909c8753))) (q (q (w 0x2a0a3f7cf8f139d 0x15744f148098172 0x6243f6485d8e12 0x21b47178b97030a) (w 0x278c33288231ede 0x21744ca85c71356 0x2f8403f87150e12 0x27744df89d713b2)) (q (w 0x235448a889313aa 0x27123f6c1010a5a 0x41ac5068a07181a 0x21e66058dfe90e7) (w 0x4041c5852f1401 0x1ec03e83a68717 0x23fe68589bc91cf 0x12f2495ce01090d)))) (q (q (q (w 0x340a058c0b102aa 0x11bc25f492f8726 0x34fc15484bd1267 0x13742cf87fa94cb) (w 0x41d4659812f0a02 0xe1c00c809b028a 0xcb43448333070a 0xd141838d7d055e)) (q (w 0x29b45b344df89be 0x27603d809c8ff7 0x17543338fe90d4d 0x19f433f801894f7) (w 0x3f404980a28cfb 0x13b43f1409381f6 0x14743ac87b08147 0x38456b467f863a))) (q (q (w 0x15741b78f0d1af6 0x4044ea89d913c6 0x1cc389870913ba 0x167c2d285a713ae) (w 0x1c544d5807f132a 0x333c3dc47e39d12 0x5ac06287229567 0x100453c8725030a)) (q (w 0x1abc11e8823038e 0x171c2ef86651512 0x2e5c63c871313ba 0x21b44388b5d0efa) (w 0x157445e886b10d2 0x25f4705870913c6 0x1c544ca89ab0fc6 0x224c48a88d500fe)))))))) (q (q (q (q (q (q (w 0x4044ea89d908a2 0x3164df8e890b3e 0x1a9c31287ed1e99 0x217437a886d172e) (w 0x27644ea86650bbe 0x277438489e30202 0x171e38985c7137e 0x2e423f1c5ff1761)) (q (w 0x171a3f6cd0b16fa 0x4002062c0c50b3e 0x2e46c445c78ab2 0x314744485d8ac6) (w 0x224e2ae90ac818b 0x166a46acb7d1699 0x2a263dc818b0a1e 0x32da24ac4950ac9))) (q (q (w 0x2f7c4ef4ac386ce 0x362c5be8c2695af 0x265403f8e88966f 0x3144ed865f1722) (w 0x2b5e56b89ab13be 0x1a9a5a7c5f71a15 0x26fc7d78b6f8bd2 0x276c32f89d70056)) (q (w 0x21b45cb89df018a 0x42144ef402b95ae 0x2772015c02b13c6 0x3a244ef802b0e26) (w 0x2bc17a82ae8057 0x18b41088614815f 0x277e516802a818b 0x3a2436387131411)))) (q (q (q (w 0x320a363c9df0d9a 0x281a56bc9b71716 0x1b1e4ef86cd0d8e 0x1fb234bc6971351) (w 0x2d7c5b347ed8bee 0x2d4c5ad8c049717 0x21ca5adc0c305c2 0x21ce080869310c2)) (q (w 0x1e1c2ae852f124d 0x249e4938c829763 0x25325e9c59f188d 0x2d3c3dc89690fc6) (w 0x21b44378b97170e 0x21cc6218bd30dee 0x28344d886c70d3a 0x1b34744807f210a))) (q (q (w 0x240c3564bd593be 0x21b43bd8b97063a 0x29e437b810d10d2 0x159c2b48bd30a4a) (w 0x238444f869d0aae 0x1fc621899b1242 0x1b1c4ef86cd1362 0x1a7c5a749039d12)) (q (w 0x25a476f8b3d05b6 0xec3f185d31306 0x166c0c5894d1bee 0x21c45cb8b870e6a) (w 0x240c641886d10de 0x2f5429685370a76 0x13cc4398bb113ea 0x310c4cd869d094a))))) (q (q (q (q (w 0x28344d88e8900fe 0x1b1c4ef86cd210a 0x338a01dce890e2a 0x331c4378b8710c2) (w 0x1b1c01d89d30a1a 0x3a2403f8bdf1886 0x1cb2279c9df0d9a 0x1dcc3ba872b041a)) (q (w 0xc7418d8c570232 0x3abc33685928233 0x29e408c83390762 0x1cd41ff859b030a) (w 0x29f43bd8b97170e 0x21bc43885370a76 0x249c435886910da 0x227c75284a515ce))) (q (q (w 0x2a344cd892111c2 0x1b1c01d89d309ce 0x1fc5ef8c431362 0x3a244ef86cd09e6) (w 0xec3848a0c8077 0x27144ef8e890d9a 0xee5e489df0d9a 0x5862cb81610b29)) (q (w 0x2aca106cb870f71 0x1ee21d8c18b05ba 0x301c64c44e78e6e 0x387a279c36f0f0e) (w 0x20a439a8615062e 0x9c35188391086 0xc5e147818b0cba 0x2a0a29bc56b1905)))) (q (q (q (w 0x25a229dccb71a6e 0x18bc4b445938d92 0x51414246a392da 0xd445ce83330136) (w 0x1cb610c8a468d8f 0x27e239bc30b055d 0x1dce4c389b51ae2 0xda3bacbad0075)) (q (w 0x27c039403781ba 0x26bc1b78998813f 0x256454889bc81bb 0x37ac25f4861934e) (w 0x136426e8af302fa 0x240e257803a90e7 0x274e2038cc515d9 0x25924efc4fb1281))) (q (q (w 0x2a464f689490b5a 0x2f3a559c4311a0d 0x1a3400c4af38aba 0x1ee44e7468b8d16) (w 0x2ec651189bb12ae 0x2d4a597c665165d 0x40ca5e4c59b0b5e 0x362c21688691052)) (q (w 0x121c67a89ad1e6e 0x31144da89b70a8a 0x1c543898039137a 0x189c5b74bd3811a) (w 0x12944368b971362 0x2e6c4d689a91b16 0x26f46228bd30972 0x1c4c01c89b7136a)))))) (q (q (q (q (w 0x2dbe04687150a8a 0x16c42f4831d1325 0x1dec435881b0c4e 0x2f044c44bd390d2) (w 0x1dec05b8bd31342 0x2c425e9cf1110d2 0x313c2718bd310c2 0xb1c4c34bd38072)) (q (w 0x287c4cf89eb12a2 0xcdc15881a517a6 0x1c4c6a882d10dde 0x4341f28b6f095e) (w 0x39cc2838d110db2 0x1c5401c88e70aae 0x148c5cd87790aca 0x23425c8c87192a))) (q (q (w 0x29bc6dc44b98a8a 0x1b6c8588a4d156e 0x81429d8b0f0132 0x110403981a10b46) (w 0x1bac1558fd71e9a 0x2dbc38a87130072 0x3cdc36c86d5090e 0x1142a2808d19ea)) (q (w 0x26625c8df30a0e 0x195412a86d91a79 0x1bbc67a8f3708d2 0x37cc04685450132) (w 0x285a046c7130972 0x148a04cc9d116f6 0x2ee47a644698912 0x168c03944b980be)))) (q (q (q (w 0x23401d453b8b42 0x25d460089d0811b 0xc4467d4655937a 0x29a44bf46db8a0e) (w 0x174627585d094d3 0x168429187791a52 0x2c741e28e44956f 0x246e48d853a878b)) (q (w 0x1b244f38ea50b7d 0x12942f48bb48b7f 0x273c4c689a50cbe 0x16fc50e8a0b1446) (w 0xf1448d83451d8a 0x2f2c1858ed50e3a 0x2e3c2718501008a 0x23401c85ff0db6))) (q (w 0xd5c49545bf8076 0x140454d8c370052 0xfec71243578072 0xd5c74d492b8aae) (w 0x16fc01c86510076 0x158c6e94b6f811a 0x17a7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,21142057230348457923022747075696958925922626701255899061731332),(2,1049465171914481850),(3,41875550170472524820356493500469641281),(4,1035932928931324066),(5,136903023509662),(6,4685968440714922221590),(7,38387453520365542636445737),(11,1139539913106489500),(12,13825851550),(14,1261091464453488645),(15,195720318353413),(16,118488824206697214043758598),(17,17377114304397155384994743370734757860141452522148067866181638),(18,1080969476504428716),(19,111225344855154132972478505),(20,129758010237125),(21,14228062292),(26,128650444644424),(27,873798943896756375),(28,2089179),(29,212),(30,99136972084698533870510148),(32,145138219417609),(33,145140367032329),(34,1245321),(35,1376393),(42,15089778950057228369924),(43,15906611389),(44,14462751801482010001480),(45,1139531665695416468),(49,13691617436),(53,14942214005766452543494),(54,3023169),(55,106389641513634774116737049),(56,1058450378587398298),(57,13020446866),(58,1139541013356355753),(59,117111680147625),(63,16980582587),(68,12617973923),(69,88521290514584),(70,139104932937947),(71,16107839694),(73,5679758058523620585362372922908680),(75,1896029738250698771),(76,76775275615318541691871319),(78,1144028117692047542),(79,873787398487720084),(81,628939431063284681300123246617),(82,1243039678521868309),(85,972894631192182932),(87,103366375219353),(88,972894630185246873),(91,529896372116492793978941063256),(93,136905372786781),(95,11437553313642614874137),(98,13355951676603928895533),(102,10256632915856673923090),(103,10256777044239291965461),(104,873787398823288983),(105,873798943896707223),(108,1121514519010680968),(110,8043645209528924586047),(111,1148531167496429742),(114,819742003801809042),(115,963857191877664914),(116,963870386419859607),(117,117659959255191),(128,136904634491092),(132,616566681865493697950359707735),(133,136901479096359),(139,12987052815129657401376),(140,17176075232764658855783719550024772785043564620736705826177028),(142,990912328102043805),(144,614090803668788126025115467897),(147,986394981894971547),(150,136905372786872),(157,435580206647277824011133123123935522635780),(158,1139543212916703420),(159,42208120932361138174425873673544728663),(160,115461049885357061880930398),(165,101165875576984),(166,105565801160859),(167,1121513415740956808),(173,29231214808626033813761762493379106538569716686866),(174,1396146674501689375),(175,1144052858447954015),(176,479136349876896128801687073510680728485892),(178,12986922203042607013913),(180,1927017100693637863179502787624964),(181,1072084487135500449676905406486),(182,33618161683530439779935596736722432317171003604996),(183,75263528436841001277137032),(184,9187446928192639803528),(185,122608432717980),(195,12986931216290182045721),(198,193137990638882247014594314246),(199,1342104578082299938),(200,105563922088092),(203,15532622428658716827673),(204,94569275646117),(205,11544101029),(212,264949695960984680731255267350),(214,188180185631299740482142339076),(218,94569275629730),(226,267897727131297790417200844082690896016707963490189316),(227,13208364209916567019555),(228,13208364209916567019567),(229,10846928735012546469922),(231,109417084915129651676692554),(233,5050864751123136243076056902467730),(235,1148518522038804630),(237,16643924073),(238,1035923583082487970),(239,918837139931873428),(244,272378244514415684236087730212),(248,6491103965106261146749767719919624),(251,210015244501039),(252,8080633282069242790060),(253,136901815623828),(254,128105722486932),(262,15827815372583122509849),(267,70730351788226114873680031),(268,118779765975004035110010884),(270,1085496716369977517),(273,1148521271623278765),(275,9372081028500267327595),(276,589330793994077818007768629410),(286,13577312605488242360365),(287,112162736734356),(288,959370087072301209),(289,11806407135271382786080),(290,127008022913175),(296,1144046254197366884),(299,1121526613773295805),(301,7896062248093343768728),(303,140202699579566),(304,129205636620437),(306,7890624882221308542132586534797318),(309,15906177189),(312,4868370110340477774517897425830024),(315,105561572720704),(316,127005942415508),(317,837753097937174561),(318,18481945347266432365480546561655249799253338523829283850338308),(322,9335034388831546867858),(328,11215908654132681343016),(329,11216124826914795126824),(330,277322145214811609954594832390),(331,11216124835161333661736),(333,58337681405931764070031520),(335,58337681405931763935813792),(336,628949711471060333078961651836),(337,1080961229026295973),(338,1135028616763637933),(349,136355080093915),(350,792301272253495174285400211479),(355,4685864843627895119897),(381,70730351792736861527957666),(394,9335115467919631769769),(395,18777536205649735363875465815851868185),(399,475423985896274857265220370458),(408,13208922725547043045482),(415,41875103962414818029478133895703232568),(416,307032101584110996091390001156),(419,1067459227311104173),(420,16913399920),(423,106115422937245),(425,77077876491556762013655195),(426,995414279200456852),(427,623997044139952278536382292137),(428,13691789501),(430,139101912703165),(434,1135019818925662394),(440,96718234826095758131191840),(441,111225640025578958186094633),(447,118479416146543790858043398),(448,14093884491595489140783),(449,117572721930475793989894150),(453,42208039755679491655242749079133528137),(455,113262651236535),(456,15436030057),(460,140201558532283),(464,8560081978854747717768),(465,1144019871287689398),(466,4685882870672667492414),(468,76773873942032803559751850),(469,115461049885357058189426750),(472,279802256865864481424481378329),(474,69521425968616984666357912),(480,8744747601617900372123),(482,70126220802706441380372616),(483,1445795135006425150),(484,9150584977888942162070),(487,131956831748201),(488,4685882870672667426838),(489,1459212463790161989),(491,1896056129751384131),(493,119860593516741),(495,1135035757414424666),(502,1720444883825385534),(503,446504301243718766543898334137896784691204),(505,13691822274),(506,104466155413652),(507,108207716346633462725738560),(508,13208377722364716572713),(511,12617996333166656823363),(516,13208364209916567281731),(517,1720444883825385559),(518,579410950118638065931665465409),(519,14630756445),(522,1117013668229980229),(523,108208159050418552149180486),(524,126458200121538),(525,1067474072463122637),(527,954852741670437013),(528,11806208973588639588377),(530,1677910021),(533,9150666053128334041270),(538,1121514519011033181),(546,8855473100950074122326),(547,103369872876509493860171863),(550,15436030054),(554,1148521271623344298),(557,1585318751787130912),(559,13577312605488242335813),(560,1585326998124339232),(561,128452353245149422426865732),(564,1080984871546527946),(566,118210252169369),(573,631421359829732681397136998572),(574,14094897809207826440224),(577,871582331692271468410621853761),(579,1121517267924459716),(580,16107954385),(583,792339660444858253688380522544),(585,16644571200),(586,131406606549150),(589,981877085327663194),(591,12987070829527898366025),(592,99136086627472196728594502),(595,12396716465226540220488),(597,5050889508714959224075677533929621),(598,16107839692),(600,756688307866116120),(601,767592344675951105515920867415),(604,1139542662825345181),(609,1121513417485918361),(616,623979814437963784836619214942),(618,14228324441),(623,75264303209105344922189976),(626,10201571352),(627,279807093712962675748760846361),(629,132507192058014),(633,38386752372952306028978201),(634,136353804877913),(635,127246157813898420060618839),(638,4464580491882179076121),(655,13208832629358260445242),(656,8670974137770540777659),(667,14093884479500391555131),(668,76776087668417987796467836),(669,1892498),(675,34155364430348514710855705),(680,14630723674),(682,594281948101736400370164080734),(688,1135028616763580572),(690,122609909481630),(694,1720444884026613839),(696,12618144951954360098889),(697,12618144951954359705625),(700,96722920871109212194504764),(702,631420149132809441467375648930),(703,1080969474960334912),(705,5152346123481363049529385952411736),(706,139652943790294),(707,14630756442),(708,139652943757487),(710,115461787800179096549769316),(713,11275313192),(716,4371425195095725532393666776781342634942791686),(726,34155881069794665024528409),(727,2892119),(735,1121524965579645097),(739,27506309415038692274659353),(740,1040448624864493737),(743,9408915964910835785887),(744,8892375605648435757214),(747,1148554809680781487),(750,38387859393793702656196664),(753,9298280527668624695432),(755,16644964457),(759,11275280489),(762,8744810636617775857818),(771,35901702239992659190927823656884683787388370075652),(782,9150665994297548857451),(783,628948501401533539093289041942),(795,117269973957727574904930308),(808,138554573168874),(809,33615797800456506078112534585438493007266933948420),(810,911200642787891809597032071272),(811,886441843404199827186375262278),(812,138554573168797),(829,2555858464789129534723152861593606),(830,132507192090782),(831,28413114401665662056882202),(832,12617969311017995788313),(833,128654337417375),(834,927847638929727662),(835,819747499278868537),(836,869298094726267039),(837,140203773485214),(839,1540279456911253535),(840,136350717059177),(841,139652607279199),(842,112161730027669),(843,105563317403681),(844,130303403532450),(845,9372026984762097524950),(847,6490997537323502481006968720310328),(848,9371999915327724838936),(849,1053934680170930216),(857,138550679740470),(858,38387564200845929960104009),(862,864793395251150911),(867,1139530565042913444),(877,1121523315103834265),(893,14093884489946221781051),(896,111225344864161332294328365),(909,9372026982006338330733),(912,13208377720715449131055),(913,14351864145614343290884),(914,14315015698961427202052),(915,14499438098204019703812),(916,1541621601013594069809542570573828),(917,14647012050793696116740),(918,12961514582983450690535880434965856260),(919,15089787958356128956422),(920,106115422945444),(921,4685954937063872380966),(922,3547457),(923,136901815509140),(924,314469112544483328403635109920),(925,1544786355409322016),(927,3252489),(928,117107921231941),(929,14499483139698522718212),(930,14610163604140780027908),(931,14794640053176776130566),(932,14942204997467551956996),(933,1932058535269662739),(934,14351918195407746891782),(935,1582216129875072045039775274549252),(936,14610172612439680614406),(937,1950081730946039843),(938,3514711),(939,279807698175922022659249332265),(940,3514715),(941,3547417),(942,3252501),(943,3186967),(944,3252503),(946,1139543212782231652),(947,3449113),(949,3514649),(950,3137851),(951,14351972229807048187922),(952,9187514477238241476767),(953,115461049831313866352484458),(954,16980353196),(955,2892123),(956,120960977551519),(957,3416379),(958,3416411),(959,12618608891993600540756),(960,3252519),(961,2548009),(962,3449129),(963,1720444882751332411),(965,3547433),(966,8855473088856519991360),(968,767599599632848366691696312446),(969,3219787),(973,138553096568925),(975,3449143),(978,3547447),(980,3383611),(981,115461787854225593565413470),(985,8670969634721742938274),(986,139104060407995),(988,12987016785231851560985),(994,2292140088245161831827152428015638),(995,693302035834394405780672684040),(996,1135043461243666541),(998,1661879945720954960),(999,1891581668591411255),(1000,1541621599501957116888347532460036),(1002,1558296054712688666),(1003,3449161),(1004,11437274092115052650518),(1005,3514697),(1007,9408681751889541669027),(1009,1121523315238051993),(1013,5172608730274814856774245351186568),(1014,38387564232361230203314217),(1015,2064456),(1017,1724930340235698198),(1019,27808651554922486483574809),(1021,11474370266987869167657),(1022,250478230253817648375336568125486260289561),(1024,572004985794387993),(1026,7084306412612870471737),(1028,136901479940119),(1033,12987016786332638437449),(1034,4685981961960171429961),(1036,3416421),(1037,3449189),(1038,9150269673678358126647),(1040,197370860912702),(1041,4685941425714630352969),(1044,3416427),(1045,3481963),(1049,13208440776058035019846),(1050,855785096552456355),(1054,3023201),(1055,37783101291024319775170601),(1058,11806208974138462511129),(1061,1589837195895308344),(1062,19647258443769187041361961),(1066,103915124465826),(1067,101166345371796),(1069,3416445),(1070,5571488715797311307838),(1072,5152207464524375785247668892794967),(1074,1724945184716423224),(1075,792356889630184769490227003451),(1081,76472528052456168988524696),(1082,136353804386393),(1083,8053252101),(1084,34155954856781406968406089),(1085,16644243545),(1087,968378385838825619),(1089,118761551593629),(1091,8043744286523381202967),(1094,119855156854877),(1096,83571004702809),(1097,38387342839917045445427232),(1098,9187518980837935972488),(1100,131957099831405),(1102,819738699427684393),(1104,31435871735624143573663766),(1105,569483248557709473859642834972),(1106,819747501359243321),(1107,579387977797812130688010534940),(1108,16107118704),(1110,10201538649),(1112,623994323245079793242580648048),(1114,64684394110170971496701977),(1116,34155954843267858098888729),(1117,1720444882952609847),(1118,14094177265709348806750),(1120,111230325530100529084858472),(1122,13355951675504417628234),(1124,115461271264297046370148446),(1127,1144052859521712237),(1129,14094177263506634293307),(1130,1661898089072255070),(1131,1144019870682701883),(1133,12986931216839401283609),(1135,572019281995948105),(1137,111230030895670031501205528),(1139,1144028117692047546),(1140,14094393464882962882622),(1141,122606352302232),(1143,2292167328669272353134623198617625),(1145,1135035761172521014),(1147,819747501359702073),(1149,103366625961301252495564825),(1151,7464555665716860119168250433577001),(1153,85),(1155,34156213151731934791540761),(1157,13872496536163998695449),(1159,4685968447862754435145),(1161,871582331840025592473989136472),(1163,8744716069821761413304),(1165,127007888736440),(1167,119861129543775),(1169,15436726471),(1171,38386863175029883291574331),(1173,1121514519010205767),(1175,1058448729051619482),(1177,995414279200546964),(1179,111225344855152482161532969),(1181,4868352778877179779426981237825672),(1257,31435871762646292033511462),(1263,837753099547910202),(1302,1736825),(1303,117655865163865),(1304,136355549855849),(1305,16644751449),(1306,9150575971239577952345),(1307,864791195288543289),(1308,12214804534),(1309,100063678832697),(1310,12885893184),(1311,136903896244377),(1312,1139541012148420756),(1313,1040440928081731734),(1314,972895730301067417),(1315,14462598659850004201478),(1316,1582191371073917402547305542893572),(1317,487301631484032697905494221091876817207300),(1318,5152326321277028057713864044576872),(1319,106115624296602),(1320,108208048189842559987408966),(1321,139104127639708),(1322,1860047126223708230),(1323,3383607),(1324,15121510078609214046209153087049875460),(1325,113645742415289237530812481),(1326,71939609518613187676946601),(1327,628938224572692002226102272070),(1328,11437445230550160171049),(1329,11437373172956122243097),(1330,972894630185492665),(1331,8117553784117240520858),(1332,117659958763574),(1333,3481959),(1334,2941239),(1335,4685981958111746515017),(1336,130305752391836),(1337,13355951676603929239594),(1338,117110941876381),(1339,1121518367436087446),(1340,18776927656597554358921924727409786884),(1341,111234383782268798545731663),(1342,3449175),(1343,3383655),(1344,99135754527527126730047496),(1345,136901479940246),(1346,1558366973414039626),(1347,8456454161),(1348,7139687982440575868690553035563033),(1349,3137879),(1350,4685981949864469717065),(1351,13208364209916567216201),(1352,4868308193993707733433075358048321),(1353,106115422855337),(1354,4464621031974131736617),(1355,3383679),(1356,279798931323641768027426439172),(1357,136904768684201),(1358,9187406393047214530718),(1359,118761684787223),(1360,911180090163266938586800857146),(1361,100616656699415),(1362,106115624263830),(1363,12987016786332369887264),(1364,210015244476478),(1365,1040432681274646678),(1366,13208377724013984276553),(1367,1121523864994226360),(1368,732894659248600801855731433497),(1369,17780270328602092265278209970992627716),(1370,990910679573176515),(1371,596757225156477615376432709798),(1372,3481897),(1373,136901949841558),(1374,3383639),(1375,572013783363952702),(1376,139100973129882),(1377,136901479940159),(1378,1860056470998671439),(1379,11437553318590484504614),(1380,13909137799641668452384),(1381,3449209),(1382,1720444882952658999),(1383,1540281106178695193),(1384,13208440772759499882534),(1385,136905304817776),(1386,139104396091548),(1387,4868253712239013754598837222596633),(1388,38387564200847579227545673),(1389,1720444882482896951),(1390,13577312605488175194160),(1391,4169459615997910245449),(1392,127008022913193),(1393,194072326029406),(1394,12138421522945456922697),(1395,210015244443710),(1396,1148521271623344282),(1397,869297544769233046),(1398,12618036868861905264713),(1399,13208440776058035019814),(1400,14094456518567757906007),(1401,1720444883825385563),(1402,101167350997015),(1403,75264118741675603613966487),(1404,4464440851153048338457),(1405,93700606277005850618298406),(1406,138553095659610),(1407,136904768684215),(1408,1720444882482847799),(1409,3481929),(1410,828762948092846230),(1411,4685954937063872184382),(1412,968391031162069145),(1413,139101174431892),(1414,15436415081),(1415,16107503721),(1416,9372067505057135509588),(1417,693273021061321334668216442900),(1418,139646433304617),(1419,1148540514955976878),(1420,1139547609352544425),(1421,869299193969500329),(1422,70126220762173494508462216),(1423,9187514494833447706774),(1424,57491281268285738268900803298793144324),(1425,76776124462826394127548574),(1426,896368328881499156793367478314),(1427,1035947769586303071),(1428,1582216135617543538238702254866436),(1429,108207716328594869120974906),(1430,4685968424769855873062),(1431,38387564200831634161197094),(1432,12986931216839937875993),(1433,14228570166),(1434,11437373174605591011353),(1435,38387564223372724122755113),(1436,13872496536165005205529),(1437,13208440772759567261734),(1438,13577312604388730675248),(1439,13577312605488510992457),(1440,136901815623844),(1441,210019539738718),(1442,210015244632151),(1443,13208440772759567261766),(1444,108207494967681377769422948),(1445,1139532766214004938),(1446,1720444884228071518),(1447,13577312605486161862697),(1448,111225344864161882050142249),(1449,12617996333166656675865),(1450,12986931216839938154521),(1451,732894659248564768110910160904),(1452,5050889508714959215060229928706197),(1453,314465182982266336189729808409),(1454,3449191),(1455,3137895),(1456,3137847),(1457,1139543212782231701),(1458,53340324183239657943196312268735709239),(1459,13208364209916567019561),(1460,128656686538949),(1461,1076489516310028442),(1462,74961259993876903864107172),(1463,75264487762128768723132540),(1464,12987052825575152123977),(1465,83569595129889),(1466,7969952807728964640904),(1467,9187446923243293974664),(1468,76776087826070366389469367),(1469,4169450608248899690569),(1470,3137905),(1471,38387564232380474274275401),(1472,981884782848499766),(1473,1540314091997560919),(1474,136905372663977),(1475,3514721),(1476,11437553330685716389913),(1477,14130701413602044600361),(1478,33249297426092078463115334),(1479,136904701575337),(1480,1720444884026400827),(1481,99136086640991242619002948),(1482,12101573075742046625860),(1483,3481969),(1484,38387564218867476167639113),(1485,1121517267924459668),(1486,139100771614868),(1487,21103786545936685854403128440490344452),(1488,11437274092115052650534),(1489,11437445232199628939305),(1490,7822248241954135670930),(1491,13577366650333239763017),(1492,9371950397727291424942),(1493,65592084914384825035800735),(1494,139103053717676),(1495,1076488965346123938),(1496,106394770366069990874906716),(1497,14020088505352482988091),(1498,314470926191660845254394208311),(1499,1720444882482872351),(1500,131957302050973),(1501,1040435979809480854),(1502,139652608213087),(1503,103366643802266),(1504,11585127268431583174682),(1505,111225344864161881848815657),(1506,1121523313560445097),(1507,14056927951404959334480),(1508,28413003779757910224273433),(1509,136905372786857),(1510,9372062999807838183486),(1511,1720444883825385566),(1512,38387564223372725263777840),(1513,14094393464882962882647),(1515,1585388571178237984),(1516,8633941017688607113279),(1517,855787295844130979),(1520,16913170516),(1521,767599598230850711266051678246),(1522,12618144953603694714950),(1523,1396176911138742319),(1524,1067481766225600674),(1525,1139539911093215405),(1526,132507057873052),(1528,1724930340235640864),(1529,210019539738734),(1530,38387564218865824484016169),(1531,119861129764959),(1532,128654538793125),(1533,193520355442705),(1534,1477242807164534791),(1535,21103076649220553042591711637287256068),(1537,228706942304350),(1538,11437553315291949621270),(1539,3137857),(1540,1121499123834806441),(1542,38387564200847579495964745),(1543,571692156758394553084105021472792922603524),(1545,131957099675729),(1546,93698835407597418945372182),(1547,11806425149670160670745),(1548,968378385838825625),(1549,12986931216290182438985),(1550,64474697436509138918827340287623430148),(1551,999917878961954969),(1552,999917329071923353),(1553,693273021061361875311803965462),(1554,34156102471267492534231065),(1556,9187559539076192600217),(1557,1121514519010205719),(1558,12987016786332638322713),(1559,871582328814318178635382071320),(1560,475425196851569623211933753402),(1561,1724912746170376218),(1562,128657827389637),(1563,9372081033454244331689),(1564,13577312605488242532429),(1565,812120101089506725772176728089),(1567,6198790603742216781847),(1568,500914421684394363038656385310789378031620),(1569,864793391560163391),(1570,8855491103255029473344),(1571,1080992561953103972),(1572,3088699),(1573,10920940896786378424337),(1574,69823546725023656029962390),(1575,1144019870952112191),(1576,7010600518157178593430),(1578,9187446939738988650644),(1579,12617996333166656446483),(1580,1121515618521759768),(1581,1121517267924459541),(1582,12987079833428014211104),(1583,9150639029325103300719),(1584,12617996333166656397331),(1585,9187451444438664585364),(1586,14631469146),(1587,11806208975238779568153),(1589,96718751605150747711701017),(1590,38822297000145119375525636012678427770286321565702),(1591,954870333856481429),(1592,573076882578891669378264390303538512994329),(1593,1135035763588440154),(1595,1558297154224234522),(1596,1558297154224087069),(1597,76775607953990680858509482),(1599,13691838661),(1601,1720444882952659003),(1602,2810185),(1603,1139531116745236628),(1604,990910129816936596),(1605,12986931214639371100181),(1606,279805884750231566270775984150),(1607,2892097),(1608,2804197857371571363849),(1609,96718751334932021290401817),(1610,1663173),(1611,13208364209916566904867),(1612,11806208975237974138905),(1613,9372081028500267327591),(1615,1720444884227596335),(1616,1657386792662138897),(1617,15680241429891399876681),(1618,14094366441079263076446),(1621,1477237858288304145),(1622,14630469717),(1623,7870268199237872552337504540499990),(1624,1540281106246066198),(1625,100065961246871),(1626,1148544913002586302),(1627,136901949841574),(1630,104466155413658),(1632,990912328102273181),(1633,16980213949),(1635,1720444882751512638),(1636,117110606332057),(1637,136903493386393),(1638,14094132197271106232379),(1640,120960977592474),(1641,1585355585829437528),(1643,65289078637662383513960584),(1646,2695489),(1648,12618144953603694714902),(1649,12987016785233059700809),(1651,106115624296618),(1652,1810629),(1653,139101174268052),(1654,1139516821349032106),(1656,3800421132487614603289),(1657,115465181766875636000587867),(1658,1139531116543770772),(1660,1585314902892421152),(1661,1121523315305283753),(1662,1720444884228071486),(1664,9372022455321329320094),(1666,968391031027605652),(1668,108505261770028966407053353),(1670,1148536114761744543),(1671,1540281106246066246),(1672,117658147291287),(1673,574473698252265855907775398024),(1674,12987079835627641561168),(1675,833266547921559714),(1678,1121499672852316308),(1681,1080966176425451578),(1684,122610110750914),(1685,1720444884026613847),(1687,15906414786),(1688,995399983804268701),(1689,4868347821978718897564501338996792),(1690,767592345487454656394670039081),(1693,981901827359596693),(1695,13691756731),(1697,8486331036854419472534),(1698,13355951676603929239626),(1699,139100973129898),(1700,1144042955796766823),(1701,120960776315033),(1702,767595368392479715489584840816),(1703,15237582610421116428361),(1704,1941701),(1705,1671365),(1707,13577312605488510984265),(1709,911158025053409130018987515937),(1713,89464679944441726964629529),(1714,74960485185578815330648212),(1716,837759151493054619),(1717,103367843513966311968006217),(1718,1855534729429385248),(1720,1720444882751332407),(1721,11474739607242592477278),(1723,210015244632155),(1725,38387564200851427920691238),(1726,11476992165),(1727,1540297599121809430),(1728,92919739654292),(1729,117109331099801),(1730,96718677764131257345040425),(1731,118209782268057),(1733,1720444884228071511),(1734,12987079853769784754256),(1735,573066081850701901132260924682485511692296),(1736,1441187618913452049),(1737,140200686051494),(1738,9150409311109021220904),(1744,139101174423700),(1745,616563659809352239834249511062),(1749,131948442607717),(1750,11806479192865622122521),(1751,102265051635863),(1752,1080966173539803194),(1755,72846340749794557503545480),(1758,109417121795082815185731691),(1761,968380583385489559),(1762,74961296594593686068265022),(1763,15385093524711979917386),(1764,120960977461407),(1765,1148544913472209071),(1766,963877533245440151),(1767,1040449724174753967),(1768,13208332667674530603049),(1769,14094393464882962882654),(1771,860289794953273506),(1772,71939794188730202729169068),(1773,14093884489946221781047),(1774,986405430141468826),(1775,38387453524891684802379814),(1776,1540287703718486089),(1778,138552693194853),(1781,819742003801809045),(1783,594281947216220601948964634689),(1785,1139531116745236676),(1786,11437553318590484504598),(1787,136904768675993),(1788,130306423758996),(1789,130304745775252),(1790,13872496536164938293273),(1791,1540287703517159497),(1792,121510733455532),(1793,9335137999664885350570),(1796,9335034398176925941915),(1799,626468994619286449688080244892),(1800,139101912670395),(1802,14362288214),(1803,11584848045254686203946),(1804,14362320982),(1805,16913186902),(1806,103366442426531),(1807,11806425149670294888473),(1809,864791194214801465),(1810,1121518367436087494),(1811,8670969634171584471212),(1813,1085495615851700387),(1814,71939794188730202393526444),(1815,4685968442364458041376),(1816,72846488553457668425375913),(1817,1148548761762881719),(1818,9408807860376494784662),(1820,1067474072261640340),(1822,104465886994601),(1823,127005875314838),(1825,8523364145386782736542),(1826,127006345191593),(1827,6653254344319295698215084533416006),(1829,1139528917520294041),(1831,1143983582705688649),(1833,869298094726373530),(1834,1932095923094683680),(1835,17046683769),(1836,1040449724778561682),(1838,990909029164458135),(1839,9187446935889221238937),(1841,15436062822),(1842,1053964920901877919),(1843,118211795779737),(1844,846777896626626708),(1845,13208364209366677250121),(1846,120960709206169),(1847,1540297599121809478),(1848,72846451511316645086986391),(1850,2064505),(1859,14228103268),(1862,76776124715054914449670331),(1863,1144050659156230239),(1866,1080990361923018823),(1867,5152326321277028183776166408863832),(1868,986407080079843481),(1870,14130714902957698392089),(1871,13208440770560342220841),(1872,1144046261109653599),(1873,1035945570563047519),(1874,117656267817055),(1875,117656268021855),(1876,1144052858179518559),(1877,16107151472),(1879,30226023524740091458338844),(1880,136901815509155),(1882,17047683198),(1883,1144042963648503908),(1884,117110941909145),(1885,2064632),(1886,873803341943267476),(1887,102265185853589),(1888,106115490046116),(1889,115461049714214774791528542),(1890,17047715966),(1891,869295344672063636),(1893,792336636875754982466774286377),(1894,14094393462682865885246),(1896,579425458704555281634485403748),(1897,14094177263506634342494),(1898,138554573144173),(1900,103365435662484),(1901,139654889193573),(1902,2576175537016149485648604884705305),(1903,864783495015989297),(1905,9372062987717371166783),(1906,136351924920378),(1908,94909827262544455701856282),(1909,9298212981914779746415),(1911,112163139387540),(1912,67103500542403732950990997),(1913,8855473085557985108026),(1914,12349243429),(1916,14094276348199954276462),(1917,138550948175930),(1918,8707921659766834151599),(1919,100616321048724),(1920,819738703186133049),(1921,7896044216645155479575),(1922,100616656683156),(1923,14832402589),(1925,57732997076640522871013512),(1927,70729244816905070747426879),(1928,115461271264300344905031774),(1931,75263712913305982071062686),(1933,136902151209108),(1934,1080992568865448047),(1937,1053947874310463552),(1938,8633941019887630368831),(1939,122060489138370),(1940,9297996782744386895935),(1942,12214837302),(1943,122608030015637),(1944,500914421643819633058664543450474798514185),(1945,71334740911058234872725699),(1946,117110941900953),(1947,990912328102264981),(1948,1058464122952671383),(1949,8670942610373790417079),(1950,70730646814523104674308159),(1952,103366442459305),(1953,9408902456310104449197),(1954,13208904702350293532772),(1955,111225344864161881983033385),(1956,16912678936),(1957,106663500767381),(1958,139104060408012),(1959,8855301946572114747451),(1960,103371643899031515965349942),(1961,6288116494234704843226664334442552),(1962,1148544913002389679),(1964,103366375317668),(1965,7896044202903743242303),(1966,115461271246282647860666462),(1970,8486367067297953923135),(1971,106663500800151),(1973,115461049885357062149365854),(1974,864793391559934015),(1975,115461271246285942704291899),(1976,116560715620410),(1977,14228602938),(1978,8486367065097252626491),(1979,12483272762),(1980,136901479956628),(1981,4612077867333056913433),(1982,72544183289049821477699648),(1983,113811936993429),(1985,1080990368768327751),(1986,990912327766720661),(1988,8117553799512148492474),(1989,66499000716590270525923474),(1990,17047388286),(1991,1024072),(1992,15638159557),(1994,136902151209124),(1995,136903963353241),(1996,1144046262451822692),(1997,93700237387201062685179976),(1998,9371999958215456432232),(1999,75264229323048209081565344),(2000,1080992561953103944),(2001,16912957498),(2003,8855491114250145751124),(2005,8633932013241286017178),(2010,1139543212514050236),(2016,999919528095088794),(2017,8228243272802927886523),(2018,1117013668229980356),(2019,4685968450062046019646),(2020,8191345281054673428652),(2021,120410819035293),(2022,846779545894019226),(2023,1135024762163880007),(2025,8633932013240480686234),(2026,111230030895604057850593384),(2027,120960574849171),(2028,8634112156673470488634),(2029,756688308402659385),(2031,76473266012294959618195652),(2032,196819561537543),(2033,1058466322647072955),(2035,84630378686081858195890196),(2037,1441187619047669777),(2038,1445725305683058747),(2040,8154447286008555176105),(2041,6653284013773808877105283510632472),(2043,102816686645417),(2048,28413003779749664155688985),(2051,126456052408487),(2055,968380583385440407),(2059,93698835389605563578744891),(2063,767597786244073872459924201513),(2066,130857655902378),(2069,1544786355140821024),(2071,103366375350441),(2075,4868357730335917158780573848526912),(2076,767593555003750291345859493947),(2077,767595366990482119991082410043),(2079,7464521003397973985507378178359354),(2081,16913317990),(2082,1121525515268055208),(2085,886423103283045288725422334016),(2086,878301993499820183),(2087,873799494055248023),(2088,4058752127208505663561),(2092,16912924726),(2093,12885925952),(2094,14094456488886245638244),(2103,12214509622),(2104,767599597861852779397077336086),(2106,116558635663509),(2115,1080994218401947820),(2118,12986931214640378028063),(2122,982950687764291913615419686916),(2124,846820508001854151458145681496),(2125,12986904192492857720863),(2126,33615797800456007090266513786885581535891198885892),(2133,1143997876692066337),(2140,1080992565644075062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283450188df1389 0xd5c70d86c9140e 0xe42df86510076 0x1c721abcb6f011a) (w 0x2dbe28086dd061e 0x149a5eac4b7055d 0x12240478fc91efe 0x1cc03184411e66)) (q (w 0x2f547eb84c11f96 0x194468981b31c02 0x2bac778408f808a 0x3ccc7c581d30912) (w 0x12dc05680730882 0x6cc15780771c02 0x2a6c51f808f1682 0x2dbc32885bf0e3a))) (q (q (w 0x3ac401c808d0076 0x264512408f86ae 0xc2c0474099943e 0x243c5bf8a10811f) (w 0x3b5404c8f1d0fde 0x2f3c4958b468133 0x121c7f8800483a7 0x2f4c6528e1b0aae)) (q (w 0x1fbc59f8837152e 0xd241858ec51e3a 0x194404785d30052 0xec04680391daa) (w 0x14045c2408f8b7e 0x12263648eb686af 0x6242cd45279dd6 0x243e04786048ca3)))) (q (q (q (w 0x2eea495cb1916dd 0x2e9226bce5909ae 0x2b8465b887f03b2 0x21fc26b4aeb85ee) (w 0x135c0bf8e5e89af 0x141460f8a450826 0x14b462d44d78602 0x170c06a84dc96ff)) (q (w 0x36401d40d58a76 0x14ee2828b8f008e 0x27ec503810902dd 0x27b436d8a3f008e) (w 0x1be2084c03b0a76 0x36c58f453b90d2 0x1b742618604974b 0x42608485070602))) (q (q (w 0x5ba5e9c0b31dfd 0x18a0b7c04701b2 0x2f560d981ff029e 0x2f5415a86ed0691) (w 0x141c6a58a9b08de 0x4240b780b3061a 0x42628380b3097e 0xea5eac03913f5)) (q (w 0x6846a141098212 0x2f5475041a185a6 0xa125eac4c50ab2 0x2eb42a280ad0492) (w 0x20544e7428582a6 0x1ca40ac66513e2 0x264a43fc87f106a 0x2d6c4ab49df93be))))) (q (q (q (q (w 0x26944c689f112e6 0x15744a54bdd9456 0x2fbe2ae896697bf 0x253c4d9828f09e5) (w 0x28444ce89f712d6 0x259441f89ac9803 0x25fc4f889e9132e 0x257c1708978907f)) (q (w 0x26aa452c8a51286 0x2bb42594007800e 0x22943cf8a7d1ea6 0x2bb406189449817) (w 0x304684c8f510996 0x14cc3fbc4ed0fed 0x25144bd89a9183f 0x2d444d44c279386))) (q (q (w 0x62c4ab4b51967e 0x2c5c26c4c3d9376 0x25145ef8c2e962f 0x30be084895297bf) (w 0x314e37a8f6f1de5 0x255c4f884ef0d69 0x28ac50a89ff139e 0x237c4f246b59446)) (q (w 0x27ec50089f71386 0x166c2998c3c98b7 0x31a62ac84a519c6 0x27dc4e186651aad) (w 0x57c3d54c7593f6 0x31d663a8a008f57 0x31f64ff855913e1 0x23ba640cb7d167d)))) (q (q (q (w 0x2ac44d948ef85ce 0x25ac4a789c71422 0x39e00880e69563 0x4d2072c01101c9) (w 0x440974c9d8022 0x460088132994b 0x4ba09ac0130269 0x4c099412f8026)) (q (w 0x24604880728027 0x1ca04dc09b00e5 0x29c039412b8256 0x2a60548072814f) (w 0x1ca070c0e100e5 0x47c0394125824a 0x1ce0568072823f 0x3f4a056c5d50e41))) (q (q (w 0x13e45534133824a 0xaee48782ba8e43 0x2f8a1a9c17906a5 0x2004051490f856e) (w 0x2f262768bc88147 0x2ac25f1c4c51821 0x20545154ab1879e 0xcfe452833e902b)) (q (w 0x2b925b2c2b716c9 0x3f840e24ae589d2 0x30462528a22838b 0x197c2ae88d5167d) (w 0x168c7a548d58c52 0x15a45984ca78b42 0x158c61089969663 0xde45db4ca98aae)))))) (q (q (q (q (q (w 0x387c31c8b9e976f 0x3a7c81f86af030e 0x2d745cb8b870e6a 0x21ac436886f10e2) (w 0xeb444488cb0dea 0x19944ae85eb051e 0x41140464b9f9342 0x266c3848efa9973)) (q (w 0x11a265dc99b1dca 0x11a67a68fdf0886 0x40265fc55d18a5 0x147c4ce4cc5947e) (w 0x333c58c8f70999f 0x2d744d086651336 0x26643898cbf10d6 0x333e4ce89a7198a))) (q (q (w 0x1b7266ac7131df5 0x3a7c54c4cd98a0e 0x333c354895d0c72 0x61424e894114f2) (w 0x165c2ca818b0312 0x30e444489091196 0x26744d386650baa 0x102484a4cdb9322)) (q (w 0x265c54c87451962 0x325c58486390d5e 0x30c481f828f1d3e 0x24244658ccf12ba) (w 0x30e453e8f731112 0x264459583fb0baa 0x21bc5c38cdb0a6a 0x21ac5ae886d172e)))) (q (q (q (w 0x269c2ae86650dea 0x26844ce8f77134a 0x2c6428f4a999336 0x264454c8941173e) (w 0x3ddc4d28f731336 0x199437a886b16ba 0x269c2ae899d1342 0x147e7bb89a50e2a)) (q (w 0x1f8402a810f0e5d 0x102428a8517086e 0x1abc4cb849d0b22 0x3a7c58486390c4e) (w 0x2574618903f051e 0x30e41fd89df199e 0x2d743be8b971656 0x32fc435886910da))) (q (q (w 0x222448488cb1322 0x19944cd85d51ee6 0x269428f855d1342 0x1c544d3899d1eee) (w 0x2502204cf77134a 0x30c46628b19116a 0x1c544c8899d12ee 0x29bc4c9449d9ee6)) (q (w 0x32e228fc99d1336 0x127428f89971632 0x19944d284091332 0x3dcc4ce89a11eee) (w 0x10264cd8cd5134e 0x102224eccd51335 0x1cec6ff44099976 0x16bc6ff451f8ab2))))) (q (q (q (q (w 0x22d6299851e8e77 0x2d742678af515a1 0x26765e7886b14fa 0x303254cc0e1163d) (w 0x18da57ac52f0aba 0x4274358866d0e9a 0x2c262f484a514f2 0x35b2595c5692119)) (q (w 0x277c4cb818b1a9e 0x17fc36d892b1282 0x1294378869d0812 0x13a46a74b9f8ace) (w 0x376c4bb84d7132e 0x16b441b8941152e 0x159c20485e91542 0x2e7c4cd895d0cd6))) (q (q (w 0x265c02380d88cd7 0x10244ef84e90db6 0x5ba5cfc903132a 0x240c4ca8c0d8db6) (w 0x6045ba4c318812 0x30c41808ca90b36 0x102436d8507008e 0x108a618c903132a)) (q (w 0xf945c783fb1a46 0x265c28084871c4a 0x62c2cd85570ac6 0x2e1c5cf8c311282) (w 0x102441d88410fae 0x2654252869d0a5a 0x1b941a04c319206 0x62c39a88450486)))) (q (q (q (w 0xfba372c2e7051e 0x2cac2148b0902da 0x19b437288170fba 0x348c5508937007e) (w 0x222448488cb12ba 0x267a0b6c4a50d3a 0x2a5c6c583ef8b3e 0x265c2b1859b1016)) (q (w 0x62c0b685ff1256 0x1a74204894113be 0x265433584a50de2 0xeea0b6cc311206) (w 0x1bbc1bc8185066e 0x1cd438e899b1612 0x222448488cb102e 0x19ac1d686f10a5a))) (q (q (w 0x257449b8625051e 0x1b6c6918c31094a 0x1024481899502da 0x2c244cd416d8d3a) (w 0xeee44489091196 0x5b41dd8b9f1655 0x2654252866b1862 0x2d120b6c9931206)) (q (w 0xfba1ddc5630fe6 0x25dc78183bb0cbe 0x1a74495899713be 0x10242ff86db0de2) (w 0x17fc36d8045078a 0x240c4ca8409061e 0x2cda1ddc16d1322 0x10244cb83ef0c52))))))) (q (q (q (q (q (q (w 0x2e6c7c2848687df 0x14cc4cc852d07de 0x25744c98903132a 0x1c544d243bb8776) (w 0x5b60b689910776 0x26921ddc5f7126d 0xe44cc85330e12 0x19b62cf808c87df)) (q (w 0x14d4372c9a51332 0x1b923f9c4090a7e 0x1fcc0b6853d0a62 0x5b620483ef134e) (w 0x5b44d080bb0811 0xfbe2d3807282db 0x2a0c372c17b01cd 0x168403947f3859e))) (q (q (w 0x12fc4cfc5a3132b 0x36c43734aa18812 0x15642ca880d10b6 0x38045d68999134a) (w 0xabc158833704a6 0x265c271816d096a 0x4b44d084a50a02 0x2c2620482f71326)) (q (w 0x1fce17b81d90fe5 0x2c24595c99f0981 0x642550c4091542 0x53c5ba80d70796) (w 0x2cc6658047020e 0x35e17b86db0a0e 0x543f98c5507e5 0xabc1298b8f036a)))) (q (q (q (w 0x92083c2f70562 0x17fc7228b1d078a 0x41c28087f310aa 0x4b415782b104a6) (w 0xbdc06b80451542 0x41e204899f0812 0x387c33580030f7d 0x232c4c88c4f1002)) (q (w 0x129420485b31112 0x269c4bb82e10bee 0xc38a8fa28007 0x10244c9812d1342) (w 0x36c42734003820e 0x1c444d28991051e 0x5b42fb80030e12 0x264c09689a11282))) (q (q (w 0x2642001c40913be 0xe438889990fee 0x167c46443cb82da 0x34542b1880b152e) (w 0x14044cb83cb134e 0x5b4001895d171e 0x277c4a0810712ee 0x264c09689a1094a)) (q (w 0xaf45ab40038812 0x1d9c3c2873501f6 0xfc3dc880f102e 0xa3c4c98d2313be) (w 0x62c4ae816d0d3a 0x12744d0416d9282 0xb64083897702da 0xc18389910616))))) (q (q (q (q (w 0xec2048107181a 0x15bc1bc86f88007 0x165c22e8b28820f 0x6c4159416d8b2a) (w 0x3d9c0ba812e857b 0xf2c0ba8ca48797 0x2544317894c82eb 0x26ec38c87c88797)) (q (w 0x25cc4ab82e705da 0x1c6476a44099daa 0x1a8c17687c908bb 0xb9c79184090796) (w 0x102620486a30796 0x2cc283814f19ad 0x1f240238e87029f 0x1a8c36489b105d2))) (q (q (w 0x379224ec40905b2 0xba43e48047029e 0x127450589731376 0xea204c40905b2) (w 0x18bc4e2449d82de 0x18bc4eb456f9392 0x1174204466b93b6 0x27ac31789e68813)) (q (w 0x10262048eba88bb 0x1fce3008047029d 0xec44c8cd90e32 0x1f2418686df0f92) (w 0x226242ac6cf0dbe 0x2d8458049998e32 0x276e17b812c934b 0x277e501862f141d)))) (q (q (q (w 0x2a862bd85770031 0x226436189db0f91 0x308c1e54b018dbe 0x1f22584c0b901b6) (w 0x226436f86c30e1e 0x2cde1868cd89653 0x1f2401d88990bf6 0x27a5a2c6df0d86)) (q (w 0x168c05c80730256 0x1efc5b2879f1bea 0x62c78786e30772 0x200422e85a105ba) (w 0x2c044798b450796 0x1c647918b29119e 0x1b7c36187c90076 0x1b8c1dc4b759132))) (q (q (w 0x31cc6b888710e6a 0xf2c0c582dd16ea 0x1c647918f0f168a 0x23cc44c8b29119e) (w 0x1b7c36187c91602 0x1f224efc9df1603 0x266636f86c31332 0xf7e2b1855907bd)) (q (w 0x2674594c6c91409 0x277c2038039119e 0x1b7c1ef82f709d2 0x53c2618046968b) (w 0x62c36583cb0cd6 0xbdc5a28c73116a 0x266479186df09d2 0x1c3c467466b93be)))))) (q (q (q (q (q (w 0x29f44358acd168b 0x226427483df1a1e 0x277c20389991e46 0xf7e36f866b11e6) (w 0x233c40088550795 0x23cc1ef8c730072 0x266479186df0cd6 0x374454f82c487bf)) (q (w 0x140435184090382 0xf7c22e8b010202 0x23cc5ae879f13be 0x1b7c01c88cf1e1e) (w 0x117444c83571332 0xb16580810107be 0xf2c0c584fb1625 0x3c8c25f80a11d32))) (q (q (w 0x30dc20486a30ece 0x404280886b058a 0xf7c22e80391602 0x2c22335c6df1332) (w 0x2e9458f83cb09f6 0x30dc35184090cd6 0xe44cc8f230dbe 0x117458081010a02)) (q (w 0x21ac162876707be 0x18940148afe858b 0x19ae58081010a02 0x19ac78785270ded) (w 0xe44678999058a 0xf7c22e8b010dbe 0x233c3648ed0858b 0x2c344cc86df0072)))) (q (q (q (w 0xf7c22e889906ae 0x2bfa335cb010202 0xf8403948558a02 0xc2ab8e2b1c4a) (w 0x1efc4078c6b0b2e 0x13ec01f80fd0ece 0x215474c83cb0316 0x14b470080a10cd6)) (q (w 0x121c25f86a30812 0x233c28082c506ae 0x226436f80390202 0x11744cc8f231602) (w 0x13ec3fe42c587be 0x157429983cb0316 0x11c58688cf02e2 0x2e1438786a30812))) (q (q (w 0x3c8c580889905ee 0x31cc1ef845d1332 0xea162c6df058a 0xf7c22e83cb8a02) (w 0x3b445a242c5858a 0xb144cc88990c5e 0x2ca45808b0d0dbe 0x11741e58899170a)) (q (w 0xbd466442c587be 0x1b7c1628eba87bf 0x1fcc36e42c58ade 0x3cb428383010e32) (w 0x10d61f284348813 0x34aa22ec5130639 0x1b2450e456f96fa 0x27ac2228d328c5f))))) (q (q (q (q (w 0x37ac82680aa888b 0x19ae5368a608157 0x4aa351c4a51791 0x150c3f9c5290b4a) (w 0x1ff67f185a70886 0x226620384ef11f5 0x9de2ac856304ed 0x15b204ccb0f0131)) (q (w 0x15b6083874d0706 0x299a467c65f1a89 0x123400c48f38252 0x23cc5df85250a52) (w 0x646e4852091e7 0x4ac497852919a2 0x2852290c5a70f66 0x169429047b39936))) (q (q (w 0x1a6c2c482288a43 0xfcc7938a9900c2 0x167c2d38039192a 0xd240398cf50453) (w 0x3cdc71c45898b4e 0x16262d285890c32 0x16262c485450691 0x4ac110834d0665)) (q (w 0x14842d286199c02 0x3de22c4c5a70b12 0x197450e469b933e 0x2ca247dca151446) (w 0x398c47d492f8cba 0x24be1a488fb125e 0x23ba4cccd49142d 0xc340a749df89f6)))) (q (q (q (w 0x299e023803b029f 0x299c27284e71f1d 0x103e207905b051e 0x14d429881691c8d) (w 0x2ec470f858f0356 0x1cd426889571ac6 0x53c3c287d7170e 0x278441d88411086)) (q (w 0x26ec36684a50776 0x24d44ff8a0b139e 0x3b54023840f1166 0x6ae2c9897282d3) (w 0x17fc2e9866302d2 0x28720b4c349125e 0x5a60b4840f9652 0x3e62268c62f1f31))) (q (q (w 0x13960b487110d92 0x5a42728711044d 0xe42684169881e 0x1b24113440f82d2) (w 0x5a401c8f99081e 0x16b438a89bc82d3 0x53a113ca2512ea 0x1564113440f8e2a)) (q (w 0x20ec2968c70844f 0x26f432a828f09ce 0x13ec11389f30e2a 0x1b344f1840f12b2) (w 0x23450085d3094a 0x17fc4ba804702d2 0x26647cc862713a2 0x281a268ca1f144a)))))))) (q (q (q (q (q (q (q (w 0x13965018a050cba 0x5aa2c7ce550f85 0x1c240b445938182 0x15742aa44d189a2) (w 0x197c4fc462f93f2 0x61c60e492f93f6 0x157427d82890ada 0x11c0a7862e8513)) (q (w 0x5a404686f11f32 0x3c742ff83ad0076 0x1a6c01d456d89a2 0x18be2688f1d0bfe) (w 0xa26407886b0511 0x2a4407e8b7f0b2d 0x21bc4008767170e 0x18bc788898910d6))) (q (q (w 0x3e642ae84fb0316 0xec0b4808d125e 0xfc3788109075a 0x25bc61782e71f42) (w 0x3c742ff856d0cbe 0x13bc5ad456d89a2 0x278603f89a08c5f 0x15b44fcc7151889)) (q (w 0xea0b4c16909a2 0x25b2268c169166e 0x1cd44f58e1f1256 0x261c5ec88711002) (w 0x311a2b6c6f10ee6 0x157432f8c451bde 0x23438a84d1125e 0xb3c0d980248ee7)))) (q (q (q (w 0x7540228205040e 0x15b43b9820585fe 0x311401d84d10d42 0x1bc40b4808d0e2a) (w 0x311a2b6c65f1e3a 0x197c2b68a1d0d92 0x1a862d180728adb 0x15ce5db8a8b0ae5)) (q (w 0x215a3b9c56d1d55 0x157456b496d80e6 0x2bfc00184e30a5e 0x24bc6178fa700fe) (w 0x1dcc5118715011a 0x1d4a4c3c1690ada 0x25bc0db820f034e 0x38fc54187270e4a))) (q (q (w 0x2f41ff874d148e 0xf4453e85730172 0x21ac43885350a62 0x1e1c56b89ed1f42) (w 0xc271850106de 0x22ac476807f15fe 0x19cc33a8c2f125a 0x157438a8c451432)) (q (w 0x24bc78e8169130e 0x15b43b98a23011a 0x30bc27d89ca834f 0x2fc396420f8ada) (w 0x2e1c39a8c1b10ce 0x21c47d080030f3e 0x3c4403f886b10de 0x2abc38a82d9188a))))) (q (q (q (q (w 0x30bc49688ab11da 0x262450c86730cea 0x5a42ae820f034e 0x1dcc511808d125e) (w 0x1c5456b472d8ada 0x157410789e1185e 0x24bc3968fa70a5e 0x15b43b98a23011a)) (q (w 0x27b440089f8841f 0x288c0d38989041e 0x69e2b68c2f0ee6 0x83e05c810d013d) (w 0x1e8a2b6c1a715a5 0x2abc01d472d8eb2 0x1dce36484e48ea7 0x23ea3a9c30b0ea5))) (q (q (w 0x69c4cc87730e12 0x33a425f47738ada 0x261e2808b9b11f7 0x16844ccc5a300e6) (w 0x25424f0c03b0ee6 0x27e64da89c90f72 0x2832533c7151d89 0x1cc13c4a6d8e22)) (q (w 0x3b6a13cc5a30b42 0x69c53687110e2a 0x2a460d38f8c9517 0x2c74167824f0049) (w 0x75644a81d505fe 0x93e4f98bbd1791 0x62c0ea898f011e 0x5a436d804512b2)))) (q (q (q (w 0x129454589bd0ee6 0x69c4e889e10ada 0x1c6c59e48959522 0x2343b48a2b172e) (w 0xfc061824f01f6 0x27cc27484a50316 0x17dc14789e1034e 0x2562127c2db0ada)) (q (w 0x26f44c7824f029e 0x25d40238a911516 0x93e0d389d1112a 0x2832180c30119b1) (w 0x1c740468a01044e 0x2254127830112b2 0x5a44e889f31522 0x69e54589e1034e))) (q (q (w 0x30ec3dc80a10e81 0x1dac3ed8b8701fa 0x17dc0c584fb094a 0x1a6a113c2e7007e) (w 0xc04127c04503aa 0xec54581690ee6 0x252c03789ae82d3 0x26b238dc4e31386)) (q (w 0x1be4e0894900de 0x203a3a0c4e918d1 0x13a42ac874109ee 0x5a43848039184e) (w 0x161c2b68a8b034e 0x1a8a27bc1a70072 0x263463e8957187a 0x1c2427b86a3939e)))))) (q (q (q (q (q (w 0x69c01c816913c2 0x386c268856d1516 0x5a64f081a70e12 0x69e4ac84ed10c1) (w 0x69a268c337182d 0x27cc5de807f02de 0x274411387c2834f 0x37dc62789591c3e)) (q (w 0x26f451281a700fe 0x89c42041a792ea 0x15b62fb88ff09ef 0x1dce4de8a2513a2) (w 0x25644e8856d1379 0x28944ba81a70602 0x2f240ea898e834f 0x2ef44ac84a50316))) (q (q (w 0x1b6c4e8804513e6 0x26f451281a71256 0x69e04681690e2a 0x5a40a7877312b1) (w 0x69c2ff804712ea 0x30405e8a48834f 0x278c38a81a68183 0x27cc5de8906834f)) (q (w 0xc5a2b6cb1913a2 0x26f41738a0d0c4e 0x287c03f87150006 0x285c51289750bc2) (w 0x289404689590ada 0x278c0d38a1702d2 0x2ddc44181728adb 0x1d5c4c78ba51842)))) (q (q (q (w 0x78428389d1008e 0x1c544de8a170bc2 0x41444e84173944a 0x17840b989f3177a) (w 0x285c0468a2502d2 0x2ef42ef905082e7 0x25d458c89d113e6 0x69c50b856d02e6)) (q (w 0x278c5128169011a 0x3b120b9c9031d8a 0xe4c00c41a79632 0x1aba2b6c32d072a) (w 0x1cc159456f8ade 0x1d5e2d285a714ca 0x12f2125c24b0c45 0x1c4c76247738152))) (q (q (w 0x136c2ab8c2c90c3 0x12fc05080f90172 0x204432b841107e6 0x1f745818a7f0eb6) (w 0x289425284290fa6 0xfc27d83fb10c2 0x263c170850113a2 0x195e4ba8b1512b2)) (q (w 0x389426e817d0155 0x31fc24340ab8a02 0x195e05586570a5a 0x1c6444ac59f02e5) (w 0x1d6c07e818b137a 0x12ac05084270fba 0x14b42438b9b07ca 0xfec4e8895909f6))))) (q (q (q (q (w 0x1c646168a248957 0x62c26d89bd0aae 0x204407c80fd0172 0x1f7458180a10eb6) (w 0xf9423784271736 0x14044e8895909f6 0x1534762442787f6 0xfc2558427090e)) (q (w 0x25644c782e113a2 0x109e32b8975162a 0x13740be8deb18c5 0x140432b84271c4a) (w 0x21544308604884f 0x276c21344ab884e 0x3ea213c4ab112a 0x2aba255c18b05ce))) (q (q (w 0x2a9c51246578c0a 0x109e213803a90ab 0x109c48180d913c5 0x11c0a74427808e) (w 0x285a47fc03b14ce 0x383a1c5c9e30716 0x13dc32a490794a6 0x13de4e88975137a)) (q (w 0x148c3128c9508d1 0x155c2fb854509ee 0x28944de8a0d0b5a 0xe2a234c9d112ea) (w 0x16b45de84690b3e 0x1c4c5128173141a 0x25644e8842712ea 0x299c76289bd11fe)))) (q (q (q (w 0x26245ad89ec8717 0x3a213c96f12a6 0x257c4bc89b30f1a 0x262459a89ec801f) (w 0x27ea234c953136e 0x1b240af44f78aba 0xddc410415f8d26 0x1bba32ace9f0cf2)) (q (w 0x112404f478d8a8a 0x4760aa8151023a 0x12fc0a8c5a507e5 0x1de42b285229043) (w 0x3b0400b812091ff 0x712090c6df06b6 0x14a20e2c187017a 0xcca17dc2fb186a))) (q (q (w 0x151476d49e18256 0x169403949e3941a 0x2a2e0d982b114ff 0x3f0c65e8cb314ed) (w 0x278c01d4a919c02 0x2460c49e38072 0x1b2449040099b0e 0x23c44578a48953f)) (q (w 0x2b4e070809e9493 0x8a2580cf6709c1 0x1cc0fd84c10dd6 0x278c2d3813f0b4a) (w 0x141c2578b1109c6 0x3b14389817300fe 0x16bc42a413f8076 0x7ee5008bbd1bfe))))))) (q (q (q (q (q (q (w 0x138c7628713027e 0x27442578b110a02 0x25644de818b142e 0x4fe533803b0a0e) (w 0xe2c09f8bcb1129 0x12fc0588560827f 0x2cc6648d4b147e 0x69c1c540b18622)) (q (w 0x199c63641a78076 0x6140c587f50cd2 0x2ef40fd8dff171a 0x26f447c89391402) (w 0x101c51284a509d2 0x241c09541fb93e6 0x14a47c481230b4e 0x7ec4f18df3192a))) (q (q (w 0x1754762871513a2 0x289409f838b03c2 0x285c01d886102e6 0x4fc5c78a0d034e) (w 0xc0c398413f8716 0x69e09f8eb482e7 0x105a0fdc0d3013d 0x27b2114ca2b1dd6)) (q (w 0xa421c5c9fb17ca 0x1b144984291993e 0x1243628eae8ac3 0x134032806700d2) (w 0x1b2449a45af8096 0x1cc636689148cd3 0x3aba42acb411209 0x19c03480490cd2)))) (q (q (q (w 0x2186025804d00ca 0x215244ac7151219 0x3644486485586d2 0x2482483c33706b6) (w 0x1b3605989150d9a 0x21c35686271241 0x229c34e8169010a 0x134033804900ca)) (q (w 0x3e52356c04b00d2 0x241c42a49e386b6 0xb9c42187351fd6 0x24b4484890d0d5a) (w 0x167c389807f13c6 0x23f443085af1262 0x1ab2366c6cd0d5b 0x24c436682b1061a))) (q (q (w 0xb8448246ad8b5e 0x413c0538a8311fa 0x6dc2d185a110ae 0x784042808103d6) (w 0x20616c86ad034a 0x2042f5812d1259 0x19c03480491d5e 0xb64025804d00ca)) (q (w 0x24742ae89388103 0x1b2449a808d0e12 0x2043c48b8717f6 0x3abc2cf86dd09c6) (w 0x19403380690092 0x20616c804b009a 0x1c2449c855d17a1 0x24d4046891d010a))))) (q (q (q (q (w 0x17ec49686270d92 0x229c75780810ba6 0x19c02480650b3e 0x2060258069009a) (w 0x24b40b486270d55 0x20ec36489350e26 0x2140438c4b0f0a 0x19c0248065114e)) (q (w 0x7ae0258069009a 0x17ac49687130cd1 0x1ab40d2808103d6 0x19c03480491d5e) (w 0x167c025804d00ca 0x1a40248eaf0ac2 0x12c026806500ce 0x7ae332856e8103))) (q (q (w 0x6dc4828bf3196d 0x20ec5ae8aef16ce 0x17846508837152e 0x24d4389892d0cca) (w 0x13404088a3153e 0x19c02580690092 0x22522b7c92100ca 0x17ee54f893505ce)) (q (w 0x5a2207c047081d 0x1abc48380b5002e 0x14b442087c31736 0x1c5448689df044e) (w 0x23f445c85fb1232 0x7840428087081e 0x24d4389892d0bc2 0x13404088a3153e)))) (q (q (q (w 0x19c02580690092 0x2a1a040c91100ca 0x158401d80810ade 0x2e407940819242) (w 0x15861ad8ec081e7 0x1994494859f1249 0x15be5cb8ca10cbe 0x17ee2ac8563150d)) (q (w 0x24e42d787111261 0x1aae0ea89048cd3 0x23f402289190fee 0x24042ff86db155e) (w 0x16bc4988a870102 0x14cc01d8669121a 0xc2c4804669950e 0x1ab62d789310102))) (q (q (w 0x24c4356870f0cd1 0x24d2334c9390b5e 0x24c449c86690e12 0x200435546698b5e) (w 0x24ac47e8919008a 0x16bc49885ff0db6 0x19a437880811202 0x2fc457346ab921a)) (q (w 0x1b3604180870bf6 0xb746558cdd0779 0x241447e83eb0bd2 0x2b843f18eaf1222) (w 0x24241b786cd1232 0x138c355891500fe 0x1ab438a8cfb121a 0x1240258713125a)))))) (q (q (q (q (q (w 0x19c032804d0106 0x16bc498808500d2 0x218433480811202 0x2c643988eae8107) (w 0x19402680490096 0x16bc498806900ce 0x20643080811202 0x228c042808703d5)) (q (w 0x1a4024804d0106 0x246403280670096 0x1c2449840858102 0x175449040878b5e) (w 0x21c49c808503d7 0x12402680831146 0x194033804b00d2 0x16bc4988713125a))) (q (q (w 0x20440f5856e810b 0x20c45184ed17f6 0x12c0348049009a 0x1c4c496806500ce) (w 0x24c404285fb150e 0x12604089190b5e 0x24740248cc511f9 0x20c2d78931010a)) (q (w 0xb43a7404990c2 0x10da00dc0490036 0x1c4c4fe404b8fc2 0x15b41d4404d93f6) (w 0x1bba032c07900f6 0x46c52982210eea 0x19e1cd832f065a 0x279c4a686811305)))) (q (q (q (w 0x38fc65382ae80d3 0x1b14470408185e6 0x21636488f48107 0x2382043c8ed0e26) (w 0x23c208dc8f50d92 0x1c4c08d40838106 0x1c2404241eb91da 0x2e44465408591c2)) (q (w 0x1c5403f886d119a 0x199457788f514d6 0x23e447080310d92 0x20c4708087010a) (w 0xb7457088c6810b 0x1d6c25580fb1186 0x13ec0c58bfd0fba 0x2334016802f117e))) (q (q (w 0x239446885e90e2a 0x1c4c47688e1010a 0x1e0c16140878236 0x231c46182db16ae) (w 0x17a404384d70fc6 0x1c5447688cd11a2 0xb4017811b0e26 0x238404288e50062)) (q (w 0x2ff42f488e0805b 0x13243fa8b030063 0xe446e855909d2 0xb446c802f0066) (w 0xc40f5408583d6 0xbc26787f51606 0x158c019802d11b2 0x21447c802d11b2))))) (q (q (q (q (w 0x234401688d909d2 0xd441ef402d8106 0x351c6be8b9c805f 0xce2f98b3e8063) (w 0x20e464855d125d 0x19940e0837b1bbd 0x284c4b88a291316 0x1e42042ca311442)) (q (w 0x21e54b8a57117a 0x46e61785c713d9 0x7ae16986e5059d 0x13d21f5c1771939) (w 0x2532264c4e3146a 0x2d7453e88991cd6 0x26a4400894489af 0x15be5af8e6a89eb))) (q (q (w 0x3f5450785df1391 0x9de13b89ac8b5f 0x171e01680491641 0x1d0a2fdc0490e49) (w 0x1243a246698092 0x15602480548d03 0x1aa355c0490e91 0x1d1a035c02d0092)) (q (w 0x1cba356c02d0092 0x1d32366c02d0092 0x1d42372c049005a 0x291a392c02d0092) (w 0x1c8a397c02d0092 0xb43954723805a 0x1240168c0e8e57 0x1c9e01687268e63)))) (q (q (q (w 0x2ffa0c6c02d0319 0xdfa3a1c049005a 0x31021bfc02d0092 0xb41324745805a) (w 0xb401042658092 0xd0602483408043 0xe0e01680490705 0x1d1e016804914b1)) (q (w 0x166601680490b31 0x29e214ac02d0529 0x1ca23a4c02d0092 0x12484e47298092) (w 0x124798474d805a 0xb402486528e9f 0x124016827c8ca7 0x4ee016813a84fb))) (q (q (w 0x6b2303c02d0c0d 0x12452541ad8092 0x12401680228ea3 0x124016867a8047) (w 0xb402481188cf7 0x58601681608233 0x86231bc0490c6d 0xb455942198092)) (q (w 0xb414447758092 0x1240b642898092 0x124060416d805a 0x1243e8402d805a) (w 0x71602481c48183 0x17ea024c0491491 0x1c4c50547838dca 0x8e414a4791940e))))))))) (q (q (q (q (q (q (q (q (w 0xa561b38dde8473 0x82227ac4f51381 0x27a23e8c2ab0552 0x1cac39244b38966) (w 0x12e02a804a8e57 0x1f763328ae31859 0x26c2051c0a3135d 0x1dbc2fd47e39002)) (q (w 0x187a3b7c189030a 0x22bc4aa8875005a 0xe44fe485593de 0x21864f78e8f0ab2) (w 0xb4c16881b70529 0x1c408e8062852b 0x4a41978cbd0886 0x47630e8a1a80e3))) (q (q (w 0x4a419a81a30265 0x68e03d821702fe 0x5f47e180710ef1 0x192038c1a302fe) (w 0x32f41108389069a 0xe40d180711f82 0x3fc25f40718252 0x169403840ff8206)) (q (w 0x5fc1f1852a8347 0x1c400a81a31f56 0x17ba038c0790252 0x279a094c5d30742) (w 0x5ca0bfc94d09e2 0xe3c14d41a3835e 0x47210bc07d05f2 0x4ac17d411d82d2)))) (q (q (q (w 0x48405a8cea8537 0x1652090c5450d9e 0x1edc35584a308ae 0xc8c18e82350686) (w 0x21a4437877b170e 0x266c4c1837b1176 0x4dc09184e31b42 0x95403183c10d2a)) (q (w 0x1b3c38f83ad0242 0x43429185570d86 0x227c21685450a52 0x281c01d8039141a) (w 0x20a46de41218d8a 0xbe638f8869070a 0x28147cc81f9169a 0x18432484710856))) (q (q (w 0x155c3678a070242 0x283421685450a46 0x48601d86c50072 0xb6417985ef0da5) (w 0x1caa0fcc4e3055e 0x11dc34780c907aa 0x2a8400c89e714be 0x2b1c6fa81b704fe)) (q (w 0x7e44c183a305be 0x82c3088213042a 0x29f4565877b0646 0x320c43588690f3e) (w 0x2814271899b1886 0xf0434a89b10246 0x2b54321813d0d72 0x484327864d0e2e))))) (q (q (q (q (w 0x1b1444f8a0d0dd6 0x148c2ab87790072 0x10b42a28529021a 0x39d436289f50076) (w 0x4f61b78c328243 0x310c18e876d1905 0xd6c0fcc99b1362 0x155c0868a0d0f6a)) (q (w 0x1e342918529066e 0x4842a880390a8a 0x1b14216803b1cea 0xbcc2e581dc8243) (w 0x9fe168870705ae 0xb7c18e8c490da5 0x179c13f89830d7a 0x138c0fc8eb50e16))) (q (q (w 0x5e40bb8073097a 0x44009817500f2 0x266c367810d0262 0x26c41b183370f6a) (w 0x1b1401d86ef06b6 0xdc06880b68023 0x12f404f84e31b86 0xee2009c03b00e6)) (q (w 0x25340c582eb0b1e 0x11d427180b30932 0x1b1401d84bb0982 0xbac564890a85f7) (w 0x144c5b843438316 0x21443bd8b87063a 0x7ea1c4c1211092 0xac44b48983035e)))) (q (q (q (w 0x1b4c16c82e905be 0xd0c4a680b30712 0xfc44e285e709f2 0x1b3c216803b05f6) (w 0x266c38586c5140e 0x26c419b8f4d0f6a 0x4436286ef06b6 0x1c7a0fdc1210a1a)) (q (w 0x1cc04f80131ce2 0x171c50285a70b4a 0x1dec3be831b0416 0x320c0fc88690a26) (w 0x1b3c21681fb141a 0xcdc3da899b113e 0x1bbc1ad89b106c6 0x143400886c50076))) (q (q (w 0x212c39040118242 0x62c17589c50bce 0x1b3c736894d1122 0x391413c4013940e) (w 0x2e4c3698a0305b2 0x3aba0fdc7d71596 0x2cf435782370902 0x166c28983af0642)) (q (w 0x203c41d8c7919c6 0xf940fd87ad0ffe 0x27142f38fc5094a 0xdac1b381210076) (w 0x1b144f38a0706da 0x114419b86cf0992 0x28c471f869083f7 0x2b2c65886d30172)))))) (q (q (q (q (q (w 0x7ea11bc6cf14fa 0x310c75a870b0026 0x266c36780110d7a 0xd6c4d88f4d0f6a) (w 0x46362803b0dde 0x281c2f3884b0f71 0x13fc17586930e16 0x247c736894d138a)) (q (w 0xd6c4d880110a1e 0x1b14367803b0dde 0x129a008c1210a1a 0x1f9c10982930bf2) (w 0x86435283230f2e 0xee41de85130672 0x1cd436985970b36 0x21c4565877b170e))) (q (q (w 0x1e1c435886910de 0x26c462182eb0316 0x10c4362899b113e 0x171a0fdc121085e) (w 0x4840fc831b0a26 0x1df43bd8c43113e 0x266c4d88c8310d2 0x31c39141f98d8a)) (q (w 0xc8c10982150dca 0x6d2063c5fb0e86 0x3b646978255002a 0xec05984c10566) (w 0x84c10a802c85f7 0x3443488290c2a 0x3e642198431169a 0x294c56a8a05140e)))) (q (q (q (w 0x2cc05a894d02fe 0x189444f81210076 0xc8637886c513ce 0x25340bf802d0019) (w 0x25a0bfc9e7113e 0x31c391875d014a 0x3b429a85fb0d02 0x84c10a851302fe)) (q (w 0x20a406286150b8e 0x21ac434877b0efa 0x12bc5038f99169a 0x44312889f0076) (w 0x1bc4362899b13ce 0x10bc21884330c16 0x70c37240978242 0x44c3a382df121e))) (q (q (w 0x1dec05780c71306 0x21a42fd894d0f3e 0xce40fd83d110d6 0x310c0fc8a2f0f0e) (w 0x2b5438b81371362 0x10c421780970eca 0x4444f81210866 0x1bc4362899b13ce)) (q (w 0x55c0c08116812f 0x2be0868513014b 0x2bc19182350639 0x21a4437877b170e) (w 0x1e4c02a837f198e 0x4dc09084370fc2 0x310c6d08982815f 0x45e4cd86f91176))))) (q (q (q (q (w 0x115c63b810d0149 0x1bac52989e70242 0x21bc5c388690efa 0xc8404b8a05022e) (w 0x29636280111336 0x279c1ea8a2f098d 0x1b4435341578d8a 0x120423f8479098e)) (q (w 0x2e5c0528157015e 0x45c435886d14fa 0x190c52986eb140e 0x227c1908097140a) (w 0x266c4f380110c4a 0xcc4e240978d8a 0x11fc26387f5172e 0x1d22052c6c50902))) (q (q (w 0x12944e240af830a 0x1d242f386b082af 0x16542cd8531030a 0x31e40ab8a07113e) (w 0x1b3c3ff880f1076 0x2944d8899b0242 0x55e36289e7140e 0x25a416f8e3f1305)) (q (w 0x2bb454a86d31406 0x281c36789c50bce 0x2b2c65880b902ff 0x1b144d889e714fa) (w 0x4843858a2f02ae 0x3ad438680110c4a 0x25e36286cf012e 0x1f8c4c182f304d5)))) (q (q (q (w 0x283411f82fb129a 0x2b543858917016a 0x1b144f3803b0c9a 0x1bc438f415786a2) (w 0xbea0fdc1570d9e 0x79c021423586a2 0x9941618dfd0e7a 0x1d6c3d2885101f6)) (q (w 0x2f243fc8755094a 0x62c16f80c3159e 0x2fa42cf81dc8087 0xb5c1798bdb04e6) (w 0x2ba41cb8d1105a2 0x2534021898308aa 0x3ad451780a5046a 0x26c40ab8a0703f6))) (q (q (w 0x4431281210d9e 0x25c1a886c513ce 0x34ec3418d468087 0x394c1c28ec114a6) (w 0x2961a8834f1b42 0x55e36980750d21 0x1d5412888511406 0xb940618acf001a)) (q (w 0x28344a680a51306 0x1c3475c8a2f140e 0x25c1a880430e2e 0x48428686cf0076) (w 0x247c36289e70022 0x10e090850d0d8a 0x179c485820d10a1 0x1b3c3858a07138a))))))) (q (q (q (q (q (q (w 0xec736894d05d6 0x143428786930d8a 0x1b144d880430242 0x1b14009803a812f) (w 0x1302009c6c51362 0x2b54052c0b51aa2 0x10c008801303cf 0xd02009c0970076)) (q (w 0x186c62340978476 0x1b4c4278b970066 0x266c6a389c50bce 0x1894367836706f6) (w 0xb943868a0d140e 0x1b1401d8e6d129a 0x280c565815683f7 0x7ec37c85dd10d6))) (q (q (w 0x39b44a686cf05ca 0x1c345068a070076 0x2e5c01941578d8a 0x3e645a689c510da) (w 0x368405a8a53140a 0x189401d81571306 0x1b143868a0d140e 0xec73686931122)) (q (w 0x4c38b86c50e1a 0x48428680110086 0x44c1c186148023 0x20c428b85c70c82) (w 0x17ec02a877d1052 0x7e4641833b10d2 0x26c444f86c31336 0x4e090842f0d8a)))) (q (q (q (w 0x10e4a6889116a9 0x145c08681df0166 0x21a4437877d170e 0x61a0abc6c50076) (w 0x3abc4a68891101a 0x33cc08383df0efa 0x4c0ab8ed303ee 0x48401d8431085e)) (q (w 0x4e36289b10462 0x41e0ab8b4317d5 0x38c2cf892309c1 0xe9c1d188e71752) (w 0x7e62cf8a0282af 0x55c2368ed9202e 0xec059899b043a 0x21bc3cf8b870086))) (q (q (w 0x41c4cd8c8310d6 0x1c5c4d88013140a 0x1a743858a0d0d26 0x14b4090850d085a) (w 0x442a68cc3175a 0x212a0abc6c50076 0x27140fdcb7109f2 0x392c4b4869105d2)) (q (w 0x83601d86c50d9e 0x8344a685e709f9 0x1b144d88a070d9e 0x2e1c3dc89c4841b) (w 0x224417586d310a2 0x1b1401d8e4b129a 0x214411389c4843b 0x179c4a688910da6))))) (q (q (q (q (w 0xba4503803b0d9e 0x8d636289b112d2 0x136c1ec82bd201d 0x2cc682850309b2) (w 0x155c2f3821d046a 0x14b436789b1041a 0x445d6854d1986 0x1b140ab8a070076)) (q (w 0x8d63868692843b 0x2e1c0fb818702c1 0x5864238851152e 0x1dc4b486911671) (w 0x2534448816182c2 0x281c44f86cf0076 0xb8c0fd41f78d8a 0x27142f389691306))) (q (q (w 0x7dc0598e4b1b42 0x87411a870d141a 0x14343678157140e 0x8c42a6852d0242) (w 0x1b1401d8011175a 0x15346618eb882af 0x28320fbc03b0022 0x7dc4a6870d02c2)) (q (w 0x227c3678717140e 0x2eb4118854d0a5a 0x28bc090850d123e 0xec00886c502ae) (w 0x7de11b8a0682c3 0x283467987871335 0x1df454b81f70e16 0x203c406880b1306)))) (q (q (q (w 0x253402182eb0fee 0x279c2a68cc30a5a 0x28bc090850d123e 0x440b089b102ae) (w 0x12a021c6c50076 0x1df42638c7907aa 0x21a4229847914fa 0x266c08b892710d6)) (q (w 0x28340098a05020e 0x14b444f869d0e16 0x2eb4118854d1986 0x484286891f13ce) (w 0x5844d88157145e 0x10c05986c50022 0x204c4e240138076 0xb7c0e18ba0820f))) (q (q (w 0x3abc2fd875f019a 0x45e0b1889f0e8e 0x31e408b845902fd 0x43462b81df1336) (w 0x8c42a6852d0a2e 0x3b40b089b1175a 0x1e7c00980430166 0x131c1ea847f1596)) (q (w 0x247c53e84cb0172 0x4451781210a1a 0x1b140ab89e70076 0x1df440681068087) (w 0x247c4f3852d0086 0x440ab81210a1a 0x10e3628013140e 0x281c021880f020d)))))) (q (q (q (q (q (w 0x55c4f3891f0026 0x143436280110a5a 0x2bc59e40118242 0x20ec40785f30e42) (w 0x120423f8b8c8027 0x171c28980c68087 0x2572062c42f018a 0x1bd2063c9750f0e)) (q (w 0x20e286855d0106 0x18fc29a80551061 0x1a9c11e8b711836 0x21b44378b97170e) (w 0x37a02ac4a50be6 0x1d7434040df873a 0x45e5f381c8820f 0x1b0c36280111415))) (q (q (w 0x48626286a28023 0xd220abc70f0541 0x17c42f489731796 0x445138a0b139e) (w 0x282c2ec89ce82c3 0x2b1a0b0c161142a 0x26220b1cd7116c2 0x254c4f689fb183e)) (q (w 0x17dc61389c082ff 0x19a42cc41c382fe 0x165c229847909f6 0x154a0e4c18b11b6) (w 0x32c02441f79e0e 0xb040dc81bd0192 0x83c28b4049857e 0x203453e877d0996)))) (q (q (q (w 0x1ff44fa40cb901e 0x22d41b38c43140a 0x62c7528abf133a 0x280c4d88a0d080e) (w 0xec5e587190e1e 0x7520dcc6c905ee 0x281c2ef8a03078a 0x138c17b8aaf0372)) (q (w 0x27141808045129a 0x1b2401d85d315fe 0x2c344ed8b0e837b 0xbdc5578e1b037a) (w 0x6f675d85d30076 0x876586812d161d 0x1fdc09f803913e9 0x279a11bc9b10fc6))) (q (q (w 0x253405d82371332 0x1b2401d8307061a 0x2ee36489830b42 0x3aec10e81bd161a) (w 0xe44468236843b 0x87458742a18e3a 0x10e43c9872e843b 0x127c6c68d8b0702)) (q (w 0x29f40c1880f10d6 0x158c5468b531792 0x281c25282a114da 0x28320c1c6c91d76) (w 0x60c38c870f0fc6 0x27142718e1b129a 0xc2c54d8aaf19b2 0x3aec0de8983043a))))) (q (q (q (q (w 0x174c01d81610d92 0x158c5f88c8282c3 0x12940c58709141a 0x138c28389c5129a) (w 0x1b7c3c8807f0006 0x6f638a89b10076 0x12c4150c7e31305 0x2a6c57f8a0d061a)) (q (w 0x279c0de87090dba 0x174c38a86df0f22 0x17ac400895a837b 0x2f5427684268583) (w 0x17ac4f642c18582 0x12c461742e392ca 0xc342bf82e30582 0x1b7454d8aff027e))) (q (q (w 0x174c38a87130e12 0xb060de807f0006 0xb8e4a285e9185d 0x271c40081d512f5) (w 0x2622172c9a91382 0x27b4508880103aa 0xb8c17285e9136e 0x2c3c0228709027e)) (q (w 0x6f416085071b56 0x174c38a803b0e26 0x6f458c8b0e837b 0x76c0dec03b0e26) (w 0x15745a589fc83b7 0x36dc59142c18aae 0x38fc04080e305e6 0x86404b42e59c8a)))) (q (q (q (w 0xee412e81430e5e 0x165c62e845b077a 0x2e1c39a80bf057e 0x21ac43788710f3e) (w 0x262c77182dd159a 0x21ec4dc818b05ca 0x174c21687170582 0x273438588af0dbe)) (q (w 0x392c022801112aa 0x1cba04bc1610076 0x25c50942e58432 0x27342f885d912e2) (w 0x76c510870b1d6a 0x440b081bd1412 0x6f438b85e6812f 0x1bba190c16103b7))) (q (q (w 0xc8e1798f41175a 0x284c04088011315 0x27bc4aa89cd0bb2 0x2cc76c40818022) (w 0x282401d80810683 0x6f419089b9012e 0xc72040c01102c2 0x6bc265820f841e)) (q (w 0x21a46c18a7d0ef6 0x21841f88ae710d6 0x15344f784c90982 0xec05989b906de) (w 0x144c09c811886ff 0x131c18e859707aa 0x21bc53e877b170e 0x2b9c2b9886b10d2)))))))) (q (q (q (q (q (w 0x22bc43088750316 0x25544dc836f13de 0x268c228837f0022 0x20419b83511986) (w 0x5840de8321012e 0x17c44e640818022 0x44504808112e2 0x32ba040c161037a)) (q (w 0x11e43ad87a504ca 0x62c5678bc90ff2 0x26e416e886110ea 0x444f789550186) (w 0x28a438585e6812f 0x58400881bd0102 0x2f2401c891e8103 0x26c43f1818b027e))) (q (q (w 0x32e0658b548233 0x15c409cc3ff0091 0x21ac16d879f14fa 0xd6c45e89b91dc6) (w 0x262c51486ef0f6a 0x2eb437682bc82c3 0x148c4fe41bd8076 0x21ac5668cc70aae)) (q (w 0x26e47718b890f3e 0x444c58a29085a 0x1e7c53e8138857b 0x371456d847910d6) (w 0x444e689ef10c2 0x171c539413985b6 0x21a43be88290643 0x20c08e82c11346)))) (q (q (q (w 0xf0c4fe8a291a8e 0x16c3c6870d0a5a 0x6d46be869900c2 0x36845858a210606) (w 0xec1ad871719d6 0x286c2168a09115e 0x354c682437f8022 0x173427043818076)) (q (w 0x3840bb817905ae 0x1c7a1c4c5a30b42 0x115416484130ba2 0xe240988d470ada) (w 0xe0418980e1013e 0x246c15982490366 0x15142a78bad1986 0x168c2d080730a9a))) (q (q (w 0x2adc38f42c98076 0xe240988039189a 0x16842d180e1013e 0x1dec10787d88703) (w 0xee43df87bd0f3e 0xe044c5836905ba 0x1bbc3da83371346 0xfcc6a8818b00be)) (q (w 0x130425e850312aa 0x441bf89b90592 0x1cc2cf842d1d76 0x83e2d1803b0b42) (w 0x1d54430887516a5 0x262c4f78b350f46 0x1bba164c01112aa 0x6cc5d680631bf2))))) (q (q (q (q (w 0x47c5ce891b0626 0x1cc16489a306a2 0x26e42d1803b0b42 0xb244d143818022) (w 0x27c074817b0266 0xec2d080730702 0x444dc859f0b46 0x10bc3a385168267)) (q (w 0x14b44fe877d0866 0x321c0d482310f3a 0x25c40da87d9097a 0xacc76c82d90206) (w 0x1cc50488af1236 0x286c2d1803b0b42 0x40e05c80110b3e 0x29f43bd845d0e61))) (q (q (w 0x13244fe84cb0fe2 0xcdc661854d1bba 0x22bc04f80b90206 0x168c2d08073085a) (w 0x21844f7859f1436 0x40e1b480110076 0x288463c862704f9 0x28a401c870b13fa)) (q (w 0x21a426389cd199a 0x29f45cb8759170e 0x1ebc3d8877b0992 0xc74228854d0f5a) (w 0x22bc04083371986 0xec43089ef1412 0x6a6008898b06d2 0x10c428b872d0091)))) (q (q (w 0x12629689fd0866 0x25c434c86ef0f1a 0x246c1598ed905b2 0xda4081810d0352) (w 0x286c2d185a100e6 0x21844c589ef0b3e 0x122081c0110076 0x27843778367021a)) (q (w 0x35f434c83f50666 0x3b6416c8971036a 0x268c1a88cc9173a 0x262c09988610206) (w 0x168c01d85a100e6 0x26e44f7859f1436 0x498022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16711630906),(2,1049465171914481850),(3,41875550170474338356722951415113941076),(4,69521167556555820678529177),(5,136903023509662),(6,4685968440714922221590),(7,4868347815329626889693385250553912),(8,991307),(9,571694483292792574144806205945567454134276),(11,1139539913106489500),(12,13825851550),(13,23576857594774246886965257),(14,1261091464453488645),(15,195720318353413),(16,14463967798669093511201),(17,258939181333737900629561295669298736157140918406070290),(18,1080969476504428716),(19,111225344855154132972478505),(20,129758010237125),(21,14228062292),(22,215425143324316055107249823748),(23,1139527816263950489),(24,1139515171880108180),(25,13577348635934931648585),(26,128650444644424),(27,873798943896756375),(28,2089179),(29,212),(30,99136972084698533870510148),(32,145138219417609),(33,31435871762646292033560651),(34,1245321),(35,1376393),(36,76473708716135029790916683),(37,262466865186226009010262474756),(38,1139530560546144346),(42,4270761505679472737992881966221086503069097988),(43,15906611389),(44,14462751801482010001480),(45,1139531665695416468),(49,13691617436),(50,9371810783939551117471),(51,9408979017502830321823),(52,103371053603253043902218310),(53,222656339492894),(54,3023169),(55,871574472272491429766374293590),(56,120410818961567),(57,117111008805013),(58,1139541013356355753),(59,117111680147625),(63,16980582587),(64,860235),(65,115461271264297046370148443),(66,5152346130131045335198107880374331),(67,1022615247725636703320915902558),(68,12617973923),(69,88521290514584),(70,139104932937947),(71,1121528264315855017),(72,13020446739),(73,5679758058523620585362372922908680),(75,5030567478076475969465985842733096),(76,76776087785534671073640535),(77,106663500800149),(78,1144028117692047542),(79,873787398487720084),(81,628939433498254900680527896601),(82,130306893586589),(83,106663500783765),(84,959373384130699413),(85,75263565330341245337649304),(86,13208377720165559099439),(87,279798025736176287515989475332),(88,9298280528218380640409),(91,529896372116492793978941063256),(93,9187564043223562633341),(95,11437553313642614874137),(96,188186230407953749620159610884),(98,1220079938601632886624118534208677176427077965619757156190947039698948),(99,115461787556948426411745320),(101,32237065014598666268370291335251894297),(102,10256632915856673923090),(103,10256777044239291965461),(104,873787398823288983),(105,873798943896707223),(106,1049465721267609753),(107,1121523315103948953),(108,1121514519010680968),(110,8043645209528924586047),(111,140201558532279),(112,968380584794800279),(114,819744752983539863),(115,963859941059395735),(116,963870386419859607),(117,117659959255191),(121,84630378541953475510697992),(127,959374485185831063),(128,136904634491092),(131,1247538881176502276),(132,136905305038960),(133,136901479096359),(139,108210298305266000912113711),(140,616558824179468891661940482073),(141,5050914267209786748025937901084727),(142,1080992561953177711),(143,873801142919995547),(144,623987673341370118847035482199),(146,873801142920011931),(147,986394981894971547),(148,6494033127949890166889),(149,986394983572717723),(150,136905372786872),(151,981891931754954907),(154,981891933634019483),(156,41210408619452152036791232559084658729),(157,53171411944247781251359023818839785476),(158,14130777953352347508762),(159,17047691390),(160,115461049885357061880930398),(165,101165875576984),(166,105565801160859),(167,1121513418089767048),(168,15772254405),(171,623997044324406195828131299452),(173,29231214808626033813761762493379106538569716686866),(174,1396146674501689375),(175,139654889947231),(176,2832539047179568191447542847968884303363383337),(177,4685882858026203275302),(178,12986922203042607013913),(180,136905305702511),(181,1072084487135500449676905406486),(182,58488242829943632366324622535810187268),(183,1121513417418801305),(184,9187446928192639803528),(185,106115422822564),(186,119857237680279),(191,594277113210177731492743872577),(193,5111761469121256811135197661028377),(195,12986931216290182045721),(198,23576414872910430543773720),(199,1342104578082299938),(200,105563922088092),(203,15532622428658716827673),(204,94569275646117),(205,11544101029),(208,1035929081647267990),(209,106115422822563),(211,2080894),(213,16912810024),(214,22971214066320769101824004),(218,94569275629730),(220,41377109959413638002655788231954079769),(222,139103053308052),(225,39881261968737444220050350866562555945),(226,147290334891500605585932112537883296228380032330810402523547099140),(227,13208364209916567019555),(228,479136183723396651758895032078049887854596),(229,10846928735012546469922),(231,109417084915129651676692554),(233,7748766908926631764523585796636775),(234,616566683673625941930799341704),(235,1148518522038804630),(237,16980123753),(238,1035923583082487970),(239,918837139931873428),(243,1139543212782485717),(244,272378244514415684236087730212),(245,7896035226495579611288),(248,6491103965106261146749767719919624),(251,1135028616763637924),(252,15771418724),(253,36574175475929235361177656),(254,128105722486932),(258,616566683673625941930799341720),(262,76473413496160157006807132),(263,1117020266440613963),(267,7121289989798891954336),(268,14499483151245609754628),(270,138549740413033),(273,1148521271623278765),(275,129665152975591273685917721),(276,886441844216090787694945042502),(282,1139530565444993119),(283,75262716271145516704129049),(284,33852800929542432855728158),(286,13577312605488242360365),(287,112162736734356),(288,959370087072301209),(289,11806407135271382786080),(290,127008022913175),(293,8781713157803979808941),(295,616566683673625953476275527832),(296,1144046254197366884),(299,1121526613773295805),(301,7896062248093343768728),(303,140202699579566),(304,129205636620437),(306,117579473290164895983525910),(309,15906177189),(312,4868370110340477774517897425830024),(315,117660629852224),(316,127007888703656),(317,837753097937174561),(318,275402446795499807081826725030768659699757971224625156),(319,77077212210585883121041558),(322,9335047913925221064853),(324,571695480092052858901124868393078014287876),(328,945878073062303178507988336680),(329,11216124826914795126824),(330,455617248347862550193281753182),(331,11216124835161333661736),(333,70730278001244872233148578),(335,58337681405931763935813792),(336,7084369449262349213721),(337,1080961229026295973),(338,1135028616763637933),(349,1080992569067618523),(350,628948501475221470279641948185),(352,76473708635063635065897055),(354,15704498285),(355,4685864843627895119897),(369,9187559496187856592920),(370,193141618117443482436774379524),(380,63641942656714797074280583029427388523),(381,130306893381785),(384,1121523864859762841),(394,9335115467919631769769),(395,18777536205649735363875465815851868185),(399,475423985896274857265220370458),(400,492786358704521257070243403166243065651204),(401,9335115467919698878633),(408,13208922725547043045482),(415,5111707026661965091489030016565336),(416,117110606209177),(417,36573843294908375208787993),(419,1067459227311104173),(420,16913399920),(423,106115422937245),(425,9408920470160737034395),(426,995414279200456852),(427,1121528812796551337),(428,13691789501),(430,139101912703165),(434,1135019818925662394),(440,96718234826095758131191840),(441,111225640025578958186094633),(447,76473708729634281787392075),(449,1751970081485447198),(453,846823530464121242065610408006),(456,15436030057),(460,140201558532283),(465,1144019871287689398),(466,4685882870672667492414),(468,76773873942032803559751850),(469,115461049885357058189426750),(472,279802256865864481424481378329),(474,69521425968616984666357912),(477,111225344855139287552237609),(480,8744747601617900372123),(482,70126220802706441380372616),(483,1445795135006425150),(484,9150584977888942162070),(485,16711885015),(487,131956831748201),(488,4685882870672667426838),(489,1459212463790161989),(491,1896056129751384131),(493,119860593516741),(495,117110606323865),(501,981889734610804891),(502,1720444883825385534),(503,129206912041109),(505,13691822274),(506,104466155413652),(507,108207716346633462725738560),(508,13208377722364716572713),(511,12617996333166656823363),(516,9187564033325810032694),(517,1720444883825385559),(518,579410950118638065931665465409),(519,1139547609217958041),(522,1117013668229980229),(523,108208159050418552149180486),(524,126458200121538),(525,1067474072463122637),(527,954852741670437013),(528,11806208973588639588377),(530,1677910021),(533,9150666053128334041270),(538,1121514519010189381),(546,4868357730335917113768215262511160),(547,103369872876509493860171863),(550,15436030054),(554,1148521271623344298),(557,1585318751787130912),(559,13577312605488242335813),(560,1585326998124339232),(561,128452353245149422426865732),(564,767595367802183902929842208827),(566,118210252169369),(573,631421359829732681397136998572),(574,14094897809207826440224),(577,871582331692271468410621853761),(579,1121517267924459716),(580,1144042963648618607),(583,792339660444858253688380522544),(585,16644571200),(586,131406606549150),(589,981877085327663194),(590,136901412847769),(592,99136086627472196728594502),(595,12396716465226540220488),(597,84628054292737532555870216),(598,16107839692),(601,767592345487634868557942292582),(604,1139542662825345181),(609,1121513417485918361),(612,136354207547481),(616,11806767449630455439385),(618,14228324441),(619,1042391456318183166034307522615),(623,75264303209105344922189976),(626,1080992568865316964),(627,279807093712962675748760846361),(629,132507192058014),(633,38386752372952306028978201),(634,7896071238247550353463),(635,1080983765860089951),(638,4464580491882179076121),(655,31133234465862214247587872),(656,1058466873409495223),(659,9372081025208846114927),(667,14093884479500391555131),(668,76776087668417987796467836),(669,228706942173246),(675,34155364430348514710855705),(680,14630723674),(682,594281948101736400370164080734),(688,139101174423716),(690,122609909481630),(694,927844889882189994),(695,14130701413052154830921),(700,96722920871109212194504764),(702,631420149132809441467375648930),(703,1080969474960334912),(705,5152346123481363049529385952411736),(706,139652943790294),(707,14630756442),(708,75264487766632369961230448),(710,115461787800179096549769316),(713,8782516118614831367528893548584985),(726,34155881069794665024528409),(727,911196413097328876616392999018),(735,1121524965579645097),(739,856686849419560108615469981700),(740,1040448624864493737),(743,9408915964910835785887),(744,8892375605648435757214),(747,1148554809680781487),(750,38387859393793702656196664),(753,9298280527668624695432),(755,16644964457),(759,11275280489),(762,8744810636617775857818),(765,1747438439814627332),(771,4382532011717853905142556598740806126390181892),(780,71032546349645473038950562),(783,628948501401533539093289041942),(791,314465182945309797647527518233),(795,14315182367886666858500),(808,12986931214640378028061),(809,500914421684391887159832337281681493032964),(810,4685936921013544935465),(811,75264487744112172801130664),(812,138554573168797),(820,1769956437951479812),(821,13245226149773696229417),(822,139104932913371),(829,38085258972482823352860702),(830,132507192090782),(831,28413114401665662056882202),(834,927847638929727662),(835,819747499278868537),(836,869298094726267039),(837,140203773485214),(841,139652607279199),(842,112161730027669),(843,105563317403681),(844,130303403532450),(845,1121523315103948968),(847,6490997537323502481006968720310328),(848,127007888785557),(854,220457316237342),(857,138550679740470),(858,628949711139082004442771554428),(862,864793395251150911),(867,1139530565042913444),(870,224855362748446),(877,1121523315103834265),(882,213860246470686),(893,14093884489946221781051),(896,111225344864161332294328365),(909,871575682120828413507873259610),(912,12987052825575151968288),(913,1751936541212688388),(914,217708537167902),(915,1769950939722170372),(916,188186230592479744849797677060),(919,215509513912350),(921,4685954937063872380966),(922,3547457),(923,136901815509140),(924,314469112544483328403635109920),(925,1589827299418234953),(927,3252489),(928,871585957067777768743332667465),(930,61146779990770796269367234535008468996),(931,225328059175747842285173432324),(932,279798025736176287515788148740),(933,1932058535269662739),(934,500914421684384451661505010528647624491012),(935,61146779985817826301106511651669286921),(936,59485062437015710193541775035629494276),(937,136904768676009),(939,8670942609273540518052),(941,3547417),(943,3186967),(944,3252503),(947,3449113),(949,3514649),(951,222852179060216033545761734660),(952,9187514477238241476767),(953,8117540287062723543193),(954,264946674236686412472698241028),(955,2892123),(957,3416379),(958,3416411),(959,12618608891993600540756),(960,3252519),(961,23576857594774246886965252),(962,3449129),(963,1720444882751332411),(965,3547433),(966,1139540462795399356),(969,3219787),(973,138553096568925),(975,3449143),(978,3547447),(980,3383611),(981,115461787854225593566183548),(985,9372081028507380973679),(986,139104060407995),(988,12987016785231851560985),(994,2292140088245161831827152428015638),(995,693302035834394405780672684040),(996,1135043461243666541),(998,1661879945720954960),(999,1891581668591411255),(1000,8560140527299170836616),(1002,1558296054712688666),(1004,11437274092115052650518),(1005,3514697),(1006,38387564200847579495866393),(1007,9408681751889541669027),(1009,7084121736438564184089),(1013,5172608730274814856774245351186568),(1014,38387564232361230203314217),(1015,2064456),(1017,8670960626971591532706),(1019,3394610784961766547481),(1021,11474370266987869167657),(1024,572004985794387993),(1026,7084306412612870471737),(1028,136901479940119),(1034,9372081014206616182887),(1036,3416421),(1037,3449189),(1038,9150269673678358126647),(1040,1058464673983725716),(1041,4685941425714630352969),(1044,3416427),(1045,3481963),(1049,13208440776058035019846),(1050,855785096552456355),(1054,3023201),(1055,5111736737222907958637723760074838),(1058,11806208974138462511129),(1062,19647258443769187041361961),(1066,345768095281637989147335773720146124062754),(1067,101166345371796),(1069,3416445),(1070,5571488715797311307838),(1072,136353804124255),(1074,1724945184716423224),(1075,792356889630184769490227003451),(1081,76472528052456168988524696),(1082,136353804386393),(1083,8053252101),(1084,34155954856781406968406089),(1085,16644243545),(1087,7932973754488771240105),(1089,118761551593629),(1091,8043744286523381202967),(1094,119855156854877),(1096,83571004702809),(1097,38387342839917045445427232),(1100,103366958029716177233043481),(1102,819738699427684393),(1104,31435871735624143573663766),(1105,569483248557709473859642834972),(1106,864791195288797241),(1108,16107118704),(1110,10201538649),(1112,623994323245079793242580648048),(1114,37782732302112296318607392),(1117,1720444882952609847),(1118,14094177265709348806750),(1120,111230325530100529084858472),(1122,13355951675504417628234),(1124,115461271264297046370148446),(1127,13356014728647979868234),(1129,14094177263506634293307),(1130,38388006967748492429844553),(1131,1144019870682701883),(1135,572019281995948105),(1137,111230030895670031501205528),(1139,1144028117692047546),(1140,14094393464882962882622),(1141,122606352302232),(1143,279805582112948285294753685529),(1145,990912327162749082),(1147,819747501359702073),(1149,121510532128916),(1151,990912328907735242),(1153,85),(1161,871582331840025592473989136472),(1163,8744716069821761413304),(1165,127007888736440),(1167,119861129543775),(1169,15436726471),(1171,38386863175029883291574331),(1173,76775977105069128298438825),(1177,995414279200546964),(1179,111225344855152482161532969),(1181,4868352778877179779426981237825672),(1206,959373385607217314),(1219,136903627808916),(1226,127007888523413),(1231,15503892629),(1234,1400689308939542583),(1257,31435871762646292033511462),(1261,136905372786871),(1263,34155954847763760607993881),(1276,106394106067088562367316060),(1302,1736825),(1304,136355549855849),(1305,16644751449),(1307,864791195288543289),(1308,12214804534),(1309,100063678832697),(1310,12885893184),(1311,136903896244377),(1312,1139541012148420756),(1313,1040440928081731734),(1314,972895730301067417),(1318,5152326321277028057713864044576872),(1319,106115624296602),(1320,108208048189842559987408966),(1321,139104127639708),(1322,1860047126223708230),(1323,3383607),(1325,113645742415289237530812481),(1326,71939609518613187676946601),(1328,11437445230550160171049),(1329,11437373172956122243097),(1330,972894630185492665),(1332,117659958763574),(1333,3481959),(1335,4685981958111746515017),(1336,130305752391836),(1337,13355951676603929239594),(1338,117110941876381),(1339,1121518367436087446),(1341,111234383782268798545731663),(1342,3449175),(1343,129206911778965),(1344,99135754527527126730047496),(1345,136901479940246),(1346,1558366973414039626),(1348,7139687982440575868690553035563033),(1349,8670929082530800148642),(1351,13208364209916567216201),(1352,5050867227003251756868200190886040),(1353,106115422855337),(1355,3383679),(1356,616563660731806544807962534050),(1357,136904768684201),(1358,9187406393047214530718),(1361,100616656699415),(1362,106115624263830),(1363,12987016786332369887264),(1364,210015244476478),(1365,1040432681274646678),(1366,13208377724013984276553),(1367,1121523864994226360),(1368,732933047292489057894790905892),(1370,990910679573176515),(1372,3481897),(1373,136901949841558),(1374,3383639),(1375,572013783363952702),(1376,139100973129882),(1377,136901479940159),(1378,1860056470998671439),(1379,11437553318590484504614),(1381,3449209),(1382,1720444882952658999),(1383,1540281106178695193),(1384,13208440772759499882534),(1385,7932973750639003910292),(1386,139104396091548),(1387,4868253712239013754598837222596633),(1388,38387564200847579227545673),(1389,1720444882482896951),(1390,13577312605488175194160),(1391,4169459615997910245449),(1393,194072326029406),(1394,1481740908562669641),(1395,210015244443710),(1396,1148521271623344282),(1397,75264155635163200807690392),(1398,12618036868861905264713),(1399,13208440776058035019814),(1400,14094456518567757906007),(1401,1720444883825385563),(1402,4685981958111075409993),(1403,75264118741675603613966487),(1404,4464440851153048338457),(1405,93700606277005850618298406),(1406,138553095659610),(1407,136904768684215),(1408,8191322751511597170843),(1409,3481929),(1410,828762948092846230),(1411,4685954937063872184382),(1413,139101174431892),(1414,15436415081),(1415,16107503721),(1419,9408812373322172489902),(1420,1139547609352544425),(1421,869299193969500329),(1422,70126220762173494508462216),(1423,9187514494833447706774),(1426,896368328881499156793367478314),(1427,1035947769586303071),(1429,127008358703300),(1430,4685968424769855873062),(1431,38387564200831634161197094),(1432,12987079835627641102361),(1433,14228570166),(1435,136904768659609),(1437,13208440772759567261734),(1438,13577312604388730675248),(1439,13577312605488510992457),(1440,136901815623844),(1443,13208440772759567261766),(1444,108207494967681377769422948),(1446,1720444884228071518),(1447,13577312605486161862697),(1448,111228259463237426821791785),(1449,12617996333166656675865),(1450,12986931216839938154521),(1452,5050889508714959215060229928706197),(1454,3449191),(1457,1139543212782231701),(1458,6511270041899372307519077395922999),(1459,13208364209916567019561),(1460,128656686538949),(1461,1076489516310028442),(1462,74961259993876903864107172),(1463,628949711471168441462466191529),(1465,83569595129889),(1468,76776087826070366389469367),(1469,4169450608248899690569),(1472,981884782848499766),(1473,1540314091997560919),(1474,136905372663977),(1475,3514721),(1477,14130701413602044600361),(1478,33249297426092078463115334),(1479,136904701575337),(1480,1720444884026400827),(1481,99136086640991242619002948),(1482,12101573075742046625860),(1483,3481969),(1484,38387564218867476167639113),(1485,1121517267924459668),(1486,139100771614868),(1488,11437274092115052650534),(1489,11437445232199628939305),(1491,13577366650333239763017),(1492,9371950397727291424942),(1493,65592084914384825035800735),(1494,139103053717676),(1495,1076488965346123938),(1497,14020088505352482988091),(1498,314470926191660845254394208311),(1500,131957302050973),(1501,1040435979809480854),(1502,139652608213087),(1503,103366643802266),(1504,11585127268431583174682),(1505,111225344864161881848815657),(1506,1121523313560445097),(1507,14056927951404959334480),(1508,3468379743009133297689),(1509,136905372786857),(1510,9372062999807838183486),(1511,1720444883825385566),(1513,117110270623897),(1514,131948912304215),(1515,1585388571178237984),(1517,855787295844130979),(1518,42208100563285757765769077923555033176),(1519,871582331249549624385353719832),(1520,16913170516),(1521,103371643899063402205216855),(1522,12618144953603694714950),(1523,1396176911138742319),(1525,1139539911093215405),(1526,132507057873052),(1527,981877086267105320),(1530,38387564218865824484016169),(1531,119861129764959),(1532,128654538793125),(1536,4868347823188013733157288264327270),(1537,228706942304350),(1538,11437553315291949621270),(1539,3137857),(1540,1121499123834806441),(1541,573073725540650269181977863729747258441801),(1542,1121523315103940761),(1544,1135039055814860873),(1545,131957099675729),(1546,93698835407597418945372182),(1547,11806425149670160670745),(1549,12986931216290182438985),(1554,34156102471267492534231065),(1556,9187559539076192600217),(1557,1121514519010205719),(1558,12987016786332638322713),(1559,136905304703000),(1562,128657827389637),(1563,9372081033454244331689),(1564,13577312605488242532429),(1565,812120101089506725772176728089),(1566,1135012669415194657),(1567,6198790603742216781847),(1569,864793391560163391),(1575,1144019870952112191),(1576,7010600518157178593430),(1577,115461271246285946663985246),(1580,1121515618521759768),(1581,9372026979813489819738),(1582,12987079833428014211104),(1583,9150639029325103300719),(1584,12617996333166656397331),(1585,9187451444438664585364),(1586,14631469146),(1587,11806208975238779568153),(1591,954870333856481429),(1594,111230547431525697561919578),(1596,1558297154224087069),(1597,76775607953990680858509482),(1598,1135026967227105375),(1599,13691838661),(1600,14130714927699797540937),(1601,1720444882952659003),(1602,2810185),(1603,1139531116745236628),(1604,990910129816936596),(1605,12986931214639371100181),(1606,279805884750231566270775984150),(1607,2892097),(1608,2804197857371571363849),(1609,96718751334932021290401817),(1610,1663173),(1611,13208364209916566904867),(1612,11806208975237974138905),(1615,1720444884227596335),(1617,15680241429891399876681),(1618,981874339568910491),(1619,15503384725),(1622,14630469717),(1624,1540281106246066198),(1625,100065961246871),(1626,1148544913002586302),(1627,136901949841574),(1630,104466155413658),(1632,990912328102273181),(1633,16980213949),(1634,136904634491033),(1636,117110606332057),(1638,14094132197271106232379),(1641,1585355585829437528),(1644,1121523864859771033),(1648,12618144953603694714902),(1649,12987016785233059700809),(1651,106115624296618),(1653,139101174268052),(1654,1139516821349032106),(1656,3800421132487614603289),(1657,115465181766875636000587867),(1658,1139531116543770772),(1660,1585314902892421152),(1662,1720444884228071486),(1664,9372022455321329320094),(1668,108505261770028966407053353),(1670,1148536114761744543),(1672,117658147291287),(1675,833266547921559714),(1678,1121499672852316308),(1684,122610110750914),(1685,1720444884026613847),(1687,15906414786),(1688,995399983804268701),(1690,767592345487454656394670039081),(1693,981901827359596693),(1695,13691756731),(1697,8486331036854419472534),(1698,13355951676603929239626),(1699,139100973129898),(1701,120960776315033),(1702,767595368392479715489584840816),(1704,1941701),(1705,1671365),(1709,911158025053409130018987515937),(1713,89464679944441726964629529),(1714,74960485185578815330648212),(1716,837759151493054619),(1717,103367843513966311968006217),(1720,1720444882751332407),(1721,11474739607242592477278),(1723,210015244632155),(1725,38387564200851427920691238),(1726,11476992165),(1727,1540297599121809430),(1728,92919739654292),(1730,96718677764131257345040425),(1733,1720444884228071511),(1734,12987079853769784754256),(1735,573066081850701901132260924682485511692296),(1737,140200686051494),(1738,9150409311109021220904),(1744,139101174423700),(1745,616563659809352239834249511062),(1749,131948442607717),(1750,11806479192865622122521),(1751,102265051635863),(1763,15385093524711979917386),(1765,1148544913472209071),(1766,963877533245440151),(1767,1040449724174753967),(1769,14094393464882962882654),(1771,860289794953273506),(1772,71939794188730202729169068),(1776,1540287703718486089),(1781,819742003801809045),(1785,1139531116745236676),(1787,136904768675993),(1788,130306423758996),(1789,130304745775252),(1791,1540287703517159497),(1792,121510733455532),(1793,9335137999664885350570),(1796,9335034398176925941915),(1800,139101912670395),(1802,14362288214),(1803,11584848045254686203946),(1804,14362320982),(1805,16913186902),(1806,103366442426531),(1807,11806425149670294888473),(1809,864791194214801465),(1810,1121518367436087494),(1811,8670969634171584471212),(1813,1085495615851700387),(1814,71939794188730202393526444),(1815,4685968442364458041376),(1816,72846488553457668425375913),(1817,1148548761762881719),(1818,9408807860376494784662),(1820,1067474072261640340),(1822,104465886994601),(1823,127005875314838),(1825,8523364145386782736542),(1826,127006345191593),(1829,1139528917520294041),(1831,1143983582705688649),(1833,869298094726373530),(1835,17046683769),(1838,990909029164458135),(1841,15436062822),(1842,1053964920901877919),(1843,118211795779737),(1844,846777896626626708),(1846,120960709206169),(1847,1540297599121809478),(1862,76776124715054914449670331),(1866,1080990361923018823),(1867,5152326321277028183776166408863832),(1870,14130714902957698392089),(1872,1144046261109653599),(1873,1035945570563047519),(1874,117656267817055),(1875,117656268021855),(1876,1144052858179518559),(1879,30226023524740091458338844),(1882,17047683198),(1883,1144042963648503908),(1884,117110941909145),(1885,2064632),(1886,873803341943267476),(1887,102265185853589),(1889,115461049714214774791528542),(1891,869295344672063636),(1893,792336636875754982466774286377),(1894,14094393462682865885246),(1896,579425458704555281634485403748),(1898,138554573144173),(1902,2576175537016149485648604884705305),(1903,864783495015989297),(1905,9372062987717371166783),(1908,94909827262544455701856282),(1909,9298212981914779746415),(1911,112163139387540),(1914,12349243429),(1916,14094276348199954276462),(1918,8707921659766834151599),(1920,819738703186133049),(1922,100616656683156),(1925,57732997076640522871013512),(1928,115461271264300344905031774),(1931,75263712913305982071062686),(1933,136902151209108),(1934,1080992568865448047),(1938,8633941019887630368831),(1939,122060489138370),(1940,9297996782744386895935),(1942,12214837302),(1943,122608030015637),(1946,117110941900953),(1947,990912328102264981),(1948,1058464122952671383),(1949,8670942610373790417079),(1950,70730646814523104674308159),(1953,9408902456310104449197),(1954,13208904702350293532772),(1955,111225344864161881983033385),(1956,16912678936),(1957,106663500767381),(1958,139104060408012),(1959,8855301946572114747451),(1961,6288116494234704843226664334442552),(1962,1148544913002389679),(1964,103366375317668),(1965,7896044202903743242303),(1966,115461271246282647860666462),(1970,8486367067297953923135),(1971,106663500800151),(1973,115461049885357062149365854),(1974,864793391559934015),(1975,115461271246285942704291899),(1978,8486367065097252626491),(1980,136901479956628),(1981,4612077867333056913433),(1982,72544183289049821477699648),(1983,113811936993429),(1985,1080990368768327751),(1988,8117553799512148492474),(1992,15638159557),(1995,136903963353241),(1996,1144046262451822692),(1997,93700237387201062685179976),(1998,9371999958215456432232),(1999,75264229323048209081565344),(2005,8633932013241286017178),(2010,1139543212514050236),(2017,8228243272802927886523),(2018,1117013668229980356),(2019,4685968450062046019646),(2022,846779545894019226),(2023,1135024762163880007),(2026,111230030895604057850593384),(2028,8634112156673470488634),(2029,756688308402659385),(2035,84630378686081858195890196),(2038,1445725305683058747),(2041,6653284013773808877105283510632472),(2043,102816686645417),(2048,28413003779749664155688985),(2051,126456052408487),(2063,767597786244073872459924201513),(2066,130857655902378),(2069,1544786355140821024),(2071,103366375350441),(2075,4868357730335917158780573848526912),(2076,767593555003750291345859493947),(2077,767595366990482119991082410043),(2081,16913317990),(2082,1121525515268055208),(2085,886423103283045288725422334016),(2086,878301993499820183),(2087,873799494055248023),(2092,16912924726),(2093,12885925952),(2094,14094456488886245638244),(2103,12214509622),(2104,767599597861852779397077336086),(2106,116558635663509),(2115,1080994218401947820),(2125,12986904192492857720863),(2133,1143997876692066337),(2140,1080992565644075062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2223197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd40698aab04f1 0x12f2081c5a10b46 0x6cc5d681338a12 0x168c2d080731e0a) (w 0xec75d8103041e 0xec2a681328353 0x218443a80ca8267 0x16c3c6852d13fa)) (q (w 0x330c15981b50d32 0x25544f7803b00e6 0x40c0d4813300b7 0x1cc75d89b90092) (w 0x442d1803b0b42 0x167c039837f041e 0xec75d85a30b42 0x29a42d6897a8197))) (q (q (w 0x25e44c4893f12b6 0x1c5412741339306 0x32c389803b0602 0x244c0628a728353) (w 0x11fc1ea859f02d2 0x1bc1e884c710ee 0x2e1c234871b18f2 0x29f43bd877d1052)) (q (w 0x21ac434886f0f3e 0x445de88bd016e 0x313c09f84e30006 0x93e2a288fe841f) (w 0x1c2454d8b19041d 0xec38a807f0352 0x23a0d4c0cb0e26 0x1c4c0d4820f8b3e)))) (q (q (q (w 0x1b6425e41a98196 0x1b6425f42c98076 0x1cc164854d07e6 0xec2d185a104f2) (w 0x2e5c59f84688593 0xe06435886d0f3e 0xe2625287cd167d 0x32a1c7cbd513d9)) (q (w 0xec59b81a90592 0x9645d641a98196 0x1f8c4a642598dde 0x5a437a813e8593) (w 0xebe13c803a8743 0x282a213c12d041d 0x111c7ea88870642 0x20a45cb801f0996))) (q (q (w 0x14b440d8a7d0efa 0x1304435886910da 0x1cc0b48ed51192 0x20400185a10b3e) (w 0x4fc1a48e1b09c6 0x1c742138bbd078a 0x141c022812d0352 0xec28083af0b46)) (q (w 0xd1448d43218196 0x6a438e8321084f 0xc86065812d0076 0x22344a682371305) (w 0x386c28381210d92 0x24ea11bc03b0a02 0xe438882370bae 0x4b41a483af0642))))) (q (q (q (q (w 0x32c28380450352 0xe438e43218076 0xbdc1838349046e 0x14e401c833e875f) (w 0xbdc18583af0176 0x141c28084e3060e 0x24ec34d433f8076 0xe438882370bae)) (q (w 0xd2401d8507008a 0x3b1a217c33f025a 0x260a21cc5a3078a 0x1b244e2894d0306) (w 0x21ac2cf83a08307 0x26347548b5314fa 0x1c7421c818312ae 0x138c19084b7085e))) (q (q (w 0x141c02285011c36 0x6a419f812d0076 0x2ec0ab41838196 0xc86186830715fe) (w 0x1f0c49b86e30af1 0x271411384a51082 0x1b244a689691362 0x358a19fc3490076)) (q (w 0x21043c489370b56 0x273c01d8c11044e 0x25cc4dd8a0b0692 0xc34190833f12ae) (w 0x60c36e8b8f060e 0x32e04080cb0352 0x4664f384a50231 0xec13c86d70195)))) (q (q (q (w 0x18ba0c1c0cb0bfe 0x25a44c189c51d4a 0x13bc5ee41a9929a 0x1b244ab89cf1d52) (w 0x4fc70d80030352 0xc860c18eba8353 0x8be2cf85a3045d 0x87e01d821f1329)) (q (w 0x5c5108bf51435 0x28a410f8bad1f6a 0xd445ce8397016a 0xec6be8275045e) (w 0x25c41908a090196 0x60c17889b906ce 0x168414d422f8022 0x15146f9859f0b46))) (q (q (w 0x4bc02d42758076 0x3ed42a6854f037a 0x286a0dec03b1a76 0x6f45108bf50b3e) (w 0xe5c1ca8a2904ea 0x282406583510666 0x440c189710642 0x17c02d41bd86ce)) (q (w 0x5dc1f58131026a 0x1684039809e80b7 0x321a09ac03b0b46 0x4d40bb805b1d7e) (w 0xbc44dc822f037a 0x171471f82d705a6 0xec05c80c31316 0x60c4aa83210196)))))) (q (q (q (q (q (w 0x3e220dec4c50022 0x26e2117c03b0a8a 0xb5c169805b05e2 0x9e202dcd111c7e) (w 0x171402d81350596 0x10b411780cb0076 0x16e00881830642 0x373409ac0730979)) (q (w 0x12f214dc03b01ce 0x16c16b803b194e 0xa6a1cac0cb0b8a 0xe547228e3f02f6) (w 0xbc45aa89b88537 0x203c817805b059e 0x330c4308cb114fa 0xa6c296854d175a))) (q (q (w 0x2554065803b0b8a 0x8bc4fe81bd098a 0x440c1842d0642 0xa6e3868a2880b7) (w 0x40044dc870d0b05 0x8bc02d898b10c2 0x255421683211346 0x16e26280110306)) (q (w 0x78c3e583d30b61 0x3ec13282c3012e 0x1d6c3d28479094a 0x1fc43fc8bc91032) (w 0x27f44308acf0316 0x20401d84af0072 0x26e416e8a21098a 0x255415e801112aa)))) (q (q (q (w 0x3bba04bc0111316 0xd1c3248d7d0d2a 0xd9c50d8d47149e 0x1e944358a631b16) (w 0x2d4c17087f914fa 0x1d4514886112e2 0x189451080970e1a 0x282406587b51f6a)) (q (w 0xd440de84c512aa 0x60c4c5832100b6 0x26540ef40978022 0x1df428b810d1f9a) (w 0x27f44308acf0fe2 0x14b42a68545175a 0x255401d898b012e 0xd4426280110306))) (q (q (w 0x77a04bc32100b6 0x145c0868333043e 0x218465887f10efa 0xec296854d175a) (w 0x2ba207dc351098a 0x4720f1c39704b6 0x28a430f821f8b3e 0x27f407d8fb503c6)) (q (w 0xd4404b85c504ea 0x60c065801100b6 0x21d40de84c50642 0xc8202dc183098a) (w 0x27bc01d85c310e6 0x32c0c1801100b6 0x27bc2e184dd048a 0x60c065801100b6))))) (q (q (q (q (w 0x25e081803a80b7 0x25c75c80d50091 0x153466180cb0306 0xc8401d805b1a96) (w 0x3561848e6880b7 0x262a07dc3750271 0x28a44dc80fb07be 0x25c4304870b0e2e)) (q (w 0x15345d68cc301aa 0xec05980110a5a 0x2f4c2d181b481f7 0x3ed435b816106c2) (w 0xec4b886090e16 0x12209cc9cd13de 0x16c28185070206 0x1d437740498076))) (q (q (w 0x4e4024807586b6 0x218427180cb01f6 0xec00885070a06 0xec2838ebb00b6) (w 0x142402d404980b6 0x6bc78240fb8092 0x1c2c37c8a288207 0x38fc16b860906ce)) (q (w 0x168475d85a301c2 0x2a9c51041398b8a 0x273409c8d650bfa 0x62c01d899f0b46) (w 0x21ac40789551372 0xb7428787c482c3 0x262c4fe8a2106ce 0x38401c870b0e0e)))) (q (q (q (w 0xb042708a290172 0x4401d842d0aae 0xee41b489a28307 0x1cd40fe833706a2) (w 0x2884252859b102e 0x262c6b282dd0bfa 0x6f64aa89b90316 0x116c0f881070125)) (q (w 0x1cd401f80fd1916 0x25c41b382d9170e 0xb5c169886f10e2 0x6f407081391c7e) (w 0x60c0b087670f0a 0x267c1bf89b90316 0x16842cf85c50b82 0x138c04084af1d76))) (q (q (w 0x170c0248955115e 0x4402d89cd0196 0x1b5401d80fb0b46 0xaca024c0cb00b6) (w 0x21ac40d85b1034a 0x284c0408a1b179e 0x155c01c8a290092 0x13041f285231412)) (q (w 0x18942a2842d1e6e 0x16e01d80110dd6 0x71c354823b0359 0x2e5c18e84530b62) (w 0x78440d8b5d0ef6 0x21a4436837b176a 0x1bd44c5808510d6 0x1c7c09b86651b42))))))) (q (q (q (q (q (q (w 0x16c32180171442 0x22bc04086250dd6 0xe451480491426 0x28242ab8529021a) (w 0xf9400885231346 0x15142168f370982 0x4f4641405b8076 0x1bbc19b835b1372)) (q (w 0xe451489a300b6 0x148c2ab8529021a 0xec008842d0a8a 0x10ac17c8dd280b7) (w 0x294c56a8a1b1e3a 0x155c02d87b51982 0x12421685450a46 0x4401c8a290076))) (q (q (w 0x184152405b9d76 0x27bc43089d28127 0x352c4e684e30a06 0x32e04080110076) (w 0x10b401d82c10de9 0x29ac4368ebb0022 0x704504866515de 0x3ee00880491426)) (q (w 0x2d742d5883b1e8d 0x284c0408b6703d2 0x444c58a090092 0x274c4e64107851e) (w 0x15ac0248a130102 0x4e6008805b13fa 0x1ed44d1836f1799 0x4451480491426)))) (q (q (q (w 0x19bc42a413d9d76 0x190c17d8a1b0866 0x4e40dd813d0dd6 0x20426480430caa) (w 0x282475d80491426 0x16c4fe89ef0ad6 0x10e00889b91452 0x2a5c6798c831345)) (q (w 0x4e6406880b0efa 0x262c16c81c102c5 0x58601d83df1992 0x25540c5887b0b2d) (w 0x28a4160813902c2 0x27f40248a13085a 0x14b44dc897100b6 0xec75d854d1986))) (q (q (w 0x277c4e641398022 0x12450983df12aa 0x1534661852d12e2 0xec75d870b1442) (w 0x188c50d41618022 0x9540f4865b0cba 0x262c5b681a51afa 0x1c2c510828f02c2)) (q (w 0x15345d68cc30272 0x284c040842d0076 0x26e44b88ebb0092 0x16944b641398022) (w 0x32c50d83130b4e 0x262c08381c10cba 0x25c40248a130076 0x32e09c80111372))))) (q (q (q (q (w 0x41e37786990565 0x305c3e182271399 0xbd44aa8107066e 0x169c2d2807310ae) (w 0x41e4b88ebb0076 0x2f4c15984d112a9 0x13041f285b1034a 0x58604080110076)) (q (w 0xc5c19b84551345 0x2cc4aa82e7182e 0x1cd4539820b02c2 0x20e4421881b1052) (w 0x189c32e80271076 0x20406581071436 0x25c450480491426 0x1c2c51081391372))) (q (q (w 0x9e008803b1d76 0x1c7c0398ad30085 0x171c50d85a70b4a 0xc7418d810d0a26) (w 0x1e7c3bd877d203e 0xb043c3886b10d2 0xcdc1a889a306de 0x124457842d0076)) (q (w 0x26e475d805b13fa 0x1bba021c0111452 0xec75d804303ce 0x25c409c80270e3e) (w 0x9ac2b040278022 0x1bbc51480fb1316 0x28841ad89710e1a 0x4475d80270e2e)))) (q (q (q (w 0x1d1c72989a28087 0x30e44c583d5021a 0x2d9c4198c970a2e 0x21b45ae877d172e) (w 0xb0437a886b10d2 0x22bc040842d0cca 0x16c4fe80491426 0xec38b8a211412)) (q (w 0x8c414d80111d76 0xd6c021852d175a 0x25c475d803b004e 0x1f744e640278022) (w 0x2302021c0110a5a 0x255402186ef0c4a 0x1bd44368b970102 0x199402d89fd0aba))) (q (q (w 0x440248a131452 0x27ba021cebb06b6 0x10c72589cd14de 0x3aec0248a130076) (w 0x4451480271412 0x2a22021c69d0e3e 0x354452040cb894a 0x286c07dca53016a)) (q (w 0x20445cb86a70cba 0x273443d84a50196 0x12450980810076 0x189475d805b13fa) (w 0x444dc801112aa 0x2cf43a7859a820f 0x2e5c40784290942 0x37fc3fa8a7d15ca)))))) (q (q (q (q (q (w 0x273451984a5080e 0x41c72589ef10c2 0x284c040803b1372 0x3aec02d89fd0092) (w 0x189400880271412 0x41e0218ebb0e1a 0x2cc5d686ed01a9 0x2c0c20a8b928273)) (q (w 0x4e44e68dff0fea 0x284c0408e4b13de 0x9c02d89fd0092 0x58601d8ebb0022) (w 0x38f41058e171315 0x286c71686231bb2 0x9c216865b0cba 0x268c3778361066e))) (q (q (w 0x32c406877b0f6a 0x26e40b0895509f6 0x284c75d81070e1a 0x10c02d89fd0092) (w 0xa9c10341638022 0x2b740db82810406 0x2d745cb81630b72 0x114065880f1022)) (q (w 0x284c04084fb0c06 0x9c02d89fd0092 0x10c38689b90d3a 0x1bbc008816112aa) (w 0x444e681071d76 0x248c2c084da820f 0x12d407b88730172 0x1d9c01d82b30142)))) (q (q (q (w 0x273443d87b9101e 0x262c16e87f713de 0x2eb437681b3205e 0x25540c581070a5a) (w 0x10c38689b902c2 0x16c4fe80490076 0x10e0138ebb0022 0xee41de823b0cd1)) (q (w 0x1cd4397845b030e 0x21bc43880bf170e 0x3b8c6b882dd022e 0x157445780811316) (w 0x444dc818b1452 0x1bba083cb5d0f3e 0xabc5d680b515aa 0x45e01d82f3205e))) (q (q (w 0x45c4c581070f9d 0x26e4013895510f6 0x284c4e688230e2e 0x1c2c514855d0092) (w 0x27f475d80431442 0xd04040801100b6 0x165a083c03b004e 0x2e1c0c5831d0a26)) (q (w 0x21bc4aa887b0ef6 0xdbc6418e4b10d2 0x1bb437589a3027a 0x9c083833706a2) (w 0x28a42ae87171372 0x3aec0218a210e16 0x4402d89fd0076 0x10e6408af2804f))))) (q (q (q (q (w 0x194a02dc25d0e51 0x3a5a083c189030a 0x45e61789cb09f6 0x16440628c610e95) (w 0x270410a87230226 0x18542fd87490b8e 0x10cc2188c790e02 0x7c3548b3f0d4e)) (q (w 0x206c4378c751faa 0x20a43be877b14fa 0x21b45cb8c3910d2 0x374c4358b5d1692) (w 0xcc2062c081177a 0x1fc00180c50c4e 0x2d745a483f7022e 0x1240408dd310d6))) (q (q (w 0x2ef409f871302d2 0x9c38a8027011a 0x412c5fa9070818b 0x40e462788a51da2) (w 0x21ac473879f196e 0x5f405c8f6f0b16 0x6dc26c84dd0aae 0x5a42db85b907f6)) (q (w 0x3004001803b0a02 0x157406e4117827e 0x29ac43686f50dee 0x45e09f8169022e) (w 0xa54050876701e5 0xbdc7bc81e510d6 0x13cc17387331722 0x293427b896f0316)))) (q (q (q (w 0x30bc50c89b7009a 0x2040088c01022e 0x4fc04681690092 0x1c5403f80031632) (w 0x9c389803b018a 0xec0628b19081e 0x1fec81d40c5804e 0x3ce508898912de)) (q (w 0xfe208bc83d167d 0x1c24062413d8cd6 0x92c6ec40c5804e 0x1c9c027843682c3) (w 0x454089872f0f26 0x11fc1ea8263032a 0x16e42db831b063a 0x21ac4348b5d0ef6))) (q (q (w 0x13b4241404f8102 0x25ac58c89e91d46 0x21c45c387351c3e 0x4564a7871310de) (w 0x1e1c280822f13ed 0x1c4c4d981151d9a 0x45603f80030076 0x3c60a8ecb20e1)) (q (w 0x137482280b9114a 0x1c543898b190a02 0x1c2409f807f0006 0x71400641638076) (w 0x13c27685930672 0x22044b389651872 0x2e1c4368b9712d2 0x16dc1ea847f10de)))))))) (q (q (q (q (q (q (q (w 0x62c040886b16ba 0x1bdc43887351c3e 0x13b45f141838cca 0x6ee27d806e835b) (w 0x2a8c00641bd9382 0x2afc27681ad1386 0xc3058183037a 0x21bc5c38a7d00fe)) (q (w 0x58c5de85b9036e 0x2045ae85b707f6 0x21ac3cf88710e6a 0x1c5408a86650dee) (w 0x1c24024813f085a 0x12a0c1c027018a 0x13c63c8c390672 0x60c4a5894d10fa))) (q (q (w 0x1fc001860b177a 0x21b45cb88690efa 0xfec0b183d508fe 0x1cd40408b5d0b6e) (w 0x1bdc435879f10e2 0x10b438a81150cca 0x9c0628709027e 0x32dc5f1404b8092)) (q (w 0x138c473855700de 0x1514117824f0a46 0x25e2027c07f0076 0x13b4567800d1012) (w 0x12c4d789ad1286 0x29f43cf8163009e 0x21c439a886f170e 0x16dc1fd85b9036e)))) (q (q (q (w 0x20437b886b16ba 0x12438a81150cca 0x314384813f085a 0x2c64822404b804e) (w 0x29ac43686f504ee 0x199465b81b715de 0x235c7b28c4306de 0x1fc0018709027e)) (q (w 0x12c1b3803b0e2a 0x12e01380c50092 0x31e402984570391 0x1cbc3c9843b086e) (w 0x1c4c58c8f82809f 0x62c0b5804e80a7 0x2a0c02680b909ee 0x25bc07981bf0b12))) (q (q (w 0x6dc23f83d500a6 0x1df45c385b90b6e 0x21a4437887116ba 0x2040088b9110d6) (w 0x26dc61788ab0c16 0xc0248a110e2a 0x12c384813f00fe 0x9c01d80c50e26)) (q (w 0x155c7128ea08023 0x1e7c8228afa809f 0xb9c0278c8310d6 0xfec2da805312de) (w 0x1fc001836f185e 0x28440088715136e 0x12c384813f0092 0x9c01d80c50e26))))) (q (q (q (q (w 0x13e8228d4c8023 0x2c644f68abf1395 0x2622079c7130076 0x29ac2dd81c1208a) (w 0x3cc4b7804f0f42 0x1c2409f836f0022 0x26dc508807f0006 0x1c4c02480810096)) (q (w 0x4601380c50e2a 0x141c20781391a95 0x9c008804b8076 0x13e47d84bc8023) (w 0x31601d80b30a0e 0xebc53240f3804e 0x215c19b884d0006 0x16942d380730566))) (q (q (w 0x82c1a4828f0076 0x4401381e11afa 0xacc02b84bc822b 0x16942d380730d32) (w 0xe411b81e10076 0x22740e08b2f027e 0x7da02bc2b7075a 0x12fc0f4846f034a)) (q (w 0x1694039865b097a 0x8dc02b85a70c46 0x704597813f0072 0xd2414781152086) (w 0x124040842d0076 0x22741d68011004e 0x4fa02bc0f3056e 0x4560e08ac70e1e)))) (q (q (q (w 0xc6c00186d90ead 0xcdc387813f06ea 0x35f403982b310ae 0x188c2d285a70416) (w 0x34fc68e41638076 0x674159416b8b4e 0x95c0d441839a3a 0xadc0b5803b0306)) (q (w 0x19145f680b50e1e 0x2d9c32d81630c8e 0x1e743d0877b14d6 0x10b401d9043022a) (w 0x4401380490102 0x3cc15b889d03c2 0x1fec563405780ae 0x410c0e0813f0a4e))) (q (q (w 0x9c02480810e1e 0x3cc15b889d0022 0x34245b3411580ae 0x58e1a490431daa) (w 0x20402b811502d2 0x15e00880270092 0x45600880492085 0x3e7a0b5cc11139d)) (q (w 0x29dc55788eb066e 0x14fc70d81370dce 0x2e40b380c30e8a 0xc1c53082c306ce) (w 0x1b244a689b105c2 0x1aa4140828b02d6 0xec76a801f0d4e 0x70402b80f30022)))))) (q (q (q (q (q (w 0x1e9440f885b1032 0x2d9c5ae883b104e 0x2040138169022a 0x2bc200fc0110692) (w 0x1b2470d82511716 0x4401380810e22 0x45600880492086 0x2cb41bd84df0005)) (q (w 0x7044a6825105c2 0x454388813f2086 0x3cc00880270092 0x26c4364801f03c2) (w 0x3ca208ac0570d92 0x4fc3d98b2d09be 0x273a09bc2b70e22 0x70409b89f119e2))) (q (q (w 0x255c4dd8a1505c2 0x9c024801f022a 0x15c07981e10022 0x45638c89ba803f) (w 0x45436487191361 0x440138057003e 0x14045c281aa803f 0x7c00880270076)) (q (w 0x14e436482c880af 0xadc70d870f027e 0x3cc008802700ae 0x27d202bc0270e32) (w 0x271450282bb11aa 0x1a4c44687dc822b 0x1b8465141378d92 0x155c37a87dd10da)))) (q (q (q (w 0x4fc1288137076a 0xec4a685010e22 0x30b209bc6c9138a 0xe4407891f111a) (w 0x237c034813f14fa 0x13ec09b8e1b080e 0xd24364894d138a 0x1c440134069a086)) (q (w 0x2b7411e8728826f 0x14d45ae8b97015a 0x1f74435886d08ae 0x2044ff815f0f56) (w 0x255c4599043003e 0xd242528a0b01e6 0x443d98027027e 0x2c7a056c04900ae))) (q (q (w 0x14b45cd84871bd6 0xed42bd85570fba 0x4fc40a8501015a 0x1a44ab89cf026e) (w 0xec1d683492086 0x4401380490102 0x1a602b82b701e6 0xec61b85011029)) (q (w 0x2847f38b1e815b 0x2aa09bcb9b090e 0x5ae237816798fe 0x137453b84911245) (w 0x12fc05080f70172 0x203c3b3813702d6 0x8dc09080cb13e2 0x13ec056803913fe))))) (q (q (q (q (w 0x9c15b803b187a 0x12482180570692 0xb744e7801f0356 0x444dd80f312ae) (w 0x169c53f40ad80d2 0x2814090c4bf01ef 0x2e5c09b8ba702d6 0x32c40788110ece)) (q (w 0xe40c584fb13ea 0xb7408c8501186e 0x1b244d8894d138a 0xd2482181ab015a) (w 0xadc07980490076 0x15c0088069003e 0x2bdc58f401f804e 0x1cc3b88dcc80af))) (q (q (w 0x2b60708d4280d3 0x273c4f88c7d13a5 0x2a5c0e94119942a 0x2afc08589d282d7) (w 0x5aa0c1c5630217 0x5ae3b4876314d6 0x62c01f80b901ea 0x6ac50281a10142)) (q (w 0xd5c8228f791362 0x13ec0c18e1b0e32 0x410c01d870f027e 0x3d6364894d05ee) (w 0x2abc4c380f70229 0xec09f88df1c36 0xd2436489c52086 0x2e9c07b8a04822b)))) (q (q (q (w 0x26c43dc8811172e 0x271401d8711130e 0x60e3648039111a 0x386c0cec73b19c5) (w 0xe44fa888d0306 0x1b244e29043022a 0x25344e280f50692 0x12407980810d92)) (q (w 0x7c82c802705ee 0x150c25d40f58022 0x2b7208ac03b1f22 0x2e5c577823d00b6) (w 0x21b429a805b96ba 0x27fc3d587dd10d6 0x1dc228811502be 0x181438e81e1075a))) (q (q (w 0x1ecc40a8501155e 0x22cc821803b027e 0x273c60883491416 0x3b542d28f3a822b) (w 0xd2420b8b3f07f6 0x6a407b81688353 0x203c4088b5d172e 0x1c444c389bb0196)) (q (w 0x273c27d803b0a02 0x45401c89ff0692 0x416417b80f312ae 0x2040248027003e) (w 0x1d020d4c01101ea 0x6dc53e8d93101e 0x6a470d81191bfe 0xd2408a803913fe))))))) (q (q (q (q (q (q (w 0xbdc02490430102 0x13ec00f9059004e 0x3d44e780f312ae 0x3aa408541158022) (w 0x410c70d870f027e 0x42e4e7895709f6 0x28405c816b01f1 0x4fc01f82e7143a)) (q (w 0x6ac8228f790342 0x1c641ab870f1376 0x273c27d81150216 0x416417b80f512ae) (w 0x44079801f2086 0x20401d8049004e 0x20446c687aa8023 0x30ec3e98b03152e))) (q (q (w 0x2d6458f401f89f6 0x27047bd89a8804f 0xe22024c97b128a 0x62c28f40818c52) (w 0x1b2444689b113ea 0x84c108877481e7 0x3f207ac1110226 0x62c17384ab019e)) (q (w 0x31e43bb8186819f 0x42e1708a6081f3 0x45639287810395 0x4660a98363055d) (w 0x54e03e80790ac9 0x12940b5d02b1bc1 0x6a65ae8aac830f 0x4fc5de8927135d)))) (q (q (q (w 0x1fc38487150006 0x13a4252858713fe 0x6ae4fd89e51386 0x27d40d5871315f9) (w 0x6b658c8afc8357 0x32b44ea89f50356 0x121c44185528357 0xc4466c41bd8a02)) (q (w 0x27d453789c2837f 0x4fc16389ae838b 0x1fc38487150006 0x2abc4f2858713fe) (w 0x71e4c0830b0bfe 0x13438481c5027d 0x1c6462d41c58d9e 0x1d22051c4c50146))) (q (q (w 0x20ec67c8b3d2136 0x65c2528635101e 0x1c3c4d789fb0316 0x14f429f80a30e22) (w 0x6ac44d81c513fe 0x27dc2ec898109f6 0x28e4fa89c3038e 0x9e24380271735)) (q (w 0x14b40e380a313ca 0x27d2051c0ed0356 0x71457e4197835a 0x27d44fb819713ca) (w 0x2c74137893a832f 0x2f2c2ff8e45078a 0xc2c02280a3032e 0x1cfc39240a381da))))) (q (q (q (q (w 0x2b9421481850082 0x129427484070b36 0x2c7c1ee82608083 0x2bf20cbc4871736) (w 0x27fa0d5c9f50e12 0x29bc36489e51632 0x270c4fa81ab027e 0x18044fd86db13ee)) (q (w 0x3194051894b037e 0x1b9431b89368147 0x387c5b289e4835b 0x5bc001894b0a8e) (w 0xadc16d837500fe 0x32b44ea80a312ce 0x1a6a0dfc9af027e 0x71665689d50146))) (q (q (w 0x3d1c35786390275 0x21b44388b970e6a 0x27dc33286551722 0x126c4fa889b038a) (w 0x28c4b389af051e 0x37400181bf1302 0x103c4a540dd827e 0x28e051896705ce)) (q (w 0x26bc051807f01b9 0x2bf438a8cad13aa 0x13457e40a393ea 0x1364fa86cf0146) (w 0x1d8439240a38356 0xbf406982d281bb 0x38447048fcc8277 0x6ae2a68bad0a8a)))) (q (q (q (w 0x2c9a0dfc54f15a9 0x48c47941c58cca 0xc2091c545002e 0x29d405a80770786) (w 0x2c2a018ca530c92 0x2fac36383c3050a 0xc47468bad0442 0x1c3438a87170246)) (q (w 0x15482e403186b6 0x8d44fa889f138a 0x15636f86c5140e 0x25544fe855d0fb9) (w 0x15451089cd1426 0x15675a887b0a5a 0x25d44c781c115f1 0x28a44e88a1712b2))) (q (q (w 0x7160e284f68247 0x1b4c042c0851345 0x7147ae886b1596 0x69416c80550246) (w 0x29fc7778da11616 0x182c75c807710f6 0x169c0ed87150e2e 0x153438680310f1a)) (q (w 0x90202ac35b0dde 0x3ec02a4123860a 0x26dc16f898880ab 0x2d4459f896081f7) (w 0x71e36289c4838b 0xe405185591c31 0x72e5e38bb28393 0xfc21080dd019d)))))) (q (q (q (q (q (w 0x724753813e819f 0x4fc01c80a281bb 0x3f1a0e4c5630ab2 0x7244b241d38022) (w 0x78e0e489e883b7 0x5d205dc0bb0259 0x54c38341e5828e 0x16942d380a883cf)) (q (w 0x167c50a40a9930e 0x2e1c0658d4483d3 0x1a9c41c88411052 0x7a450e81691daa) (w 0xe405187111376 0x17a44ab84fb1822 0x288c4e780c51416 0x31f40b589f083d3))) (q (q (w 0xe46a981bc83e3 0x6f42378120837b 0x5a4090c501032e 0x4860908ed4832f) (w 0x38942d383d91531 0x155c0e78027090e 0x1ee42cd80cb0a5a 0x20e44208829170e)) (q (w 0x28c0cb81210d4e 0x17a44ab84fb1822 0x16cc51189cf1416 0xec61e89bb03d2) (w 0x30f40f88039018a 0x255c27d8c110072 0x1c440f489cf018a 0x394826904e837b)))) (q (q (q (w 0x6f638781bc81cb 0x1f720e7c44b0c45 0x1342fb801f086a 0x7a640a8a22803f) (w 0x2e1c2ca85570769 0x2ac1fd8833104a 0x28ac013852d0a86 0x13ec51184a51416)) (q (w 0x7a428080c512ae 0x1da055c1bd142a 0x3c5a03bc4870a86 0x95c32c808b042e) (w 0xa402b83f118fe 0x30dc2d380771532 0xa6280808f1256 0x2ac014860516f1))) (q (q (w 0x3140de81e90a02 0x16a02bc7ef142a 0x21ac43685350a62 0x30440af87ab0fba) (w 0x28ac45983ad139e 0x17543d980c512ae 0x1345058a23142a 0x1360f081bd00ae)) (q (w 0x1ad402dc501186d 0x13402b80c5037a 0x30440af801e809b 0x3144ab8a2b0d6a) (w 0x6f402b8a151446 0x7e3f7804d12e6 0x2e5c59f859f1da9 0x288c50585eb10da))))) (q (q (q (q (w 0x28ac00f89cf0dea 0x2694602404d837a 0x1b3c10f804c80af 0x6f4754801f1456) (w 0x1de0de871c809b 0x22e18785ff0789 0x3ca41e8820f13fd 0x30c21381bd1456)) (q (w 0xc3c022808b131a 0x13b4026897300ee 0x27c400f80c512ae 0x13740be80e4809b) (w 0xc1c55785c309b2 0x13400f80c50a02 0x1de03b801f0d36 0x13403b85ff16dd))) (q (q (w 0x14e200fc1bd003e 0x3140de81570a02 0xadc38c804d803e 0x276c4c64077803e) (w 0x274a03bc01f00ee 0x17640de8a2b0ac6 0x1dc50a8a0b139e 0x32dc1b3885c8117)) (q (w 0x6dc04540ab9506 0x28ac2628fcf0156 0x22e03b8a15037a 0x133c3fa8a6b14a1) (w 0x2f5c09b40ab8172 0x21ac4378767170e 0x39456186f881cb 0xb9c61e80771456)))) (q (q (q (w 0x26ec0de8c3712e6 0x22c4f885010e32 0x3960628957003e 0x176c0de90450451) (w 0x1dc50a8a0b12e6 0x12ac3b48a6b07f6 0x155c7128a770172 0x255c4e7803f01ca)) (q (w 0x30dc4b989bb018a 0x14040de801f0e32 0x3baa072c08b13e2 0x176c51585b9208a) (w 0x25cc03b8a151416 0x6f400f8719186e 0xbdc77a41378a02 0x1e2c07e81ed0142))) (q (q (w 0x4dc41288270ed6 0x273c072803f036e 0x30dc4b985db05ce 0x140438c89bb187a) (w 0x282c0de808b13e2 0x285400f80c512ae 0x13ec4e7407780ee 0x134062895700ee)) (q (w 0x16a200fc01f0e32 0x7c01d404d98de 0x1de00888ce803f 0x25e44d9813d12bd) (w 0x1382045c9b5136e 0x37c072c413048a 0x4de2eb825f15d6 0x40209ecf5504bd))))))))) (q (q (q (q (q (q (q (q (w 0x1ac3cc41578812 0x6f6008861282fb 0x14520f4cfdb1009 0x210449b41f18022) (w 0x1aca0fbc4a5044e 0x260c2838d4b0272 0x7f601d816f0076 0x25ea101c71520b1)) (q (w 0x1c544bc818b030e 0x29a43898989130a 0x2ccc58c897f09da 0x61e82c81fd127e) (w 0x81e82c8b191665 0x263c666807f0005 0x166c4058a970e12 0x263438a89790316))) (q (q (w 0x25fc27684a51e5a 0x81c53481fd127e 0x2f2c4c4420792f6 0x41620c3c187040e) (w 0x167c85c42078e26 0x7f449f897b03ee 0x256c4c185eb12f2 0x25f41038989030e)) (q (w 0x4ca0fbc20320de 0x1a740c381fd0e2a 0x313c74e88d28267 0x256c0fe893f12ee) (w 0x61e4bc898f030e 0x7dc0fe80270265 0x263438989890076 0x263401d85451e5a)))) (q (q (q (w 0x1fc0c341339e5a 0x1bc40998b810406 0x3cb44c687131312 0x4cc384898e8267) (w 0x198c3974133a0b2 0x285c01c89f6830f 0x28c2a889fc83ef 0x7f655a81348147)) (q (w 0x2a941a78175149d 0xe1c3424203870a 0x7960f28334840f 0x295426786670ea1) (w 0x83e55e83ff080e 0x2eea0d5c54f0355 0xbc416742178172 0xf34071814a843f))) (q (q (w 0x52e178846d154a 0x12342458b010665 0x89e2d385a50c42 0xacc15783030369) (w 0x2543b741b5868a 0xc741dc83b70466 0x295c39a87d90636 0x212442388530ef6)) (q (w 0x8cc18d409586d2 0xdbc01083b30cd2 0x8a61ef803a8043 0x162117c7490d51) (w 0x31c4af40598cd2 0x8ee09f8a28846b 0xcca120c0031345 0x9162d2861b023e))))) (q (q (q (q (w 0x27744df88ef128d 0x1c72125c9ab12c6 0x93e36f89db0406 0x94655d8327013d) (w 0x19f421f84a9092d 0x34fc1288037153a 0x261c39b85850832 0x93c2d383ef208a)) (q (w 0x245a128c03b0b4a 0x13ec4a442559a7e 0x14cc0f8425789d2 0x122437a425b8efa) (w 0x28c09f825b10d2 0x93c05182510aba 0x93e36f871d027e 0x93a128c5a51e71))) (q (q (w 0x2d3c4f642038406 0x1dca127c9651382 0x1fc00f42618a0e 0x32da101c20304c7) (w 0x766101839703b2 0x67e0cf81e517b5 0x7961018397196e 0x368c0a383531949)) (q (w 0x79416b81d717b6 0x80c387839703b2 0x80c1cb8aba83af 0x3eac5d781e683b3) (w 0x39720f2c335197a 0x7947b38d1107ba 0x3841ee848683cb 0xec0eb81d903ca)))) (q (q (q (w 0x41120ebc203072e 0x2aea0ebc1d70b3e 0x80c1cb8cb7033e 0x7742cf822a833f) (w 0x5240ba82d704e6 0x5261cb845515d2 0x9cc0ee859f1f55 0x32dc55d8175066a)) (q (w 0xe5c049814902aa 0x1c240cf81d70406 0x1c2410140938406 0x410c07987ee8293) (w 0x138c079cf491c36 0x154c23784bf033f 0x67c25e41d782aa 0x34c7a58ae903ae))) (q (q (w 0x2f142d282511ece 0xbfc168803b0fbe 0x80c38883970126 0x15f20a4c149003e) (w 0x3eac0ba805d028e 0x30243ef82d10292 0x80c1cb809305fe 0x3c5c0ab8d108127)) (q (w 0x3eac09583e1011e 0xadc5e2883505a2 0x23400f803b00e2 0x51e60482ff0126) (w 0x52630085ff0575 0x3d2470d81b90fdd 0x1c740abc4e3003e 0xe41808385011a)))))) (q (q (q (q (q (w 0x24c0a48aaf0dba 0x51e0a3803b05fe 0xe40a38b0d1f39 0x1a6c049808d003e) (w 0x3f0a0a4c1470076 0x1c478b8e250726 0xaea0bac03b0126 0xf842e180ad1c56)) (q (w 0x3e442438e0102ea 0x24c01d8149155e 0x18620a3c2f7028e 0x51c2d285210b4e) (w 0x1302049c03b0126 0xccc69f846708ca 0x1a2c68041478c42 0x188c6fc8d3e8293))) (q (q (w 0xc9468e41758666 0x51c0a481750442 0x169c1f7809f02f6 0x3c6a0a3c5a50126) (w 0x16940a3834507de 0x5d62808c62828f 0x3a4283893304c1 0xc9c78d40e982ea)) (q (w 0x51c2d385a50136 0xf6c23384c0833f 0x37ec03141b98896 0xc9c0dc86231bf2) (w 0x26c08f81770292 0xcac2d285a70256 0x6e60cf8093028e 0x188a0ebd0250981)))) (q (q (q (w 0x6e42a9843f1bf2 0x5240eb811f0256 0x26c0498177033e 0x51c19585a70b4a) (w 0x153404e81ce8373 0x75c0dc870914a6 0x26c08f819f0292 0x5dc2d285a70256)) (q (w 0x47e04981470656 0x34c408f83f500c5 0x188a0a3c11f03ae 0x75c0a3847308ce) (w 0x169404d8334828f 0x51e08f85a7028e 0x380400c848d0fe5 0x89411080711c4e))) (q (q (w 0x26c1948d1c80e3 0x51c2d385a50442 0xfbc074809e8293 0x18c2d2809300f6) (w 0x8840a4832f02aa 0x3a608f85a7028e 0x138c079811f149d 0x27c0ba84bf01a2)) (q (w 0x11bc074800b01ee 0x5545d68063003e 0x51c03882250442 0xcbc2d3859f0b4a) (w 0x3ca005c11f0292 0x51c038801f149e 0x2c13081490b3e 0x138c08f85a70b4a))))) (q (q (q (q (w 0x2c09a807f0a02 0x106a005c5a70b4a 0x47c5b5407188e6 0x6d438e40d18016) (w 0x1a2c33e807f07ea 0x3442d2809b024a 0xec005811f0b4e 0x189c2f481168017)) (q (w 0x27b44f389c100de 0x129434b409b93d6 0x12fa068c5950b2e 0x3a6280817502ce) (w 0xc2c37884270e39 0x45e01d807f1796 0x14cc0bf880d01a1 0x1c4482d80a304b6))) (q (q (w 0x16fc06e81170476 0x2f2c00f84e30a02 0x1b3c36d807f171e 0x45e01d800b0126) (w 0x259208fc99f01d1 0x202092c93d159e 0x26d44db894309f6 0x712040c57f1352)) (q (w 0x1fc441c81250386 0x27aa092c17f04b6 0x5fc0928629081a 0x24c09980dd0102) (w 0x47c299800b02d2 0x7c01c80a30e1e 0x24c01d816f00fe 0x2ec38e4081822e)))) (q (q (q (w 0x1fc00f80930102 0x157412d8c028103 0xd14183891a822f 0x7c2040c03b0102) (w 0x496434811f8efa 0x1e6c365824b13b1 0xea0a3c4d5003e 0x45c09f414986ae)) (q (w 0x2c0b48117803e 0xd240c1904282ab 0x28c00f81551e92 0x2040a4800b011e) (w 0x316062803b1632 0xed45488577040d 0x3cd40408093004e 0x2f8438881550146))) (q (q (w 0xf2c03f801f0d96 0x280c2f0816282cf 0x1b244d88a0712d2 0x20404981330dbe) (w 0x59c0058169018a 0x59e38c816384c6 0x1c4c0bfc6c9003d 0x874768418382c6)) (q (w 0x7c09f81670306 0x3140b187130e1e 0x316040800b0126 0x2c5028eb703a5) (w 0x4cc1ba86f10102 0x2c16241638126 0x27120b1c26302c6 0x279c1628a0715be))))))) (q (q (q (q (q (q (w 0x7c062800b02d2 0x1fc46ff416780fe 0x279c4e2818384b6 0x59c389801f01ba) (w 0x8ec01c80a3018a 0x20450186cf02c6 0x58c03f817e82c7 0x2c04c8e1a82c7)) (q (w 0x26638880c50102 0x2640aa808f0145 0x26603f87110016 0x26d403f9037003d) (w 0x2040058099136e 0x26a203fc163018a 0x7c06e80a30306 0x3144d6807f0e26))) (q (q (w 0x2660b180811366 0x250c4358a7d1131 0x4fc51f89a91d86 0x26cc4d580990072) (w 0x2c0498133135a 0x37436581630102 0x31403f8713003e 0x26a2005c07f0e32)) (q (w 0x26cc4db8943184a 0x1fe4d68277136a 0x416a040c1250dfd 0x96c3ce40938e22) (w 0xc01c80a31746 0x7a049c0930016 0x24e04980998e12 0x2a605480f701d1)))) (q (q (q (w 0xadc05480dd0131 0x1c4c22240c58126 0x3741b482db003e 0xadc0058003135a) (w 0x2e9c81c415583c2 0x1e9441d903b1f36 0xf3c2de882716ba 0x7c1fd870f02d2)) (q (w 0xc0aa87091c4a 0x7040f082b70016 0x1c4406280930aae 0x3163848e1a8127) (w 0x2cfc0aacdad185d 0x217c4318b970e6a 0x58e00580031766 0x218c2ef873502a9))) (q (q (w 0xc76a8bb302c6 0x14cc00f81690016 0x10043a34155803e 0x7c0aa905a82c7) (w 0x1c2438780390146 0x3d418e41558e22 0x20ac3d488c50c2a 0xcf45d9885f10b2)) (q (w 0x18a438889a906d2 0x272c58c801f0a66 0x5544b089c9111e 0x28c062870f02d2) (w 0x24c00580030072 0x24c05480c48127 0x301c4694093856e 0x26b419e80dd1926))))) (q (q (q (q (w 0x252416e800b0006 0xa062c2b7135a 0x1c4c00f800b1b5a 0x7bc598823881eb) (w 0x19dc55c8b8703da 0x2cb43d087a30cf2 0x17940e0810b007e 0x3d44d4895f09f6)) (q (w 0x1a74005800306f6 0xadc013852d1e92 0x5bc389800b16ca 0x229207ac13f056e) (w 0x3d615b80f502de 0x42e61782e712dd 0x34d46028c3f1ea5 0x55600580030266))) (q (q (w 0x4ca0b3c4070749 0x281207ac70f01ea 0x26c44b4894d1dba 0x411400580030d92) (w 0x4fc02385e3003e 0x5bc3648c4282df 0x3d409f800b003e 0x1c4c82187130e1e)) (q (w 0x35c405140f58076 0x1eec5b28a970202 0x30a44a7416f8016 0x2844147816f1932) (w 0x2c0018f7501ea 0x25ac4d9813305b6 0x280c364809882df 0x5be367816f0476)))) (q (q (q (w 0x62c27d803f0f8d 0xbdc4a78ab105ce 0x26cc07a804702e2 0x1d9c0b789c712d6) (w 0x60e3df817f8f0a 0x50c0fb855b1145 0xdbc12184610906 0x211421083bb06da)) (q (w 0x387c0c584fb02ca 0x253c407883b05ce 0x5bc0c1817102fe 0x28444e384a5051e) (w 0x2c00189b312d6 0x8ea0a1c0f5008e 0x21141b7833d0132 0x2c00186cf1c3e))) (q (q (w 0x19943f64099851e 0x16dc0b1851a82cb 0x72c008863b0c7a 0x2c00184a50a66) (w 0x20e45ae877d192e 0x28c1478add1076 0xc0b2823b0072 0x51c0cb86cf0016)) (q (w 0x8ec01c8709003e 0x2644a2887d02ca 0xf3c00580030d9e 0x11c0b8814301ea) (w 0x1c2432b814682c7 0xbdc07a81478072 0x2aba0b7c04702e2 0x155c5f78101000a)))))) (q (q (q (q (q (w 0x2e444378b870b36 0x62c0b7813f0cca 0x258449e84a509f6 0x50c005800302c6) (w 0x58e17b804702e2 0x26ac0808af50145 0x50c07a813f0cae 0x3d40b181471352)) (q (w 0x40617b804702e2 0x363c435904511d1 0x324c19b8b41034a 0xfc0b7813f06de) (w 0x30bc4e5818b09f6 0x4044b789b70216 0x3d41e7800b0006 0x16b4501410185ee))) (q (q (w 0x51e2ff82048217 0x371a02dcb1900b5 0x1a46a141638022 0xbdc05d406990ae) (w 0x35120b7c713003e 0x26dc0b489b10022 0x1f6411d89b50e1e 0x1b3c09988a5180a)) (q (w 0x1fc4414800b0006 0x28c65887f90f4a 0x8dc458417f8d36 0x34ac11d81470e12) (w 0x5fc5c78bcb02d2 0x1b3c6588a7d10d6 0x51e00580a3098a 0x20c0bfc7090475)))) (q (q (q (w 0xb8c3138381046e 0x2f2c0b4811b128a 0x4cc05186cf171e 0x25444a1800b0006) (w 0x58e0b188388107 0x1a7431381691786 0x4b60b7812c8307 0x2dc04181831279)) (q (w 0x250c4a8812d0236 0x2c00181330186 0x51c05181c9098a 0x20c71f869a8107) (w 0x2532041c1470172 0x24f40968c2f0306 0x13b45c7894312a2 0x3032041c08309c6))) (q (q (w 0x167c04180b781ae 0x2e5c0e283488107 0x5a477c886d161e 0x2c047808d1daa) (w 0x13142cf8039027e 0x20e01d812d0106 0x2ee00f89db0175 0x1df43ec8c2b0a29)) (q (w 0xc3df87bd0f3e 0x361443340c38016 0x440618dad127a 0x4cc0058003067a) (w 0x229401d801f0a66 0x35e19f801e8187 0x2abc06180bb0afe 0x1c7401c80a30076))))) (q (q (q (q (w 0x1c72061cdf70176 0x2ec17b8aaf026e 0x1d4c061411b9bee 0x2ec06b40c38236) (w 0x46e06185ff0ba6 0x4244eb8635000d 0x28c299811b029e 0x7c365800b0072)) (q (w 0x30c2ff80470176 0x35a003c0bb0e3a 0x17fc023800702e2 0x386405d80c30ba6) (w 0x4ca003c083003e 0x202c54b88bb03aa 0x27b4005800300de 0x16fa037c0450bfe))) (q (q (w 0x2dc0378bf70b3e 0x2e3c27187130106 0x1be0038709027e 0x62c1b882e51925) (w 0x1bc01d40bb85ba 0x30e05b803a80df 0x1bec06bc59f02d1 0x387c5de87bb152e)) (q (w 0xdbc06189490cda 0x27b400580030de2 0x25944d680070e26 0x1b3c0bf808300de) (w 0x189c2aa406f800e 0xd425286af1dbe 0x3c42041cb0f038a 0x20c41b8a970d36)))) (q (q (q (w 0x2dc04680a30aba 0x4fc0378b190e26 0x20e2cf80070e12 0x26ac4df87ed12c5) (w 0x20e041803a816f 0x3a4439841100e5 0x140458c85a30d36 0x1c4c04181090076)) (q (w 0x2772037c06f000e 0x34456b4083816e 0x2e1c041852f17be 0x2c00186f510de) (w 0x20e051855d09aa 0x1c38980d700dd 0x1c822849c800f 0x2de261803a80df))) (q (q (w 0x1b2c28285070efd 0x28c2ae801f186e 0x30e09f8007198a 0x30a06bc1391f2d) (w 0x22f44358a7d0096 0x3314051855d016e 0x2c09f800700de 0x1be0c480ae8097)) (q (w 0x2be15a83651041 0x2cc384804703fe 0xec0a78cd90a0e 0x12e005830d0096) (w 0x2be00580f7015d 0x2bc271850101e5 0x7c01c804b000e 0x138c079801e815f)))))))) (q (q (q (w 0x2de01c804b000e 0x18140d78a7f009d 0x140405b404f8dba 0x1c3c00380af009e) (w 0x13a4605880e809f 0x22c441f80dd0e82 0xc2c17b80a90092 0xe4051870f009e)) (q (w 0x12c003800b0006 0x35cc0aa404f803e 0x4fc0058c4f114a 0x1c02590450153) (w 0x2aea057c01f01ba 0xd9c20385d90156 0x26cc4d689a91362 0xc64188bd0df2))) (q (q (w 0x30da055c0070016 0x1c7402580af02ae 0x29f422380b7809e 0x30dc27180ab10d6) (w 0x4fc06e804b015e 0x4ca055c01f009e 0x12c05580c5016e 0x2ae027813f003e)) (w 0x1c74055805b01e9 0x27c007009e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16711630906),(2,1049465171914481850),(3,16711999680),(4,69521167556555820678529177),(5,2039995),(6,4685968440714922221590),(7,4868347815329626889693385250553912),(8,75),(9,571694483292792574144806205945567454134276),(11,1139539913106489500),(12,13825851550),(13,23576857594774246886965257),(14,1261091464453488645),(15,16913473660),(16,63477005789805021523071643244493504516),(17,258939181333737900629561295669298736157140918406070290),(18,1080969476504428716),(19,75264118764194702336376984),(20,345768760524454975778223259304384968073368),(21,14228062292),(22,215425143324316055107249823748),(23,1139527816263950489),(24,1139539912636768443),(25,13577348635934931648585),(26,128650444644424),(27,873798943896756375),(28,2089179),(29,212),(30,99136972084698533870510148),(32,3925084979853291203247878731360813009099620376),(33,2576145827362085657847993329213513),(34,1245321),(35,1376393),(36,64684615718845668768940091),(37,136904969814169),(38,70730646904581905028677781),(39,1135044011067351232),(41,76473745605119026282758215),(42,1139539913777782977),(43,4685864840329158909974),(44,277323052425806766473933455364),(45,9372067503963463221417),(49,13691617436),(50,9371810783939551117471),(51,9408979017502830321823),(52,5050889508412727701610328308859032),(53,222656339492894),(54,3023169),(55,34155032438498081972166660),(56,130306625151181),(57,117111008805013),(58,1139537714083274921),(59,1630372891680661605),(63,72544183289049821478060096),(64,4685968442364458131518),(65,5050914268422402371362857654673518),(66,5152346130131045353220206192689246),(67,1022615247725636703320915902558),(68,12617973923),(69,4868357730335105457028970565845048),(70,139104932937947),(71,1121528264315855017),(72,13020446739),(73,77078208514926336440713271),(74,7646691272755740037933549132111876),(75,15503646873),(76,11807037665608097669145),(77,4868357725499402043430581222178902),(78,1144028117692047542),(79,873787398487720084),(81,1785946),(82,130306893586589),(83,106663500783765),(84,5152348602988219106155422113005662),(86,69521167601592367714730146),(88,9298280528218380640409),(93,435582533445339745603358037828822079053828),(95,11437553313642614874137),(96,188186230407953749620159610884),(99,115461787556948426411745320),(101,871543943169015606222101422105),(102,10256632915856673923090),(103,3568500362639103587725493971852160064572080153),(104,106392556360420943918235736),(105,873798943896707223),(106,846771849044107412),(107,1139547609217966233),(108,1121514519010680968),(110,136903559979103),(111,140201558532279),(112,968380584794800279),(114,1040453574143369399),(115,963859941059395735),(116,9187446939737444778132),(117,117659959255191),(122,9187564042675820167336),(123,15772328085),(124,3468397761805957701657),(125,8855301946572719128633),(127,959374485185831063),(128,96723253083665166014800040),(129,100616656674964),(131,61146779990770494038065470859580284932),(133,569486573989238209266040774681),(138,23576045938032805247467550),(139,1144052860528214107),(140,139103053480093),(142,1080992561953177711),(143,229254483378267),(144,631425591549739200912752812141),(145,959372836119806105),(146,210562785706075),(147,986394981894971547),(148,6494033127949890166889),(149,986394983572717723),(151,981891931754954907),(153,16711598134),(154,990910679573086370),(156,1139532216055177369),(157,7158160952250988773529),(158,1148544913539522743),(159,17047691390),(160,115461049885357061880930398),(161,9187514494832038183014),(164,136905372655785),(165,7932969250889412305072),(166,105565801160859),(167,1121513418089767048),(168,15772254405),(169,14967029935),(171,623997044324410711522453823640),(173,29231214808626033813761762493379106538569716686866),(174,1396146674501689375),(175,139654889947231),(176,71939794188730202729193658),(177,1661890392289534053),(178,38387564200836032811720745),(179,38387195211919610905960510),(180,136905305702511),(181,31133308239327159978106912),(182,58488242829943632366324622535810187268),(185,106115422822564),(186,1121514519011106964),(190,167680758104094),(195,14462756321576257962014),(198,23576414872910430543773720),(199,1342104578082299938),(200,105563922088092),(204,94569275646117),(205,11544101029),(206,4169428082003620323401),(208,1035929081647267990),(209,106115422822563),(211,2080894),(212,15532667477301387780169),(213,1139532216055324835),(214,4103490941441495588895915511379415092225605636),(218,869297543963754644),(221,7139938076856249792646138078765081),(222,199018987487339),(223,1139543212782493909),(226,111228259710937055728861288),(227,991304),(228,16710885463),(233,572017633064214590),(235,8781708645958753271956),(237,1121513966234492968),(238,1035923583082487970),(239,918837139931873428),(241,1121522765414580319),(244,864783497633407033),(245,7896035226495579611288),(248,190221820592219),(251,126452293746778),(252,15771418724),(253,36574175475929235361177656),(254,990910679573176482),(259,113262651236539),(262,76473413496160157006807132),(263,562205955398371524500925653173606552100868),(267,1040435979809480727),(268,14499483151245609754628),(271,106115624263846),(273,1148521271623278765),(275,8670938102376452030651),(276,12617965721),(279,500914421684394363039910921553030173392900),(282,115461787583979924948213800),(285,17046683768),(286,13577312605488242360365),(287,112162736734356),(288,12483231802),(290,8744815140217403228317),(295,111230030805563951274442817),(298,1067470223366906040),(299,117657945448521),(300,76473265913198172744007844),(301,229256563769435),(303,140202699579566),(312,4868370110340477774517897425830024),(315,117660629852224),(316,127007888703656),(317,837753097937174561),(318,275402446795499807081826725030768659699757971224625156),(319,77077212210585883121041558),(322,9335047913925221064853),(324,571695480092052858901124868393078014287876),(328,945878073062303178507988336680),(329,11216124826914795126824),(330,455617248347862550193281753182),(331,11216124835161333661736),(335,58337681405931763935813792),(336,7084369449262349213721),(337,1080961229026295973),(352,76473708635063635065897055),(354,15704498285),(394,9335115467919631769769),(399,475423985896274857265220370458),(401,9335115467919698878633),(417,36573843294908375208787993),(419,1067459227311104173),(420,16913399920),(426,995414279200456852),(428,13691789501),(430,139101912703165),(441,111225640025578958186094633),(449,1751970081485447198),(453,846823530464121242065610408006),(455,131955757547615),(456,15436030057),(460,140201558532283),(465,1144019871287689398),(468,76773873942032803559751850),(469,115461049885357058189426750),(472,279802256865864481424481378329),(480,8744747601617900372123),(483,1445795135006425150),(484,9150584977888942162070),(487,131956831748201),(488,4685882870672667426838),(491,1896056129751384131),(495,117110606323865),(502,1720444883825385534),(503,129206912041109),(505,13691822274),(506,104466155413652),(507,108207716346633462725738560),(508,13208377722364716572713),(511,12617996333166656823363),(517,1720444883825385559),(527,954852741670437013),(530,1677910021),(550,15436030054),(557,1585318751787130912),(559,13577312605488242335813),(560,1585326998124339232),(561,128452353245149422426865732),(564,767595367802183902929842208827),(573,631421359829732681397136998572),(574,14094897809207826440224),(577,871582331692271468410621853761),(583,792339660444858253688380522544),(585,16644571200),(586,131406606549150),(595,12396716465226540220488),(598,16107839692),(601,767592345487634868557942292582),(604,1139542662825345181),(619,1042391456318183166034307522615),(626,1080992568865316964),(627,279807093712962675748760846361),(629,132507192058014),(634,7896071238247550353463),(638,4464580491882179076121),(655,31133234465862214247587872),(667,14093884479500391555131),(669,228706942173246),(688,139101174423716),(694,927844889882189994),(695,14130701413052154830921),(700,96722920871109212194504764),(706,139652943790294),(708,75264487766632369961230448),(710,115461787800179096549769316),(713,8782516118614831367528893548584985),(726,34155881069794665024528409),(727,911196413097328876616392999018),(740,1040448624864493737),(743,9408915964910835785887),(744,8892375605648435757214),(750,38387859393793702656196664),(755,16644964457),(759,11275280489),(762,8744810636617775857818),(765,1747438439814627332),(771,4382532011717853905142556598740806126390181892),(808,12986931214640378028061),(811,75264487744112172801130664),(820,1769956437951479812),(829,38085258972482823352860702),(830,132507192090782),(831,28413114401665662056882202),(835,819747499278868537),(836,869298094726267039),(837,140203773485214),(844,130303403532450),(847,6490997537323502481006968720310328),(848,127007888785557),(854,220457316237342),(862,864793395251150911),(870,224855362748446),(882,213860246470686),(912,12987052825575151968288),(914,217708537167902),(919,215509513912350),(921,4685954937063872380966),(922,3547457),(924,314469112544483328403635109920),(927,3252489),(931,225328059175747842285173432324),(932,279798025736176287515788148740),(934,500914421684384451661505010528647624491012),(943,3186967),(947,3449113),(949,3514649),(954,264946674236686412472698241028),(957,3416379),(958,3416411),(961,23576857594774246886965252),(963,1720444882751332411),(969,3219787),(975,3449143),(986,139104060407995),(988,12987016785231851560985),(996,1135043461243666541),(1000,8560140527299170836616),(1002,1558296054712688666),(1005,3514697),(1006,38387564200847579495866393),(1013,5172608730274814856774245351186568),(1015,2064456),(1019,3394610784961766547481),(1024,572004985794387993),(1038,9150269673678358126647),(1044,3416427),(1045,3481963),(1050,855785096552456355),(1072,136353804124255),(1074,1724945184716423224),(1084,34155954856781406968406089),(1085,16644243545),(1087,7932973754488771240105),(1096,83571004702809),(1097,38387342839917045445427232),(1104,31435871735624143573663766),(1106,864791195288797241),(1108,16107118704),(1110,10201538649),(1112,623994323245079793242580648048),(1114,37782732302112296318607392),(1118,14094177265709348806750),(1122,13355951675504417628234),(1124,115461271264297046370148446),(1127,13356014728647979868234),(1137,111230030895670031501205528),(1139,1144028117692047546),(1140,14094393464882962882622),(1147,819747501359702073),(1153,85),(1165,127007888736440),(1169,15436726471),(1231,15503892629),(1257,31435871762646292033511462),(1263,34155954847763760607993881),(1276,106394106067088562367316060),(1302,1736825),(1304,136355549855849),(1305,16644751449),(1307,864791195288543289),(1308,12214804534),(1309,100063678832697),(1310,12885893184),(1313,1040440928081731734),(1314,972895730301067417),(1318,5152326321277028057713864044576872),(1323,3383607),(1325,113645742415289237530812481),(1326,71939609518613187676946601),(1332,117659958763574),(1333,3481959),(1336,130305752391836),(1338,117110941876381),(1341,111234383782268798545731663),(1342,3449175),(1343,129206911778965),(1344,99135754527527126730047496),(1345,136901479940246),(1346,1558366973414039626),(1349,8670929082530800148642),(1351,13208364209916567216201),(1353,106115422855337),(1355,3383679),(1364,210015244476478),(1367,1121523864994226360),(1374,3383639),(1375,572013783363952702),(1376,139100973129882),(1378,1860056470998671439),(1379,11437553318590484504614),(1381,3449209),(1382,1720444882952658999),(1384,13208440772759499882534),(1386,139104396091548),(1388,38387564200847579227545673),(1389,1720444882482896951),(1393,194072326029406),(1395,210015244443710),(1398,12618036868861905264713),(1400,14094456518567757906007),(1409,3481929),(1410,828762948092846230),(1411,4685954937063872184382),(1414,15436415081),(1415,16107503721),(1419,9408812373322172489902),(1420,1139547609352544425),(1421,869299193969500329),(1426,896368328881499156793367478314),(1429,127008358703300),(1430,4685968424769855873062),(1437,13208440772759567261734),(1438,13577312604388730675248),(1439,13577312605488510992457),(1443,13208440772759567261766),(1446,1720444884228071518),(1454,3449191),(1457,1139543212782231701),(1460,128656686538949),(1465,83569595129889),(1469,4169450608248899690569),(1473,1540314091997560919),(1474,136905372663977),(1475,3514721),(1478,33249297426092078463115334),(1482,12101573075742046625860),(1483,3481969),(1484,38387564218867476167639113),(1486,139100771614868),(1488,11437274092115052650534),(1492,9371950397727291424942),(1493,65592084914384825035800735),(1494,139103053717676),(1497,14020088505352482988091),(1500,131957302050973),(1501,1040435979809480854),(1503,103366643802266),(1504,11585127268431583174682),(1511,1720444883825385566),(1513,117110270623897),(1522,12618144953603694714950),(1523,1396176911138742319),(1525,1139539911093215405),(1531,119861129764959),(1532,128654538793125),(1536,4868347823188013733157288264327270),(1545,131957099675729),(1549,12986931216290182438985),(1559,136905304703000),(1562,128657827389637),(1564,13577312605488242532429),(1569,864793391560163391),(1575,1144019870952112191),(1576,7010600518157178593430),(1577,115461271246285946663985246),(1580,1121515618521759768),(1582,12987079833428014211104),(1583,9150639029325103300719),(1587,11806208975238779568153),(1596,1558297154224087069),(1597,76775607953990680858509482),(1601,1720444882952659003),(1602,2810185),(1604,990910129816936596),(1606,279805884750231566270775984150),(1607,2892097),(1608,2804197857371571363849),(1609,96718751334932021290401817),(1610,1663173),(1615,1720444884227596335),(1619,15503384725),(1624,1540281106246066198),(1625,100065961246871),(1626,1148544913002586302),(1627,136901949841574),(1633,16980213949),(1636,117110606332057),(1638,14094132197271106232379),(1641,1585355585829437528),(1648,12618144953603694714902),(1649,12987016785233059700809),(1651,106115624296618),(1653,139101174268052),(1654,1139516821349032106),(1658,1139531116543770772),(1662,1720444884228071486),(1670,1148536114761744543),(1672,117658147291287),(1675,833266547921559714),(1684,122610110750914),(1687,15906414786),(1698,13355951676603929239626),(1699,139100973129898),(1702,767595368392479715489584840816),(1704,1941701),(1705,1671365),(1709,911158025053409130018987515937),(1714,74960485185578815330648212),(1716,837759151493054619),(1717,103367843513966311968006217),(1720,1720444882751332407),(1723,210015244632155),(1725,38387564200851427920691238),(1726,11476992165),(1727,1540297599121809430),(1728,92919739654292),(1733,1720444884228071511),(1738,9150409311109021220904),(1744,139101174423700),(1749,131948442607717),(1751,102265051635863),(1765,1148544913472209071),(1766,963877533245440151),(1767,1040449724174753967),(1771,860289794953273506),(1788,130306423758996),(1791,1540287703517159497),(1793,9335137999664885350570),(1802,14362288214),(1805,16913186902),(1806,103366442426531),(1807,11806425149670294888473),(1809,864791194214801465),(1810,1121518367436087494),(1814,71939794188730202393526444),(1815,4685968442364458041376),(1816,72846488553457668425375913),(1817,1148548761762881719),(1818,9408807860376494784662),(1820,1067474072261640340),(1822,104465886994601),(1823,127005875314838),(1825,8523364145386782736542),(1826,127006345191593),(1829,1139528917520294041),(1831,1143983582705688649),(1835,17046683769),(1841,15436062822),(1842,1053964920901877919),(1843,118211795779737),(1846,120960709206169),(1847,1540297599121809478),(1862,76776124715054914449670331),(1866,1080990361923018823),(1874,117656267817055),(1879,30226023524740091458338844),(1884,117110941909145),(1885,2064632),(1886,873803341943267476),(1887,102265185853589),(1894,14094393462682865885246),(1905,9372062987717371166783),(1908,94909827262544455701856282),(1918,8707921659766834151599),(1920,819738703186133049),(1925,57732997076640522871013512),(1928,115461271264300344905031774),(1934,1080992568865448047),(1938,8633941019887630368831),(1939,122060489138370),(1943,122608030015637),(1950,70730646814523104674308159),(1953,9408902456310104449197),(1954,13208904702350293532772),(1956,16912678936),(1958,139104060408012),(1959,8855301946572114747451),(1961,6288116494234704843226664334442552),(1964,103366375317668),(1965,7896044202903743242303),(1970,8486367067297953923135),(1971,106663500800151),(1973,115461049885357062149365854),(1974,864793391559934015),(1981,4612077867333056913433),(1982,72544183289049821477699648),(1983,113811936993429),(1996,1144046262451822692),(1997,93700237387201062685179976),(1998,9371999958215456432232),(2018,1117013668229980356),(2026,111230030895604057850593384),(2028,8634112156673470488634),(2038,1445725305683058747),(2041,6653284013773808877105283510632472),(2043,102816686645417),(2051,126456052408487),(2063,767597786244073872459924201513),(2071,103366375350441),(2082,1121525515268055208),(2093,12885925952),(2106,116558635663509),(2115,1080994218401947820),(2133,1143997876692066337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2223197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d44db818b185d 0x262055c53310f2 0x26a44b080d1191e 0x37405589cb128a) (w 0x42c4a740998a66 0x26cc4b589c71422 0xe3c0b281e28157 0x2a427a800f03b6)) (q (w 0x411409988a5189e 0x4fc389804b000e 0x2c001804f0e12 0x252461c80ba801f) (w 0x15a413b8ea5112e 0x2c00181c90ace 0x2de0dd8948815f 0x19942ef80af09ae))) (q (q (w 0x2e1c39a84690966 0x21bc438879f172e 0x13d4766886b10da 0x4fc0038133189e) (w 0x2da057c00b0006 0x21ac43781a9170e 0x33d205bc66518a6 0x155c5fb8f2707de)) (q (w 0x1624276838a8177 0x1c4c617805313da 0x75a061c709027e 0x239c6eb86d504e2) (w 0x4d45458073006e 0x6dc29681eb196e 0x35ec6d5829501a2 0x3db44e089c509da)))) (q (q (q (w 0x11433280b7128a 0x29f4061886f170e 0x169405d8c5310d6 0x2bc005813f0616) (w 0x3c02587130e12 0x120a007c007009e 0x26cc4e389e909d2 0x314c4378b87001e)) (q (w 0x12c00385a50176 0x13c384813f0e26 0x29fc074400f8016 0x3c58c85a7208a) (w 0x3e0258007009e 0xea01bcb731361 0x39c034400f801e 0x239c0bd858b1c4a))) (q (q (w 0x6dc1fd8a83196e 0x21ac5ae85b90b6e 0x2c09f855d18a6 0x5a417b850d000e) (w 0x20c09f404b801e 0x1c4c0b4808d0e12 0xf3c025404f801e 0x1c2402780070e26)) (q (w 0x3004007808d0146 0x1c0058709027e 0x12e007808d0e26 0x24f44b0852d0f71) (w 0x21c0e080271016 0x22c0418c010152 0x313c526855d165a 0x1c4c1e78169027e))))) (q (q (q (q (w 0x3c04680a3000e 0x2c0258133114a 0x21e4458404b8e12 0x24c26281c90092) (w 0x14cc00580030266 0x13e00f80390146 0x21e4034c4ed1289 0x14cc26281c90132)) (q (w 0x2522041c04b003e 0x1fc4e0896513be 0x71431489f8810f 0x1f043e18b97170e) (w 0x5a404180870202 0x14cc00383cf001e 0x27b2041c04b003e 0x62c27d851f0cae))) (q (q (w 0x20c4db8c2f1396 0x1c01d804f05ee 0x7c01c80a30a66 0x78c055404f8096) (w 0x1c74003804f0286 0x3d47ce404f8096 0x3c025801f009e 0x1c3c0038b0d000e)) (q (w 0x3dec4f4404b809e 0x28a027c9b3129e 0x3dec7a440838072 0x313c58340878dbe) (w 0x26c438785d9027e 0x101c04389b51efa 0x13c00782c50092 0x2c00180070266)))) (q (q (q (w 0x2ba024c6df1c36 0x12400f87130e12 0x20e422d822e8093 0x20bc4148b870b26) (w 0x3e40088d45105a 0x223c4e489c50316 0x2e340298407128a 0x13e00580030392)) (q (w 0x13b4029c4fb1381 0x20e4471818b0b2e 0x374299825b101a 0x1c3c03f8709003e) (w 0x3c00380390146 0x2fdc046801e80ff 0x35ac241408781ba 0x13a045c2570136))) (q (q (w 0xd46d58a7b09da 0x272c4e289c10fde 0xec04589c7128a 0x5a41fb808f0146) (w 0x2e5c4358b5d14fa 0x3dac4378b8710da 0x2c09f804b010e 0xd6007800700fe)) (q (w 0xd438981571709 0x12a01ac04b0092 0xea024c0350292 0x6f47ea404f80b6) (w 0x2ecc42f8b971056 0x4842e9905b0a66 0xec58c8aaf003e 0x5a404780a3009e)))))) (q (q (q (q (q (w 0x12c18580350092 0x3c003800b0006 0x11c06b80b0800f 0xec003814f0a0e) (w 0x3e2748068800f 0x3e00780531291 0x1fba01ac715000d 0x1a024c0070e2a)) (q (w 0x2afc024404b8e32 0xe412d80a2809f 0x7c06e8aed0fe2 0x12427784c50e12) (w 0x14e0258af08073 0x14c02dc5d913a5 0xd400f80dd0092 0x2e42668a7d10d6))) (q (q (w 0x4cc65b82d1036e 0x4fc027836706f6 0x131427784070072 0xc1c024800b0006) (w 0x140af4003800e 0x2c00f80dd155e 0x155c003803b060e 0xd22002c0070e2a)) (q (w 0x9c296800b8fba 0x16cc025803b0092 0x14cc005402781da 0x12401380290146) (w 0x386c025801f000a 0xc076813f006a 0x2abc302803b0b66 0xec18380351c36)))) (q (q (q (w 0xc2d9804b000e 0x1a001c0070e22 0x13a456c400b8e22 0x4fc0258c2f0092) (w 0x16cc001800b000a 0x7fc1ac8122800b 0x2cc06c8175008e 0x1c5436e8e1b1e92)) (q (w 0xc1c001800518b2 0xe73180070076 0xe0018035003d 0x23c13c40058b3e) (w 0x12c01d8007060e 0x45a001c0050006 0x28c00387150e22 0x1402581690006))) (q (q (w 0xcca002c4930007 0x3aea003c34d0436 0x20744dc400b8006 0x7e0018e231316) (w 0x4d2013c42d0a31 0x28ca014c07306aa 0x167c49140358006 0x1260018a308073)) (q (w 0x180a025c0031411 0xc509404f8006 0x1a6001895480a7 0x27ba03fc0030a15) (w 0xc28440878006 0x23600189cc8117 0x262a047c0031441 0xc50d40938006))))) (q (q (q (q (w 0x26e001871e8133 0x22ba054c0031371 0xc4b840ab8006 0x2c60018312815f) (w 0x365205bc00310f5 0xc74640bb8006 0x3160018ee88187 0x3b8a068c0031f89)) (q (w 0xc80f40d78006 0x37600187c881b3 0x179a073c003078d 0xc1e440e98006) (w 0x216001808481e7 0xb0207ac0031ac9 0xc43040f98006 0xe0018c5e8203))) (q (q (w 0x12a084c0b51c71 0x3ec047410b9122 0x45e1c68b1a81f7 0x19fa030c06103bd) (w 0x1094016411b8022 0x1963448064805b 0x7ea004c2f50011 0x13a40b541218be6)) (q (w 0x32e27d80ca8247 0x10a096c69d0b5d 0xa0c14440438cba 0x4de22180a28267) (w 0x28a09fc4490145 0x15dc0514143887a 0x5262bd80a2828f 0x28a0a7c5490145)))) (q (q (q (w 0x151405141558882 0x57e2a580a282af 0x28a095c12b0145 0x14940514127824e) (w 0x5a629180a282cb 0x1612051c5290145 0x1434098416b8a1a 0x5be286844a8263)) (q (w 0x4ba0b8c50d089d 0xa4414b412f8a1a 0x24c16d80ae82eb 0x306c037417f8d0e) (w 0x6a0c1c4a50b36 0x16742af855b0a6a 0x108c22f8c910e42 0x8f41b984f90852))) (q (q (w 0x6e25286af050e 0x167423085350e91 0x62c22f8ff2832f 0x1c9439f819700de) (w 0x6c20281830abe 0xdcc35386af050e 0x2a3a00dc4a509f2 0x44c18e406f8ce2)) (q (w 0x9a434f418386da 0x100c13e874d0cf6 0x213c5cb86f11cde 0x214c39a8847157a) (w 0x129432880831836 0x1c840c281210a5a 0x17cc3698851170e 0x19a40c3412189f2))))))) (q (q (q (q (q (q (w 0x18b43158189020e 0x4c3308032820f 0x4e27c84a50ca2 0x1c1c6e585cf0031) (w 0x12a019c13d196a 0x61e04c808f0c4e 0x39606f813d01c9 0x11ec00480a701a9)) (q (w 0x136c245807f02c2 0x169c2d280e109c2 0x97c38380df1c66 0xbcc2d381dc8013) (w 0x1c0c68680e305a2 0x11ea004c0090d16 0x1c0c245813100ba 0x13840bb80df072e))) (q (q (w 0xfbc070809f04fe 0x20c00485a50b4e 0x2eb4026400984be 0xabc08c81af0366) (w 0x13617986ef1eb2 0x27a02ec6c50af1 0x119c09886ef0552 0x351c311816f00be)) (q (w 0x38405682d704e6 0x20c34685a70b4a 0xe7471e807900fa 0x61c38580dc80fb) (w 0xf9c1fe83d680ff 0x85408987470e5e 0xc6c18e860f0426 0x2b631886330cd2)))) (q (q (q (w 0x1e0a06fc8690f0d 0x183428c81130222 0x147208cc6730cea 0x14d4334872f0226) (w 0x19cc33a860d0232 0x23208cc77d0aba 0x14d428e8319015a 0x1df43bd86170a2a)) (q (w 0x46437e886b1052 0x2ac04c86310c66 0x8ec054836f0aba 0x2a406f801100fe) (w 0x1ed2008c07f0476 0x1be4434877d150a 0x2b611d855d0c4a 0x43405683671581))) (q (q (w 0x1fc06e80110482 0x290a056c0990c1a 0x37e05b8a4501b6 0x20340b684e3006a) (w 0x17ec29a85190efa 0xd9c1bc80d70706 0x19cc2ae80a90156 0x466306823b0cea)) (q (w 0x14742ae877d0a75 0xc30680ad0232 0x157404c86330c62 0x1ed2056c07f0476) (w 0xde404041198a5a 0x2a405586690e5e 0x4f631281190aba 0x20611d855d0101))))) (q (q (q (q (w 0x21c27484a71c5d 0x37e27180df0476 0x1fa406f8ae302d9 0xd9c1bc80d70d9a) (w 0x46409e81890102 0x18c431380ab0c4a 0x157405480990c66 0x44120807f0476)) (q (w 0x10742db408181ba 0x6143c140df8bb2 0x43c28b413d8312 0x16425387e50dca) (w 0x5b409e8e2f01be 0x2d743be8b870232 0x2f3c435886910de 0x2ac312808100a6))) (q (q (w 0x26431986310c4e 0x8ec2ae80a901ba 0x2b4008824100fe 0x1df4218851480b3) (w 0x2642ae86f510d2 0x8ec31280590232 0x374008824100fe 0x4641204059815a)) (q (w 0x1bf4434877d03e2 0x8ec2ae80a906ee 0x189400880ad00b2 0x102a008c0dd00fe) (w 0x26402980030ade 0x2060ab87b480b3 0x312056c4651e99 0xdbc37c88690ef6)))) (q (q (q (w 0x28c08680f90482 0xcdc26080ad02ae 0x8ec05481570dde 0x2da47bf816481bf) (w 0x3cbc051410f986a 0x1044350411982d2 0x267c06f413d89c2 0xcdc086831c82c3)) (q (w 0x164046416d8482 0x7a0cbc23b010e 0x324c2ec82d9052a 0x140c2698069011a) (w 0x5b40b28557032e 0xcdc08c810f0976 0x1cd4434877b0006 0x26402983ed10e2))) (q (q (w 0x8ec054824106de 0x28c08680c482db 0x1dec0b684c1015a 0x58402983ed10d2) (w 0xcdc040824106de 0x2a400881570dde 0x26403f823b0c4a 0x4c2008c0dd0056)) (q (w 0x1c5c008402b82f2 0x62008c0dd030e 0x4203fc149028e 0x1fc07940119206) (w 0x18400380a7194e 0x53c2d080630256 0x1e3da85a302be 0x2d1c56885db0229)))))) (q (q (q (q (q (w 0x185c592800107aa 0x192000c72f0f26 0x2fe203cc07917f2 0x5a2040c333177e) (w 0x4402540a7885a 0xffc60d87468023 0x2340558087006a 0xce0728032818b)) (q (w 0x3762cd85110639 0x39612382990751 0x5d2079c13702d1 0x1abc11e8c9f02fa) (w 0x4562b485670de6 0x5c2095ce1d00e5 0x50c12a414788ce 0x50e0ab807f02d2))) (q (q (w 0x50c045807104a9 0x30c10383870786 0x3254260407182ae 0x5940bb8ebf0287) (w 0x1c437c855702d2 0x1c60ab83670de2 0x50a0afc6f10135 0x50e0ab8017028a)) (q (w 0x5b61c78cfd13d5 0x351c6d7813d11d1 0x12ec260850300e2 0x57c5dc8c9514e2) (w 0x5b40ab816502d2 0x158c0b481650286 0x2aa40ab86ef0aae 0x4f40b640718df2)))) (q (q (q (w 0x4dc6d784c11e3a 0x155c0b4816508ca 0xd7c37c86f715ce 0x57c038835d0696) (w 0x26a038caa902ae 0x10a0a1c6f106b6 0x6c4e240438bbe 0x1b145038a0309ca)) (q (w 0x1dac5c3801d000a 0x213c4288b971606 0x23120afc0490da6 0x21044148b870196) (w 0x23432e8b3f1072 0x264008805300d2 0x13920b6c0a9011e 0x2e1c5cb801b0d8a))) (q (q (w 0x2c0c428876b003a 0x2dc02486d3109e 0x20c0e388a9089a 0x5fc51b80a88037) (w 0x5d61a88cc882e3 0xfc415881af013d 0x2f042a6810d0982 0x33240bec3371986)) (q (w 0x2b34434877b0482 0x1451d80930202 0x5d40b88e4b0166 0x29a20bfc2d9003e) (w 0x61e080827705be 0xf20cbca3b0009 0x604260810507ca 0x2e1c671859b0a5a))))) (q (q (q (q (w 0x4201ec4a50fb6 0x12942cd8d5b0b3e 0xd8406a4181811a 0x7c16c8cc881ab) (w 0xc7401e87b0833f 0x20c38580fb01d2 0x90415c817f0476 0x5d40498087011a)) (q (w 0xcdc7258035030e 0xac40d7809f021a 0x330c1f880b905b2 0x3545d684c1033e) (w 0xf600f81710166 0x203c5ca818100a5 0x1fd453e8b971606 0x1c2c26580fb01d2))) (q (q (w 0x13041f28035030e 0x2a405980d5175a 0x5c4725808d010e 0x3ee0cb803d003e) (w 0x5fc1e880eb0145 0xf41b480fb0476 0x2a404980870482 0x2eb42608c95032e)) (q (w 0x392c0ba803501aa 0xb6400f80b302e2 0x330c23880de803f 0xb6415784c106a2) (w 0xf043da403d82ae 0x325408c80a31fee 0x2cc0ab808b01a2 0x2cc03482e7015e)))) (q (q (q (w 0x131405482d9007a 0x38fc00b8002807b 0x34440a28d7d050a 0xcbc6a382af055a) (w 0xdbc1208351005e 0x131400683d106ce 0xb64262803d006a 0x3611d80a9003e)) (q (w 0x3845d58131013d 0xb9c057810310fe 0x12f4260806907e2 0x330c1b18bad1912) (w 0xac4157825306a2 0x9bc1d340eb85b2 0x3ee169820102f6 0xfc40fe887f039a))) (q (q (w 0x3ec41a4145896e 0x3c2c1d340fb839a 0x169404c4171859a 0x2ec0bac5d90e66) (w 0x38c0b882cf036e 0x5d2071c0af0476 0x38fc1698053036e 0x157407d807301c6)) (q (w 0x2bc11d82d90556 0x3ac059806905ce 0x74a071c0a9003e 0x44001c5a10006) (w 0x38c00b812b0132 0xb9c05780b505b2 0x7c07580b300d2 0x2a411d824106de)))))))) (q (q (q (q (q (q (q (w 0x5c61b0902e81c7 0x17d40bac079025d 0x22415680170256 0x2eb40718351062a) (w 0x11417380af02e2 0x3ac05a80b300d2 0x7c04680a905b2 0x2d456a809a8113)) (q (w 0xb6415786ef01c7 0x3ec0aa80728257 0x1fa0aac2ab0232 0x3840b482d303a2) (w 0x13040818c9507e2 0x4ac1a88cc302aa 0x7c16c8e4b008a 0x36c034412b82ae))) (q (q (w 0x2bc13c81a105ce 0x3404380890256 0x12c054801f05b2 0xf7c129819a801b) (w 0x784173806917a6 0x7aa06dc0a9003e 0x22c09a4155839a 0xb4c167817b1b9a)) (q (w 0x7c0aa8171175a 0x228405d413585b2 0x21c0078135036e 0x2bc38580e9011a) (w 0x5b205dc01f01b6 0x13c3f580730b4a 0x11405d803301d6 0x3a404180a905b2)))) (q (q (q (w 0x3406d80af0e16 0xf9464640bb803e 0x1304043803500a6 0x2ec0598e4b012e) (w 0x36c0578171175a 0x3438580e9011e 0xf2006c01f011a 0x38fc02980f102ce)) (q (w 0x3405c82e7015e 0x8ec046801f0152 0x21c044812a8177 0x12c11d836f0176) (w 0x22605482e7015e 0x224c11d8e3501a1 0x26408c84750932 0x1cc2d283e107c6))) (q (q (w 0x3c416981d1039a 0x2e471f805301de 0x2eb416c8351001a 0x1a417380af02e2) (w 0x82205dc01f0152 0xb440128045009e 0x38fc0b88b630172 0xb9c057800d0172)) (q (w 0xb6400f80a900d2 0x2c140fe40258556 0xb6401280bb096e 0x5c45d6800d0172) (w 0x2a403482e7015e 0xc8c0574025803e 0x13e00f80a905ce 0x26c05dc16d0105))))) (q (q (q (q (w 0x2342ec804f15aa 0x2e471f80530096 0x5c45d68017001a 0x2a403482e7015e) (w 0x9602f8025003e 0x22404180eb0115 0xabc25e83510482 0x2bc0b88bad004a)) (q (w 0x7c054806905ce 0x2d4157402585b2 0x5c40128cc300c6 0xb6403482e7015e) (w 0xf2012c0a9003e 0x3340ac81310106 0xfc43af8091013e 0x6bc17784c10f4e))) (q (q (w 0x3405c82b703c2 0xd8c661802f01da 0x94c5d68c89010e 0x2cc00f83df17a6) (w 0x664169403d804a 0xf7c129803d009f 0x3405c802517a6 0x7a2006c01f05b2)) (q (w 0xab405a80630366 0xb6466183df055e 0x2532012c00d003e 0x28f4175803d8d8a) (w 0xba436289688113 0x4ea048c00d000a 0x27c0a6810503ea 0x6bc26083f101a6)))) (q (q (q (w 0x2f4c05983df0122 0x942a6801f05b2 0x22c0aa81fc803f 0xdbc1e840258a9a) (w 0x3400f80888123 0x1aec35f87d0801b 0x51403983e308ea 0x380a00fc2ab01f6)) (q (w 0x3af409840898cfa 0xfc4070887f013e 0x17e02f81030982 0x1bbc56a80030211) (w 0x1a40c583b9066e 0x1cd400880991cda 0x1ed406f400390e2 0x1a405984c11aa2))) (q (q (w 0xc043816b1002 0x155c37c86f1001a 0x33604980a906ea 0x32cc64a813d0981) (w 0xfb407c816500a6 0x26400186f91ae2 0x34736809306ea 0x582001c0cd0152)) (q (w 0xffc0ca82110e8e 0xd45e0831b00b2 0x114419b8ac7011a 0x1ed47a686ef0482) (w 0x1bc402580ab001a 0x29f43cf810106ea 0x2b6c434877b10d6 0x2a40498003010e)))))) (q (q (q (q (q (w 0x168469740cd8132 0x23402c80b30982 0x1a406680870096 0x24c00180871002) (w 0x157409240038152 0x33629681571ae2 0xe04980a90006 0xdd4001811d03a5)) (q (w 0x4404c80930152 0x3a44cf816c8007 0xcb412680631bf2 0xda412083510f6a) (w 0x20c04980a906ce 0xc11d870b0972 0x2e1c0658d4480c7 0x2cfc41c88411052))) (q (q (w 0x34e6a88b2a8197 0x20c37780e902da 0x36e001823b0e16 0x2e1c25280dd0761) (w 0x1f0c04680b70ef6 0xd441dc82410f7a 0x3403180db066e 0x1c2c04780830126)) (q (w 0x1a40c580030476 0x58c59f40638152 0x3ae06986ee81b7 0x1d24303806d0d61) (w 0x46c08981110e5e 0x330c120845106d2 0x1984075833706a2 0x2dec02980db0cc6)))) (q (q (q (w 0x2ac04680e9094a 0x1c2c047804b0126 0x20c73680870202 0x264054800d00c6) (w 0x18e001823b0022 0x118a036c99f1739 0x157c3ba874907d2 0xda41d881f10676)) (q (w 0x2bc0d9806d0482 0x198c330828f0efa 0x32c273880d1022 0x3a40b684a50f72) (w 0x24c05480ab011a 0x26404180110096 0xc11d870b011e 0x18c5d682310a5a))) (q (q (w 0x1684014406d80d2 0x14c04385a30a06 0x2d745c383f919c6 0x23459e883b1082) (w 0xa3c58780830126 0x2cc06a808f015e 0x18c2968bad00da 0x1c2c00880990152)) (q (w 0x28a001c0030476 0xc746b8810d026e 0x1ef43dd877b152e 0x1bbc12083371926) (w 0x33404987b51e9a 0x24c054800d00d2 0x35c11d80030c86 0x3140ad40638e16))))) (q (q (q (q (w 0xedc0ca81890466 0xafc5e0831b0772 0x29f43bd8b870e6a 0x21bc43880c90f3e) (w 0x333402b886b10d2 0x90419b80870202 0x24c3da86ef1912 0x9c70140578166)) (q (w 0x8840308c7b021a 0x9042cf80d8804f 0x21a43cf877d004e 0x35c42ae80af10d6) (w 0x55c5d686ed0272 0x18c05980570a5a 0x1c2c321823b01ae 0x182c04980a9001a))) (q (q (w 0x6bc12240278006 0x95405a80b1047e 0xd443da80170c92 0x5c05286ee80af) (w 0x1dec5c380dc80c7 0xee41d887bd0f86 0x2dc2528063066e 0x1a40c5808f011a)) (q (w 0x20c120809306d2 0x26c054800d00ae 0x188a02bc0270006 0x8843458019044e) (w 0xaca00cc0670446 0x2bc0d985a507de 0x1ee440b87351c3e 0x641208369011a)))) (q (q (q (w 0x1a404787f7010e 0x1bb437480930106 0x2a402b852d175a 0x6601380030136) (w 0x14c6ff8c851729 0x20c260859f07ca 0x23c6448087011a 0x3d0c58b40578166)) (q (w 0x140c64a83f307b2 0x167c02940679cce 0x2340338087033a 0x15343748083011e) (w 0x6402b852d175a 0xe01380030136 0x345a00cc1370231 0x42415982af002a))) (q (q (w 0x1bbc3278ad5016a 0x1e1c0b040158006 0x1ce43dd8053152e 0x904326836f1926) (w 0x5419b83511986 0x2a4034818b001a 0x5604c870b0476 0xbcc48d40278136)) (q (w 0xcc08085ad015e 0x9c02580e90176 0x23c03480030152 0x7f2013c08d002a) (w 0x5b4019808b0b46 0x50c11d808301d2 0x5400180271986 0x2e471f804e802b))))))) (q (q (q (q (q (q (w 0x8ec02c80df0122 0xc054870b0c9a 0x14a013c04b0482 0x9c0478b7b012e) (w 0x330c043808d006a 0xbd41ef8c8904a6 0x545e980b3005e 0x5600880990006)) (q (w 0x2dc2cb811f1019 0x14b4385823b0aba 0xf7c034818b02ae 0x2a40018bad06c2) (w 0x139c0464027802a 0x9c0478b0f051e 0x40bc1ef80af00d2 0x542968bad06c2))) (q (q (w 0x5600180a90022 0x284120836707e9 0x2a5c07e87870df2 0x203c405803f0ece) (w 0x15748178597015e 0x62c2968157175a 0x190c05b823b0dde 0x2341ef80690e16)) (q (w 0x1bbc0848016804f 0x2bc4ef8052805f 0x14b45d6902f0b3e 0x1a405485a5005e) (w 0x9c047808d07be 0xc00a80a9001a 0x2603e8008804f 0x325464980f91fd9)))) (q (q (q (w 0x16941f784c100d2 0x14a017c23b1cda 0x21c046859f157e 0x90411d836f005e) (w 0x262cf8008805f 0x2e5c40781ad0081 0x99c0c581850cce 0x14d45c687f514fa)) (q (w 0x101c6ff805b0246 0xd42cf8053033a 0x129400480870202 0x20c385808f01d2) (w 0x12c055808d005e 0xcdc1a886ed0dd6 0x2a40018015004e 0x38c2604003801a))) (q (q (w 0x9e1c886d2802b 0x2a5c0d38c4f1551 0x2dc013802f908e 0x86412e872e8083) (w 0x2e8405f83b9077a 0xdc4cd853118ba 0x7c44a689c51306 0x1df45c3801d0d8a)) (q (w 0x21bc07387670f3e 0x2aa42ae886b10d2 0x395a027c0b7189e 0x211c54b80539552) (w 0x354400a40578da6 0x15747b540158dde 0x16e3628f4480b3 0x342034c12f0b51))))) (q (q (q (q (w 0x57a036c6ef1aa2 0x1b473680b701a6 0x1c2c0418003001a 0x280a00ac0150dde) (w 0x1b144e289e71bfe 0x56031801480db 0x18e2ac855d13e5 0x1f615981b301e9)) (q (w 0x211c54b855d1e21 0x24607481a70da6 0x2562049c55d1cad 0x504050c9bd09fa) (w 0x211c0948a970126 0x267c12c8027200e 0x2eb429680e5050a 0x2dc04881bf008a))) (q (q (w 0x54006800302ae 0x2444cf80408123 0x34001801502ae 0xacc0d8807c8083) (w 0x545d6804100fb 0xde36280368083 0x211c55e899f00d9 0x2dc00185ef0da6)) (q (w 0x4bc197406d801a 0x136426e8e650596 0xa1403982ad07c2 0x12d42a781570356) (w 0x24402c8e568123 0x2a5c0ab806d133e 0x40bc2f786d3108e 0x5405b8bad0082)))) (q (q (q (w 0x282036c003001a 0x390c27085571552 0x16847b383670726 0x6c403083f500f2) (w 0x15740f840918566 0x33a049c8490efa 0x269c27e855f0ab6 0x24c4e889bd12b2)) (q (w 0x2a5c2f780b7046a 0x1cd4428876b108e 0x244034409390a6 0x1314049806100f2) (w 0x12fc159808b0362 0x153c0ab852d00da 0x1b4c4238a97056e 0x2eb4020902f0bde))) (q (q (w 0x3400a80b70006 0x10600a854d1aa6 0x18408680630a2d 0x1a4627805280d3) (w 0x2124423877d152e 0x14e2f780350da6 0x1a611f817500c1 0x211c54b8aa9034d)) (q (w 0x1452d81c680db 0x399c1f98069005e 0xf7c06a85ef00a6 0xc00680410166) (w 0x153c5d681570a5a 0x12017c0150a9a 0x1ee4503401b8036 0x1b144a689b1138a)))))) (q (q (q (q (q (w 0x2dc3698851170e 0x3a42968003001a 0x10600a802f0e16 0x125c1fd8e6f1c29) (w 0x1c0c382812f028e 0x1841fa83990736 0x1f5412789ac80a7 0x4c40bb87070cb6)) (q (w 0x3fc04f810d0056 0x3e6a034cd530b42 0x2466a68f5319c6 0x2cc38580691991) (w 0x2e1c02980910b46 0x1df45cb8a57157a 0x2124427884710a2 0xc00680350da6))) (q (q (w 0x3a42a781570a5a 0x3541ef854d095a 0x1c2c02080b3175a 0x832029c015005e) (w 0xfcc1ec84d90aae 0x1040298e670a06 0x14b4001802f0e16 0x3dc017c0150a9a)) (q (w 0x22c6a984be8083 0x1f45d640538a9a 0x222034c0150082 0x1f6032856d044e) (w 0x4c4270807b0071 0x27c03e802b8056 0xacc2d2824901c2 0x55c020805300d2)))) (q (q (q (w 0x26c5d685a70a9e 0x22201cc02f002a 0x19404e812f02de 0x1065f5822100c2) (w 0x14e627803500ad 0x10402981511ccd 0x2cc1ef80d50bde 0xc006809b0072)) (q (w 0xbc2a6854f02ae 0xa201cc015175a 0x1a400485a50116 0x545d6864b0b4e) (w 0x16a004c039005e 0x29ac05980d507be 0x19c01a86d3109e 0x1c2c074864b0a9a))) (q (q (w 0xbc2cf8003001a 0x545d680090072 0x46408784ba8013 0x253415089e6802b) (w 0x9da014c6c5034e 0xbe7b58aa91eb6 0xe60518c3502c9 0x274200ac0150979)) (q (w 0x62401040419c9e 0xeac7ec83b70772 0xd0c4ac40538dee 0x14c02bc9d1137a) (w 0x2a5c424877b189e 0x744298735108e 0x2dc01388510ed6 0xa7452e40538722))))) (q (q (q (q (w 0x49c07a807f09d6 0x2b401c83f102d2 0x168c116899f0982 0x11441b0833700a6) (w 0xa404d864d0746 0x241a88cc30a9a 0x26f2014c00d0006 0x2a5c55489d10686)) (q (w 0x2dc369803d108e 0x13e0278004807b 0x34014803d0082 0xd4462783370006) (w 0x9ec1dc40298012 0x1cd402b8005063e 0x167c2e9802710a6 0x1fc10580f51c62))) (q (q (w 0x11ac04580891ad2 0x12f42ab8179021a 0x4640b480a30982 0xcdc001800d026e) (w 0xd44627854d06c6 0x26c0048cc30c92 0x69a014c0b70052 0xc0068029009e)) (q (w 0xee2014c00906a2 0x1b1435e4037806e 0x214c39a8036807b 0x1405b80e90da6) (w 0x1067a789a0806f 0x3419b803d006d 0x1c2c00483510006 0x2f401140298052)))) (q (q (q (w 0x1cbc4cb879319c2 0x8e1bc837706de 0x25244a0853712b1 0x5400c84bc806f) (w 0x319c01b40158a9a 0x211c4298a970e6a 0x13e2d180268033 0x1bcc5dd8b83132d)) (q (w 0xd9c6bb802f06de 0xffc201802c80a7 0xdac2ac8e6f1afe 0x15e4d389d113e6) (w 0x2dc00c803700a6 0x211c55e8a970326 0x35fc1b3821680a7 0x26f44d68aa9005e))) (q (q (w 0x211c55e8a9700a6 0x12145f28996805f 0x15c6bb836f0046 0x1df405b8019006e) (w 0x211c55e8a971092 0x2b141ff802c8033 0x9dc554837d1afe 0x26f44a18991135a)) (q (w 0xbc30580191352 0x13c4238a97157a 0x22c0fe8193002a 0xd4419b8003001a) (w 0x24661854d08a2 0x250200cc0b70052 0x42ac0c581890042 0x1cd400e83b70772))))))))) (q (q (q (q (q (q (q (w 0x214c3bd8a970ed6 0x86424884710a2 0x16842f780e11c7d 0x8e01386d30b46) (w 0x1fc0448efd18a1 0x16940b480e10292 0x19342a681370b4e 0x1fc0568168805b)) (q (w 0x15344cf8dcf0982 0x63a017ccc30c9a 0x3d9459d8001032a 0x11f4035878f1e7a) (w 0x250424785ed0316 0xdbc7b68c431e4a 0x605b837906ee 0x15d4028854109f9))) (q (q (w 0x1e5440188070526 0xefc37286ad019e 0x62c1b6836b00de 0x274450f81f70bda) (w 0x45068959134e 0x1b7c0108367005e 0xadc2288337095e 0x212441484c50d3a)) (q (w 0x211c54b884f14d6 0x1cd44288b870ed6 0xc05b802310a6 0x26c00c802d001a) (w 0xd4466183610052 0x42aa000c0050012 0x2a5c39a83b91552 0x27a010c84710a6)))) (q (q (q (w 0x16941f780e10056 0xae1b183510b4e 0x250424781330469 0x3db4792836f1c8a) (w 0x2a02016c36700b2 0x130401f80cf07ca 0xadc722899f046a 0xbcc00f805e805f)) (q (w 0x285c03780cf018e 0x131432682b7005e 0x28342f68351134e 0xc0048cc30a9a) (w 0x269c4e88a1f0306 0x841b3802d12b2 0x26c0228351066e 0x2c0c424877b1596))) (q (q (w 0x211c54b884f14d6 0x1dac00e88530e6a 0x2dc001802310a2 0x64000802b001a) (w 0x600280090052 0x1cd402e82f30049 0x3407486d310a6 0x1c2c66183370006)) (q (w 0x240148001001e 0xac019801a801f 0x4041870b001e 0x24001800d0052) (w 0x263c04a89a68003 0x211c54b88bd116e 0x17440f98d80801f 0x1b4c2e985ef0d82))))) (q (q (q (q (w 0x34a424a800f004e 0x11ac0b481790aae 0x1934056803907e2 0x3404d80150982) (w 0x2cc2288351066e 0x40018e6d006a 0x3e0048cc30a9a 0x266c65880b902f9)) (q (w 0x1b1418489e71306 0x2b2c3bd86d30bde 0x2aa4435886914fa 0x2cc006800f034e) (w 0x40018e6d006a 0xd446278cc30a9a 0x19f4716400f8012 0x5a4051815302f2))) (q (q (w 0x56324854d026e 0x54036859f004d 0x34627800f0136 0x39b401a836106a2) (w 0x330c2a680010006 0x7d4023400f8012 0x54c5d4810505aa 0xe40b4814d1b5e)) (q (w 0x26c260864d015a 0x39b4059836306a2 0x2f4c0048cc30a9a 0x66000800f05ea) (w 0xb4200dc097004d 0x265a00eccb10172 0x7400fc9f31906 0x64036836700c6)))) (q (q (q (w 0x2af454b82f506a2 0xd4007801b108e 0x330c2a680011cda 0x6600680030012) (w 0x27cc6ff859f142d 0x7a00ecaa913a2 0x18c16880b91afe 0x26c00a801d06ce)) (q (w 0x211c54b8abd0032 0xd400782f50036 0x39b41b08351001a 0x330c2a680030002) (w 0x4a002c0050012 0x281c5028403020e 0x614362889f138a 0x20c22885591cde))) (q (q (w 0x2af44278b971596 0xee44288b87108e 0xd436988530e6a 0x39b470a80e91cda) (w 0x83c090400f807a 0x22244d089771326 0x3a52009c0830ab2 0x100c4e240158b3e)) (q (w 0xa1c14686c51d5e 0x6240c28e6f002a 0x211c55e808308a2 0xee41db8351001e) (w 0xd436988530e6a 0x1438580e91cda 0xc661854d0002 0x38540068009066e)))))) (q (q (q (q (q (w 0x330c2a680011cda 0x48200ac0030012 0xda4442897b1bfe 0x2af404185590026) (w 0x25fc1b489968027 0x182c00a80410026 0x211c1a88337001e 0xd4369884f14d6)) (q (w 0x1438580e91cda 0x24661854d0002 0x8f2007c003001a 0x100c0c680c117ce) (w 0x129463c872102ba 0x26dc13b89791cde 0x222c4c889ad1352 0x3b42288351001e))) (q (q (w 0x2e5c424877d0106 0x211c55e8a57109e 0xd43698851170e 0x1438580e91cda) (w 0x24661854d0002 0x412007c003001a 0xe7c0cc819103ea 0x20a009c2d105a6)) (q (w 0x1b4c4238abd1afe 0x2e470a80e9006a 0x3c5e982f50026 0x2cc73680050e16) (w 0xd841b1854d0002 0x3400180091986 0x107c83a85f48003 0x155c0a780f28007)))) (q (q (q (w 0x6000803a800b 0xd9c0b48347210d 0x265a68cfd0aae 0x2d344678557014d) (w 0x3c74004812c801b 0x30c03a812f0c4a 0x1e40da807314ea 0x5cc0d18bad0102)) (q (w 0x4181835b1526 0x211c54b884f172e 0x304c0ab800c8013 0x1634038855d022a) (w 0x2e5c54b80091192 0x212442788471052 0x3a40f08001075a 0x1b1478086d28013))) (q (q (w 0x3a44548009001b 0x1bcc669829e8013 0x2e1c6bb8aa906ce 0x344238851152e) (w 0x1d42968157175a 0x154074835b0606 0x28b445680010012 0xec01880008013)) (q (w 0xc34c8cea801b 0xd2c0038bb90b46 0x267c67540038002 0x3a9467380031afa) (w 0x2d3450183670aba 0x29ac54b83f90dee 0x25a4369884f108e 0x1b147cc8a050216))))) (q (q (q (q (w 0x2447b8b0f0002 0xe4548a39001a 0x266c1bd85dd03f1 0x23dc36289830216) (w 0x1e45480030012 0x1b1408588650b19 0x2c3c47b8003000e 0xd6c75c40038012)) (q (w 0xe001803b0002 0x1e000838519d9 0x28b4004c0550001 0x2d40ab8016801b) (w 0x32007c00106b6 0x329c71f400d8b3e 0x421c02181188027 0x2eb402689c50c4a))) (q (q (w 0x45c11580070076 0x6bc1ad902f1b42 0x280c50280010ac2 0x46d086c50026) (w 0xa8a003c00d0006 0x52c167801384da 0x2d3467e8ea506ce 0xbb43698847152e)) (q (w 0x42c4a68a0512d2 0xd6c0038b0f0d8a 0xc00082f10ac2 0xd6c0018229001a) (w 0x1722001c8a90002 0x69a003c00106b6 0x1c3400040038006 0x43868002801b)))) (q (q (q (w 0xec00380548007 0x55c03a40078002 0x2e6200ac0010aba 0x12c047808d01d2) (w 0x1c3411d8015002f 0xc00380990002 0x20a446740158076 0x2cfc07c8839085a)) (q (w 0x12c047808d002e 0x5402480178006 0x4404c811d0076 0xc386823b000e) (w 0x1c5c00040078002 0x1da003c007002b 0xea00cc8691052 0x87a004c59f0012))) (q (q (w 0x21c1b3814b0026 0x26400c8d8b0dee 0xd6c2b08009023a 0x1c04780010476) (w 0x5400680030096 0x8ec32f80168013 0x23c58780110132 0x3400380150006)) (q (w 0x167c04240118076 0xc0188009000e 0x3400080110e2e 0x4fc71c40078076) (w 0x3e400781571e9a 0x8ec003855d000a 0x3400887170006 0x580010076))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h58 h64 h89 h90 h100 h105 h112 h114 h123 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z998,Z4139,Z998,Z998⟩,Z1749,Z2691⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3905,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1163,(R u7 Z1974 7),Z2837⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,Z1411,Z2252,(R u128 Z3245 128)⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,Z1552,Z2425,Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3787,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1039,Z4162,Z1039,Z1039⟩,Z1809,(R u113 Z2745 113)⟩,⟨⟨Z421,(R Z3926 u114 114),Z421,Z421⟩,Z1202,Z2023,Z2865⟩,⟨⟨Z613,(R Z4001 u114 114),Z613,Z613⟩,(R (R Z1453 u25 25) u61 61),Z2317,(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4086,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1581,(R u121 (R u113 Z2528 113) 121),Z3577⟩⟩,⟨⟨⟨Z162,Z3831,Z162,Z162⟩,(R u6 Z1076 6),Z1883,Z2779⟩,⟨⟨Z481,Z3944,Z481,Z481⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2168 u105 105) u122 122),Z2908⟩,⟨⟨(R u6 Z651 6),Z4018,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1506 u26 26),Z2354,Z3372⟩,⟨⟨Z907,(R Z4103 u100 100),Z907,Z907⟩,(R u128 Z1617 128),(R u113 Z2621 113),Z3617⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3878,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R u6 Z1925 6),Z2809⟩,⟨⟨Z516,(R Z3965 u114 114),Z516,Z516⟩,Z1383,(R (R Z2222 u105 105) u123 123),(R u58 Z3175 58)⟩,⟨⟨(R u7 Z695 7),(R Z4036 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u90 Z1525 90),(R u48 Z2387 48),Z3425⟩,⟨⟨Z951,Z4121,Z951,Z951⟩,(R u113 (R u65 Z1682 65) 113),Z2654,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R Z4150 u114 114),Z1003,Z1003⟩,Z1760,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3911,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1174,(R u71 Z1993 71),Z2841⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,(R u90 Z1415 90),(R (R Z2274 u100 100) u112 112),(R u128 Z3291 128)⟩,⟨⟨(R u48 Z755 48),Z4073,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1563,(R Z2431 u112 112),Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3803,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1051 u69 69),Z4166,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1824,Z2755⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,(R u90 Z1307 90),Z2040,(R Z2881 u64 64)⟩,⟨⟨Z622,Z4005,Z622,Z622⟩,Z1462,(R (R Z2327 u105 105) u125 125),Z3320⟩,⟨⟨Z849,(R Z4090 u100 100),Z849,Z849⟩,Z1585,(R (R u113 Z2537 113) u114 114),Z3589⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3859,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1089 70),Z1895,Z2787⟩,⟨⟨Z490,Z3950,Z490,Z490⟩,Z1353,(R Z2192 u41 41),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z668 70),Z4022,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1510,Z2363,Z3378⟩,⟨⟨Z916,(R Z4108 u100 100),Z916,Z916⟩,(R u128 Z1628 128),(R u113 Z2632 113),Z3625⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3882,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),(R u70 Z1941 70),Z2813⟩,⟨⟨Z525,Z3969,Z525,Z525⟩,Z1393,(R u48 Z2228 48),(R u128 Z3198 128)⟩,⟨⟨(R u7 Z706 7),(R Z4041 u114 114),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1535,(R u48 Z2392 48),Z3436⟩,⟨⟨Z973,Z4126,Z973,Z973⟩,Z1705,Z2659,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1013,Z4154,Z1013,Z1013⟩,Z1786,Z2716⟩,⟨⟨Z368,(R Z3916 u100 100),Z368,Z368⟩,Z1184,(R u71 Z2002 71),Z2850⟩,⟨⟨Z590,(R Z3991 u100 100),Z590,Z590⟩,Z1421,Z2280,(R u128 Z3297 128)⟩,⟨⟨(R Z789 u112 112),Z4077,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1567,(R u48 Z2446 48),Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3817,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,Z1866,Z2759⟩,⟨⟨Z460,Z3934,Z460,Z460⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R Z2139 u41 41),(R Z2885 u64 64)⟩,⟨⟨(R Z630 u69 69),Z4009,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1478 u125 125),(R u48 Z2331 48),Z3331⟩,⟨⟨(R u90 Z876 90),(R Z4095 u114 114),(R u90 Z876 90),(R u90 Z876 90)⟩,Z1599,(R Z2564 u49 49),Z3595⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3863,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1097 70),Z1905,(R Z2800 u114 114)⟩,⟨⟨Z501,(R Z3955 u100 100),Z501,Z501⟩,(R (R Z1371 u89 89) u123 123),Z2201,(R u58 Z3066 58)⟩,⟨⟨(R u70 Z676 70),Z4027,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u90 Z1514 90),(R Z2377 u112 112),Z3385⟩,⟨⟨Z929,(R Z4112 u100 100),Z929,Z929⟩,(R u1 Z1644 1),(R Z2645 u123 123),Z3651⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3886,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R u70 Z1950 70),Z2818⟩,⟨⟨Z537,Z3973,Z537,Z537⟩,(R u90 Z1402 90),Z2233,Z3211⟩,⟨⟨(R u71 Z720 71),Z4045,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1539,Z2399,Z3443⟩,⟨⟨Z977,Z4130,Z977,Z977⟩,Z1724,Z2663,Z3718⟩⟩⟩,⟨⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨(R Z1027 u5 5),Z4158,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1796 u100 100),(R u113 Z2732 113)⟩,⟨⟨(R u65 Z396 65),Z3920,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1193,Z2011,Z2856⟩,⟨⟨(R Z602 u5 5),Z3995,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1436,(R Z2300 u61 61),(R u128 Z3308 128)⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,(R (R u48 Z2459 48) u64 64),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),(R Z1876 u5 5),Z2766⟩,⟨⟨Z474,Z3938,Z474,Z474⟩,Z1328,Z2161,(R u128 Z2900 128)⟩,⟨⟨(R u6 Z642 6),Z4013,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1483,(R u48 Z2341 48),Z3339⟩,⟨⟨Z900,Z4099,Z900,Z900⟩,(R Z1610 u64 64),(R (R Z2616 u49 49) u59 59),Z3613⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3873,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,(R u6 Z1915 6),(R Z2805 u114 114)⟩,⟨⟨Z507,Z3959,Z507,Z507⟩,Z1375,(R (R Z2217 u105 105) u123 123),(R u128 Z3097 128)⟩,⟨⟨Z686,Z4031,Z686,Z686⟩,(R u90 Z1519 90),(R u48 Z2383 48),Z3405⟩,⟨⟨Z939,Z4117,Z939,Z939⟩,(R u65 Z1670 65),Z2650,Z3656⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3901,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u7 Z1962 7),Z2824⟩,⟨⟨Z551,Z3977,Z551,Z551⟩,Z1406,(R u48 Z2240 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4064,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1544,Z2420,Z3472⟩,⟨⟨Z987,Z4135,Z987,Z987⟩,(R (R Z1745 u100 100) u114 114),Z2667,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1000,(R Z4147 u114 114),Z1000,Z1000⟩,Z1751,(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3906,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1168,(R u7 Z1976 7),Z2838⟩,⟨⟨Z563,Z3982,Z563,Z563⟩,(R u90 Z1412 90),Z2253,(R u128 Z3246 128)⟩,⟨⟨(R u48 Z746 48),(R Z4070 u114 114),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1553,Z2427,Z3508⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3789,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1041,Z4163,Z1041,Z1041⟩,Z1820,(R Z2750 u125 125)⟩,⟨⟨(R Z446 u26 26),Z3927,(R Z446 u26 26),(R Z446 u26 26)⟩,Z1212,(R u48 Z2025 48),Z2875⟩,⟨⟨Z616,(R Z4002 u114 114),Z616,Z616⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2323 u105 105) u125 125),Z3317⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4087,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1582,(R u121 (R u113 Z2529 113) 121),Z3578⟩⟩,⟨⟨⟨Z164,Z3832,Z164,Z164⟩,(R u6 Z1077 6),Z1886,Z2781⟩,⟨⟨Z484,Z3945,Z484,Z484⟩,(R (R Z1346 u25 25) u59 59),(R Z2169 u122 122),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u6 Z653 6),Z4019,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1507 u26 26),Z2360,Z3373⟩,⟨⟨Z909,(R Z4104 u100 100),Z909,Z909⟩,(R u128 Z1620 128),(R u113 Z2623 113),Z3618⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3879,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1122 7),Z1926,Z2810⟩,⟨⟨Z519,(R Z3966 u114 114),Z519,Z519⟩,Z1384,Z2223,(R u58 Z3176 58)⟩,⟨⟨(R u7 Z697 7),Z4037,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u90 Z1526 90),(R u48 Z2388 48),Z3432⟩,⟨⟨Z954,Z4122,Z954,Z954⟩,(R u113 (R u65 Z1685 65) 113),Z2655,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z4151 u114 114),Z1004,Z1004⟩,Z1763,Z2700⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3913,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1176,(R u71 Z1997 71),Z2846⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,(R u90 Z1416 90),(R (R Z2275 u100 100) u112 112),(R u128 Z3292 128)⟩,⟨⟨(R u48 Z758 48),Z4074,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1564,(R Z2432 u112 112),Z3515⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨(R Z1053 u69 69),Z4167,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1825,Z2756⟩,⟨⟨(R u90 Z453 90),Z3931,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u90 Z1312 90),(R (R Z2062 u100 100) u112 112),Z2882⟩,⟨⟨Z625,Z4006,Z625,Z625⟩,Z1468,(R (R Z2328 u105 105) u125 125),Z3321⟩,⟨⟨Z858,Z4091,Z858,Z858⟩,Z1586,(R u58 Z2559 58),Z3591⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3860,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1091 70),(R Z1900 u69 69),Z2788⟩,⟨⟨Z493,Z3951,Z493,Z493⟩,Z1354,(R (R Z2193 u41 41) u59 59),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z670 70),Z4023,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1511,Z2365,Z3380⟩,⟨⟨Z919,(R Z4109 u100 100),Z919,Z919⟩,(R u128 Z1629 128),(R u113 Z2633 113),Z3632⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3883,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R u70 Z1944 70),Z2814⟩,⟨⟨Z526,Z3970,Z526,Z526⟩,Z1394,(R u48 Z2229 48),(R u128 Z3199 128)⟩,⟨⟨Z709,Z4042,Z709,Z709⟩,Z1536,Z2394,Z3437⟩,⟨⟨Z974,Z4127,Z974,Z974⟩,Z1707,Z2660,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z4155,Z1019,Z1019⟩,Z1789,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u1 Z370 1),Z3917,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1186,(R u71 Z2003 71),Z2853⟩,⟨⟨Z596,(R Z3992 u100 100),Z596,Z596⟩,Z1426,Z2285,(R u128 Z3301 128)⟩,⟨⟨Z792,(R Z4078 u100 100),Z792,Z792⟩,Z1571,(R u48 Z2450 48),Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1060 6),Z1869,Z2760⟩,⟨⟨(R u90 Z463 90),Z3935,(R u90 Z463 90),(R u90 Z463 90)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2154,(R u128 Z2887 128)⟩,⟨⟨(R Z631 u69 69),Z4010,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2332 48),Z3333⟩,⟨⟨(R u90 Z882 90),Z4096,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1601,Z2594,Z3596⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3864,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),(R u6 Z1909 6),(R Z2801 u114 114)⟩,⟨⟨Z503,(R Z3956 u100 100),Z503,Z503⟩,(R (R Z1372 u89 89) u123 123),Z2203,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4028,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1516,(R Z2379 u112 112),Z3386⟩,⟨⟨Z931,Z4113,Z931,Z931⟩,(R u1 Z1647 1),Z2647,Z3652⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3896,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),(R u70 Z1951 70),Z2820⟩,⟨⟨Z548,Z3974,Z548,Z548⟩,(R u90 Z1403 90),(R u48 Z2234 48),Z3231⟩,⟨⟨(R u71 Z721 71),Z4046,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1540,Z2401,Z3445⟩,⟨⟨Z978,Z4131,Z978,Z978⟩,(R (R Z1742 u100 100) u114 114),Z2664,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3778,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1032,Z4159,Z1032,Z1032⟩,Z1803,(R u113 Z2733 113)⟩,⟨⟨(R u65 Z399 65),Z3921,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1194,(R u48 Z2016 48),Z2857⟩,⟨⟨Z609,Z3996,Z609,Z609⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2301 u41 41) u61 61),(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨(R u65 Z824 65),(R Z4083 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,(R (R u48 Z2460 48) u64 64),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1071 6),(R Z1878 u5 5),Z2767⟩,⟨⟨Z477,Z3941,Z477,Z477⟩,Z1330,(R (R Z2164 u105 105) u122 122),(R u128 Z2902 128)⟩,⟨⟨(R u6 Z647 6),Z4014,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1484,(R u48 Z2342 48),Z3341⟩,⟨⟨Z902,Z4100,Z902,Z902⟩,(R Z1611 u64 64),(R (R Z2618 u49 49) u59 59),Z3614⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3874,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1113 7),(R u6 Z1920 6),Z2806⟩,⟨⟨Z510,Z3960,Z510,Z510⟩,Z1380,(R (R Z2219 u105 105) u123 123),Z3098⟩,⟨⟨(R u7 Z688 7),Z4033,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1520 90),(R u48 Z2384 48),Z3408⟩,⟨⟨Z942,Z4118,Z942,Z942⟩,(R u65 Z1673 65),Z2651,Z3658⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3902,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u7 Z1965 7),Z2832⟩,⟨⟨Z552,Z3978,Z552,Z552⟩,Z1408,(R u48 Z2241 48),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z4065 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2421,Z3483⟩,⟨⟨Z990,Z4136,Z990,Z990⟩,Z1746,Z2678,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R Z4148 u114 114),Z1001,Z1001⟩,Z1752,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3909,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1170,(R u7 Z1977 7),Z2839⟩,⟨⟨Z574,Z3985,Z574,Z574⟩,(R u90 Z1413 90),Z2259,(R u128 Z3247 128)⟩,⟨⟨(R u48 Z749 48),Z4071,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1561,(R Z2429 u112 112),Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3791,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1045,Z4164,Z1045,Z1045⟩,Z1821,Z2753⟩,⟨⟨(R Z447 u26 26),Z3928,(R Z447 u26 26),(R Z447 u26 26)⟩,Z1213,(R u48 Z2028 48),Z2878⟩,⟨⟨Z618,Z4003,Z618,Z618⟩,Z1456,(R (R Z2325 u105 105) u125 125),Z3318⟩,⟨⟨Z845,Z4088,Z845,Z845⟩,Z1583,(R u121 (R u113 Z2531 113) 121),Z3579⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3854,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1079,Z1889,Z2782⟩,⟨⟨Z486,Z3946,Z486,Z486⟩,(R Z1347 u59 59),Z2170,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u70 Z664 70),(R Z4020 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1508 90),Z2361,Z3375⟩,⟨⟨Z911,(R (R Z4106 u100 100) u114 114),Z911,Z911⟩,(R u128 Z1622 128),(R u113 Z2624 113),Z3619⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3880,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),(R u70 Z1938 70),Z2811⟩,⟨⟨Z521,Z3967,Z521,Z521⟩,Z1385,(R u48 Z2224 48),Z3178⟩,⟨⟨(R u7 Z700 7),Z4038,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1531,(R u48 Z2389 48),Z3433⟩,⟨⟨Z957,Z4123,Z957,Z957⟩,Z1693,Z2657,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,(R Z4152 u114 114),Z1009,Z1009⟩,Z1769,Z2703⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3914,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1178,(R u71 Z1999 71),Z2847⟩,⟨⟨Z580,Z3989,Z580,Z580⟩,(R u90 Z1417 90),Z2276,(R u128 Z3294 128)⟩,⟨⟨Z760,Z4075,Z760,Z760⟩,Z1565,(R Z2433 u112 112),Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1055 u69 69),Z1852,Z2757⟩,⟨⟨(R u90 Z457 90),Z3932,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2063 u100 100) u112 112),(R Z2883 u64 64)⟩,⟨⟨(R Z627 u69 69),Z4007,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2329,Z3327⟩,⟨⟨(R Z866 u26 26),Z4092,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1587,Z2560,Z3593⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3861,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1093 70),(R Z1901 u69 69),Z2793⟩,⟨⟨Z495,Z3953,Z495,Z495⟩,Z1365,(R (R Z2194 u41 41) u59 59),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u70 Z673 70),(R Z4025 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1512 90),Z2372,Z3382⟩,⟨⟨Z926,(R Z4110 u100 100),Z926,Z926⟩,Z1634,(R u113 Z2636 113),Z3641⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3884,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R u70 Z1946 70),Z2815⟩,⟨⟨Z527,Z3971,Z527,Z527⟩,Z1395,(R u48 Z2230 48),(R u128 Z3200 128)⟩,⟨⟨(R u71 Z714 71),Z4043,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1537,Z2396,Z3439⟩,⟨⟨Z975,Z4128,Z975,Z975⟩,Z1715,Z2661,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1022,Z4156,Z1022,Z1022⟩,(R Z1794 u100 100),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u1 Z379 1),Z3918,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1187,(R u71 Z2004 71),Z2854⟩,⟨⟨Z599,Z3993,Z599,Z599⟩,Z1428,(R (R Z2297 u41 41) u61 61),(R u128 Z3303 128)⟩,⟨⟨(R u1 Z804 1),Z4079,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1572,(R (R u48 Z2456 48) u64 64),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1065 6),(R Z1874 u5 5),Z2764⟩,⟨⟨(R u90 Z466 90),Z3936,(R u90 Z466 90),(R u90 Z466 90)⟩,(R (R u90 Z1321 90) u122 122),Z2156,(R u128 Z2894 128)⟩,⟨⟨(R Z632 u69 69),Z4011,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2333 48),Z3335⟩,⟨⟨(R Z894 u114 114),Z4097,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1604,Z2613,Z3602⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),(R u6 Z1912 6),(R Z2802 u114 114)⟩,⟨⟨Z504,Z3957,Z504,Z504⟩,(R Z1373 u123 123),Z2205,(R u128 Z3095 128)⟩,⟨⟨(R u70 Z679 70),Z4029,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1517,(R Z2381 u112 112),Z3388⟩,⟨⟨Z933,Z4114,Z933,Z933⟩,(R u1 Z1653 1),Z2648,Z3653⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3897,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),Z1952,Z2821⟩,⟨⟨Z549,Z3975,Z549,Z549⟩,(R u90 Z1404 90),(R u48 Z2235 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4047,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,Z2408,Z3446⟩,⟨⟨Z980,(R Z4133 u114 114),Z980,Z980⟩,(R (R Z1743 u100 100) u114 114),Z2665,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3784,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1034,Z4160,Z1034,Z1034⟩,Z1804,Z2736⟩,⟨⟨(R u65 Z405 65),Z3922,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1196,(R u48 Z2019 48),Z2859⟩,⟨⟨Z610,Z3997,Z610,Z610⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2302 u41 41) u61 61),(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4084,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1578,(R (R u48 Z2461 48) u64 64),Z3574⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,(R u6 Z1073 6),Z1880,Z2768⟩,⟨⟨Z478,Z3942,Z478,Z478⟩,Z1339,(R (R Z2166 u105 105) u122 122),(R u128 Z2903 128)⟩,⟨⟨(R u6 Z648 6),Z4015,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1485,(R u48 Z2343 48),Z3351⟩,⟨⟨Z903,Z4101,Z903,Z903⟩,(R Z1612 u64 64),(R Z2619 u59 59),Z3615⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3875,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R u6 Z1921 6),Z2807⟩,⟨⟨Z512,Z3961,Z512,Z512⟩,Z1381,(R (R Z2220 u105 105) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z691 7),Z4034,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1522,(R u48 Z2385 48),Z3415⟩,⟨⟨Z947,Z4119,Z947,Z947⟩,(R u113 (R u65 Z1676 65) 113),Z2652,Z3660⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3903,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z2835⟩,⟨⟨Z553,Z3979,Z553,Z553⟩,Z1409,(R u48 Z2242 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4066,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2422,Z3486⟩,⟨⟨Z992,Z4137,Z992,Z992⟩,Z1747,Z2680,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,(R Z4149 u114 114),Z1002,Z1002⟩,Z1754,(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3910,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1172,(R u7 Z1978 7),Z2840⟩,⟨⟨Z577,Z3986,Z577,Z577⟩,(R u90 Z1414 90),Z2265,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u48 Z752 48),Z4072,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1562,(R Z2430 u112 112),Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3792,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1048,Z4165,Z1048,Z1048⟩,Z1823,Z2754⟩,⟨⟨(R u90 Z450 90),Z3929,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u90 Z1306 90),Z2034,(R Z2880 u64 64)⟩,⟨⟨Z619,Z4004,Z619,Z619⟩,Z1457,(R Z2326 u125 125),Z3319⟩,⟨⟨Z846,Z4089,Z846,Z846⟩,Z1584,(R u121 (R u113 Z2532 113) 121),Z3581⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3858,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1086 70),Z1892,Z2783⟩,⟨⟨Z487,Z3949,Z487,Z487⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u70 Z667 70),Z4021,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1509,Z2362,Z3376⟩,⟨⟨Z913,(R Z4107 u100 100),Z913,Z913⟩,(R u128 Z1626 128),Z2626,Z3620⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3881,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),(R u70 Z1940 70),Z2812⟩,⟨⟨Z522,Z3968,Z522,Z522⟩,Z1392,Z2225,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4039,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,(R u48 Z2390 48),Z3434⟩,⟨⟨Z961,(R Z4125 u114 114),Z961,Z961⟩,Z1696,Z2658,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1011,Z4153,Z1011,Z1011⟩,Z1772,Z2710⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3915 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1181,(R u71 Z2000 71),Z2849⟩,⟨⟨Z584,Z3990,Z584,Z584⟩,Z1419,Z2278,(R u128 Z3295 128)⟩,⟨⟨(R Z787 u112 112),Z4076,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1566,(R u48 Z2436 48),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3809,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1056 u69 69),Z1860,Z2758⟩,⟨⟨(R u90 Z459 90),Z3933,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2117,(R Z2884 u64 64)⟩,⟨⟨(R Z628 u69 69),Z4008,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2330 48),Z3328⟩,⟨⟨(R u90 Z873 90),Z4093,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1595,(R u58 Z2561 58),Z3594⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3862,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1095 70),(R Z1903 u69 69),Z2794⟩,⟨⟨Z500,Z3954,Z500,Z500⟩,(R (R Z1370 u89 89) u123 123),(R Z2195 u59 59),Z3052⟩,⟨⟨(R u70 Z674 70),Z4026,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u90 Z1513 90),Z2374,Z3384⟩,⟨⟨Z928,(R Z4111 u100 100),Z928,Z928⟩,Z1640,Z2639,Z3645⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3885,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R u70 Z1949 70),Z2817⟩,⟨⟨Z533,Z3972,Z533,Z533⟩,(R Z1399 u26 26),Z2232,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4044,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1538,Z2398,Z3441⟩,⟨⟨Z976,Z4129,Z976,Z976⟩,Z1718,Z2662,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1025 u5 5),Z4157,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1795 u100 100),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3919,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1189,Z2005,Z2855⟩,⟨⟨(R Z601 u5 5),Z3994,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1430,(R (R Z2299 u41 41) u61 61),(R u128 Z3305 128)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4080,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1573,(R (R u48 Z2458 48) u64 64),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1067 6),(R Z1875 u5 5),Z2765⟩,⟨⟨Z469,Z3937,Z469,Z469⟩,Z1322,Z2158,(R u128 Z2896 128)⟩,⟨⟨Z633,Z4012,Z633,Z633⟩,Z1481,(R u48 Z2340 48),Z3337⟩,⟨⟨Z898,Z4098,Z898,Z898⟩,(R Z1609 u64 64),(R (R Z2615 u49 49) u59 59),Z3603⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3868,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R u6 Z1914 6),(R Z2804 u114 114)⟩,⟨⟨Z506,Z3958,Z506,Z506⟩,(R (R Z1374 u89 89) u123 123),Z2214,(R u128 Z3096 128)⟩,⟨⟨Z682,Z4030,Z682,Z682⟩,(R u90 Z1518 90),Z2382,Z3390⟩,⟨⟨Z935,(R Z4116 u114 114),Z935,Z935⟩,(R (R Z1661 u41 41) u49 49),Z2649,Z3654⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3900,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),Z1958,Z2823⟩,⟨⟨Z550,Z3976,Z550,Z550⟩,(R u90 Z1405 90),(R u48 Z2236 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4063,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1543,Z2419,Z3467⟩,⟨⟨Z981,Z4134,Z981,Z981⟩,(R Z1744 u114 114),Z2666,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3786,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1035,Z4161,Z1035,Z1035⟩,Z1806,(R u113 Z2739 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3925 u114 114),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1200,(R u48 Z2022 48),Z2863⟩,⟨⟨Z612,Z3998,Z612,Z612⟩,(R Z1452 u61 61),Z2306,(R u128 (R Z3315 u112 112) 128)⟩,⟨⟨(R u65 Z830 65),Z4085,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,(R u121 (R u113 Z2525 113) 121),Z3575⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,(R u6 Z1074 6),Z1881,Z2778⟩,⟨⟨Z480,Z3943,Z480,Z480⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2167 u105 105) u122 122),(R u128 Z2905 128)⟩,⟨⟨(R u6 Z650 6),Z4017,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1496,(R u48 Z2345 48),Z3353⟩,⟨⟨Z905,(R Z4102 u100 100),Z905,Z905⟩,(R Z1613 u64 64),(R (R Z2620 u49 49) u59 59),Z3616⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3877,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u6 Z1924 6),Z2808⟩,⟨⟨Z513,Z3962,Z513,Z513⟩,Z1382,(R Z2221 u123 123),Z3158⟩,⟨⟨(R u7 Z694 7),Z4035,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1523,(R u48 Z2386 48),Z3422⟩,⟨⟨Z950,Z4120,Z950,Z950⟩,(R u65 Z1679 65),Z2653,Z3663⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,(R u7 Z1971 7),Z2836⟩,⟨⟨Z556,Z3980,Z556,Z556⟩,Z1410,Z2243,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4067,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2424,Z3491⟩,⟨⟨Z993,Z4138,Z993,Z993⟩,Z1748,Z2682,Z3737⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
