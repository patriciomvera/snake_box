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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981370) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351829) (lf 995415378645057692) (lf 3457321)) (node (node (lf 1234000593027235859) (lf 138554572243056) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 140200686117023) (lf 57731273269289) (lf 3359079)) (node (lf 2214846491) (lf 58829979639883) (lf 69826572574767) (lf 14630469637)) (node (lf 1400875) (lf 120960574849172) (lf 69826438225983) (lf 819217))) (node (node (node (lf 319495) (lf 14630469704) (lf 319495) (lf 319495)) (lf 66524279136281) (lf 140202699612375) (lf 3506491)) (node (lf 47832446984211) (lf 12953559217) (lf 131957033582760) (lf 3506545)) (node (lf 1318945) (lf 5436448843) (lf 140203773485231) (lf 1187975)) (node (lf 7315365933) (lf 5973401673) (lf 16980582593) (lf 105563317338136))) (node (node (node (lf 9887797121271134814212) (lf 139652204838996) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1414164371881811994) (lf 1585318752055656528) (lf 3375433)) (node (lf 6789122479188201341064) (lf 97926681115943859833552900) (lf 68727060930667) (lf 3441021)) (node (lf 55528357437477) (lf 6376005711) (lf 16175194349) (lf 14362402902)) (node (lf 11879702699) (lf 1794139) (lf 3547567) (lf 116559507521576))) (node (node (node (lf 1695879) (lf 15435874404) (lf 1695879) (lf 1695879)) (lf 16980091037) (lf 128108608413863) (lf 3539287)) (node (lf 4093878299) (lf 127007486173379) (lf 139104396091597) (lf 10200743941)) (node (lf 26940786663433) (lf 7583965263) (lf 1693419987324829752) (lf 10201735192)) (node (lf 62126769446957) (lf 6241869901) (lf 3227925) (lf 819254)))) (node (node (node (node (lf 1089541) (lf 116561118134336) (lf 1089541) (lf 1089541)) (lf 34638307581975) (lf 6376087631) (lf 3260715)) (node (node (lf 117108525703317) (lf 139654889193596) (lf 117108525703317) (lf 117108525703317)) (lf 1144019871287591070) (lf 66527500738633) (lf 3506535)) (node (lf 6375858207) (lf 129206509478091) (lf 69826438291535) (lf 15435874309)) (node (lf 58827831861283) (lf 1540282755513507862) (lf 1720444884026638398) (lf 15704662122))) (node (node (node (lf 1368199) (lf 16107044936) (lf 1368199) (lf 1368199)) (lf 66524279021593) (lf 140202699579599) (lf 3350935)) (node (lf 86871620378758) (lf 1597507) (lf 59930564976683) (lf 3375481)) (node (lf 4362346525) (lf 7315529805) (lf 9372026984762365821102) (lf 11275395112)) (node (lf 15906218155) (lf 66526426882073) (lf 139654621692096) (lf 119856968712216))) (node (node (node (lf 1679517) (lf 128657222615126) (lf 1679517) (lf 1679517)) (lf 35738222026797) (lf 1585317652275527712) (lf 3490121)) (node (lf 7969822190145161576584) (lf 954875284410613892) (lf 59930565189709) (lf 3359103)) (node (lf 1368103) (lf 6375989319) (lf 16175177905) (lf 1106020)) (node (lf 11745452199) (lf 1558297154291458122) (lf 3195149) (lf 126455112319016))) (node (node (node (lf 927837191354318982) (lf 16912449636) (lf 927837191354318982) (lf 927837191354318982)) (lf 35738356244511) (lf 127558852591782) (lf 3342685)) (node (lf 4093878293) (lf 1035945575865442438) (lf 1080994218401956012) (lf 442373)) (node (lf 89464347826477860678565896) (lf 7583965257) (lf 136904835801273) (lf 1187894)) (node (lf 91882494649641645491191824) (lf 8389369941) (lf 3424537) (lf 16643981366)))) (node (node (node (node (lf 565253) (lf 126456722931776) (lf 565253) (lf 565253)) (lf 11437260579666835849238) (lf 8523604055) (lf 3359031)) (node (lf 1237015) (lf 35738356162593) (lf 66528037642281) (lf 3457387)) (node (lf 14966595743) (lf 120410416439491) (lf 132507192090799) (lf 16643981317)) (node (lf 15704899755) (lf 122060287959238) (lf 17114587327) (lf 16644186232))) (node (node (node (lf 79790579942186610048679940) (lf 117661971955796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12416524441) (lf 1144036915530088606) (lf 3473729)) (node (lf 1253401) (lf 13356277955) (lf 1630363545428901930) (lf 3473785)) (node (lf 106113677893785) (lf 14832738507) (lf 62129856913489) (lf 1105978)) (node (lf 15906349229) (lf 5973286937) (lf 3195139) (lf 131951596797976))) (node (node (node (lf 385041) (lf 139652339056726) (lf 385041) (lf 385041)) (lf 11658900734477227884572) (lf 1892455) (lf 3211601)) (node (lf 50031738740763) (lf 47833655337027) (lf 62129722662957) (lf 3473791)) (node (lf 56628540153895) (lf 13893198023) (lf 991333) (lf 16107233392)) (node (lf 16040452263) (lf 122610379350219) (lf 3326221) (lf 138549740404776))) (node (node (node (lf 401425) (lf 136354877866086) (lf 401425) (lf 401425)) (lf 69823350956087) (lf 62129454243941) (lf 3440993)) (node (lf 14832345243) (lf 57729259986953) (lf 62129856929895) (lf 12885426181)) (node (lf 97318121808009) (lf 12544200349672429617172) (lf 8389500989) (lf 589841)) (node (lf 106114751783081) (lf 105181121517887267174711324) (lf 3195163) (lf 589882)))) (node (node (node (node (lf 1613957) (lf 138551351017536) (lf 1613957) (lf 1613957)) (lf 35737953558553) (lf 69825364451415) (lf 3506487)) (node (lf 47830836387863) (lf 11806208975238779568160) (lf 132506789404841) (lf 3408241)) (node (lf 12819095703) (lf 981897982156300482) (lf 140203773485287) (lf 17046683653)) (node (lf 4094009387) (lf 122060220711062) (lf 17114833089) (lf 17046839422))) (node (node (node (lf 237585) (lf 128657088397396) (lf 237585) (lf 237585)) (lf 136901614182553) (lf 6376103969) (lf 3424579)) (node (lf 84628054252196339615170568) (lf 1613893) (lf 129758144315562) (lf 3219847)) (node (lf 864779649611399312) (lf 15906611405) (lf 13577312605488510992432) (lf 1105992)) (node (lf 3288719399) (lf 119311441764505) (lf 3416479) (lf 11274731560))) (node (node (node (lf 1433745) (lf 131956025983066) (lf 1433745) (lf 1433745)) (lf 16980123837) (lf 1612345848116068390) (lf 3408215)) (node (lf 14631010459) (lf 56630687899719) (lf 132507057873101) (lf 1089543)) (node (lf 127005338443943) (lf 16040714439) (lf 827477) (lf 16912539772)) (node (lf 62125695688745) (lf 120960977551514) (lf 3260687) (lf 589878))) (node (node (node (lf 1450129) (lf 136355146301546) (lf 1450129) (lf 1450129)) (lf 69823216705567) (lf 66528037642343) (lf 3539297)) (node (lf 14832345237) (lf 99135754527527676485877768) (lf 69826572574823) (lf 14227767301)) (node (lf 8560081976655523119240) (lf 121510330671253) (lf 16980484285) (lf 14362001425)) (node (lf 8855301943827497320592) (lf 139103053766861) (lf 3277089) (lf 819258))))) (node (node (node (node (node (lf 1597573) (lf 16912449594) (lf 1597573) (lf 1597573)) (lf 12685090981) (lf 1135028616763637916) (lf 3506473)) (node (node (lf 1220629) (lf 139654083887216) (lf 1220629) (lf 1220629)) (lf 105565935485086) (lf 66528037642341) (lf 3408231)) (node (lf 4228128799) (lf 58829979607107) (lf 69826438324327) (lf 14630821978)) (node (lf 32438613270563) (lf 1761367) (lf 210015244632158) (lf 1187940))) (node (node (node (lf 581639) (lf 819272) (lf 581639) (lf 581639)) (lf 35737953443865) (lf 122610245099679) (lf 3522875)) (node (lf 47832447049751) (lf 12953526433) (lf 136355549880488) (lf 3539313)) (node (lf 2214846489) (lf 6241755211) (lf 140203773452495) (lf 10200743943)) (node (lf 11879686315) (lf 8120901719) (lf 16980517057) (lf 10201137176))) (node (node (node (lf 1286289) (lf 119861129461846) (lf 1286289) (lf 1286289)) (lf 1414163272302936090) (lf 1585318752055656480) (lf 3408201)) (node (lf 7969714099905612644488) (lf 117111747289283) (lf 62129722712141) (lf 3473789)) (node (lf 10773096719422698307588) (lf 7449747535) (lf 16175194345) (lf 14630469639)) (node (lf 11879702695) (lf 52233044189259) (lf 3383707) (lf 117659019165736))) (node (node (node (lf 1433759) (lf 15704342628) (lf 1433759) (lf 1433759)) (lf 1135012671898615964) (lf 131407143297191) (lf 3391835)) (node (lf 6241361947) (lf 127008023044291) (lf 139104396091565) (lf 10201636888)) (node (lf 89464347826477860678582308) (lf 5436448841) (lf 16712016089) (lf 11274616849)) (node (lf 62126769446953) (lf 8389369947) (lf 3277079) (lf 15435874358)))) (node (node (node (node (lf 73733) (lf 117660629778496) (lf 73733) (lf 73733)) (lf 1396149973103861798) (lf 8523604059) (lf 3178801)) (node (lf 14295441557) (lf 139650795946142) (lf 66527500738601) (lf 3539303)) (node (lf 86441664369572614550798358) (lf 120410282221763) (lf 69826438291503) (lf 15436128358)) (node (lf 10994736874783114616866) (lf 1540279456911376406) (lf 1720444884026638398) (lf 16107044881))) (node (node (node (lf 1630343) (lf 16643981384) (lf 1630343) (lf 1630343)) (lf 12953526441) (lf 140202699579551) (lf 3375425)) (node (lf 117657945956486) (lf 4765294659) (lf 61030076604459) (lf 3408249)) (node (lf 4362346521) (lf 7315497029) (lf 9372026984762097385646) (lf 442375)) (node (lf 11879686309) (lf 5973385289) (lf 138555110064320) (lf 10201366552))) (node (node (node (lf 1679533) (lf 131955757547606) (lf 1679533) (lf 1679533)) (lf 35738222026781) (lf 7315693605) (lf 3539273)) (node (lf 7969822190145161560200) (lf 116561924366468) (lf 59930565189677) (lf 3383707)) (node (lf 30239321546787) (lf 7449731143) (lf 16175145169) (lf 15435874311)) (node (lf 12819226795) (lf 1558297154291458074) (lf 3244301) (lf 128654135607336))) (node (node (node (lf 1187857) (lf 17046683748) (lf 1187857) (lf 1187857)) (lf 69823350956091) (lf 1071984270166769830) (lf 3318163)) (node (lf 6241624093) (lf 40136939708425) (lf 1135037413930401964) (lf 1089590)) (node (lf 97318121824421) (lf 101553901283135817486237712) (lf 136904768684216) (lf 475153)) (node (lf 91882494649641645356941328) (lf 6241820701) (lf 3473689) (lf 16912449590)))) (node (node (node (node (lf 1122437) (lf 128655746220096) (lf 1122437) (lf 1122437)) (lf 1396149973036613654) (lf 6376054815) (lf 3408183)) (node (lf 30238247673875) (lf 35738222010401) (lf 62129453998121) (lf 3342701)) (node (lf 10671579287) (lf 129206509461699) (lf 140203907735783) (lf 16644087928)) (node (lf 1417261) (lf 122060287959190) (lf 140203706269886) (lf 16912449553))) (node (node (node (lf 79791760605864921497911300) (lf 119860995244116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16711622825) (lf 1144036915530023070) (lf 3506497)) (node (lf 31338296188951) (lf 13624713411) (lf 130857723322570) (lf 3506553)) (node (lf 725166411895472272) (lf 15906480331) (lf 62129722499121) (lf 12885426183)) (node (lf 8707709976289488486564) (lf 8120901657) (lf 3219847) (lf 136349643374616))) (node (node (node (lf 647185) (lf 14630551642) (lf 647185) (lf 647185)) (lf 11658900736126696652828) (lf 61029808136231) (lf 3391829)) (node (lf 50031738707987) (lf 56629748359235) (lf 110016824868412175078228012) (lf 3506559)) (node (lf 30239724199971) (lf 14966972619) (lf 991317) (lf 16643981319)) (node (lf 16040583343) (lf 122060556427466) (lf 3162383) (lf 139649252048936))) (node (node (node (lf 663569) (lf 138553901154406) (lf 663569) (lf 663569)) (lf 69823350956063) (lf 66527500755045) (lf 3473761)) (node (lf 10805813397) (lf 99135754527527676485877828) (lf 69826572574827) (lf 12885991488)) (node (lf 128104984289445) (lf 121510599237829) (lf 68726792364093) (lf 1187912)) (node (lf 106114751766697) (lf 121510733455565) (lf 3244315) (lf 14227767354)))) (node (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 66524816023607) (lf 69825364418639) (lf 3522871)) (node (lf 47832447000599) (lf 11806208975238779502624) (lf 136904835915945) (lf 3441009)) (node (lf 14966579351) (lf 1053955576194228418) (lf 131407411994831) (lf 17046741118)) (node (lf 3288703013) (lf 1777753) (lf 17114800369) (lf 92369177608216))) (node (node (node (lf 368657) (lf 131955623329876) (lf 368657) (lf 368657)) (lf 1116998273120665752) (lf 6376005665) (lf 3178821)) (node (lf 84628054252200188107210760) (lf 55530236715075) (lf 130857655943338) (lf 3375485)) (node (lf 2885984291) (lf 8707854109071898132676) (lf 13577312605488510795824) (lf 14227767303)) (node (lf 4228259887) (lf 136903762043033) (lf 3449251) (lf 11274764328))) (node (node (node (lf 1695889) (lf 136354072559706) (lf 1695889) (lf 1695889)) (lf 139101174472877) (lf 13208364209916567142438) (lf 3424599)) (node (lf 14631026843) (lf 56630687883331) (lf 132507057873069) (lf 1187845)) (node (lf 95668787273862) (lf 16040845519) (lf 1675407239156629588) (lf 17046683655)) (node (lf 62126769446959) (lf 122060489179290) (lf 3293455) (lf 14227767350))) (node (node (node (lf 1712273) (lf 138554169589866) (lf 1712273) (lf 1712273)) (lf 69823216672815) (lf 62129454243913) (lf 3375461)) (node (lf 14832607389) (lf 99135754527527676485861384) (lf 62129856897103) (lf 14228168788)) (node (lf 8560118005452542083208) (lf 120960776315076) (lf 16980353213) (lf 14362484822)) (node (lf 1515685) (lf 139103053766813) (lf 3227941) (lf 15435874362))))) (node (node (node (node (node (lf 1597575) (lf 17046683706) (lf 1597575) (lf 1597575)) (lf 103366442385556) (lf 1826911) (lf 3522857)) (node (node (lf 10182981046451145187332) (lf 138555109113976) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 139650863194286) (lf 62129454227529) (lf 3424615)) (node (lf 2080595991) (lf 12175328513094859710530) (lf 69826438324303) (lf 819205)) (node (lf 58827831877675) (lf 1540282755513507910) (lf 210015244632126) (lf 15435874321))) (node (node (node (lf 1122439) (lf 15435874376) (lf 1122439) (lf 1122439)) (lf 66524816023593) (lf 140202699612367) (lf 3277117)) (node (lf 84022336846697872777953286) (lf 12953460897) (lf 1925227) (lf 3228021)) (node (lf 4362346527) (lf 7315497035) (lf 140203773452463) (lf 10201653272)) (node (lf 11611234469) (lf 5973401625) (lf 16712081601) (lf 116558433779736))) (node (node (node (lf 1679505) (lf 14362116182) (lf 1679505) (lf 1679505)) (lf 1414164371814563866) (lf 1585318752055590944) (lf 3424585)) (node (lf 7969822190145161576596) (lf 112163408068740) (lf 62129722712109) (lf 3506557)) (node (lf 11611218085) (lf 5302214727) (lf 16175194289) (lf 14630838362)) (node (lf 12819243183) (lf 52233044189211) (lf 3227913) (lf 119858042454056))) (node (node (node (lf 1695903) (lf 16107044964) (lf 1695903) (lf 1695903)) (lf 1564735) (lf 130857454854342) (lf 3440987)) (node (lf 4093911069) (lf 963883583311200390) (lf 1135039063399416012) (lf 11274616837)) (node (lf 89464347826474012186542088) (lf 62127843418185) (lf 16712016057) (lf 11275477032)) (node (lf 91880723694654925561987088) (lf 6241869853) (lf 3375385) (lf 15704342582)))) (node (node (node (node (lf 172037) (lf 119859653066816) (lf 172037) (lf 172037)) (lf 1396149973103861782) (lf 6376087583) (lf 3211569)) (node (lf 14295474325) (lf 1581121) (lf 57731139051561) (lf 3359083)) (node (lf 10805829787) (lf 129206375243971) (lf 132507192090855) (lf 16107044869)) (node (lf 129204361732267) (lf 12617996333166656798742) (lf 17114718431) (lf 16107315312))) (node (node (node (lf 1122313) (lf 16912449608) (lf 1122313) (lf 1122313)) (lf 12953526425) (lf 1144036915530088654) (lf 3408193)) (node (lf 963857191877664902) (lf 5033746499) (lf 1630363545496281162) (lf 3424633)) (node (lf 87045020344130017658339344) (lf 7315628109) (lf 1974385) (lf 1105974)) (node (lf 15906250925) (lf 5973385241) (lf 3162371) (lf 126454038577176))) (node (node (node (lf 918828892453732484) (lf 136353804124246) (lf 918828892453732484) (lf 918828892453732484)) (lf 68723839311931) (lf 59930162274341) (lf 3195211)) (node (lf 1269787) (lf 1630279) (lf 68727060930661) (lf 3408255)) (node (lf 30239724216359) (lf 7449862223) (lf 8892402629997261095088) (lf 15436144742)) (node (lf 16040452267) (lf 12765570287955624935450) (lf 3260685) (lf 131952670539816))) (node (node (node (lf 139273) (lf 128658296356966) (lf 139273) (lf 139273)) (lf 35738356211759) (lf 130857387475110) (lf 3375457)) (node (lf 10537361557) (lf 57729796874311) (lf 1135039063399170220) (lf 475141)) (node (lf 128104447402149) (lf 131955422773392) (lf 2072701) (lf 12885426193)) (node (lf 97318524526761) (lf 8389369933) (lf 3490073) (lf 17046683702)))) (node (node (node (node (lf 1220741) (lf 131954281152576) (lf 1220741) (lf 1220741)) (lf 1515577) (lf 8523604047) (lf 3424567)) (node (lf 47830433718291) (lf 35737953509409) (lf 66527500509225) (lf 3285391)) (node (lf 12819095707) (lf 129207314800843) (lf 132507192058063) (lf 16912449541)) (node (lf 3288703019) (lf 118761685827734) (lf 17114833145) (lf 16912621692))) (node (node (node (lf 684626317392527492) (lf 14227898452) (lf 684626317392527492) (lf 684626317392527492)) (lf 16711622809) (lf 1144036915261587614) (lf 3522881)) (node (lf 84628054144109948558278664) (lf 13624729795) (lf 130857723322538) (lf 3539321)) (node (lf 864779649745649808) (lf 14832738501) (lf 62129454063665) (lf 12886007872)) (node (lf 1433647) (lf 66526426767385) (lf 3227907) (lf 138548666662936))) (node (node (node (lf 9961593105864873607174) (lf 126458467762266) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953559213) (lf 1612349146718330950) (lf 3424597)) (node (lf 10404368998033204142098) (lf 47834058006599) (lf 110016824881924623227781164) (lf 3539327)) (node (lf 56628540137507) (lf 16040714443) (lf 1024101) (lf 16644104312)) (node (lf 8781505959783715651750) (lf 122060556427418) (lf 3211535) (lf 475190))) (node (node (node (lf 1187977) (lf 139653412798566) (lf 1187977) (lf 1187977)) (lf 69823216705591) (lf 57731273498697) (lf 3490145)) (node (lf 14832378013) (lf 99135164195684672269221896) (lf 62129856929871) (lf 589829)) (node (lf 128104447385737) (lf 121510599237781) (lf 1711436585126035516) (lf 14227767313)) (node (lf 132503030833321) (lf 139103053766869) (lf 3277083) (lf 14362001466)))) (node (node (node (node (lf 73735) (lf 14227767368) (lf 73735) (lf 73735)) (lf 31339772715033) (lf 69825364418591) (lf 3359035)) (node (lf 30238650327059) (lf 11806208975238511067168) (lf 136905372803241) (lf 3457393)) (node (lf 14966841503) (lf 1053962173398221003) (lf 131407411994799) (lf 1187847)) (node (lf 4094042157) (lf 5973401685) (lf 17114800321) (lf 10200989720))) (node (node (node (lf 630801) (lf 136353669906516) (lf 630801) (lf 630801)) (lf 33539064422427) (lf 6241853521) (lf 3342661)) (node (lf 84628054252200188107194376) (lf 55530505183301) (lf 1941613) (lf 3391869)) (node (lf 2886000675) (lf 1695823) (lf 13577312605488242360368) (lf 14228185172)) (node (lf 3154468903) (lf 136903762026649) (lf 3482023) (lf 105564391079976))) (node (node (node (lf 1302663) (lf 138553095848026) (lf 1302663) (lf 1302663)) (lf 139101174472861) (lf 131407277777095) (lf 3473751)) (node (lf 1286173) (lf 98531217821735768159698950) (lf 139104127639757) (lf 1089553)) (node (lf 126455515504774) (lf 1712209) (lf 2039929) (lf 17046757502)) (node (lf 35737416605737) (lf 1810525) (lf 3424531) (lf 14362001462))) (node (node (node (lf 1543675923) (lf 139653681234026) (lf 1543675923) (lf 1543675923)) (lf 69823216672799) (lf 62129454243881) (lf 3391845)) (node (lf 8117414157133615939732) (lf 1663051) (lf 62129856897071) (lf 14362001413)) (node (lf 8560118009301034123400) (lf 120960776315028) (lf 139104060407996) (lf 14630469649)) (node (lf 1515669) (lf 139103053717709) (lf 3375401) (lf 15704342586))))) (node (node (node (node (node (lf 13020217476) (lf 12885491776) (lf 13020217476) (lf 13020217476)) (lf 31339772698647) (lf 6376087639) (lf 3195179)) (node (node (lf 10537345173) (lf 139654620758136) (lf 10537345173) (lf 10537345173)) (lf 139650863194270) (lf 62129454227497) (lf 3457383)) (node (lf 4228112407) (lf 12175328519692063703115) (lf 69826438324271) (lf 1089636)) (node (lf 58827831894059) (lf 12617996333166656798742) (lf 210015244501054) (lf 15436226662))) (node (node (node (lf 1237127) (lf 15704342600) (lf 1237127) (lf 1237127)) (lf 66524816023577) (lf 140202699612319) (lf 3309885)) (node (lf 118208171548823) (lf 7121298999747529801888) (lf 61030211084363) (lf 3252619)) (node (lf 2214830105) (lf 6241787981) (lf 8855513644349823500462) (lf 11274616839)) (node (lf 12684992683) (lf 48934106505241) (lf 139654890127552) (lf 117657945423896))) (node (node (node (lf 1417373) (lf 126458199326806) (lf 1417373) (lf 1417373)) (lf 1548349) (lf 1585318751787155488) (lf 3457353)) (node (lf 7969822186296669536392) (lf 116561454579844) (lf 68726792478821) (lf 3539325)) (node (lf 94569275629700) (lf 7449731147) (lf 16175177961) (lf 819207)) (node (lf 16040468655) (lf 51133398212635) (lf 3178765) (lf 11275108392))) (node (node (node (lf 1695919) (lf 16643981412) (lf 1695919) (lf 1695919)) (lf 35738356244535) (lf 130857454854310) (lf 3490139)) (node (lf 6241394717) (lf 1035941177349128326) (lf 1135039063399415980) (lf 11275378728)) (node (lf 89464347826477860678582280) (lf 7583965261) (lf 16711884985) (lf 442385)) (node (lf 91882494582086001678942224) (lf 6241820749) (lf 3408153) (lf 16107044918)))) (node (node (node (node (lf 303109) (lf 12885721152) (lf 303109) (lf 303109)) (lf 1396146674501730326) (lf 6376054863) (lf 3309873)) (node (lf 954848893111279748) (lf 35738356228129) (lf 66528037642313) (lf 3391851)) (node (lf 10805829783) (lf 129207314784459) (lf 132507192090831) (lf 16107217008)) (node (lf 11678351531) (lf 122610110881991) (lf 17114718399) (lf 16643981329))) (node (node (node (lf 40134926082057) (lf 17046683720) (lf 40134926082057) (lf 40134926082057)) (lf 16711688377) (lf 1004422578034032798) (lf 3440961)) (node (lf 117658348609670) (lf 1450199766641705027) (lf 1630363545496281130) (lf 3449251)) (node (lf 106113677910173) (lf 13758980293) (lf 62129856946225) (lf 475143)) (node (lf 15906218149) (lf 8120901705) (lf 3187075) (lf 128653061865496))) (node (node (node (lf 253969) (lf 138552827412566) (lf 253969) (lf 253969)) (lf 68723839311917) (lf 13134568226422339960868) (lf 3342667)) (node (lf 50031738724379) (lf 43435608825923) (lf 62129722662989) (lf 3441023)) (node (lf 56628003282983) (lf 14966989007) (lf 1024121) (lf 16107044871)) (node (lf 12819226791) (lf 1558297154224209946) (lf 3293453) (lf 136350717116456))) (node (node (node (lf 270353) (lf 131956831289446) (lf 270353) (lf 270353)) (lf 35738356211743) (lf 1908841) (lf 3408225)) (node (lf 12684861595) (lf 44535120453641) (lf 1957999) (lf 1089594)) (node (lf 128105521160359) (lf 1744981) (lf 8389501021) (lf 12886089792)) (node (lf 106114751783085) (lf 8389369885) (lf 3522841) (lf 12885426234)))) (node (node (node (node (lf 1351813) (lf 136352327729216) (lf 1351813) (lf 1351813)) (lf 35737953558569) (lf 8523603999) (lf 3473719)) (node (lf 30238650343447) (lf 11806208975238779568176) (lf 136905372803303) (lf 3375473)) (node (lf 14966579355) (lf 129207314768067) (lf 132507192058031) (lf 16912523388)) (node (lf 3020251173) (lf 999917878962077846) (lf 17114833137) (lf 17046683665))) (node (node (node (lf 756683911430455428) (lf 126458065109076) (lf 756683911430455428) (lf 756683911430455428)) (lf 136902151184553) (lf 6376104025) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 111063963566275) (lf 1071986469458493610) (lf 3187075)) (node (lf 864779649745617040) (lf 15906480325) (lf 13577312605488510992464) (lf 589831)) (node (lf 3288719403) (lf 136903762043093) (lf 3326211) (lf 139648178307096))) (node (node (node (lf 1302673) (lf 128657491050586) (lf 1302673) (lf 1302673)) (lf 12953559197) (lf 1612349146718330918) (lf 3359063)) (node (lf 10604478619) (lf 56630151028807) (lf 139104396091627) (lf 1105925)) (node (lf 56628540203047) (lf 14966972615) (lf 1024085) (lf 16912449543)) (node (lf 1450033) (lf 999920078253801626) (lf 3244303) (lf 12885426230))) (node (node (node (lf 1319057) (lf 131957099724906) (lf 1319057) (lf 1319057)) (lf 69823216705583) (lf 57731273498665) (lf 3514795)) (node (lf 12684861589) (lf 99135754527523827993837576) (lf 62129856929839) (lf 1089608)) (node (lf 6789194545579406164104) (lf 119311307415701) (lf 16980484317) (lf 14228267092)) (node (lf 132504104607913) (lf 121510733455517) (lf 3522847) (lf 14630469690)))) (node (node (node (node (lf 188423) (lf 14362001480) (lf 188423) (lf 188423)) (lf 66524279136297) (lf 122610245099727) (lf 3391803)) (node (lf 47830836371475) (lf 11806208974138999439392) (lf 136355549880550) (lf 3482023)) (node (lf 8191210140627843104918) (lf 1679437) (lf 140203773485263) (lf 1105937)) (node (lf 7315267629) (lf 48934106603593) (lf 16980582641) (lf 10201022488))) (node (node (node (lf 630789) (lf 138552693194836) (lf 630789) (lf 630789)) (lf 1414164371881812010) (lf 6241787937) (lf 3342663)) (node (lf 101715094462613) (lf 55531042054213) (lf 62129722712165) (lf 3416479)) (node (lf 1351717) (lf 5436465227) (lf 13577312604388730732592) (lf 14362001415)) (node (lf 7449600047) (lf 136354006220952) (lf 3514795) (lf 11274879016))) (node (node (node (lf 1433735) (lf 139652607492186) (lf 1433735) (lf 1433735)) (lf 16980091053) (lf 131407277777063) (lf 3490135)) (node (lf 2214830107) (lf 118211393151171) (lf 139104127639725) (lf 1187973)) (node (lf 1384489) (lf 5436465225) (lf 8121032793) (lf 10200743953)) (node (lf 62125695672361) (lf 6241869909) (lf 3490067) (lf 14630469686))) (node (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 140200686117039) (lf 66527500755017) (lf 3424613)) (node (lf 1302559) (lf 58829979623499) (lf 69826572574799) (lf 14362386518)) (node (lf 8560118009301034107016) (lf 118761551593620) (lf 2089087) (lf 14630920282)) (node (lf 1548437) (lf 139103053717661) (lf 3424553) (lf 16107044922))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222e2a885531069 0x21ba446c3a31089 0x2192447c4730906 0x223e447886108f2) (w 0x219c438847110fd 0xebc40f488f911e 0x8943dc48918746 0x1f8244ac7d71127)) (q (w 0x226610d88978aa2 0xdfa44dc551101d 0x15dc1c0489d8116 0x228615984b2913f) (w 0x1752451c5d500a9 0x402a85b10d72 0x229e0aa8157114b 0x1612454c311056d))) (q (q (w 0x10941e948ab84ea 0x132457c315115b 0x1152458c4df09ba 0x1b2c30848b38d02) (w 0x16b435b85c6916b 0x12e245bc0010082 0x16b400048b9862e 0x22ee27884568b5b)) (q (w 0x1042d9c5b30b91 0x1322eac5d50b93 0x54410548bd87f2 0x230604d820c917f) (w 0x185c461c69f0d0d 0x28c05088a6918b 0x1a0436585fc914f 0x74c034416382c6)))) (q (q (q (w 0x1a36365868c918f 0x231a464c4bf095d 0xedc1c948c786b2 0x32c08781349197) (w 0x1340a28037018e 0x15ec1ff83fd040a 0x233604582350b42 0x1822467c6cb0d01)) (q (w 0x1c12304c5f50d2a 0x1abc36748d18aa2 0x192246ac65b11a7 0x170c30e46498b7e) (w 0x235e21083988c3b 0x236635686af0d35 0x1aa446dc6cb0d91 0x237627c85610b0a))) (q (q (w 0xe5246fc2330ad5 0x96c02648e1859a 0x238e277846684b7 0xe4a472c4230731) (w 0x102c2c348e7880a 0x23ae1db856a91d3 0x23b637c85590e09 0x180235ec6bf0d79)) (q (w 0x1b242c346018b7a 0x234438848ef8b86 0x17c635c85f091a3 0x1612478c2710415) (w 0x18ba1a6c587069a 0x1ab2479c6ad0d5e 0xec437a48f58b76 0x1844365862a91ef))))) (q (q (q (q (w 0x16ec30a820a91f3 0x233c33648fb8d9e 0x234e469858491fb 0x17f22f6c6770bd9) (w 0x138c02645fd916a 0x19f635f867c91ff 0x19c21a1c3430b05 0x195422489018b76)) (q (w 0x1a232ac37106d2 0x236c3364903839e 0x161a483c583120b 0xb641c249098822) (w 0x13e423884569217 0x243e27c8454921b 0x161a47fc4e111fd 0x24462e186c911ce))) (q (q (w 0x19ee2c388db0cf5 0x160a2ffc6af0bfd 0x170430249138a12 0x2f448885e48c0b) (w 0x244006800b0256 0xbea488c6fd11ee 0x237c23786f506d2 0x191c14e81e30dca)) (q (w 0x17ac2dd85bd0c5e 0x1c3409580bd0bd2 0x2c48887190b36 0x1b9647b8011001a) (w 0x244620282cd0731 0x1c341b4844705ea 0xdc41f487150b3e 0x16f432986710c8e)))) (q (q (q (w 0x17a42f585b90b76 0x1bd409580bd0bce 0x2c37283b70df2 0x23dc0488011001a) (w 0x23bc32045bd8dfa 0xe5420282cd05ea 0xda4008800b1196 0xb3420283968dcb)) (q (w 0x190c33782f50882 0xfa41b886530b72 0x1bd41b486e50df2 0xe5e008800d0016) (w 0x1102372c4050731 0x190c33782f51222 0xda41b886530b72 0xedc37c86f507d2))) (q (q (w 0x1c5438c870d072e 0x1bc42d0859d0b4a 0x44006800b0b7a 0xbd637e88f70122) (w 0xe5e17a82710dd1 0x108422183e30e01 0xfa41b845bd880a 0x19c42de88cb0df2)) (q (w 0x17a42dc85bb0ca6 0x1c5409580bd0bce 0x2c1cb87190b2a 0x23dc0488011001a) (w 0x9d437643978dfa 0x1bc42ce87190dd2 0xb9a17ac2f5072e 0x86437443978562)))))) (q (q (q (q (q (w 0x111c48086448b7b 0x11bc37a836905ee 0xe54202856b059a 0x854008800b1196) (w 0x19bc47384428bcf 0xfa41b886530b72 0x1c5438685e70df2 0x16f437885a10b4a)) (q (w 0x19521b8c011001a 0x169438a870d07d2 0xfa6008800d0b42 0x1bd41f485bd0de1) (w 0x2cc1b883b70df2 0x1bf447b809105ea 0xbd61b484468167 0x2ce059809b0dd1))) (q (q (w 0xd0a1b8c2090539 0x2cc46843418682 0xd0e16c84548167 0x195a1f4c1e302d1) (w 0x233438a45b98d96 0x22c382837d0aaa 0x1b8436d86d70012 0x23b22dec8ed0166)) (q (w 0x2cc37085bd077a 0x179e357865a8b7b 0x2424321c8d50709 0x161a329c2d90822) (w 0x19be208865584e2 0x1c4236dc4bd0a75 0x195c1c245bd8b7a 0x9d448446e98b86)))) (q (q (q (w 0x191e34f86468de3 0xa62466c1f302fd 0xfec45e48d184ce 0x11d423b87be917b) (w 0x209424687c891db 0x12343e648ed91da 0xedc42048f79052 0x23dc432491190a2)) (q (w 0x20bc246886a91ef 0x124c24287c6922b 0x1efc2438822922f 0xb2247bc8f7122e) (w 0x145c0ad4917866a 0x2466171846508d2 0x246e43384851055 0xb2212dc25d04b5))) (q (q (w 0x22da48ec2b3065e 0x33c069830305fe 0x6140c483cb0792 0x16b62d785ac923f) (w 0xa722d7c5c70081 0x22ca137c12504de 0xda429b86970d96 0x26c1c545c785b2)) (q (w 0x17562ea80549167 0x11922d8c6b90b61 0x234c30a492189de 0x248e13888d38416) (w 0x184630886cb0bc9 0x1162492c5590eed 0xae41c0492782a2 0x99c106492987ba))))) (q (q (q (q (w 0x1e42496c09b1257 0x140c22b492f8aa2 0x24ce1b4853e9263 0x1e5249ac3690a6d) (w 0x10442c149378aaa 0x24ee28184549273 0x170431a493d85b2 0x18d613588e88b83)) (q (w 0x100249fc31b07b5 0x4ac17a494186ea 0x11402189409287 0x25162ca87909283) (w 0xf4a4a3c2470af9 0x13cc2c1494987ea 0x25360f185389297 0x1e0a4a7c09b0711))) (q (q (w 0x32a4a8c7770ab2 0x4ac2214953846a 0x170c336844292ab 0x4ac1c485c38cae) (w 0x78c0b349578136 0x240648086ac92b3 0x18624adc5510f05 0x1a824aec65f0cee)) (q (w 0x1a122dfc9330b7e 0x2586367895f8d5e 0x1b3c30ac6af0c29 0x9c447d865492c7) (w 0x25961b4844091f7 0x54422b49678756 0x16ec367858292d3 0x15dc2a645bb8d0a)))) (q (q (q (w 0x1e422a6c07b00f2 0x16fc33a496b92b6 0x100c4ad89448b7f 0x251602180450842) (w 0x1102470c09111c1 0x11524b6c369075e 0xfd4219496f89e2 0x25c64a8805b00ae)) (q (w 0x25ce3ca85550f05 0x32a4a2c94512e2 0x1b2c34b49718116 0x14dc4bbc6c912eb) (w 0x1c8405f80a892f3 0xfd421740bf80ae 0x25144a8805b00ae 0x25ee2dc866c928b))) (q (q (w 0x25c24a2c94512e5 0x1dc03a8235077a 0x1c8404580a892e3 0x19dc33a497d80ae) (w 0x25ae1db896a92ff 0x25b44c0c5970f19 0x1e341b487729307 0x19b41cd85970882)) (q (w 0xe6c1c486570d96 0x1dec203877b0122 0x26062478980930b 0x110c480c9010ac1) (w 0x25ac4c249878256 0x2414221498587ba 0x1c844b580ac9313 0x17e409640ad80ae))))))) (q (q (q (q (q (q (w 0x17642b08695051e 0x6fc2a6805508de 0x37c080834109de 0x110448485830f1a) (w 0x1b4c1e5896d0886 0x19dc331866d0d52 0x195c32f86bf0d96 0x1dcc3c883890cb2)) (q (w 0x2c41dc83bd0ef6 0xe6c38e806b07ba 0x1e6405680df8816 0x1152056c091130a) (w 0x1974096c69f0d0e 0xd0616c828f870a 0x1abc32d894f0ed1 0x1e341b484410ce2))) (q (q (w 0x1dcc3bd859f080e 0x1d844ad8791076e 0x11022fcc39b07ba 0x19b41c2856105da) (w 0x1abc365865b0d5a 0x292176c6cf0d92 0x168c2f1876f0caa 0x1fc02a85d90d2a)) (q (w 0xf241e58385068a 0x1afc36586630cae 0x11bc2b086ab0d52 0x13bc38e806b0a9a) (w 0x24240838583037e 0xf741cd840705da 0x123c480896c80d7 0xf7406f806b0f1a)))) (q (q (q (w 0x101c3b980b10736 0xef43c883b90ef6 0x1abc338898280d7 0x1e644c085610d5a) (w 0x1dcc3c8840700d6 0xee41de82150ef6 0x250405685f90182 0x1141ee84010806)) (q (w 0x1dfc03b80750086 0x175c02a406b8736 0x9c44ae820c814b 0x2b604d8219129e) (w 0xb6406fc6430b05 0x9ac2c2410789f2 0xb641b482f285db 0x153623d84018742))) (q (q (w 0xe122ebc69f0d39 0x25e44a545d9859a 0x9c43b445e389e6 0x195e1da85608bf3) (w 0x24ca343c4ef0965 0x1d943c481e3097e 0x126c3b983190966 0x243c3c382e308ba)) (q (w 0x1abc34f86850d3a 0x1142c386cf0da2 0xb343bf840b00b6 0x17e41c8856b08de) (w 0x1b4c2fc89088d0b 0xda422086750cee 0x259233ac7730742 0xf7433a46ad8742))))) (q (q (q (q (w 0x16843b7859f0f1a 0x1dfc2ca87990816 0x25842c3467592e6 0xdfa364c471121e) (w 0x1e1c17182c5017e 0x1a141c882cd0d92 0x19d43bd88cb0bf2 0x1e643c6876f0816)) (q (w 0x15dc2ca859f0b42 0x1dfc4a286df008a 0x1ae4b9878300d6 0x197205fc5d70c61) (w 0x1ac49745f99186 0x1ae3c189250f06 0x19d617180a90731 0x10e02b804301ad))) (q (q (w 0x191230dc6370c35 0x4b436846458d5e 0x17a635785e8825b 0x1ac4b983f512a1) (w 0x1a162f3838480d7 0x197c33b86d30b05 0x19fe357867e8d97 0xc6a38ec1e30a7d)) (q (w 0x1adc2e947878566 0x1ade08c83988ba7 0xdf23c4c75500d1 0x641bf4941876e) (w 0xa44814951802a 0x256e2ac87da9207 0x85c4b2c2670415 0x11ec260853692d7)))) (q (q (q (w 0x1324b9c36909e2 0x16124c0c3ff07fa 0xe9c1c54983825a 0x25e445549858136) (w 0x263620e85869317 0xa1614380630509 0xa1e08c811d1195 0x263e024804709d1)) (q (w 0x16144c8c26b0fad 0x9d412049939156 0x265e243894c932b 0x1396272804b09cd) (w 0x1a02273c5511069 0x25d629b868192ea 0x196e357865b0711 0x2ea273c4e71079))) (q (q (w 0x140c2c149998bca 0x5560aa84569337 0x20e24cec8d5129d 0x6e4105499f897e) (w 0x16cc30649a18376 0x22d9c1e50082 0x155441a45b18b62 0x19ca4d2c83f1347)) (q (w 0x111c34ec69d0d3e 0x10433585ce934f 0x26a620b85868b9f 0xbe417d82ab0581) (w 0x174e2e980548583 0x136626c84db0099 0x1a4226dc6bf0d1d 0x2414223468f8d3e)))))) (q (q (q (q (q (w 0xc5428d84b28d23 0x26ae4bb85848d3f 0x24724d6c1a303f1 0xcbc3c3491d8032) (w 0x5e00b81468f0f 0xb120a3c0190595 0x6416442c58032 0x576014815c8593)) (q (w 0x7e209ac0770269 0x9c05741f980f2 0x56e014815a815f 0x2a2055c0270155) (w 0xac46340a9804e 0x4ce03b81328597 0x4e201ac0250069 0x1dc09b413980ee))) (q (q (w 0x23e00a808e826f 0xb1a01bc025006d 0xac17342c78032 0xba601582e885cf) (w 0xdb2172c02b05c9 0x6448b407b80f6 0xe5e015839686db 0xca03cc0791359)) (q (w 0x1cc1b540338016 0x216006808486d7 0xb72018c00b0061 0x3c0a142dd8046) (w 0x79603881e48287 0x79a0f5c07103d5 0x1c40f441e780e2 0x19d6002867483d3)))) (q (q (q (w 0x2462453c01f114d 0x16d400048c7800a 0x62db80008b6b 0x1022dbc5cd0081) (w 0x174402045cb8b96 0x1562ed80548083 0x2022e6c5df0101 0x17dc08540818bba)) (q (w 0xabe31c82ae8217 0x197a2adc6a50ab5 0x19dc33345d18cee 0x173633b85cc8bb7) (w 0x188a2eec6370bdd 0x18dc08545df8c6e 0x17be35f861e8217 0x2022fbc6bf0cc5))) (q (q (w 0x1abc15740818d5e 0x181e35c8606855f 0x171230fc6b90c99 0x1a9c2f045c58d4e) (w 0x17ee35385fa8bc3 0x156a2dac6a70b69 0x1a542db455b8d4e 0x15633580548b6f)) (q (w 0x102000c6290001 0x9c00340418c52 0x1860308006804f 0x1a311c6d7000d) (w 0x94003401b8036 0xa60148006804b 0x1a015c02b000d 0x17c003405d80ba))))) (q (q (q (q (w 0x18a638f800680bf 0x1a31bc721000d 0x1cc400346398e8a 0x197e39480068c9b) (w 0x1a331c749000d 0x1c9400346678e9a 0x19de39c80068cd7 0x1a34ac75d000d)) (q (w 0x1d6400346a58eaa 0x1abe39680068d4f 0x1a35cc735000d 0x1d0400346bf8e7a) (w 0x1e3a880068daf 0xca002c00500d1 0x740184033803a 0xce03680328063))) (q (q (w 0xd2018c06d0061 0x4c01b40358026 0x1a60e08078806f 0x6a004c0090c45) (w 0x4c012401b8db2 0x9636e86288027 0x18e203cc6df0c6d 0x1bbc32641c18e06)) (q (w 0x18a6373865e8c47 0x199a31bc7070cc5 0x1b8c33546398e16 0x197e37b86768c9b) (w 0x1a92331c71b0d29 0x1c5c35346678e26 0x19de37586ae8cd7 0x1afa34ac6f30d71)))) (q (q (q (w 0x1bfc36b46a58df6 0x1e38780068d4f 0x2372357c471121d 0x1a7429f46b988f2) (w 0x23e414b46bf888a 0x99c10b81510416 0x4ac111829e8daf 0x12cc0d484ba8db3)) (q (w 0x1b7e18b82b68dbb 0x1b8e1338217052d 0xf441fb86dd0099 0x1f9c09588d08dcf) (w 0x1bbe10a82350f62 0x1bce25986dd09d9 0x1bde015802908d9 0x1eca381c04901ad))) (q (q (w 0x1bca385c84d074a 0x702387c2b30586 0xe8c353471387c6 0x31604580c48e2f) (w 0x1c7e1d183b30f4d 0x1b9e4a283f30dcd 0x1c861bf80f906f5 0x1c96390840306f5)) (q (w 0x1ca63d4809b0fbd 0x1eaa396c3e310a5 0x133443147318766 0x85c3ce47358982) (w 0x8643cd47398446 0xda39ec7390f72 0x5c102403780ea 0x121c24888668e83)))))))) (q (q (q (q (q (q (q (w 0x1d2608d80ae8e8b 0x20aa385c71f0e15 0x1e8a38fc7b30762 0x1c7c3a6c3af0766) (w 0x150c2a384b28e3f 0x10c4032842c8ea3 0x10c60318434885b 0xe523aac35b0a56)) (q (w 0x18c08d852b08ba 0x1d66216835b0866 0x1f4c43a89270fd9 0xda401782f88ebb) (w 0x237613a858691a3 0x1cd443b84c710c9 0x1fbc32a87d48e6b 0x245e08b80d6921f))) (q (q (w 0x1f9248cc4f10959 0x249e46e87e71296 0x251643e84c710d5 0x26462c388dd1321) (w 0x26b613582750fad 0x1ea487c991121d 0x9c1ca434f869e 0x1b740c749af8056)) (q (w 0x19c1a989b18976 0x26d626c84b29367 0x1f824dbc3e310bd 0x1e6a4dcc7e5098e) (w 0x1e724ddc221043e 0x26ee4dd87b90452 0x17524dec09b0719 0x20524dfc36706c2)))) (q (q (q (w 0x124e0c7bd090e 0xe524e1c4290856 0x12da4e2c37f0562 0x101c42f44b7831a) (w 0x104442149c790a2 0x271e4e389c98816 0x1b5a000c0010c7d 0x140e0463f83c6)) (q (w 0x101c42946d78efe 0x1bc223477f908a 0xda417c49cb80e6 0x22de06988b6939b) (w 0x273e13c82770ba9 0x8324e8c1e31265 0x170436a49d384ea 0xe741d0881c93ab))) (q (q (w 0x27664bd86ac93af 0x276e27c890712cd 0x209a4eec97f0881 0x24c24efc87706d2) (w 0xd8c22049e182a2 0x208a4f2c3e113c7 0x1752245c48b092a 0x14da3c2c7850e96)) (q (w 0x178a4f3c36909e6 0xb722f1c4bf06d2 0x10434942dd8556 0x101404888ca93d3) (w 0xda41d8844093d7 0x259e4b387b093db 0x1b524f7c3e713c5 0x143423245df8bbe))))) (q (q (q (q (w 0x27ce2ef824093e3 0xfc24fac3530f0d 0x14da1f8c0410cd2 0xbea334c4cf06ce) (w 0x1401449f7805e 0x27ee04d879a93f3 0x20524fec26b101d 0x218a4ffc81309e6)) (q (w 0x62a500c86509e6 0x2042304c0d50c12 0x1c40b44a0389f2 0x99c3f64a0580da) (w 0x2444734a079036 0x184c366820d0b0e 0x2826208838891cf 0x2e2505c07f0711))) (q (q (w 0x36006800b0166 0x2ce1db83bd0f4d 0x111a506c0831281 0x140c4384a0f86be) (w 0x1f603e83889423 0x3524f1c3ed13c5 0xa6203fc10500fe 0x284e12681058256)) (q (w 0xb5417c4a1584d6 0x9dc451435f86be 0xc417c427784f2 0x744e6873684f3) (w 0xb7417d49cd8046 0x18b216ec02f05f2 0xae44fb4a178bde 0x111c19384429433)))) (q (q (q (w 0x286e08b83d8864f 0xf3a50ec4830f8d 0xf2a50fc3cb0646 0x39c2234a21819e) (w 0x288e1d083690d5a 0xf4a510c3e51441 0xac41624a1b9436 0x289e48b83d8944b)) (q (w 0x161a514c1230ba9 0x15dc1e94a2b84d6 0x16e43204a2d8966 0x26fe03989be945f) (w 0x142416b812d1225 0x244e1b487be825b 0xdf2518c3f506f9 0xb441c24a338772))) (q (q (w 0xd9c195853685a3 0x28be51782f28657 0x172a51ac5c10cf1 0x9ac0824a378b8a) (w 0xacc19782c49473 0x88c095829c9477 0x111c1f78a28947b 0xda41d889ed13c6)) (q (w 0xb761d882dc947f 0x15aa50ac2231429 0x14042c24a41892e 0x1cc038853c9487) (w 0x291e2eb8536948b 0x160c4a584f910d9 0x292e4af83429493 0x293615a835105c9)))))) (q (q (q (q (q (w 0x1982527c4cd0a7d 0x37a528c0bb0bba 0x62a06fc4ff05aa 0x1dc209dc13b032e) (w 0x62e039806d05f6 0x65e1ca8357072d 0x228a529c005004d 0x2a2084c3490212)) (q (w 0x148c2c943498226 0x17240844a558852 0x124429e41098046 0x93431f449183c6) (w 0x295e04d87b68c7f 0x296612f82610099 0x59c05d82910421 0x198430085dd0c36))) (q (q (w 0x120401789850cba 0x19860a8809b05b2 0x13aa52dc5f908b1 0x243a275c049008e) (w 0x15643834a5d8822 0x44409a46fb8df6 0x298651a829894bf 0xf624a8c3b712a1)) (q (w 0x4842214a6386a6 0x299e2aa870694cb 0x29a620885950e35 0x299c535c5950cd5) (w 0x168434a4a6d8006 0xc37580ad14df 0x29b438d864d14d2 0x1bfc0018a670cd6)))) (q (q (q (w 0x1bae37d839b077a 0x32c063810f0269 0x1bac1bf86fa8dff 0x25ba00ac019002a) (w 0x78c371401985b2 0x4d605381348dd7 0x5600a89510df5 0x1194234851702b5)) (q (w 0x1c6e32486328df7 0x5433385510e0d 0x154433340038006 0x1c1e20386ac802b) (w 0x251a06fc41b01bd 0x39414b4947897a 0x15543354951853a 0x29a6051838894cf))) (q (q (w 0xe02312c5b70c49 0x25c1064a6d87ea 0x14142e9409784fa 0x29c60ad846c84fb) (w 0x29ce05c8611041d 0x15aa53ac40f141d 0x43c0574a778936 0x29ee279858494f3)) (q (w 0xb5620d82d50709 0xc220dc8f30531 0xee41bf48f3946e 0x29f61b4853c946f) (w 0x1af43164a7f83c6 0x2a0e2a185929503 0xf4c542c35b0965 0x2a262038388950f))))) (q (q (q (q (w 0xe22545c4190b0d 0x9a40854a8d8832 0x101c1c2410b81a2 0x2a3e04d80b684d3) (w 0x1c5a548c4110881 0x18da38bc39b135e 0x16843334a938aa2 0x15643524a959526)) (q (w 0x5f42b1837d152f 0xa431b80130e82 0x23454b4a998006 0x98431b85771532) (w 0xa340fc80791162 0xc26b84df00be 0x10441ce80ac9533 0xdf435386a5015b))) (q (q (w 0xc2bb8567135e 0x2a640fe82350c9a 0x2a5434a86630cee 0x2a6e1b4898a9533) (w 0x18e254cc5951531 0x2a7627784f90dee 0x2a6454fca930ccd 0x2a8607a81329533)) (q (w 0x2a72551c4690c71 0x6940c74a9d8006 0x1c5e0018716954b 0x2a5434a821b0ced) (w 0x2a9e2b0854f0cd6 0x5631b859f0029 0x35a554c2710ced 0x2aae1ea80ef81de)))) (q (q (q (w 0x10d4556c3b7135d 0xc02e80610b52 0x2ac60eb8178955f 0x2964130832f144d) (w 0x2aac03c81ff0702 0x1e6001805d0afa 0xac23784791545 0x63a23cc0030052)) (q (w 0x3243264a27834e 0x48409585630aca 0xda431c844708d2 0x9c015801305b2) (w 0xe841c280030052 0x1b4c2f3897f0cbe 0x102c2c486a70d9e 0x2abc54e8aa90732))) (q (q (w 0x70454f85950cc6 0x15f412c869500f2 0x5400380270056 0x78c53740798006) (w 0x126c277853d0c52 0x18e4234846d08de 0x19cc2f385d71216 0xe841b486ad0ce2)) (q (w 0x5400380290056 0xfd40e0840707ba 0x162632f800300f2 0x1a9a537c0031559) (w 0x197a2c4ca6f0b12 0xf742038aa392da 0x1acc4bf83f50382 0x11e403c8717154e))))))) (q (q (q (q (q (q (w 0x16243338015000e 0xe642028aa28383 0x1acc4bf81c10d4e 0x199c23c8717154e) (w 0x1c03c83dd0b12 0xc013802b002a 0x160a03cc577002b 0x2341be41c18832)) (q (w 0x162619b82c488f3 0x5603c801506f6 0x1e600a8563153d 0x104435788fd088d) (w 0x198c16c83690256 0x1a9c32680070d2a 0xef42cf85a10b2a 0x197c549866714de))) (q (q (w 0x18e400a839b0c6e 0xa4015807908d2 0xc45840158006 0x136001804c80f3) (w 0x96a333c0031179 0xc47f425b8006 0x136600184d88e2f 0x1bda458c0031301)) (q (w 0xc01546f78006 0x22f600189ae8057 0x182014c0030051 0xc01340618006) (w 0x176001805c804f 0x26d2373c0030dcd 0xc02f48fd8006 0x23fe00189f880bf)))) (q (q (q (w 0x29624c0c00314a5 0x7842ea40038006 0x26d645f8846935f 0x8340a8809b0f59) (w 0x22c24fcc9b50416 0xfac22148b180d6 0x143264a538252 0x298c1ea464d8ec2)) (q (w 0x44007844e94b3 0x4624c84ec801f 0xad4232846d02b6 0x298e37b89b10666) (w 0x19de3b480050ced 0x132549c15908cd 0xdea54fc33901f6 0xe9c1a04aa3876e))) (q (q (w 0x2a9e24d88de8683 0x8fa521c1bb1485 0x1b8e13386e3142e 0x1ff250bc0f9011d) (w 0x2aa63ea880513c2 0x1e2555c4bf0959 0x22c1be4aad84ba 0x32605780c8955f)) (q (w 0xb52559c14908d1 0x14042c54ab58b72 0x15c064427b84f6 0xd0203ac07700ea) (w 0x11ec49a407788f6 0xd0609589888193 0xa5a55bc59f126d 0x12f4297857d048e))))) (q (q (q (q (w 0x2ae609184428a5f 0x128a55dc2951265 0x2af6236846502de 0x230255fc31707a5) (w 0x93c14b4ac184e2 0x10e02183d4849f 0xfa6017822307d1 0x10741c44ac38926)) (q (w 0x1ba4320441d8132 0x76c4d746e985b2 0xac44be8394935f 0x2a8c1db8941058a) (w 0x111a022c06b008a 0x4ac477897d8cda 0x1d2562c41104e2 0x2b143b083bd0472))) (q (q (w 0xda4022877b0742 0x24bc49287690ee6 0x11455b878c808b 0xad41734045925e) (w 0x1dce205865480eb 0x1dee27989ab132d 0x1b5c32a84050085 0x15c02c805b0ee6)) (q (w 0x1dda021c76900d6 0x28f43b0855912e2 0x1e442cf878d03c6 0x10c36a85c10aa2) (w 0x1da4022876504e2 0x196c3674043926e 0x1a2c30d88f0808b 0x85c23b815108ae)))) (q (q (q (w 0x16626885ae80af 0x160a02dc39d1411 0x1054507406b8816 0xcb419484488cb7) (w 0x67c0d0829e8653 0xcb61de8a408343 0x5a44fb844d1265 0x19cc2ff86450bae)) (q (w 0x78c1b484470ce2 0x123401782230256 0x1d864b0858a82d3 0x1dbc2aa85a10f29) (w 0x1e62021c92f0086 0x15443c880430b2a 0x18941284043926e 0x191450c8aa284a3))) (q (q (w 0x1d960a488e28c4b 0x279a375c24d0dd5 0x235448447698926 0x10444a5476f871a) (w 0x1e3646c85608eef 0x1e4620583e30881 0x1e0a14ac295088d 0x1e0e48180438086)) (q (w 0x1e5602180050ded 0x1a5602180050d29 0x1e6602180050c71 0x63a03ac35100e9) (w 0x146423648d98392 0x240e281858491c7 0x26ca00cc47b0031 0xe841af492586b6)))))) (q (q (q (q (q (w 0x24be1d589ee86bf 0x261a49bc3a114e9 0x1c243c24971844e 0x1de27880768e13) (w 0x132330c2170cc1 0x25c23c2c04301da 0x86456043b38766 0x261e1468a5c92e3)) (q (w 0x23fa330c3a70cc1 0x26ae0e888ff8086 0x19aa0e2c1c502f9 0x242a335c043000a) (w 0xafc1b489b3945e 0x279e1ce847105b2 0x115423b84710f99 0x2606021898093df))) (q (q (w 0x282623a84711051 0x283e10c82671425 0x284e3ff84cd0ff1 0xf6c1e980f101ad) (w 0x46608c82829433 0x84a52ec3310635 0xaf4179421384ea 0x2414484436586ca)) (q (w 0x47408a83d494eb 0x2b0608980d6956f 0x119a562c5250b25 0xad418c4ac78936) (w 0x17e41c6431986a2 0x17e616c83a70032 0x2b260a8848108b1 0x17441d084111215)))) (q (q (q (w 0x7340c74acb8d12 0x162a566c4b90966 0xfcc1ec4acf84e2 0x13e43b0890c95a3) (w 0x162c4b084568ec3 0x2b561d0890a95a7 0x228c29f84cf0b91 0x115c1a584fd137e)) (q (w 0x185c2eb88c308b2 0xa5c4a8820b0492 0x156441f495184de 0x5444a8880295af) (w 0x121c3c987570e2a 0x28bc1c5495183c6 0x11940e8815a945f 0x9d44014ad988d2))) (q (q (w 0x2b760788ac095b7 0x2b7e02180050c51 0x2b8602180790969 0x2b8e043822d0e81) (w 0x2b960d881af0409 0x832573c0fb04c5 0x260a574c96f118a 0x8324c1c4f908f6)) (q (w 0x18bc3754aeb84e2 0x2bb60f181670bfe 0x2bbe44182711029 0x2bc619b83390701) (w 0x10c21284270f11 0x1e26021878895e7 0x2bd604580f506f9 0x13257bc4071215))))) (q (q (q (q (w 0x2be602183f707e6 0x13203cc04300f1 0x10c165404d8086 0xd602180348597) (w 0x96a333c0430ccd 0x10c38b425b8086 0x136602184d88e2f 0x124e1c0431385)) (q (w 0x10c47e40058086 0xe021800291fb 0x2ab254fc043153d 0x52c47840438086) (w 0xbfc2ea4aad842e 0x2bf62a8884495f7 0x213c57fc5551089 0x2c0e0f18a3c9603))) (q (q (w 0x16ee28185bb1261 0x24c611382210fad 0x24c43d0821b0f39 0x2c161db83909263) (w 0x2c1e12b82550099 0x111213ec50704f9 0x270c1cc4b09920e 0x2c362c483809617)) (q (w 0x5f40bd81ab03f1 0x7e600286a68357 0x2b32353c2e30055 0x12243e34b0f862e) (w 0x17ee2fd85ca9623 0x2c4e28e851b1301 0x2102331c0050cc5 0xb8c2364b158ab2)))) (q (q (q (w 0x2c664bf8446962f 0x21aa58dc55110d5 0xb7c5854b1d8912 0x122443042df800a) (w 0x2c862aa8860963f 0x122e2458b110f7d 0x1f443da88d11101 0x22de06788b69623)) (q (w 0x1e361d7878d1265 0x23ca591c08b146d 0x812479c1290256 0x22c40018b25828a) (w 0x2c8c045837d066a 0xee45574b278772 0x8940f1878c9653 0x14642c9478d891e))) (q (q (w 0x101c1d183849657 0x29643c383d8965b 0x1a0e26d868294b3 0x21a2597c3f71281) (w 0x44c0574b318aa2 0x2cce2aa8636815f 0x219c59ac5551109 0x20c41d687a6966f)) (q (w 0xe741d287a49673 0x155c41a439d9672 0x21a259dc5551673 0x2cee59d8b3d95ae) (w 0x219a57ecafd1099 0x10444264b3f911a 0x21d403b87b69683 0x1de417888310fa))))))))) (q (q (q (q (q (q (q (q (w 0x2d0e43782d91051 0x21dc5a18503051d 0x2d16425888310de 0x21ec4398acb0031) (w 0x2c0a5a3c889109e 0x1dc4284b4993aa 0x220c208884a80ef 0x2d3620888469697)) (q (w 0x15545a7c4111089 0x2224208884e96a3 0x2d562aa886496a7 0x22025abc55510d5) (w 0x221a5a3c82d168e 0x140c4304b599636 0x284443c4b5b90c6 0x2cc62a78b309423))) (q (q (w 0x24f44114b5d966e 0x24f6431884510c2 0x21325afcb571111 0x2246448882b0742) (w 0xf5a5b0c0ed01ad 0x1e725b1c11d022a 0x72c25a4b659606 0x13e45a641cb83a6)) (q (w 0x2d9e2c385851696 0x240c5b4c96113c1 0x1f1c43088630fc2 0x21ec25f888096d7) (w 0x2dbe2aa888896db 0x218c41184f31535 0x113c3fc88650fc2 0x2db44344b718cf6)))) (q (q (q (w 0x275450a4b6d8e6a 0x2dce0f1880e942b 0x17e21c7c38f05c9 0x1ed43f585f98136) (w 0x21ec439884f1102 0x12c1314b75905a 0x1c0c0a342638092 0x15642a9886696ef)) (q (w 0x3bc2be44e789ce 0xf640318b7696f3 0x1c0c1644b77923a 0x16441eb4703800a) (w 0x24745b188ad0e06 0x22b62d084e68e07 0x2ddc59d87030512 0x22ea144c91d16c6))) (q (q (w 0x126c538470382a2 0x2d8e51d83d294e3 0x1fe45bbc5511001 0x21142fc87aa96f7) (w 0x208c3f0886310c2 0x2dd42fccb550aaa 0x2df62c88b6296eb 0x2dfe43d850310e5)) (q (w 0xf4a5c0c2b105c9 0x28aa5c1c0670f0e 0x1f1c3d58a15942a 0x2e163fc880f10d6) (w 0x2d8452c4b878aaa 0x19c21a8b5d1282 0xa2c5c18ab70516 0xa261448ab716fa))))) (q (q (q (q (w 0x2df62be80ef14b1 0xa0a144cab70512 0x6440a4b8380ce 0x2e2640588071022) (w 0x2e2e43e84c11105 0x1b82588cb111059 0x258449d400d801a 0x2134438890305b2)) (q (w 0x2e3644388791056 0x1f0a5c7c2411001 0x1e524dac7dd136a 0x2aa43dd4b918a52) (w 0xeec1a44aa98ff6 0x1f425c9c3990722 0x21ec3f5887313c2 0x2e564b0890293c3))) (q (q (w 0x2e5e3f082210f55 0xf6406b80471599 0xa261448ab71476 0x35a533ca670c6d) (w 0x51a55bc0f1022a 0x2e6e1448b99866a 0xb1255bcab707b5 0x2e7e1448b9d866a)) (q (w 0xa245cf82b3156d 0x14599866a973f 0x16462c88b9e8cd7 0x2d72599c0670515) (w 0xa245cd8ba187ea 0x16442d282849747 0x2c1c1024ba59746 0x11b42508237028a)))) (q (q (q (w 0x74c5d28285144a 0x107c3c183951302 0xdcc1bc8335144a 0xa242c88b9b15f2) (w 0x74e5d18b9f023a 0x4740e98b330869 0xf6a0e9c591173e 0x64440428981ae)) (q (w 0x21ec416884f10e6 0x1fd404d879e8b23 0x2cce0328b329737 0x81255bc317156d) (w 0x23e4581408f811e 0x2e8e49c87f4973f 0x26025d2c35b0a55 0x26065828395083e))) (q (q (w 0x2e9e437850310ed 0x2e9c27c84f310d9 0x2ea6133880e974f 0xdb25d5c59716b9) (w 0x9ac409436d87ea 0xcd41e94bad8ffa 0x1fe25d7ca3b058a 0x140c45549fd93fa)) (q (w 0x200c439887b0fd6 0x32c53c80c69763 0x200c13a87ea94f3 0x2ed602489169767) (w 0x45c5b04bb787b2 0x2eee52c8a311773 0x1f6a5dec9d51471 0x2eb44844bbf84ea)))))) (q (q (q (q (q (w 0x2ee41ec4bc19092 0x24e44054bc387a6 0x9c43ea4bc59036 0x109c5b04bc78fde) (w 0x2f265b18a5906fa 0x2d8c52c8bb906f9 0x2f2e2aa87e096c7 0x2f36292815908d9)) (q (w 0x24745e7c04b1599 0x2ed456842c98592 0xb2451d82c5175e 0x2476031852a8593) (w 0x1f8a25bc521096d 0x1ffa568c7fb11ba 0x2b4427c87e711ba 0x1fe445587e0976b))) (q (q (w 0x12cc0e684b897a3 0x2f562a887e897a7 0xb245ae836d16f9 0x2df613388088593) (w 0xc3c5ebc0030af9 0xb2450d80650f0e 0x1f1a164cb5d06da 0x2df43ed4b7396e6)) (q (w 0x50e2fd814296fb 0x20dc4188ad51039 0x1f6448587e28bf7 0x202c13389b497b3) (w 0x14da5edc7f50fba 0x1eb20cfc53d033e 0x26ca5eec847129e 0x1e1a4d9c36905b2)))) (q (q (q (w 0x2f7e1ea83d9084a 0x2a12501ca031029 0x7bc0d94a85862a 0xc5454341ef831a) (w 0x2f141768ba2950f 0x2f164a587fe9747 0x221a5f0cbb50b05 0x9c43f74b419682)) (q (w 0x1fec135881097c7 0x2e34135881697cb 0x281c4024b8d9002 0x2f9e32486a0940f) (w 0x249e4938bc50ff9 0x161c5d6850317c9 0x27844b08bb0978b 0x28ac501858293c3))) (q (q (w 0x25ae0a8896a9763 0x2d0448488d51215 0x20ac4438891109a 0x213453a8a9097d3) (w 0x286c06b4a759122 0xeac4184beb87b2 0x1fca4ebc9d7103e 0x2fbe3fc8bed8ab2)) (q (w 0x2fc640882670fc5 0x1f825f9c5550ff1 0x2fd63e3880f0c7e 0xcd45e1856306f9) (w 0xb2459d8a3b058a 0x2fdc2ca82c897ef 0x2fee0328b6097f3 0x2ff65e18a590f0e))))) (q (q (q (q (w 0x2daa5a1cb431095 0x2aa42aa87e104ea 0x278636789e112be 0xdf2554ca3b1785) (w 0x140c5a64bff9786 0x27845d18bc1121e 0x10c6033843093c3 0x21aa5e0c76910c5)) (q (w 0x2f0c5184c01962a 0x15f4001832f058e 0xb245fb836d0ac6 0x12cc5e9852a858f) (w 0xdb609f844e8593 0x2fde40784c71025 0x1f84407827116d5 0x2bbe57787e696d7))) (q (q (w 0x300e44084f31111 0x17c030805d1721 0x30165d385829723 0x24f2603cacb0685) (w 0x2114411886b1596 0x2a1c5e980049813 0x19543f24c0b9436 0x87c3de4c0d9026)) (q (w 0x205a44ac8950436 0x2bba607c7e904e2 0x2bbe2c38c0d1296 0x160a606cbcd0945) (w 0x2ea43fc4bc5978a 0xf6450d8b789753 0xb1c1598b5d16f3 0xacc6058b629823)))) (q (q (q (w 0x27845af4c13858e 0x30442b18c1293c3 0x304e608859f1676 0x204a60ac5551045) (w 0x17e45a34b899712 0x15a402387410936 0x245c0778b2f077a 0xf6450d8bc316c6)) (q (w 0xd6c2944569880a 0x108c1db89808bf3 0x2cec15985689303 0xb1c1598c0b1822) (w 0x158c5e445699826 0x2f7c48b8049028e 0xacc6058c110ad2 0xef45574569858e))) (q (q (w 0x2d8e15983d2965f 0x2d8a5e4c52914e1 0xb1c1598b790ad2 0x2d8e4bf86ac8ad3) (w 0x139c5bccba10ad1 0x7340e4846c97bf 0x1f644b58806839b 0x30463f887bf104a)) (q (w 0x304e2b483d10ea1 0x304c4f0c5a513c1 0xfd424e849708de 0x15a45ef8335028e) (w 0x2a452f89529827 0x304c21189c50b4a 0xdcc1fb83790b36 0x12741628147006e))))))) (q (q (q (q (q (q (w 0x254e5ef8569066a 0x21824e2c8a1058d 0x2d1c609c5551812 0x11bc3aa89c5182f) (w 0x1594153475592a6 0x213c3568880938b 0x1b4c4bf8b87105a 0xe840b44b879746)) (q (w 0x206c3e987b71833 0x220c428886b105e 0x30c4e28b87970e 0x68c21a811b0222) (w 0x22e454284ef034e 0x10141ee81d31142 0xdc1bc837312a6 0xb1c5ef87550936))) (q (q (w 0x29c2088c56915f2 0x2f7c3aa81110bf2 0x15a419a8a2512a6 0x51a088cb3b0862) (w 0x15a419a811107ea 0x297c0628b748223 0x12dc119859d0e92 0x10145fc80050942)) (q (w 0x2f7c213842507a2 0x15a457c83f706e6 0x2bb2062c9530222 0x1f843d58739005e) (w 0x21a44118865101e 0x1ed2218c7f90f8e 0x213c44088191832 0x10c42aa882d0fa2)))) (q (q (q (w 0x297c0a487490186 0x14292859d08da 0x31424d82c5006e 0x11bc1b983f706f2) (w 0x254c2b48405066a 0x10945c0842717be 0x2192062cb3b0222 0x1d2641d84318ab2)) (q (w 0x2f7c08885950189 0x1f1c5e08822818b 0x1d565aa88808223 0x1fe43f0827516e1) (w 0x2ecc33d4a8590d6 0x2a142aa844f1112 0x169c5838205027e 0x26045e98b6d0aca))) (q (q (w 0xcd415c846f144a 0x10844a983d1080a 0xfd41bc8bdf018a 0x23144b540c58ad2) (w 0x206c3f688050e06 0xf4643a87d310fa 0x31433dcb990ad1 0x254e0d384b8818b)) (q (w 0x1d424c0c4c7101d 0xfd423789e11476 0xcd45128b05093a 0x27865bc80c50ad2) (w 0x35c03282c9182d 0x11bc16382b307b6 0x2c144f083f507ee 0x3142b48335144a))))) (q (q (q (q (w 0x69410242c796f2 0x18c29388b9034e 0xacc1ed80d700ca 0x2a0c2c9856517f2) (w 0xde457c8b79058e 0x3142b481d307ee 0x1f040a887da858f 0x149e1b4881c8593)) (q (w 0x1f0c42389690fb9 0x26b64d68a0693c3 0x139a163c2c70cf5 0x125c5e4467b87ea) (w 0x15545a7886a9507 0x68c4e28b8716a6 0x228445c84ef034e 0x125c1ee81d31506))) (q (q (w 0x289458283f515f2 0x434061806300ca 0xde41b982c501ae 0x28ec06283db1582) (w 0x15a419a814707ee 0xb1c5ef849b006e 0x1bac05f871c834f 0x1fe440787e106d2)) (q (w 0x22e62aa87c71046 0xda44cb8be713ed 0x213c3da88190742 0x22e43e88869105a) (w 0x2db42ce84ef0eaa 0x30c0d38b2b0b26 0xf6c56080d7021a 0x125c0e982b908de)))) (q (q (q (w 0xdcc24d80371476 0x2c141fa837907ee 0x2f7c51280c5028e 0x3162b48335058e) (w 0x436438893b10f1 0x51e2e9860b03d1 0xdec1c0808b077d 0xc5428784b2834f)) (q (w 0x21ec4b7888083a7 0x15a657c838083d3 0x291a45ccc0f110d 0x2342b4496f86d2) (w 0x9e62e282788ad3 0x812078c0f107b5 0x1a3c36849c5810e 0x1ffc45587e6948f))) (q (q (w 0x21dc4ef85369507 0x2bb60d28016950b 0xcea0eec1dd049d 0x142c22b424f861e) (w 0x24405b414f829e 0x1bc038829c96e3 0x2de618b86dc96eb 0x2f5a018c03105f5)) (q (w 0x31433d854b049e 0x902127cb5d09ae 0x1b342be85ef048e 0x27f406682ed0a8e) (w 0x1fe42d183d5101e 0x2d7433d855116b6 0x2ca43d5454b849e 0x203c1d78561044e)))))) (q (q (q (q (q (w 0x24f444583f50b46 0x266c367895f11ea 0x1544430882310c6 0x2d74237854b080a) (w 0x2b041cc454b849e 0xe040768b8d0cf7 0xf541e98a3b00ea 0xfd4127854b08de)) (q (w 0x2e1e5ae84e70b46 0x2f405a82070fd1 0x1ecc095844705de 0xe041cd83b90106) (w 0xb1a05ac40506f6 0xd0c42680b50a8e 0x17a44af897f021a 0x266c2dd86cf0da6))) (q (q (w 0x168c40b8b87080a 0x21e428184e707ea 0x93c2a588711056 0x5da05ac46f16ba) (w 0x15f2086c22b028a 0xb3422c424f8a8e 0x2d605a8b58858f 0x23a177cae515f1)) (q (w 0xfd433383fb028a 0x2aaa047c22b04b2 0xd54295454b89b6 0x1a40f68ae10972) (w 0x1044567406989be 0x14ae18b805e83db 0x25c25c3c1c902b9 0xe025c6c6cf0c2a)))) (q (q (q (w 0x2d424f4b999786 0x32c0ba8204816b 0x11c2b44bc18462 0x2f2618b8c0a8ad3) (w 0x1f825efc12b151d 0x2f9e3e3880f12d6 0x24fa05acbab0169 0x207249fc0d7000a)) (q (w 0x2fe641b88310686 0x21143f08bdf0f55 0x1431b4bdf901e 0x303e4b587e89817) (w 0x22ba0e9c4d903a5 0x3c618a81d301e2 0x74e1ea8b610701 0xf541c0811516c1))) (q (q (w 0x22be607887089b3 0x203a5b0c1f3054d 0x229a607c7f9049a 0xc5437942db85b6) (w 0x306618a86dc982f 0xd641aa82b700c1 0x6dc08086089837 0xa22080c2970532)) (q (w 0x2e0a0dbc0650622 0x263c2be428980ca 0x211c278884a8623 0x2d605a849e8c13) (w 0x74a5c1caab101d 0x4ac3d74c1d87ea 0x212446087ae983f 0x1f944b587ca9843))))) (q (q (q (q (w 0x1f32611c86d1026 0x309640a87e712d6 0xd5418d4c2790de 0x1eec4a687ee9853) (w 0x1a3434b4c2b8ffe 0x30b655f805c8d1b 0x2b761e98add07b5 0x30be430855510e5)) (q (w 0x30c641c85031081 0x2b725adcb5b10d5 0x1fca56ec39100ea 0x2b741c94bbf977e) (w 0x1bc44b08ac895bb 0x30d61db8adc9867 0x29e261bc5a50169 0x29e60458235077a))) (q (q (w 0x30dc2aa8b4f170a 0x127401b8b3b186a 0x1faa5c2c0b50b36 0x213c16c87d11866) (w 0x200c4168b3b186a 0x2d7c05a849d170a 0x2e1661780b50b36 0x158c56e4c338942)) (q (w 0xd0c4184c37816a 0x2da45414c3992be 0x2a0e43b87cd0fce 0x2da63ed85271315) (w 0x30ee5d384f110f9 0x1fe261ecbd110d5 0xba25fac55517ea 0x15a453386df036e)))) (q (q (q (w 0x2b92533c0b5186a 0xf4c16184ed06f2 0x30fe51d8baf018a 0x2d41198b8514ce) (w 0x30242aa8b469883 0x2e142378c41186a 0x302605a8c331676 0x24fa620c3750409)) (q (w 0x310e02e806100be 0x26c574c21915d1 0x203c4318ba905b2 0x208c3f088450f56) (w 0x1a0c48c4c4590ca 0x1554440887b0b22 0xba415b82fd188a 0x158c44e8c43036e))) (q (q (w 0x30dc23783f30b3a 0x30fc5338b6d0ad2 0x30cc60480b50466 0xdea0dbcb851676) (w 0x8cc61f81b70ac6 0x2cec05a8b851866 0x164619c84ec836f 0x35c341c0651239)) (q (w 0x21aa06bc3db0dba 0x222248ec86509f2 0x2e4a533c88109f2 0x2e161ea83d300ea) (w 0x26d64f088c51369 0x20220dbc1b7185d 0x1dea4f0c80f0ab2 0x2e9c541477b897e)))))))) (q (q (q (q (q (q (q (w 0x167c2ac883a9507 0x167c43280b5036e 0x202a5c9c0b5036e 0x302627c8807180e) (w 0x1b3c4af855917f1 0x302627c8c0905da 0x10444f34c338b42 0x30cc3fa87f30fe2)) (q (w 0x6dc05a846f162a 0x27f432988449867 0x275c619882310d6 0x30dc05a81b70b42) (w 0x167c3a44b939726 0x1fd460387f09867 0x2c5658a84f91812 0x21ac5a781071089))) (q (q (w 0x16844eb8b151046 0x15644304b159866 0x2e4c61bc8371867 0x20c45658bf89727) (w 0x165405a4bf9903a 0x2ff25c9cb93036e 0xdec07680c500f2 0xfd42b1837d07aa)) (q (w 0x2d605a81b71726 0x1f820dbc4810f8d 0x274c3dc4b938ab2 0x11ec4114c3f8fa6) (w 0x24b610c892c988b 0x99c3ce4c4791f2 0xa242c94c498f42 0x2f4c55284b89897)))) (q (q (q (w 0x1c740f088f2989b 0x1f0c23e89b4989f 0x30e24dac8471096 0x1bc261cc4f908f6) (w 0x11f43df4c5191aa 0x11ec3e64c539052 0x2cea629cc530902 0x165459d4c558b3e)) (q (w 0x1e7c05687d498af 0x1fcc3fa87ef100a 0x21ac23883d0815b 0x220c541886e87a3) (w 0x20d45048bf89507 0x2fe641b88411862 0xbb2618c3bb0ad5 0x20543d88b4b0682))) (q (q (w 0x10441a0877698b3 0x20c440487a51072 0xb6c22b4c5b873a 0x1eb43ce87ab08e2) (w 0x4ac4a787d685b7 0xe142de836105b6 0x16c54889cb0886 0x1b3c4af85e70822)) (q (w 0x16e4c986d312fe 0x16c16dc5591089 0x2e9c1ce8c5918b6 0x16842ae8c01015a) (w 0x12fc5b4405b87ba 0x20e441a8471015b 0x1eaa5b4cba7106e 0x5140bd4c598ab2))))) (q (q (q (q (w 0xe442b380351822 0x24343578149059a 0x11241b4882318b7 0x257c30a8c590256) (w 0x264c369897f0d9e 0x317e2ac880e98bb 0x316c3d54c5d98ba 0x30cc62e83ab075a)) (q (w 0x18544af874916d2 0x30045d389930d9e 0x316e2ac87f896d3 0x2d402d8b6917dd) (w 0xf742d08c5518ae 0x311202dcb3b0cce 0x2da63a48b1508e2 0x8d46188bf91866))) (q (q (w 0x315462b80b500b6 0x24b43ed405b9676 0x2fe641888090f4a 0x1dda5eecbdd0fc5) (w 0x1f543fe8411133a 0xe743fa87ff0f3e 0x1eac4968844873b 0x2fe42ac880f0fc2)) (q (w 0xe744c986cf0c2a 0x168462a8c01174e 0x16c5c28b3b18ae 0xe761e8887480b7) (w 0x2cec62a8c5716d1 0x8d461843d1986e 0x2d402d83d116d3 0x2fe662b8c0080b7)))) (q (q (q (w 0x28264118a091811 0xc5c58783fb01ad 0x31543a440d7957e 0x112448282ec87f7) (w 0x1e9429384f90256 0x31723a4c8371012 0xe6c31c80b509f2 0x2e141ee8add0776)) (q (w 0x2fe41dd839b0e92 0x15dc06b83fb07ba 0xf4456e8b850cce 0x315c02d85a118aa) (w 0x15dc06b86231676 0x315402d83d1170a 0x266a02dcb3b18ae 0x55c22b40d78822))) (q (q (w 0x1bc038829e87a3 0x6c60d88a9e853f 0xe3a1fdc379142d 0xfd41bd438f86ae) (w 0x18e61d08af68c47 0x30ea3a4cab7157d 0x7cc0864a1788a2 0xd962428364821b)) (q (w 0x53a54fc37917f9 0x1094078414f88ee 0x2ade0238ae281e3 0x188a479c00b11e5) (w 0x1c40a34add9776 0x194e1d08652828f 0x2bba571c57f1745 0x2c6274aef8afe)))))) (q (q (q (q (q (w 0x285e2968a1695ef 0x1c0a587c231164d 0x11d41a1470388fa 0x2ade12b8ab68687) (w 0x2b72479c06f11e5 0xec40b44add87ea 0x2c9e2bf8b6682d3 0x197a4a8c21712a1)) (q (w 0x14352465f800a 0x2e165f9880296cf 0x11c44cb868112d1 0x268c2ca883e9747) (w 0x1b3c61c881c9347 0x210441d84051456 0x268c4d2859f1012 0x257449649a380b6))) (q (q (w 0x1eac3f08bbb929e 0x11ec504882e97f3 0x315c59d8431162a 0x1f5a4d1c9a318aa) (w 0x2fba504c7bd0e06 0x2cea4d1cc371346 0x268e4d18b158b42 0x8644968611151d)) (q (w 0x268c27346118256 0x5ec0e1815c9347 0x2f2c3f541c382fe 0x2ff62aa880e951f) (w 0xda400c847b12e9 0xa4429e497589e2 0x134449942918b16 0x4942234c0983c2)))) (q (q (q (w 0x19c414884469873 0x110a148c6cf0d36 0x40c2234127824e 0x40e0dd85331146) (w 0x23420ddc413088d 0x26bc29e453385b2 0x76c14e48d186d2 0x9e40524c3b84da)) (q (w 0x1b6c2be42798c8e 0xa5c14e8247087e 0x11ec53e443f87ba 0x1a06340894c8db7) (w 0x1eda53ec975100d 0x162a622c81b0256 0xb6c4184c4f974e 0x31760e3817c85b7))) (q (q (w 0x31861c8807507a5 0x185a631c34907b5 0x266c5d64c658bae 0x313e6278be5189e) (w 0x136c2eb84ad1509 0x1f9425f87e698cf 0x2e5449d4c698fc2 0x1ebc0b487ca9277)) (q (w 0x30da5cac877104e 0x1f6a635c46f08aa 0x277c2234c6d9726 0x29741ea4c1f983e) (w 0x124c4124a5d87b6 0x314e629886f0f92 0x1eea47fc8ff0355 0x26fa637c7f114fe))))) (q (q (q (q (w 0x27a42694c7184e6 0x24bc529898b033e 0x1f8441183ab06d2 0x25fc2ac8a450e0a) (w 0x264436886d30bae 0x129423784f918b6 0x1b7c35249e98862 0x12f436480c5059a)) (q (w 0x149c3f984f91316 0x2efc41a883b0fb6 0x23ca4f4c46f13d2 0x111c17d892f1812) (w 0xda432285d712fe 0x1b4436983ab057e 0x2b4443788250d9e 0x11bc4f4883710c2))) (q (q (w 0x15b40af8c0113c2 0xda414a86da85f7 0x274c2ac88230756 0x1b442eb861518b6) (w 0x313c36786d312fe 0xa5662f8431174e 0x20ec41c80ad0fe5 0xe540488295106a)) (q (w 0x30dc4af8c6b059a 0x313c6368ba70d9e 0x30c423782fb1802 0x10144d183bb0472) (w 0xda434840ad80b6 0x203c4118bd10256 0x13e462c83ad0ab2 0xda458c42958862)))) (q (q (q (w 0x1eb409586d30756 0x2044568886f104a 0xec43484295852a 0x20743f9812b11ba) (w 0x20ec3d287db0a4e 0x101460082951012 0x204a056c0ad00b6 0x2b459d4295983e)) (q (w 0xbee11c8c30815b 0x2ed44c88bc70b15 0x8344e98be28863 0x27862508b68925f) (w 0x1f524d1c0ad1346 0x1fbc3dd87f900ae 0x20d4164876080af 0x15645f342c9977e))) (q (q (w 0xb2627c80570592 0x1eb23b0cc270ffd 0x20445f287c91606 0x18542e087610592) (w 0x101421886cf0daa 0x16e05689a300b6 0x1f4c3db8b9f12d5 0x21d440d88830fda)) (q (w 0x268c02d8805140e 0x15140be405b815a 0xe4c03a8c62815b 0xec43d242c98722) (w 0xeb43d145458756 0x5e21d6c545103a 0x15543d54545827e 0x27a65fe88189347))))))) (q (q (q (q (q (q (w 0x1faa02dcc5500b5 0x200c40c87d112d6 0x2b464b1890e94a7 0x17525cfc88914a6) (w 0x2ed638287470f02 0x16a5e8c1d10975 0x1faa02dcc57162a 0x20b43da87d10cc2)) (q (w 0x1612330c84f10e6 0xd40bf4be3974e 0x2f9e2aa880297cb 0x26e45d682711301) (w 0x208c0db88609303 0xc2c19d41b791da 0x302623e894c91db 0x302a60fc9a30f69))) (q (q (w 0xa42344c278ab2 0xd642344c3185ca 0xd44232435988ce 0x126c618435186aa) (w 0x11a44d584649863 0x104432181ec986f 0x211443587e103db 0x313e27988388c87)) (q (w 0x11a423281d10a51 0xb8617088a883a3 0xa6014802b08d1 0x1612454c1cf08d9) (w 0x119a523c4ad148e 0xb2e61b87830596 0x203a62cc4f3148d 0xc5c37946438c86)))) (q (q (q (w 0x280443546f38dee 0x20a427988268def 0x313e627883a98b7 0xd6e1ab835b08c9) (w 0x1ed25b3cc2716cd 0x20643e8882d02d2 0x2e565ca881298bf 0x12ea631c20b0fcd)) (q (w 0xad461b4c6b8a3a 0x124c3dd4c7386a2 0x30da63ac7f10ffe 0x146c60b4c7785ca) (w 0x2a4e28e8a92982f 0x14ce1d2847d0a65 0x202a63cc4e50189 0x303a53ec81114fa))) (q (q (w 0x2112607c5750aaa 0x1eac3f087f90c22 0x204a63ec55518f7 0x12ea53ec81514fa) (w 0xe843084c7f9476 0x320e4bd84469903 0x1ffc3b088f9141d 0x1baa47cc7b10fce)) (q (w 0x211c3fd87e3188e 0x23e45fa87ad0f92 0x2fd66238a0e91f3 0x1ec43f3884b0ffe) (w 0x18544968afe990b 0x268c5e58a0f0c5e 0xe945dd4c8797e6 0x200c3f587b5109e))))) (q (q (q (q (w 0x16542ce89e9190e 0x15aa643c421080a 0xef411a889d018a 0x2abc045823505de) (w 0x227664382ef877a 0xa2414187830389 0x18c0ae81aa838b 0x2d411981c50507)) (q (w 0x23fc4d58c5c838b 0x31741aa8a1898bb 0x8cc1418593016a 0x11ec2e34283816a) (w 0x7160e282828b8f 0xd444e859d11f2 0xa0e2ce8bfd0b36 0x254401681c50fa1))) (q (q (w 0x17b431788690176 0x24b404d86190c2a 0x99c0958219074a 0x20643f587b5109e) (w 0xa0c40188731102 0x22742cd85950b3a 0xb6177889d186a 0x120e2c2b1175d)) (q (w 0x1efa141c425084e 0x1a44ec7c30d5a 0x56456348f982d2 0x126c2cd858d11fe) (w 0x2b7c47c865e91ff 0xa0c605864d0d2a 0xa0e2138425080a 0x26fa47ccc851101)))) (q (q (q (w 0x110c22081250252 0x19144bf800d139a 0x303c36086c50bd2 0x254662f88688d83) (w 0x23dc47c873d0d82 0x2be40c989e916da 0x158c63983d907ba 0xb40da839b0b3a)) (q (w 0x245c141805f0b2a 0x109c47f84050ad2 0xb41778035084a 0x1bac3f841b58b3a) (w 0x22740f189330fb2 0x1b1c2eb897f0b82 0xa0e60786c30d8a 0x1b144058b63100d))) (q (q (w 0xa0e4a88c0f0506 0x1b064408c851029 0xdec5b683dd0506 0x101447b81b50c46) (w 0xd4212842711fe 0x6d62ce802d05de 0x24fc56285630595 0xb2e2918c4a8507)) (q (w 0x74c1fb83f30505 0xa0e2ce802d0596 0x244a1fbc2e508c9 0x148e2778537129a) (w 0x1b0c2eb815b08ce 0x1b045b688f7181e 0x99c6238b02913b 0x1f4440187b511f3)))))) (q (q (q (q (q (w 0x227447fc7eb109e 0xfd44f485630d82 0x18c2ce82ef07ba 0xb42cd81b50506) (w 0x244e63e8bfc913b 0x213c40186110f69 0x165448988190fd6 0xe6c44e83810106)) (q (w 0x22a244ec2ef0b3a 0x310c2928ac5056a 0x29c2292c93f1432 0x45452e83db056a) (w 0x149429180630b26 0x166c47b859d0596 0x303c36185d7005a 0x32043da45238b3a))) (q (q (w 0x1fac427882d1006 0xfcc04189e90a46 0xdfc5b686c107ba 0x15ac311837b0e42) (w 0x6d4177859d113a 0xad423243f38b36 0x45452e83db0a47 0x283c3f843db8b26)) (q (w 0x1eaa292c7d90f46 0x1124242889d8256 0x149629283690a6e 0x203c40384851269) (w 0x175c4bf85c10a4a 0x303c36186c50d8e 0x24b463285368a4b 0x200c3da8369090a)))) (q (q (q (w 0x1fac427882d10d2 0x20c48946c59032 0x1b1429283dd0702 0x2db436083db09de) (w 0x29dc1cd82830b2a 0x6d416583f30936 0xb42cd859d05de 0x15ac2ca8c78836b)) (q (w 0x2e042b18c368507 0xdcc50d83d3084a 0xb42cd8a3b0506 0xa0e2b381b5836a) (w 0xa0c1bf81fd0369 0x13940628c368507 0x159c5ff43db87ea 0x10942138b8107b6))) (q (q (w 0x6d41418a3b005a 0x7141198ad887b7 0x6d4016856507b6 0x31da0dac59b0506) (w 0x2f0a0e2c425084e 0x1b9c3ca83810a56 0xb428c8425084e 0x73c5384283836a)) (q (w 0x1d2417288e308ca 0xb2e28c8b2b0596 0x1e545c081cd18fd 0xb2c21284270506) (w 0xb42ce81b50a32 0x2c1417188bc836b 0xb40da8421076e 0x6d6624879e805b))))) (q (q (q (q (w 0x205a141c5511815 0xb45ae42cb9136 0x219c263888487b7 0x165c1ed43f390f2) (w 0x302c2a887888a4b 0x109421387948a57 0xad45e18a6c8d8b 0x30341c7c38f0562)) (q (w 0x2e623c4c02d15ba 0x2f3406282e5056a 0xb421284a309ca 0x109c14140c58f12) (w 0x3140168af3084a 0x25b43428670818b 0xa0e440884f105a 0x3160168ba10189))) (q (q (w 0x30dc63982b11731 0x3142138425038a 0x69a062c02d1742 0x312342c4650562) (w 0x28ec0d340c58a4a 0xb4062878987a6 0x1aac63386b0818b 0x2b1413f85aa9137)) (q (w 0xb45d080c484ff 0x22a62478822818b 0xb94158838f0c45 0x244e6068c36871f) (w 0xe3c18b8bb70de5 0x1b14016891305ca 0x109c06285190dce 0x151c25a438f884a)))) (q (q (q (w 0xc5c17288e30392 0x712379c5190ea2 0x1b9c1c786f30d0a 0x146401684250d8a) (w 0xa043ca41c5818a 0xfd460c827f0b56 0x1464595802d15f2 0x56a13fcb2b09b2)) (q (w 0x238c23281cf0932 0x2ebc13f80f105ca 0x14640e28b2b0e92 0x1a9c47240c5818a) (w 0xf4c51d81d30226 0x316062842107aa 0x31606283f507b5 0x3c60168421034d))) (q (q (w 0x3be0778311122d 0xb40788a5916ba 0x3c60168ba1084e 0x213c41682d90505) (w 0x149407841c590e6 0x73e045820481e3 0x1e220e9c125135d 0xd2213fc02d01e2)) (q (w 0xa0663083990772 0xf4c03a83d504fe 0x208a13fc0c501e2 0x218a141c47308fe) (w 0xc4642488270686 0x7d60fa814502fd 0x9fe13f83f51661 0x69a1c7c45305e5)))))))))) (q (q (q (q (q (w 0x192417983db8572 0x213416c80190d12 0x21e41b483f51122 0x20ac438887f08f6) (w 0xf541e980750502 0x31401683f50b2e 0xb459b827f01e2 0xb644c2401984fe)) (q (w 0x9fe188886c81e3 0x2182140c14502f1 0x26cc42243118aa2 0xc442a888651046) (w 0x10140d382b9111e 0xb42108891018a 0x712213c3f50623 0x109c18883dd0a9e))) (q (q (w 0x10844488405018a 0x1b7c02f41c5805a 0xda437482f30572 0x213443f82d908f6) (w 0x7144158af310e2 0x109417484050032 0xb42108891018a 0x2eba0e2c02d1756)) (q (w 0xba61fa8c1d157e 0xc463fa83430ff1 0xf54173811311ad 0x30b41744113957e) (w 0x6459882e787ea 0xc443f84421838a 0x641748b348623 0xb42108867038a)))) (q (q (q (w 0x44c5d781a685d3 0x1940e28019157e 0x2e84062802d05d2 0x48c4df4019805a) (w 0x31663d880e805b 0x1f1c5b986d9101d 0x139a089c8650f56 0x149c41d41c58032)) (q (w 0x6462b81c485d3 0x7164e0880e8033 0xa0e1418b1f1049 0x1722210c2e508d9) (w 0x92414b44258492 0x109e5ba89af0b92 0x29a2239c21b1125 0x120c454447f8826))) (q (q (w 0x122441444839236 0x1366241887f10ca 0x14963a28a1d0f9d 0x1f822d5c12b0f45) (w 0x1a3446446859752 0x12fc27b8187129a 0x78426285388d1b 0xf4627e83d083c3)) (q (w 0x1b160a48ab10539 0x20444128a7f0f91 0x1bac54085748dbf 0x20ec3e086e7849a) (w 0x1bce41f87f30fb6 0x16a23a2c2190f65 0x154443247498032 0x1e2600c8b588ea3))))) (q (q (q (q (w 0x1e561cd8aaf0e15 0x1fe441184bd1535 0x154437b82590afa 0x1e2444b83f50032) (w 0x139c3a884830e92 0xda4415478996ba 0x175c25f88938a6e 0x120c279894b0da2)) (q (w 0x64443887f080a 0x1e263c4886710f2 0x39c26184c507e1 0xda44b68537088e) (w 0x6458d40e7875e 0x1c14073882287e3 0x175c4bf8551148a 0xf044a586d10da6))) (q (q (w 0x226a073c4f306de 0x88432b857d097a 0x208c1dc87ab04b2 0x28ec3118551169e) (w 0x13cc1fa83d305fa 0x1e243a4848301ce 0x154443140e787e2 0x2d743a8889701ce)) (q (w 0xfd420587f681cf 0x16342c7811e87e3 0x1d262a0857c8987 0x217c4e383e312ad) (w 0x113c43548978706 0xca417882eb027e 0x8cc2138033040a 0x1f4c12380e90b8a)))) (q (q (w 0x2c0c14c80a51146 0x18bc05d838b1876 0x19f42f685d112fe 0x1854041840f0826) (w 0x18445dd86130c32 0x220c5038805125a 0x1e5c3ad87190b3e 0x1edc10c812b0136)) (w 0x19c7ed1036 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12064467880474358890500),(1,16980213949),(2,113262785314974),(3,16107716720),(4,1589253),(6,1261091464453488645),(7,1603340847951945733),(8,76171071441878296795906217),(9,1589385),(10,16980287682),(11,11544101029),(12,2089179),(13,1589255),(18,1589265),(19,1589399),(20,15571148994),(21,1630402),(22,2292112845403273377191477546893316),(24,6653284013773808877105283510632472),(25,628950013702407128351207260247),(26,1245321),(27,1376393),(32,15089778950057228369924),(33,1139541013624791229),(34,1724930340235698198),(38,13691617436),(42,14942214005766452543494),(43,7084306398868237246522),(44,960675626661704320010273554436),(45,136904634491092),(46,1589407),(47,1589423),(48,1695938),(52,42208120910083054572565086587309072540),(53,210015244632155),(58,15436701895),(59,628946084140262229467548598366),(60,139104127639708),(61,16107839694),(62,12617996333166656397331),(63,1270064574820999191),(64,1896029738250698771),(66,1243039678521868309),(71,9335047917224158634136),(75,11437553313642614874137),(82,14610172612439680614406),(84,10604445847),(85,14362542231),(86,72846599220384920904188040),(87,14362566807),(89,1121515618521759768),(90,128108541493467),(95,3023169),(98,7896071238245738545172),(100,13577312605488510984265),(107,1720444883825385559),(111,4685981949864469717065),(115,74962256307225113039700089),(119,76473413581745599001378971),(120,12618036865012607672345),(128,29231214808626033813761762493379106538569716686866),(129,533621239656028231563185861985799621443590),(130,11806208975238779568153),(131,38387564200847579227545673),(132,1927017100693637863179502787624964),(133,1072084487135500449676905406486),(134,869289847181066376),(136,111229809237446944113918052),(137,96722920871109212194504764),(140,105565935485079),(147,12986931216839937859609),(150,4685941425714630352969),(153,88521290514584),(154,7932964731344718602391),(155,105563922088088),(156,105563922071704),(157,1342130966160039973),(161,188180185631299740482142339076),(163,277322145214811609954594832390),(167,13208440770560342220841),(170,13208364209916567019555),(173,11678318759),(174,15436464295),(177,108504929485408270180204580),(180,34155881069794665024528409),(197,1477237858288304145),(203,8486506695384983183510),(207,13577312605488242360365),(208,11806407135271382786080),(211,1117013668229980356),(213,594281343638898662748470952072),(216,15906611389),(218,105563317329944),(219,15436415081),(221,12986904192492857720863),(224,1720444884026613847),(225,8560325179281939660936),(226,1080969474960334912),(229,129758144225455),(230,127006881996971),(231,959370087072301209),(232,76775645036654204835971270),(233,18776927656597554358935435526291898372),(238,96718677547956825762406441),(240,111225344864161332294328365),(242,11215908654132681343016),(243,11216124826914795126824),(244,886441239310459064335869993030),(245,11216124835161333661736),(246,38387453452825293060841527),(247,71335294196275858717909156),(250,8892375579808234807432),(252,963883581633183830),(265,11437553315291882373142),(295,1139543212514050236),(296,307032101584110996091390001156),(301,139101912703165),(305,138552223989949),(308,1540281106246066246),(311,11806208971939909074975),(315,118479416146543790858043398),(316,38822297000145119375525636012678427770286321565702),(317,14093884491595489140783),(318,117572721930475793989894150),(319,13208922725547043045482),(320,8560081978854747717768),(321,15436030057),(322,17047224511),(323,1121514519010992287),(324,13893107903),(327,33249297426092078463115334),(328,8518926504459893220883204403757121),(330,871582331840025592473989136472),(335,1441187618913452049),(343,1896056129751384131),(352,446504301243718766543898334137896784691204),(354,13691822274),(355,1612398074985766950),(356,8486502193434690511000),(357,16644571200),(360,12617996333166656823363),(362,12618144951954360098889),(365,14363033686),(366,54504960150234700186573878032471498777),(367,9408807858725817925782),(368,1040451924338966723),(370,117661570228418),(371,1139539913240961237),(372,131955623100497),(374,1720444884026400827),(375,136903896244377),(378,12987016786332369887264),(381,1121523864993865881),(392,1612406321725628474),(396,119860459299015),(403,1585318751787130912),(404,1585326998124339232),(405,13577312605488242335813),(406,9187564043225441697945),(416,14130629349409930354713),(417,13208364209366677250121),(420,10403119255),(422,210015244378174),(423,16107954385),(424,127558852665547),(428,127558852665510),(429,127558852796623),(431,12101532534548770398216),(434,99136086627472196728594502),(437,12396716465226540220488),(438,13134824933800324931652),(440,792301272253495174285400211479),(455,6652905204122340989096021310603303),(459,126457663250629),(462,76775423657688927350800497),(470,14228324441),(473,4464580491882179076121),(488,13208377720715449131055),(493,1117013668229980229),(500,732894659248600801855731433497),(504,9335047913921193959482),(505,1135043461243666541),(507,8781695141207252517058),(509,121509256560789),(512,99136086640991242619002948),(525,13909137799641668452384),(526,12618144951954359705625),(528,8781690628261239341222),(530,973043842867233055622014566404),(531,35901702239992659190927823656884683787388370075652),(534,139652943790294),(536,14094393462681389490270),(543,61150978803611114779619886986185605168),(569,92367097438265),(572,120960776315037),(575,1540279456911253535),(577,16643924073),(581,11275280489),(584,111225640025578958186094633),(603,9408902456310104449197),(609,9408915925874414665878),(620,16644964457),(621,3416427),(626,138554573168874),(627,2031828),(629,138554371817629),(657,1071984270166810819),(658,136350717059177),(659,116555816534097),(661,136353267695774),(663,6490997537323502481006968720310328),(665,99136086636478845958823961),(674,8560081976655522889765),(677,15385093524711979917386),(678,12101573075742046625860),(685,1787997229840891988),(692,120410819035293),(708,15906414786),(712,1135039063399309484),(725,83567716081697),(726,14351864145614343290884),(727,14315015698961427202052),(728,14499438098204019703812),(729,1541621601013594069809542570573828),(730,14647012050793696116740),(731,14794631044877875544068),(732,3383639),(733,4685954937063872380966),(734,8053252101),(735,13023910282177444126768),(736,3547457),(737,1544786355409322016),(738,3252489),(739,4169459615997910245449),(740,14499483139698522718212),(741,14610163604140780027908),(742,1932058535269662739),(743,14942204997467551956996),(744,3514711),(745,14351918195407746891782),(746,1582216129875072045039775274549252),(747,3481969),(748,1540340480276627543),(749,3514715),(750,3547417),(751,3137851),(752,3252501),(753,38387564218867476167639113),(755,3449175),(756,3449113),(758,3514649),(759,3416379),(760,3219739),(763,3416411),(764,9372026984762365960366),(765,12618608891993600540756),(766,2548009),(767,3449129),(768,3481897),(770,3547433),(771,3219755),(772,8855473100950074122326),(776,26599578057757082368811028),(778,3449143),(781,3547447),(782,3383611),(783,3219787),(785,1139531116745236676),(786,573076882578891669378264390303538512994329),(788,13020495912),(794,1720444882751332411),(795,1589348),(796,1540287703517159497),(799,37783101291024319775170601),(801,76774685616744108588204102),(802,3449161),(803,3481929),(804,3514697),(806,927837191354384408),(809,572013783363952702),(810,1720444882952658999),(811,13872496536163998695449),(813,12987079833428014211104),(815,113261375897672),(816,76170813101858233835814977),(817,1144027566728003710),(819,139103053766828),(820,13577312605488242532429),(821,138552290951326),(823,1720444882482896951),(826,8523395679381676605592),(827,113261375897654),(829,999917328065069211),(831,3449189),(832,108505261770028966407053353),(833,1144046262788341919),(834,12885721151),(835,129758144315503),(838,279806791481548300089664331817),(839,3481963),(840,1724930340235640864),(842,927847088032825408),(846,3023201),(847,1062978720179642575),(850,14228668500),(851,15503909063),(854,12987016786332638437449),(855,13208440776058035019846),(859,999917328065355935),(860,38387859393793702656196664),(862,3416445),(863,279807093712971693394382684192),(864,9298239994720813252720),(866,53173825768897986358560526998975078432),(868,38387564200851427920756798),(869,188574767890526),(875,981897980142665818),(876,11806208974138462511129),(877,13577312605488175194160),(878,130857655943341),(879,911193389232974114674956894310),(881,19647258443769187041361961),(882,118210788769887),(883,309519165960660268824035516457),(884,12138421522945456922697),(885,96718677764131257345040425),(887,792356889630184769490227003451),(888,1720444882482847799),(889,623994323171184687669691711553),(891,1144046262451822692),(893,1085495069048881320),(895,65289078637662383513960584),(897,13208377722364716572713),(899,12987016785233059700809),(900,569483248557709473859642834972),(901,136353804386393),(903,76171182144862936817508547),(905,119859787571293),(907,139104396091548),(909,2695489),(910,111225344855152482161532969),(911,16644243545),(912,118761551593629),(914,9298140916629932441796),(916,981868287690989591),(918,119855156854877),(920,83571004702809),(922,131957099831405),(924,83567246254121),(926,92369177813049),(928,846777896559509652),(930,9150269673678358126647),(932,1139543212916703420),(934,10201538649),(936,16107118704),(938,16913399920),(940,76775645059172752191865048),(942,108208232837419037316939846),(944,11438062316067214393456),(946,127558851878951),(948,111225861386506745001091113),(951,38386863157014934355165206),(953,1720444882751332407),(955,1720444884228071511),(957,38387564218865824484016169),(959,119861129543775),(961,113262516822174),(962,112161730027669),(963,128656686538949),(964,1117024664688517339),(966,4464621031974131736617),(968,12987079853769784754256),(970,1117013668229980249),(972,1035941175671111782),(1093,1736825),(1094,117655865163865),(1095,136355549855849),(1096,16644751449),(1097,111230325530100529084858472),(1098,105564391546937),(1099,5152271819270428113726304562896921),(1100,8120705081),(1102,83569595129889),(1103,1139541012148420756),(1104,1071986469458452675),(1105,14462598659850004201478),(1106,1582191371073917402547305542893572),(1107,2089303614319446410256819423412228),(1109,1720444884026351671),(1110,16980279489),(1111,93700901641088210332770345),(1112,139103053717676),(1113,12617969311017995788313),(1114,3383607),(1115,15121510078609214046209153087049875460),(1116,1144050657679835199),(1117,13208377722364784074790),(1118,14497276098),(1119,11437445230550160171049),(1120,11437373172956122243097),(1121,3481959),(1122,2941239),(1123,8892375605649576845480),(1124,13355951676603929239594),(1125,1121518367436087446),(1126,70124818809618394554597512),(1127,3383655),(1128,33615797800456007090266513786885581535891198885892),(1129,4685968424769855873062),(1130,3137879),(1132,11544125607),(1133,3383679),(1134,1720444882952609847),(1135,136904768684201),(1136,118761684787223),(1137,1148547113099509926),(1139,125736255201705019729969207),(1140,210015244476478),(1141,1121523864994226360),(1142,71334740911058234872725699),(1143,227057674731582),(1144,11437553318590484504614),(1145,2804197857371571363849),(1146,3449209),(1147,16107503721),(1148,34155364430348514710855705),(1149,4685896368825085386790),(1150,1085498367852232860),(1151,76170222598873494298959937),(1152,1589837195895308344),(1153,1720444883825385534),(1154,3137889),(1155,194072326029406),(1156,210015244443710),(1157,12618036868861905264713),(1158,13208440776058035019814),(1159,210019606847582),(1160,9372067505057135509588),(1162,139646433304617),(1163,14966554779),(1164,13355951675504417628234),(1166,1144046254197366884),(1167,57491281268285738268900803298793144324),(1168,127558852591727),(1169,4685968426419123314726),(1170,15772410063),(1171,1720507014755377246),(1172,117107921231941),(1173,11437274092115052650518),(1174,11437373174605591011353),(1175,11437846086651124047894),(1176,105563317805113),(1177,13577312604388730675248),(1178,13577312605488510992457),(1179,1585314902892421152),(1180,210015244632151),(1181,4685954937063872184382),(1182,108207494967681377769422948),(1184,1121517267924459668),(1185,106389641513634774116737049),(1186,1144042956669296749),(1187,139102985756733),(1188,1139532766214004938),(1189,1720444884228071518),(1190,111225344864161882050142249),(1191,12617996333166656675865),(1193,1062978718233239725),(1194,12986931216839938154521),(1195,28413151358217948490031129),(1196,732894659248564768110910160904),(1197,14227906614),(1198,2810167),(1199,3449191),(1200,3137895),(1201,3137847),(1202,11437274092115052650534),(1203,871582328814318178635382071320),(1204,13208364209916567019561),(1205,11437445232199628939305),(1206,12987052825575152123977),(1207,15680241429891399876681),(1208,11437553330685716389913),(1209,13577366650333239763017),(1210,4169450608248899690569),(1211,3137905),(1212,14130714927699797540944),(1213,2892119),(1214,1855534729429385248),(1215,3514721),(1216,8633940987451903156287),(1217,4685981958109867327550),(1219,210015244443713),(1220,1724930340504141856),(1221,314470926191660845254394208311),(1222,1720444882482872351),(1223,131957302050973),(1224,1720480619295391803),(1225,1720480619295522875),(1226,11585127268431583174682),(1227,111225344864161881848815657),(1228,124522606299482950872514568),(1229,1720444883825385566),(1230,14130629347210839908377),(1231,8634031051746795364436),(1232,1396146674501820463),(1233,10201571352),(1234,16913170516),(1235,1661879945452453920),(1236,210015244238879),(1237,131405465313438),(1238,139650862145595),(1239,18776927656597554358921924727409786884),(1240,130857655943342),(1242,594280739987573501893122965560),(1243,1144034160576274525),(1244,128651249950774),(1245,92369178271801),(1246,103366625961301252495564825),(1249,1148540514955976878),(1250,846777896022548633),(1251,139652608213087),(1252,119861129764959),(1253,193520355442705),(1254,1477242807164534791),(1255,21103076649220553042591711637287256068),(1256,111225344855152481691770921),(1257,11437553315291949621270),(1258,3137857),(1259,14363033689),(1260,12654975393005866508361),(1261,38387564200847579495964745),(1262,1932095923363184720),(1263,131957099675729),(1264,9187559539076192600217),(1265,12987070829527898366025),(1266,12986931216290182438985),(1267,34155954888307703603175497),(1269,1121514519010205719),(1270,12987016786332638322713),(1271,108207716049329909171789894),(1272,1085496718383702214),(1273,1724912746170376218),(1274,128657827389637),(1275,812120101089506725772176728089),(1276,767592345487454656394670039081),(1277,6198790603742216781847),(1278,105561639911487),(1279,8855491103255029473344),(1280,1080992561953103972),(1281,8855473088856519991360),(1282,10920940896786378424337),(1283,139650862661695),(1284,108205945161900482590728256),(1285,12617996333166656446483),(1286,1121517267924459541),(1287,11806479192865622122521),(1288,9150639029325103300719),(1289,131949784834106),(1290,38388006882157006745313305),(1291,1144042955796766823),(1293,120960977551519),(1295,1558297154224234522),(1296,1558297154224087069),(1297,12987016786332302778397),(1298,13691838661),(1299,12685000875),(1300,12961514535936590303646308439838212100),(1301,1720444882952659003),(1302,9335124487215863521482),(1303,257518127749484415953385586710),(1304,1139531116745236628),(1305,990910129816936596),(1306,2892097),(1307,968391031027605652),(1308,96718751334932021290401817),(1309,1663173),(1310,11806208975237974138905),(1311,3925101314902102322247408787101870053792989188),(1312,1121528813870317752),(1313,1720444884227596335),(1314,1657386792662138897),(1315,4685968450062046019646),(1316,14094366441079263076446),(1317,15532653963203970785353),(1318,14362960071),(1319,111225787599528250737033264),(1320,103668635911130597608833032),(1321,11438116338370410938471),(1322,1148544913002586302),(1323,9371630605862884007959),(1324,1053963273782206618),(1325,1544791853705510950),(1327,122608432717980),(1328,13023694084103609974816),(1329,76171108353383043559702700),(1330,1585355585829437528),(1331,9372081028500267327591),(1333,140204444237948),(1334,1139531116543770772),(1335,136903627808962),(1337,217894373905014531829954412552),(1338,74961296594593686068265022),(1339,1121523315305283753),(1340,1121513969254867080),(1341,1720444884228071486),(1342,72544183289049821477699648),(1343,111225344864159680946511913),(1345,76775645036653101095714920),(1346,111230030895604057850593384),(1347,1062978719441445071),(1348,1540281106246066198),(1349,1720444882751512638),(1350,12618144953603694714902),(1351,2064438),(1352,12987079835627641561168),(1353,1058473471284469929),(1354,16980132033),(1355,14228668517),(1356,139104127639746),(1357,314470926191660845253924446263),(1358,106661151645807),(1359,1053962723623739541),(1360,121506840690840),(1361,1121517267924459716),(1362,11678343333),(1363,136904701575337),(1364,120960977510549),(1365,13355951676603929239626),(1366,11437553318590417281059),(1367,120960776315033),(1369,127558852591655),(1370,15237582610421116428361),(1371,106114147655833),(1372,12986931216839937875993),(1373,911158025053409130018987515937),(1374,9150666055327893995705),(1375,1058467972988494019),(1376,10470252695),(1377,89464679944441726964629529),(1380,13208332667674530603049),(1381,1616862092127297609),(1382,129758144315564),(1383,14093884489946221781047),(1384,170986944061534),(1385,38387453524891684802379814),(1386,1540287703718486089),(1387,138552693194853),(1388,127558852591784),(1389,1134976933407744055),(1392,1139541563380416668),(1393,1720492718285643886),(1394,130304477339796),(1395,1135028615018684588),(1396,18777515915812188027552749346281955350),(1397,11437553318590484504598),(1398,11476992165),(1399,14094393464880412745822),(1400,130306423758996),(1402,972894628306198681),(1403,500914421643819633058664543450474798514185),(1404,121510733455532),(1405,145655974592827369775372087065332959723524),(1406,16644751446),(1407,14362320982),(1408,16913186902),(1409,11806425149670294888473),(1410,1121518367436087494),(1411,13691789501),(1412,4685968442364458041376),(1413,9408807860376494784662),(1414,1067474072261640340),(1415,1139528917520294041),(1416,6653254344319295698215084533416006),(1417,1076489519061254295),(1418,16711844033),(1419,1071983719337189542),(1420,1932095923094683680),(1421,17046683769),(1422,1143983582705688649),(1424,15436062822),(1425,118211795779737),(1426,846777896626626708),(1427,14094393462682865885246),(1428,120960709206169),(1429,1148547113099706558),(1430,1540297599121809478),(1431,136903963353241),(1432,2064505),(1433,17047347391),(1436,14228103268),(1437,2064596),(1438,16913170556),(1439,136353803960409),(1440,1144050659156230239),(1441,1080990368768327751),(1442,5152326321277028183776166408863832),(1443,76776087785534671074017404),(1444,14130714902957698392089),(1445,1144046261109653599),(1446,1035945570563047519),(1447,117656267817055),(1448,117656268021855),(1449,1144052858179518559),(1450,16107151472),(1451,17046683773),(1452,17047683198),(1453,1144042963648503908),(1454,2064632),(1455,17047715966),(1456,58337681405931763935813792),(1458,96719673888311237862146089),(1459,116562058395806),(1460,136904768675993),(1461,70730646814513209069600868),(1462,138554573144173),(1463,139654889193573),(1464,84630378686081858195890196),(1465,864783495015989297),(1466,1441187619047669777),(1467,16643825722),(1468,1071985918628880557),(1469,2031674),(1470,954868679756472379),(1471,9298212981914779746415),(1473,109414870733815482992377920),(1474,2064442),(1475,15436439719),(1476,108207716346633462725738560),(1477,9372026982006338330733),(1478,14130777965447310925849),(1479,11585672236972045205530),(1480,1144046262452805826),(1481,696374),(1482,594281948101736400370164080734),(1483,83571004702777),(1484,990912328840593604),(1485,963853887033761815),(1486,14832672962),(1487,76776087569325597962068062),(1489,279807698323495990642088534057),(1490,9372026984762097524910),(1491,1080992568865448047),(1494,1053947874444656703),(1496,115461271246285942704291899),(1497,138546988941375),(1498,30226023524740091458338844),(1500,14966546581),(1501,28413003779749664155688985),(1502,115759332993862430792024089),(1503,116556756058175),(1504,70427898832761641369804948),(1505,120960977551509),(1506,14094366441083625267294),(1507,105561639608378),(1508,1062978719441445059),(1509,1024054),(1510,1148544911861473449),(1511,129758144340170),(1512,1058456974851915943),(1513,129758144315567),(1514,16643825718),(1515,139104060408012),(1516,12618608826014581317686),(1517,93700237486283552082018360),(1518,103371644043178590817992792),(1519,693311106615396663033671909396),(1520,1720507014486941790),(1521,14094393464882962882622),(1522,8560118009301034107032),(1523,16912261178),(1524,9372062999807838183486),(1525,120960977551516),(1526,14227906618),(1527,1736762),(1528,1035933474257100859),(1529,1024058),(1530,4612077867333056913433),(1531,1053947874310463552),(1532,45942870917557399872610363),(1533,13892804757),(1534,12885925952),(1535,990912329042010314),(1536,17047388286),(1537,9372081028500267327595),(1538,14094393464882962882654),(1539,4685968447862754435145),(1540,111225344864161881983033385),(1541,113261375897700),(1544,1396242341208326216),(1545,9371999958215456432232),(1546,1024072),(1547,76171182131349939314876620),(1549,16040714436),(1551,16912678936),(1552,767593554413274295213503217719),(1553,93700385132293735796523067),(1554,93700606322072636573409339),(1555,113261375897685),(1556,1076488967493869762),(1557,911196411547523149598492000314),(1559,16913317990),(1560,9187518997882849476777),(1561,15435874389),(1564,12986931214640378028063),(1565,96718234826095758131191840),(1566,210023767457892),(1567,93701122722760382241636374),(1568,8154438278809367543972),(1570,1144019868669952033),(1572,864774695567187992),(1574,129758144315557),(1575,8855491114250145751124),(1576,1544804497015398455),(1577,131956831748201),(1578,16712081620),(1579,17114800340),(1580,4685981960860928131134),(1581,1080992561953103944),(1582,4868370110340477774517897425830024),(1583,623979814437963784836619214942),(1585,11438062251187303284774),(1586,3023159),(1588,131957099700278),(1589,1058472919582498986),(1590,1736758),(1591,111227374019521888494559290),(1592,21103786545936685854403128440490344452),(1593,1044962120767660190),(1594,131952670482490),(1599,130857655902378),(1601,1544786355140821024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c0a8816312d1 0xef457a80ca81d3 0x1320b1c08d046a 0xa9a175cb07164a) (w 0x18c0f8817d0f06 0x7c40be42f180ce 0x22ec43c440f82b2 0x10d2209c87f10e2)) (q (w 0x214a217c42f0032 0x23645e844358aaa 0xc6e1a8831a8cfb 0x1d5238cc6f71879) (w 0x214a3c1c8830b2a 0x49a44dc83507be 0x295c488412787ca 0x18e2454c36f077a))) (q (q (w 0x3c245dc6410b72 0x133c02c40f18bce 0x26c1d28a8880b3 0x46c1cb8b0491af) (w 0x2396054839780ca 0x65e1db81971195 0x244e24d88e591ca 0x21f45038ae90fd9)) (q (w 0x246e441881b10ea 0x115443789ed1049 0x1b3c369895f12fe 0x102c42a493f921e) (w 0x1b3c4af845512a3 0x2e9c49f83f11326 0x24ea1f8c3dd1236 0x1eb43cf87af135a)))) (q (q (q (w 0xb3403483f10f6e 0x46c0ae8b0502ee 0x167c04880a900c6 0x1c8423785a10b2a) (w 0x15940a280350c46 0x2a8c458849b076e 0x26b436440699226 0x1eb43d587b10f3e)) (q (w 0x2e9c49f43f18f6e 0xda425f86be8d93 0x21ac417887d0256 0xfc436488831036) (w 0x18c0c881b303ae 0xb3403a84330966 0xe5420283570eb2 0x15dc0a280691196))) (q (q (w 0x188c1ee88b10af6 0x167c1db89131546 0x126c23785a10b2a 0x6461ee8aa280d3) (w 0x2a2034cb0f00d1 0xe541c883578236 0x243c4f5892e87e3 0x18ac46d862f0c2a)) (q (w 0xedc03488de8867 0x1afe20587de80d3 0x174c020834b033d 0x160a1a5c63b0c7a) (w 0x237a31dc88914ce 0x9342ba463d893a 0x1b264d6820a8aeb 0x1d663d389551015))))) (q (q (q (q (w 0x244e3ef82711019 0x246e42985591065 0x215a49fc7291085 0x2616429885d098e) (w 0x1faa4a2c9451111 0x26b45e349b39372 0xac4f849b9940e 0x26243b9402b892e)) (q (w 0x27062ac8852937f 0x266237dc2b10df5 0x864017809b11de 0x213c4168adb0256) (w 0x20643f5888916a6 0x2024ccc7b50fa2 0x16d404280a11416 0x77416885cb0bc2))) (q (q (w 0x1e6c39187a3155a 0x170400689cb12e2 0x17a430a85e712fe 0x104436786d30daa) (w 0x20eec2710cde 0x27dc16e80930556 0x191405d8aad05f2 0xbc09585e90c2a)) (q (w 0xdbc0ee8afe8003 0xfbc1db83bd0736 0x28543ea409387da 0x1f743dc879d0822) (w 0xedc1de873d0126 0x1b3c30a89d28127 0x26c208890f0fde 0x1f5c3de880b043a)))) (q (q (q (w 0xedc1de80930f42 0x22d449688048127 0x4ac01780bb0bca 0x1edc41788a90e7a) (w 0x206c3f687d31222 0xef41cd836f0126 0xe6c1de83b71332 0x24e2d28c550b3e)) (q (w 0x125c155c8c714dd 0xe940ee42dd98aa 0x1f7c42187a9101a 0xac54f41dd90be) (w 0x7741be837b0df6 0x85424b85a506de 0xf8c16e8a41046a 0x315404983ef07da))) (q (q (w 0x58410841dd87ba 0x1b3c14e80bb0c2a 0x26c484862b0bca 0x2d4c42788ef074a) (w 0xaac444812b04e2 0x1ed43e888190fd6 0x290410a823503ba 0x167c24b85a50126)) (q (w 0x26c528409398aa 0x213c09588d7005e 0x20643f5885d105a 0x10d20b0c7b50fa2) (w 0x166c04941dd87c6 0xaae5c686548127 0x52416680ad08d5 0x18542f38213137a)))))) (q (q (q (q (q (w 0x104404d86f10d9e 0x1e8440d880b0fde 0x19bc4b1892c815b 0x19ba235cb0105bb) (w 0x1bee3fa85e5971a 0x2012235cc1f08d6 0x2144454c7b717ea 0xd4056846b1112)) (q (w 0x8cc2cf859b0b4a 0x24c24b88df0736 0x22245a982aa815b 0x11ae2aa87ea8557) (w 0x2b62cf80ad151d 0x237c05683bd1675 0x2b6049859f092e 0xae4f882e30055))) (q (q (w 0x167c05683b71675 0x24e24b809311be 0xfda056c9b71111 0x1faa1a8c52306a2) (w 0x1952155c8190556 0x202c3ee8759120a 0x26c3f043f790a2 0x23be2aa83890f56)) (q (w 0x243c36789718bce 0xcb41db83f71333 0x24c2cd8a410736 0xaac3da49b78b4a) (w 0xaac4db8b568557 0x166c04985a507ee 0xedc196839b0b3e 0x22a43f643f79482)))) (q (q (q (w 0x2d4c57f84111036 0x167c2cd85a507ee 0xcb61968a41076e 0x217218cc3190965) (w 0xaa1fbc8890816 0x92c212402b892e 0x167c1968b3a884b 0x22a646b87aa865b)) (q (w 0x26124dbc0470805 0x100a4f4c9450032 0xbbc5918aaf066a 0x41a4f8c3bd02c6) (w 0x11ec6034a078832 0x1b6a50cc4f9142b 0x175c4ac82f908a6 0x19c433985ff0c8a))) (q (q (w 0xda4017812b0892 0x14ca50ec1e308f6 0x13e403545339176 0x27764ee86d29177) (w 0x294623983af0ac1 0x101c3f680190fbd 0x643cb4a578822 0x254c0264a5d8efa)) (q (w 0x6c407d83350566 0x254e2aa885c8363 0x31c06585a10269 0x8d40b1808b13e2) (w 0x161c5ac40c7876e 0x213a065c62b11b6 0x2e741bf41358556 0x15ac11981fd118e))))) (q (q (q (q (w 0xb1a155c135076e 0x101430b8b051186 0x1fac0a88b9f14a6 0x2502163c7d108ee) (w 0x21a223bc37f066a 0xb1e09a8873058e 0x231e16c8acb0d5d 0xdf24f8c63d0b4d)) (q (w 0x125c52082ab03fa 0x2cec4f882c70b4e 0xb1e119832c8557 0x19aa520c3a10cbd) (w 0x29040fc466b952a 0x2906002839b117a 0x29e2335c0050cd5 0xef445e80138026))) (q (q (w 0x19da45ec00516ce 0x198c33586950bca 0x7e445e864d0b36 0x19ae0028b6714de) (w 0x2a5a33bc40712ad 0x22f6605800514de 0x193445e80050025 0x4e0028c270d4a)) (q (w 0xd7e55a864106bd 0x14f429b85c90205 0x162c511819f0cd2 0x191446d86730d36) (w 0x12141b486410c8e 0x76451441038822 0x67c29e8a23088e 0x1b4436985d712fe)))) (q (q (q (w 0x40c4fb82bd1272 0x6c2088a9d06be 0x7e452080250012 0x18dc2428369117a) (w 0xbc002866b000e 0x167434a40098026 0x6436b840702d2 0x7e400980090cc6)) (q (w 0x19ac0038637117a 0x30c43144009800a 0x2600288bd0012 0x19c4220871314d5) (w 0x1b5c20386390bce 0x22f40fc8a410032 0x1c004879906d2 0x301a009c0050cd6))) (q (q (w 0x11ec009866309f2 0x19ac00380090f32 0x197c45e81f9000a 0x2a3420c86ca800b) (w 0x260a888d2800f 0x14aa009c0790af9 0x267c41a4005800a 0x208c25f88268037)) (q (w 0x4ac1d88448804b 0xdf419b87848207 0x250c41241d986f6 0x1e20fcc7ad10de) (w 0x11e403c42bd811a 0x21243bd87c286bf 0xe761ce888288f3 0x21144078bf90ff1))))))) (q (q (q (q (q (q (w 0xe8e1d184428a57 0x6fe2c181bf0b0d 0x12314caf91731 0x12ea214c42b0852) (w 0x64406463791b2 0x2354546464d9036 0x2aa44a0465f9516 0xcdc60b46639546)) (q (w 0xf4c50d842f150e 0x121c3cd466b9476 0x24b43d646958f56 0x1a963fd88110fc6) (w 0x145628b85150009 0x164428bc3370701 0x2b94097807905d6 0x145c27646cb8456))) (q (q (w 0x8ac57285178b22 0xc4c4d846d78932 0x1428d86d7002a 0xe02365c4990d96) (w 0x1374458846d144a 0x14740ac851715ca 0x56624c822b15ca 0x5cc15381150515)) (q (w 0x10c458820501fa 0x1b2c36b859900f2 0x5661158ae502b2 0x4bc07e8115054d) (w 0x11a428d816b1356 0x2a941c082b118fe 0x10c4588205002a 0x5641158ae500f2)))) (q (q (q (w 0x13b42868a628087 0x10c578822b15ca 0x5ea021c1591526 0x298c15b8463006a) (w 0x4be549804b0666 0x1340acc0351199 0x5ca0bdc33702e7 0x8ac014817b025e)) (q (w 0x80404680790116 0x267446e40298086 0x1fa4400884d0832 0x4be44387b310b6) (w 0x10c046807916b9 0x4cc15341738936 0xf52099c0651666 0x1e2404781a70cf6))) (q (q (w 0xadc2cc8133063a 0x22c01a810d08c2 0x13a400a82eb03e6 0x2c1c0b984e5131e) (w 0x23e24d84990456 0x4ce15b86a7034d 0x7c45314015802a 0x8ac230845d02ee)) (q (w 0x120b9c49909ca 0x17e02e806100be 0xd400a8173056e 0xce41c0808b0402) (w 0x126c047804b0666 0x22c01a810c80c3 0x44387804308be 0xcdc162849909ca))))) (q (q (q (q (w 0x10e15e80428023 0x21943f08a9b0ff1 0x15445ac86f71046 0x16641f88795025e) (w 0x2a7c04583fb06ee 0x44021898f05d6 0x126c0308337144a 0x8ac25e846f0932)) (q (w 0x6bc045817a8023 0xcdc4c784e905d6 0x56427440438456 0xccc19c801480c3) (w 0x6bc0458060802b 0x263c00a84e905d6 0x8ac2d185a10086 0x7d200ac0110052))) (q (q (w 0xbac026808b006a 0xa427284eb0456 0x2f92021c0150022 0xce41c0808b0402) (w 0x8ac27281f70086 0x10e00a80110052 0xbac045820102f5 0x54021833709d6)) (q (w 0x4611580110052 0x23bc3f08c510ff1 0x154442940158aaa 0x10e279887e8053) (w 0x1ada030c0111159 0xd64294408f823a 0x306c0e8411d88ce 0x5b4236417388ca)))) (q (q (q (w 0xba4220417788ca 0x3e007870482f7 0x746435840b10a5 0x238a0f8c69d0a75) (w 0x5a0fac5190c6e 0x13cc3d74017835e 0x43c07e41f78f6e 0x6ac0318c5c821f)) (q (w 0x206c59588128357 0x25ac402428b9022 0x21d440d87ed0fa6 0x117e31d887287f7) (w 0x1102275c3690205 0x19a446845178d3a 0x18ee60a882c8c6f 0x19ee2ca840b1081))) (q (q (w 0x175c09281290c6d 0x4b45d886d11612 0xba4404884109f2 0x16842ca867b0fe6) (w 0x207441a8837134a 0x1dd437c88331076 0x18de02d83dd0e76 0x21ac43289db1045)) (q (w 0x276431c46b79866 0x22407d837c8d97 0xe2c203872881f7 0x23144b4438b870a) (w 0x143c28880048daf 0x14461d288968a1f 0x9041e785db0c41 0x188626e8bce8bb7)))))) (q (q (q (q (q (w 0x2b8428e805d0009 0x1b342f7823f0302 0x19ec4208a2b04d6 0x15f44198595048e) (w 0xcc41868309061e 0x16843f988090c42 0x17659d84dd0092 0x16b2184ca6109d5)) (q (w 0x16bc092810b013a 0x4b40aa82d3135e 0x13e44c1853d033e 0x167c41d82e908f6) (w 0x257c2fb85d71442 0x1b3c36686d10daa 0x1654420840b121e 0x1fcc40487db16fa))) (q (q (w 0x1be43ba873b0b42 0x16c4198837063e 0x17640e8b3b00ba 0x111c4f283e503a5) (w 0x1be43ba873b02f6 0x276174881d1076 0x14dc25e863717ad 0x19ec2c186d10bae)) (q (w 0x20dc41984f908f6 0x20ec2ca884100b6 0x42e2cf82e9103a 0x228a0e9c49b05f5) (w 0x14fc27f84cf084e 0x288413788f70a7a 0x17dc2eb85c1029a 0x1b4436a821711f6)))) (q (q (q (w 0x2efc48787db0d9a 0x1f040f188350fe6 0x1cec1d689d703a6 0x165442086f90eea) (w 0xba42d088091076 0x19ec02e810b0b3e 0x14dc27f809c85a7 0xf742be84bd1266)) (q (w 0x1b4c2eb897f02f6 0xc3f98a2b0da2 0x16544208835090a 0x20742d088091076) (w 0xb4c33d859f05d2 0x25dc176409d80ba 0x2de402f417b94fe 0xeec41842d38cce))) (q (q (w 0x40c54888df0f4a 0x1b4c3e0897f0936 0xb4c27782ed02f6 0x16544208bd707ba) (w 0x1684404859f1076 0x25e417642fb8fe6 0x12ec15a8a98861b 0x126c5498465031e)) (q (w 0x2afc02f418f89be 0x1a5c46d8a2b080a 0x13bc0c787c10e3a 0xba425e8577061a) (w 0x20ec40e8835090a 0x17408587f30b3e 0x165442085a11012 0x1f020c7c09d1066))))) (q (q (q (q (w 0x275c27781d302f6 0x2f5c17d82d3075a 0x1fcc04e8833031e 0xba40858835090a) (w 0x1654420805d103a 0x1684404859f1076 0x2762038bba80bb 0x2cea085ca3b1599)) (q (w 0xf0c223405d80ba 0x20f20c7c4eb0256 0x25dc3b442d3962a 0xbb43f942e98eee) (w 0x20f402e883909e6 0x29fa169c2d31012 0x121429b42fb8926 0x6c40e8527061b))) (q (q (w 0x17441c84f3106a 0xb4c36885d7107a 0x210462b883c8037 0x167c41d401b8036) (w 0x6e59d883d0036 0x12ba02ec49514a1 0x6a169c4c5030a 0x167c43344c59116)) (q (w 0x13142ac8b3b0aa6 0x20541a08a2a899f 0x156426788648683 0x16ac40344cf898a) (w 0x5ee249817a8a3b 0x8744a7895d13a5 0x226c35b45278136 0x27722a9c05b03a2)))) (q (q (q (w 0x16ae31a840b07be 0x17a310c9dd1455 0x13bc5008a2d062e 0x1f1c0e987aa8c6f) (w 0x175c4bf82fb09d6 0x18dc2c286d10da6 0x154c4fe8621080a 0xeac2d588530a5a)) (q (w 0x21ac40784cf06d2 0x156459d87f918ae 0x251c29d4667898a 0x1b442f785d70482) (w 0x26bc2c280cd0d9a 0x105420b863707aa 0x1d1c382852d080a 0x203c4fe87f90f02))) (q (q (w 0x2cec26784c50ab2 0x85c29782fa8a77 0x1f843e38b731266 0x1eac5b481d308de) (w 0x25fc2e084470256 0x1b4436986d50bae 0xf9c1f5853b1456 0x16ac429866707ba)) (q (w 0x14b41b483ab0aa6 0x203c59d89fd0ff2 0x13142ac8c5710d6 0x14be59d85a1099e) (w 0x1b4c4bf889b0e0d 0x14bc16d83c11516 0x156458a89fd099e 0x60c2db453b898a)))))))) (q (q (q (q (q (q (q (w 0x3542f985f50b6a 0x356120823f1416 0xa4c5da8501087d 0x4944d780d50492) (w 0x25fc2e082d1088e 0xfac2f385ef0bae 0x1b4436986d507ce 0x242431086cf0d9a)) (q (w 0x1d1c3828b4f06d2 0xe7c06f87f90f02 0x203c267852f05b6 0x156429d8b1513fa) (w 0x21aa0c1cb3b098a 0x2cec2ac81830b2a 0x13142ac8823098a 0xa4e3bf852a8307))) (q (q (w 0x11020c1c18309cd 0xbea016c443005a 0x271216dc7070d3a 0x25fc275439f8462) (w 0x4ac10c830887cf 0xfae2df84ea8613 0x9ac31a89d51479 0x13162aa87c6887f)) (q (w 0x133e3e584c70f8d 0x215a273c4251145 0x14be3f288130ee6 0x1efc3e1890b0f91) (w 0xd5e1ab83948a77 0x242a2a9c36f0305 0x1e7a2d5c2d914b6 0xad44d845b78762)))) (q (q (q (w 0x5a43e142e585ca 0x2bea2dfc84b0f4e 0x1a9c56c45f38602 0x147c29080048beb) (w 0x1ed4275882c8c6f 0x248a333c8811032 0x25ec4a7467b89f2 0xad45e1469d888e)) (q (w 0x17c00c8a6d02e6 0x11ec525829082e7 0x209c4ef8ba70822 0x21dc43e884910da) (w 0x1b3426d8b828523 0x202c5e1877705fa 0x20541fa8aa314da 0x6440d89ff1026))) (q (q (w 0xc3235bc5a10b3e 0x1b442eb880f097e 0x202c403877706d2 0x27fc35b8a9f1282) (w 0x6440a88131036 0xc362d083f50b3e 0x28ec50d80ef07a5 0x3be1fa8a590b3e)) (q (w 0x1ade07781ff14d9 0xe745418c590521 0x168400c81731372 0xbf41cd8aa3061a) (w 0x6b40bf88f7097a 0xccc27481af0ace 0x1adc2be8a6d1786 0xef401a856307ea))))) (q (q (q (q (w 0x3be2cf80ef0c46 0x14a4614806318e5 0xb8c232417386aa 0x5cc291831a835b) (w 0x1244c78bd682e7 0x3be07781828093 0x206c3e989d1105d 0xe4c52f80c28523)) (q (w 0x6418581728187 0xef411c8a7682e7 0xc6e52b87dc861b 0x8145c881731785) (w 0xa8457c811d02d6 0x23b208ec01903e6 0xddc02682e100f6 0x5da0b5caf9011a))) (q (q (w 0xe0415883d30bf2 0x6402f817302d6 0x4740bf814515f2 0x8cc27285a7081e) (w 0xc345538035058e 0x60c07780190936 0x15ac11b85a6823b 0x5403b416b876e)) (q (w 0x2c0451d83d3080a 0x5600c8b470736 0xd3c03d8bfb07ad 0x17c026830b11da) (w 0x2be400a83810ad2 0xd427281c3028a 0x5ac08e88df05de 0x8cc00c80ef0306)))) (q (q (q (w 0x292420280b4802b 0x18ec49a869711b6 0x11bc3aa8b5f174e 0x3bc00c8b6d002a) (w 0xedc31e4015823a 0x2dfc2aa8b5a80ef 0x5ae034816a80f7 0x28320b9c257054d)) (q (w 0x224009417787ba 0xef407783f51462 0x7ce130874082ff 0x28ec38785890965) (w 0xdc0638a7884af 0x5d40b1804c8543 0x15ec3aa42e1828a 0x237c19a82e1040a))) (q (q (w 0x22c11a83bd155e 0xef4045837f0542 0xc2e00c885885c3 0x7d2170c2e10305) (w 0xc2c5a5434f8dba 0x20b2185c383080e 0xe7627c884f142a 0x31aa1ebc5b70fe1)) (q (w 0x149c3da41cd839a 0x200c3f5884f0fa2 0x102c3d444e59112 0x20440f1843e8a47) (w 0x1fec42a87c90f5a 0x179c1c5452990de 0x201c4ab87d88717 0x202a2dbc81f0f46)))))) (q (q (q (q (q (w 0x211c3fa87c30c7e 0x1f5a2fcc7dd109e 0x1cf43d087bd043a 0x1ade37988088c7f) (w 0x179c5ed890b0d49 0x1e8a379c63f0c2a 0x2f641c4890b0136 0xe9433b46f997ba)) (q (w 0x1f6440383e30cef 0x2062389c8210f46 0x253440346618cc2 0x4ac3da4729926a) (w 0x270c1c8473b9032 0x1e8c29189668e7b 0x1da617087b08a47 0x1ed442783a7140d))) (q (q (w 0x2224439885d105a 0x286442147859102 0x216442f88551042 0x111c1f1873a8f2b) (w 0x1e6620383690e0e 0x215441084f90191 0xfdc22f40c990b2 0x326064885e88bf)) (q (w 0x1e9642e8407109d 0x28720b9c22b02e5 0xfa440848318446 0x1f243d6882510de) (w 0x20de28c84b287d3 0x18421e8c47107a1 0xebc17a4611874a 0x1760af805c9073)))) (q (q (q (w 0x1a321a7c519069d 0x1794288468d890e 0x1dbe208876e8a23 0x1be234ec3a50d39) (w 0x314c1f446f98706 0xe761ce888887d3 0x1ba20b0c63f02c1 0xda444046e98742)) (q (w 0x46e08d8b12907b 0x263244bc4171571 0x1344638489b84e6 0x30ac29e81271606) (w 0x175c4bf85c1029e 0x1b4436986d512be 0x1bb439785830d9e 0x1eec24381e3051a))) (q (q (w 0x2f9a0a7c7ff09f2 0x1fe45bb87f90b2a 0x10c6205843089a3 0x1fea456c2ef00b5) (w 0x1a45f648bd8622 0x1ffc27c87f9117a 0x167c21886cf12be 0x1fec40288ad0fee)) (q (w 0x22f62cf8be68863 0x15a466c3bd0ad5 0x201427c84318862 0x1ffc3fd8bf31006) (w 0x53c034831091db 0x1fe43f788ed0f3e 0x257c5f9880317de 0x1ffc27c85830d9e))))) (q (q (q (q (w 0x1684402840b0ff6 0xf5a0a7cbf31006 0x53c3ff84f90862 0x20143fd8bf31006) (w 0x53e5f988030b42 0x22b403486fb0f3d 0x1fbc3fd87d500ae 0x53c3fb8bef0b42)) (q (w 0x1ffc5f984f91006 0x1fe445e88050ff6 0x53e45e87f880af 0x18e202bc4d100ad) (w 0x18e2188c4070b86 0x174c02c443192f6 0x26bc468853f0a02 0x30e202cc48506d2))) (q (q (w 0x2ad44be44d1882e 0x1e7c1eb87f50256 0x15c24d830d02d6 0x10541b4857f0a5a) (w 0x236c56787d48b87 0x10542428c6f0d2e 0x170e2e187f909fe 0xc343fa8037018d)) (q (w 0x1fcc02b83d70742 0xc3415046fb8aa6 0x15c2a987f30ff7 0xb3463a82f2917b) (w 0x2a8c58282b9154e 0x101420887f5076e 0x22f43cf812b088e 0x1a84322897f0df6)))) (q (q (q (w 0x14b41ee80570d36 0x22f62a987f306d2 0x1b640d0857304a1 0x88c0f1812b0b82) (w 0x1641a582c08343 0x19e432584d105f2 0x1c7401785010342 0x1cbc3dd8c7518de)) (q (w 0xda429686ed0ed6 0x1fd42f287d48343 0xf5c0d0849b02d6 0x15fc29680570f3e) (w 0x22f42a987f30b86 0x494123829a8343 0x1fe402c857d04e6 0x1cbc33c85c10b4e))) (q (q (w 0x15fc1ee86ed0ed6 0x12f40f185c3051a 0x22f41b487bb0e3a 0x1fcc0d0830d18ea) (w 0x68629680570aa6 0x1dac39780590ff1 0x1bec268429b8dda 0x170c45e81a10536)) (q (w 0x1fc42a987f306d2 0x104402289388343 0x1a7c1728464808b 0x11427784f30ffa) (w 0xf5c3ea8b9b0022 0x15fc296816b0fea 0x8dc1868035081e 0xf8c3fb80570936))))))) (q (q (q (q (q (q (w 0x154c3f985a11006 0xba211bc1a10fde 0x77c0b3429b8982 0x161c27f8209147e) (w 0x2e421c827b0b06 0x17743028673017a 0x1904325864711b6 0x2a8c04182b913ee)) (q (w 0xbc1b483dd1282 0xf7433541df843a 0xf8c3fb856d0a5a 0x524210420980ae) (w 0x2f0c5398317062a 0x13bc10483810106 0x2e6c14d80450ffa 0x1f5410e81df0fea))) (q (q (w 0x1fc463a83d7005e 0x15c376876b0e5e 0x8dc3dd852d07ba 0x154c3f983e30fee) (w 0x2aa41bd40458f3e 0x1fdc02283bd06fa 0x154c3f983dd07c6 0x1142d08802808b)) (q (w 0x1c72022c1a10fde 0x165440141a18926 0x77e00c87f707c6 0x3bc03c8bc900bd) (w 0xfbc1f288030fee 0x2f5a104c3dd01ba 0xfb4401831f07ba 0x77c4028209008a)))) (q (q (q (w 0x179433187f4846f 0x1e7c2d087ef07ba 0x200c11b857902fe 0x1fdc2a987f307da) (w 0x2014104804507c2 0x15a022c7d503be 0x11602287ff0126 0x18ba0bfc22312b1)) (q (w 0x179458185c30002 0x1bb439787ef1372 0x124c1b4805708a2 0x640287d5043a) (w 0x1ffc00085a11709 0x602b87f1065a 0x1fbc0f18a1307d5 0x42ca859d1006))) (q (q (w 0x1ffc3cf80450926 0x15c1eb87f1065a 0x1fdc33b87ee8003 0x77e02280190b3a) (w 0x26f449c82cd1241 0x19c433685e711b6 0x77c4028a910822 0x126c55383b70fea)) (q (w 0x1f5402280010f76 0x1ffc1b483d70f3e 0x602b87f1065a 0x170405d837112b1) (w 0x19c433c85e90bfe 0x31d41eb802f09d6 0x11429681e30fe2 0x1163cf812b0f76))))) (q (q (q (q (w 0x1f54022814f0ffd 0x8bc3f78233042a 0x60c02b87fb0002 0x1ebc26387aa8003) (w 0x20642d283f2808b 0x1f443da82230452 0x16945b6405796da 0x133c11483f3029f)) (q (w 0x88c5fb8057008a 0x15e02b84cf008a 0x22c1de81630dfd 0xfcc01b8b3902c7) (w 0x133c2aa880f044a 0x2b5a0efc057042a 0x8941f9803702c6 0x77c43487d11032))) (q (q (w 0x60a02bc057042a 0x131c41141df8542 0x53c02b4209904e 0x2124263884480af) (w 0x15e02b8b5c829f 0x169424e803702c5 0xfcc0c18735119a 0x15b41f982350ada)) (q (w 0x169439a42298aba 0xa6e4b186f0846f 0xb0643084c710d9 0xb96211841f0009) (w 0x15b42a7859b07e5 0x8d446642e98e6a 0x60c39a8497062b 0xd2e2b6854f07e6)))) (q (q (q (w 0x53c1b8c1ad00bd 0x26cc1a580450bca 0x16945fb82e9128a 0x15b42a783f3092e) (w 0x41402242e98e6a 0xcb410a82350ae2 0x9c42c286d50b82 0x25142a783f31366)) (q (w 0x13bc2b687350a26 0x8dc5fb410585d2 0x15b42a783f3020a 0xfca160c2c1020b) (w 0x8de2b6854f046e 0xba6208840713d1 0x25121a5c55510c5 0x1b3c32a83d78b36))) (q (q (w 0xe8417482690bce 0xb6411b8bf70e6a 0x9a62b689b30582 0x25142f282290089) (w 0x26cc13489850032 0x11611b8bf70ada 0x54456488e10421 0x16c1db84cf00ae)) (q (w 0xb04022814f020a 0x26044d9895f0c2a 0x8dc2b68019128a 0x1140a7873500ee) (w 0x15e367810500b6 0x15c4c0807b0b09 0x15b400c8945046e 0xedc0c14057820a)))))) (q (q (q (q (q (w 0x131c5b583d68423 0x6dc2b682370e6a 0x1cd431e834b020a 0x2d74022814f0422) (w 0x9cc4d440458ada 0x1160228208829f 0x7020c8c2b90321 0x155443d41c192ee)) (q (w 0x1f4436b896a8413 0x84640c87eb10e6 0x8a642486091369 0x1a7211bc8c5117d) (w 0xbec3eb426986d2 0x26f2139c7b90fb2 0x1932160c2d9074e 0x2aaa174c4070822))) (q (q (w 0xda43c842fb89e6 0x107e533887287af 0x21cc44084f110f5 0x10e6278834a8843) (w 0x108421c8b210841 0x285c43a44398eaa 0x133e1d88830898f 0x60c0b1c23502c5)) (q (w 0xfac60a44d1806e 0x2ff40f184d11346 0x42458841dd83ba 0x10dc0a083e507c2) (w 0x1ed456186671606 0x19144bf85c118be 0x1a8435181630bfe 0xda40d0883f0d36)))) (q (q (q (w 0x21a441688190ab2 0x77438a879310ba 0x1f42084cb6d006e 0x13dc0848141898a) (w 0x1d5421c849b08de 0x6861a5887a8213 0x82437b41098212 0x16742aa86f683bb)) (q (w 0x167460142098212 0x4260d081090412 0x686084801903b9 0x1bdc0d085551805) (w 0x206a084c1090032 0x220c3e981690b42 0x7762d081628343 0x18920d0c4070341))) (q (q (w 0x78c1f5869b07ba 0x21442d0881b0522 0x7743db83b10342 0x11bc1b485591082) (w 0xdc08480ef10be 0x12fc417849b0fa6 0x21f444184c70dee 0x8260f183ea8343)) (q (w 0x218443184f110c9 0xd2e58c86328523 0x6860d085950211 0xfae42b840b1729) (w 0x10de42c84f310ad 0x1bdc01b816307d5 0x60c08480ef0afe 0x6845d3849b051a))))) (q (q (q (q (w 0x2f40bb84428873 0x17942f4897f0b7e 0x2bbc3f386cf0da6 0x1bdc20583b10256) (w 0x60c08480ef086e 0xbc2bf82e1051a 0x1f343b4822318b6 0x2e9c24d843909e6)) (q (w 0xe9c29341778342 0x13162d089fe8873 0x42608481a102ee 0x5de08483150305) (w 0x2124581816b0f95 0x2eb436a85e50b82 0x7dc2bf852f0fca 0x16844ff818302ee))) (q (q (w 0x13cc2bf810901de 0x21ec2aa8a008343 0x10720d0c4f30342 0x2d520fbc89b11aa) (w 0xec4414441d8342 0x139a268c1a10ed2 0x17044f286ef012e 0x316c000861512fe)) (q (w 0x2bbc36786d30daa 0x23ac2d0821513fe 0x1da43c5870d0e9e 0x1f9c43b85050a0e) (w 0x10dc084840b09a2 0x68420e888101de 0x1da42d0834089cf 0xf7c20584d10ffe)))) (q (q (q (w 0x3bc21b84e7189e 0x10de0d0841d1102 0x10dc42585e50989 0x1da420e88810fce) (w 0x10763c181a18342 0xa4221bc8eb0305 0x8cc21b44c58aaa 0x13142ca8420886f)) (q (w 0x108620e81a1098e 0x1084262c4ef06e1 0x16845af41098212 0x13462ce886a898f) (w 0x13442ce85a116dd 0x68460044e78342 0x21444e3869c89ff 0x4ac3f680150a27))) (q (q (w 0x206c210830d0f6e 0x42420e836909ce 0x108627f81a1105e 0x22242eb8b8b1265) (w 0x144c05d80ef0bd6 0xda4095802f0136 0x4240d088510742 0x85c20e849303c6)) (q (w 0x144c0b187b68a27 0x13fc273881b0fda 0x20bc21087d3006e 0x20c49444218342) (w 0x25fc05e89f709d6 0xec41b485ed0c92 0x88c01784930256 0x1ea44a1880c89ff))))))))) (q (q (q (q (q (q (q (q (w 0x202a289c39b1042 0x14be40f87a71286 0x19c22b9c3a10f31 0xe84203857312e2) (w 0x10842ca80190e26 0x6421a841d09ce 0x1cec13445bf8842 0x20b43f587a50f6a)) (q (w 0x4242ca85bf04d3 0x107427384210032 0x10842ca8b0102ee 0x25445241098212) (w 0x1a45af40958132 0x5de0e0853c8133 0x13bc0d0831908c9 0x7062cf8b5e8343))) (q (q (w 0x2441c9840513d9 0xb141bf80830172 0x1774339875d05c6 0x19043258647119e) (w 0x704441836905f2 0x20bc01783b1059a 0x1edc3f6821d076e 0x2c1218cc7d3122a)) (q (w 0x10761db835786ae 0xc641ee8a251545 0x16840564319883a 0x2f4095881b1786) (w 0x20c17b864b0bba 0x2a8c4a082b91476 0x20bc3db83b107ba 0x27b444140ad859a)))) (q (q (q (w 0xe4c40d84050b4a 0x2e405e80910256 0x191c04185dd0ce6 0xcd417b89410c96) (w 0x20bc3db83b10572 0x2d7a05cc2cd076e 0x2b405c8aa307fa 0x1fb410e882f005e)) (q (w 0xc643e989150f6e 0x220a056c3b706ae 0x2b40c140b985ea 0x154c0638840815b) (w 0x58a056c037015a 0x60c26380bd806e 0x21441d0803285eb 0x2d7c17a882f015a))) (q (q (w 0x149c42540ad898e 0xbd63e687b10fce 0x1f5c4088a030011 0x24b442540098f7a) (w 0xbde3d888150fce 0xfda18cc40b10b1 0x15f21abc1d10aaa 0x6c416243f787ea)) (q (w 0xf4a0d8c37d06fe 0x39a210ca1b085e 0x39e2b682590026 0xd861b084090881) (w 0x60c43583f516dd 0x10443bc44e78032 0x170e2aa87808b7f 0x17ae3a987111149))))) (q (q (q (q (w 0xdbc488839b0065 0xce0c18b5f077a 0x271c31c897b0171 0x131c01940b990be) (w 0x60c04c80ac8067 0x13f427d82788133 0xa3c092812b0cba 0x217c4e380b90c72)) (q (w 0xe8440d875b0f2e 0x214416c888306d2 0x188c51d8bfe8173 0x168441780b909ce) (w 0x2b40af847116be 0x60c0e088830066 0x2a9c435809910ea 0x2d64019c0ad0066))) (q (q (w 0x2b652181e48133 0xe5205cc5510f1d 0xb8c23683910236 0xe42a88bb48237) (w 0xf4027805100a6 0x15543c941c18076 0xcc277898a84f3 0x1134166846d11c6)) (q (w 0x1b4039818b05f2 0x293a147c76b0ee2 0x1dd2226c07100e6 0x46c2df44c78ab2) (w 0x16542b189cb0066 0x19cc34d844d0f26 0x17c14786470c8a 0x1d9c24b878b08de)))) (q (q (q (w 0xe45da846f140a 0xf4027805100a6 0xa3e0e0878f0076 0xb3423684ef1489) (w 0x17fc324869b05f2 0x1b4039828f0c06 0x1dc424b878b08de 0xca147c1c10f1e)) (q (w 0xa7452289cb0b02 0x1bc2d0876d0b2a 0x293c3c9444d80e2 0x25fc318869b089a) (w 0x59c30186010bfe 0x1b4039828f0292 0xe45da846f00e2 0xf4027805100a6))) (q (q (w 0x1e3c24b878b0076 0x58c3af428f8382 0x16841d583b10eea 0x1dc401b828f04f2) (w 0x2ed40af81c10f1e 0x13c02880530072 0x2ed2147c03b007a 0x144029803904f2)) (q (w 0x9e601d803d009e 0x85c1d5c5a10ed9 0x113613c828f0ece 0xa3e147821f0ecd) (w 0xa3e147844d0f1d 0x2dd2226c59f0171 0x102c1358445146a 0x15f41ee85950066)))))) (q (q (q (q (q (w 0x11163b5806f00e6 0x170414e82670ecd 0x111425e853f0d46 0x1dac038806f00e6) (w 0x59c3b28a44888b 0x18bc31885ff0bae 0x1b6147807100da 0x9ac123844514b9)) (q (w 0x1dac036829d053e 0x1e2c243807100de 0x1e3c2d0876d089a 0x85c3b3406d8aa2) (w 0x1e3c2d0876d00da 0x1b613c87810aa2 0x91c12c829f0ed9 0xa7e0e0878e851f))) (q (q (w 0x1df43b6843f0f2d 0x1c407785a10b2a 0x1d7c2e18793053e 0x1e3a036c06d0ed6) (w 0x57c03681c103be 0x5de27c817680db 0x1a6c4af89690ecd 0x1e2c27c847d148a)) (q (w 0x1c242e187930b3e 0x14c01c803d00da 0xa7e02780510076 0x170c3c982230755) (w 0x77601b81dc8757 0xa3c04680130211 0x1a8431989410a7a 0x1db426784ff07ba)))) (q (q (q (w 0x14cc1d587790b42 0x1c403981dd0ebe 0x167c3c5847d02be 0x1b438485c30f26) (w 0xec0298039007a 0x1b63b8804f00a2 0x60c036829f14b9 0x2972036c7810172)) (q (w 0x1e3a05cc4070822 0xa3e3cb81c10b3a 0x1d7c3bc86770ecd 0x1d8c24d830d11d6) (w 0x7043c78a5d00da 0xf8c0c1828f0eda 0x8cc3b1428f94ba 0xa7e0e0878f00da))) (q (q (w 0x16543c9428f851e 0x7043c78797051e 0xeae2f28766851f 0xc340b5875f0ef2) (w 0x1d8c0e0878f0936 0x1db4147857f00da 0x2e4348890882d7 0xa7205cc06f00e6)) (q (w 0x121410c818b0e36 0x1dc43b3875f057e 0x2e43bc81d3176a 0x5ac3ba876b04d6) (w 0x168453b876d0736 0xec2cf878b053e 0x13c01e806f0072 0x1e3c038805300a2))))) (q (q (q (q (w 0xa3c03687630382 0x131c5da406f84f2 0xf401c803b00d2 0x1e3c0298051009e) (w 0x9e403687630382 0x1c4039817680db 0xe401e806f0e12 0x13c028803b00a6)) (q (w 0x1e3a038c06d0ef2 0x1e02039c1c10b2a 0x1cc3cb807108e2 0xe401e806f0e12) (w 0x13c028803b00a6 0x7043c7859f0f16 0x1db41d58a5c8073 0x7043c780390b42))) (q (q (w 0x1d7a01dc06d0ef2 0xe43be803b115a 0x9e403781c10f1e 0x2c00e85d48073) (w 0x14641b8400b8072 0xf62ca8c1e8077 0x16541f186771601 0x2ff401e849b0076)) (q (w 0xe2c338404f8b3a 0xf8c09583a50886 0x13c18d87d70fba 0x1194166803b0032) (w 0xf424d85190b3a 0x1f7c5fa8000809f 0x64027880d1086 0xf424d859d0076)))) (q (q (q (w 0xe945dd8000809f 0x213c40c87a50fd6 0xec00c803d009e 0xee24d85950b3a) (w 0xee01d830d0305 0x160a01ec64f0609 0x216a027c8ab0636 0x1f82028c8590b3e)) (q (w 0x14e42287ab1166 0x1d5a036c5510e8d 0x1d3c2cf806f8aaa 0x1d5c2aa874680e3) (w 0x1b6036875280e7 0x2e63a7859f00e5 0x1be3a3859500dd 0x1b4439982ed0e5d))) (q (q (w 0x24343ab88c30b42 0x1d1c010855509f2 0x1d1c038806f0eb6 0x864395406f80da) (w 0x273432585dd0176 0x7c39183b10256 0x12142d08733003a 0x167c3a787470e6e)) (q (w 0x17f4107407180e6 0x1cac393821712b2 0x1cdc242807103a6 0x167c2d0874f0e66) (w 0x8400e801f00e6 0x763a3806f0e96 0x864e684850e8d 0xe841c3865d0c8e))))))) (q (q (q (q (q (q (w 0x8c00c8743080e 0x2e400e873f003e 0x191c01080b880df 0x1cfc00f838d0cba) (w 0x1cfc2088023003a 0xe84037875b003a 0x1b439b801d0e7e 0x7e2478934803b)) (q (w 0x8fc12280e100fd 0x96455b80128043 0x54413a8ad28047 0x1f3c44387e909f2) (w 0x1b6447887f10e2 0x1aa446d8be116b1 0x2dec447806d0ac2 0x22d448783fa80df))) (q (q (w 0x5b4102407191b6 0x11b40d6815b02de 0x274425407380be 0xd0c3d5407f8ed2) (w 0x2764af85e70582 0x2e640385e50f45 0x202a05dc9610685 0xaf451840e185d2)) (q (w 0x229a0b5c3f517ae 0xe448f416d8072 0xe42d7416f803a 0x62e01c85c882ef) (w 0x1020e0c0390b95 0xe42e740418072 0x7401c805483a7 0xe400e85d280ab)))) (q (q (q (w 0x7401c80a4841f 0x7401c88a2814b 0xa3e00e85ac84f3 0x16c214fc01d0b69) (w 0x744e742bd803a 0xe413b42bf8072 0xe41284277803a 0x7401c827c84a3)) (q (w 0x7401c88b684fb 0x51e00e81468583 0xba600e8039135d 0x2bda1a1c0390b65) (w 0x7421343718072 0x50e01c8142870f 0x35600e803901a9 0x1092016c01d0059))) (q (q (w 0xe402c438b8072 0x742f94059803a 0xe404a438d8072 0xe42f5401d803a) (w 0x25610781768073 0xeae432859f10d1 0x207a0a3c19b028d 0x13ac3d340b98172)) (q (w 0xfee35288468337 0xf214fc29f0149 0x241c4f6403d8082 0x1444406442589f2) (w 0x11162f2880e884f 0x90c12280e5057d 0x101c00c885a81cb 0x21e2121c84d1682))))) (q (q (q (q (w 0xea442240438086 0x42402143a98f56 0x113627784b50087 0x1bc15884a315b1) (w 0xe6c02f82150456 0x2342b4816b040a 0x642ae80e70f12 0x1102073c40507ea)) (q (w 0x189c0e983670646 0x914120819904a6 0x1b3436985ef12fe 0x1fe43f0827511ba) (w 0x1340ec80dd0736 0x16a414680e7035e 0xf4c202854f0aba 0xbf41fa83d9019a))) (q (q (w 0x15e400c886b0e0a 0x39e2a888650306 0x157407384dd0f11 0x60c17e83f507a6) (w 0x284156829e81cf 0x2114321833d08fe 0x5240ea82e5000a 0xa1410d88f115d6)) (q (w 0x12ac0c381890fc2 0x179c2f782450302 0x28ac36786cd0c2a 0x218c1cd87f913fa) (w 0x1d242a481d9101e 0x39c27185a309ae 0x1544382886b0af2 0xf4c2028a1b0032)))) (q (q (q (w 0xbf41fa83d9019a 0x2cc42a888530306 0x5ae13589f281cf 0x27f412085df1455) (w 0x9640e9c7f9101e 0x91c20280cd10d6 0xfd41fb83d307b2 0x2cc407380290032)) (q (w 0x39e2a882fd0306 0x4ac113834b0531 0xe6c045835d0f56 0x60c1bd83810676) (w 0x106c32b41d98aa2 0x17a129c12b044e 0x60c0ec829f8586 0x203c1238bd705fa))) (q (q (w 0x7662a8857d04b2 0x208c26c89011071 0x1eac398812b044e 0xcee432855d1652) (w 0x15f412c868503b1 0x240427541d98aa2 0x7442cb886509b2 0x1eac41183b5044e)) (q (w 0x7641e1877f1652 0x60c2be8259101e 0x39c1e085510aba 0x79c24a836a83b3) (w 0x9143068651030e 0xf1c124838b0a6a 0x110c2238299053a 0x17bc4bf85c10ac2)))))) (q (q (q (q (q (w 0x1b3436986d511ea 0x89c09586350d9e 0x1fe4382880f13fa 0x39c17f83010aa2) (w 0x8fc1e3816e83cf 0x27f438280e703a6 0x28ac36685f70bde 0x74e2a887f9101e)) (q (w 0x20e425483c701c9 0x25fc169801f1522 0x1b4c2f784db0bae 0x252c1b486cd0da2) (w 0xc0438288650dee 0x21ac073886305fe 0x27c14740e58aa2 0x9140c38189041e))) (q (q (w 0x7204fc177057e 0x136c25781870312 0xc044a580070d9a 0x218c43286f70606) (w 0x1eac1d480790e2e 0x39c0c1808b011a 0x154442284bd0e0a 0x7400342bf8afe)) (q (w 0x211438287ab0752 0x17840428080803b 0x5dc0e0809f051e 0xf1c00e80b107ca) (w 0x12bc0b781870312 0x17bc2fb84db05a6 0x1bdc4a586cf0d9a 0x1c140c1836f10ca)))) (q (q (q (w 0x1fe442281d9097a 0xc0c252857f0aa2 0x7607382ff0602 0x86c3648153041d) (w 0x27c3f080d10582 0x1b340bb86150bde 0x18d4124865f0d9e 0x203c4fe81d3111a)) (q (w 0x7438b85a301ba 0x39c181830105fe 0x1fe442281d90e0a 0xe8a00ec57f0aa2) (w 0xf1c040c0fd0242 0x6641204085819a 0x17bc4bf8085048a 0x9dc54586cd0da6))) (q (q (w 0xc14327861f0082 0x1f82042c0dd01ce 0x2020a9c7f911ba 0x39c1918a1f019a) (w 0x17dc2bc8079108a 0x54c369897f0d9a 0x1fe415f801d10c6 0xe12040c55103b2)) (q (w 0x154442282ad111a 0xe142af85368333 0x2141a38345067e 0x179c2eb80810332) (w 0x21940a986cf0da2 0x218c26b80790af2 0x12f438282bf003a 0x15443fc884503b2))))) (q (q (q (q (w 0x175c00f8822803b 0xd1c1a283850cba 0x49417440818aa2 0x6661b48822810b) (w 0x49417484d90a7d 0x1c14220844707c2 0x1a6c510819910ca 0x39c2ae86650ce2)) (q (w 0x2194040880f0ff2 0x1f82040c551108a 0x157426c85610436 0x154440788f50333) (w 0x12f42cb888d0102 0x745ac859903b2 0x149200ec5510aba 0x72040c56100c2))) (q (q (w 0x39c1e085510efe 0x195c1f386b2803b 0x165c432882309b2 0x2ca43d582270aba) (w 0xf0c0e885510306 0x203c00e80e70782 0xcec0c142778aa2 0x67412842bf8aa2)) (q (w 0x1cc40f3886a84a3 0x76426b859710c6 0x60c00e8b290f56 0x9dc15f855104ee) (w 0x79e2a8801d101e 0x166443582750ff1 0x23d404042778aa2 0x161c35c86cf10c2)))) (q (q (q (w 0x1eac2ae822104ee 0x21ac43281831652 0x15443f085510b32 0x60c59481d10e62) (w 0x79c2d185510b32 0x39c1e081d9003a 0x34413e84ae803b 0x1a4c1e5816f09aa)) (q (w 0x5dc02085f709b6 0x74c515824b0d9a 0x203c382854f0ff2 0x20607382ff0aa2) (w 0x74e3d5873112a9 0x208a040c1930101 0x74c58787c700ba 0x1b3c36988f512fe))) (q (q (w 0x168c40787f91456 0xf042cb886b03a2 0x60c00e83dd01ce 0xebc480405d8aa2) (w 0x89441181d392da 0x157458787c70a4a 0xeca0ecc1830aa2 0x15740ec87ab09b2)) (q (w 0x7662a8880f10ca 0x1acc4bf84eb1045 0x1eac39882270ac2 0x79e2a88183161e) (w 0x158435984ff1045 0x157426c87ab0e62 0x1f1c11288650306 0x9a112c551101e)))))))) (q (q (q (q (q (q (w 0xee41c883930562 0x79c112808b146e 0x203c0ec840509b2 0x60c00e83dd0aba) (w 0x9e2a8805d10ca 0xb20f3c59903a1 0x236c4bf81bf024e 0x1582016c6a90d66)) (q (w 0x15743f0822109b2 0x1eac398802d0f56 0x49e2a888650e0a 0x1f1c3f0821f03a5) (w 0x49c587882309b2 0x9c0f3859910d6 0xf042ae805d10ca 0x22c40c983dd01ce))) (q (q (w 0x9e2a88183003a 0x208c626859901c9 0x8b43fc8ae5040a 0xc45882fd0116) (w 0xf043bf884507fa 0x1544013888d01ce 0x1762d18183003a 0x158429886711521)) (q (w 0x235c11080070bce 0x21ac01687e10136 0x219402e87ab0b32 0x64c1ee87050b46) (w 0xf043bf88451162 0x1544013888d01ce 0xf2003c183003a 0x17dc1c28a21055a)))) (q (q (q (w 0x1b34190833f0bce 0x1fe40a986210d9e 0x14b42cb886b0102 0x22c40c983dd0e0a) (w 0x39c1e0877f108a 0x1c4078027111a 0xb60c18551003a 0x203a02ec6ad1045)) (q (w 0x23d401680070332 0x1e2a88027111a 0x1c02ec67100b9 0x21143bf802d10ca) (w 0x154400e83dd004e 0x3f2003c0e70782 0xf1c04f401d8112 0x9e17f82d302de))) (q (q (w 0x134c1f280410d25 0x14dc0cf896d13ca 0x1b4436985d712fe 0x21a2016c369091e) (w 0x1e2a78551000e 0xaaa020c38304d1 0xb1c3aa40818b36 0x20b424684850fa2)) (q (w 0x226003888510d2 0x21cc43484751059 0x258c47840898112 0x28c01c409f8ee6) (w 0x8340a5814d0142 0xcb447b40398416 0x6442940a3836e 0x203c22286770066))))) (q (q (q (q (w 0x15c2ba87f881cb 0xae049880f0056 0xac42981d1137d 0x1af409588230762) (w 0x8541db827111ce 0x394422859b10d6 0x8d43d58093101e 0x1f842aa8183045e)) (q (w 0x28c0db802b8aaa 0x1cb4072405796ba 0x2c04049c5a70032 0x15e02b88f68147) (w 0x9ec183861f04f1 0x1b3c4f187910eee 0x1a742f381230ce2 0x134420880df129e))) (q (q (w 0x2d7443283690126 0x111443540938aaa 0x1eac04985a50b36 0x2334411839b1602) (w 0x15c11988df11d6 0x2242aa8b5d0fc2 0x28aa02bc46f0306 0x165443584110d22)) (q (w 0x208c3d583690256 0xeac000839b077a 0x168440781830ada 0x1a5422287e08113) (w 0x15ac46f886b046a 0xeac42280890b2a 0x22623785a10ada 0x37e24385e50f71)))) (q (q (q (w 0x37c18583a505e9 0x1f0c243884a81bf 0x37c34a876881cf 0xcc11a81c501ce) (w 0x167c2ca856b11be 0x224000846f0b42 0x1e8c242876881bf 0x207c2f287d881cf)) (q (w 0x17943f34123900e 0x48c24288151096 0xef42ca803301ce 0x60c2cf808901be) (w 0x1a447b40898b42 0x2260c1859f0112 0x252442d40df8906 0x942073c4050816))) (q (q (w 0x6e407582790716 0x196c193829d0532 0x170404b820b0886 0x1b4c36a861512fe) (w 0x22e410c86550d9e 0x1c7c40b812b0fd2 0x15b417e85a301ce 0x1ecc41585970e22)) (q (w 0x15c0c18b0f000e 0x48e1c5827881d7 0x170414e82991342 0x18d436786d50c2a) (w 0x49e10c826b0256 0x20ac24680eb0f9d 0x37c43f859716b2 0x1c02b808910ce)))))) (q (q (q (w 0x2242d184d881bf 0x13620a5c05701d7 0x17943f441538112 0x666003884d0f66) (w 0x1d240dfc2b108c9 0x11d44588871034e 0x814415805f028a 0x54c0cc808b0462)) (q (w 0x37c433846f0306 0x15c044814b102e 0xa7c1c04153800e 0x60c045819987fa) (w 0xf1c07180d483a7 0xe141208443055a 0x1b4c2f385ef12fe 0x24240fb86cf0d9a))) (q (w 0x1c44121870b0256 0x1ecc40b826b109a 0x200418f81d3000e 0x37c0a982470006) (w 0x1c02b80890296 0x1f3c246882a81ab 0x224003886701aa 0xd580ae))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2039866),(1,16980213949),(2,13825851550),(3,991307),(4,594280739175916771994275135544),(5,23576857594774246886965257),(6,1261091464453488645),(7,195720318353413),(8,1067480119575584937),(9,1139539913106489500),(10,1121528264315855017),(11,15906177189),(12,2089179),(13,14228062292),(14,66498779238544706291056793),(15,13577348635934931648585),(16,94911081208764017685118999),(17,9335110968168697626777),(18,128650444644424),(19,1220079938601632886624118534208677176427077965619757156190947039698948),(20,14630723674),(21,1121528813870063741),(22,4270761505679472737992881966221086503069097988),(24,6653284013773808877105283510632472),(25,17047691390),(26,1245321),(27,1376393),(28,51512615171379102132344893827237470249),(29,1148554809949610153),(30,262466865186226009010262474756),(32,76170370280912475032264791),(33,1080992561953177711),(34,15704498285),(36,1139542662825345181),(38,13691617436),(39,1720492713923428411),(40,1139530560546144346),(41,12618536800307185909830),(42,222656339492894),(43,16912293963),(44,500916747894216876435001891181195474206724),(45,136904634491092),(46,15495773983655806599255),(47,194),(48,1139541013356355753),(52,1139547609352544425),(53,210015244632155),(54,628948502213262362319497445435),(55,628948502213262362317752565816),(56,15238154645646165213278),(57,71939609631215273861562516),(58,15436701895),(59,1121528812796551337),(60,139104127639708),(61,9372081025208846114927),(62,12617996333166656397331),(63,5050914267209786748025937901084727),(64,76171514199756615701430396),(66,279798025736176287515989475332),(68,16980582505),(71,118210789105823),(73,5111761469121256811135197661028377),(74,23576857594774246886965252),(75,11437553313642614874137),(76,2080894),(78,1042391456318183166034307522615),(79,4685882858026203275302),(81,5111783786803230314312759901610009),(82,217708537167902),(84,10604445847),(85,14362542231),(86,945878073062303178507988336680),(87,14362566807),(89,1121515618521759768),(90,128108541493467),(92,7896071238247550353463),(93,14130701413052154830921),(94,1121513418089889945),(95,3023169),(97,534855083818340935043606806664),(98,7896071238245738545172),(99,1121514519010680968),(100,111230547431525697561919578),(101,1445795135006425150),(106,8523685963),(107,1720444883825385559),(112,117660629852224),(114,75262716271145516704129049),(115,76473708635063635065897055),(116,272378244514415684236087730212),(117,16980123753),(119,139104932937947),(120,15532622428658716827673),(125,972894630185246873),(128,29231214808626033813761762493379106538569716686866),(129,12986922203042607013913),(130,128658363621485),(131,38387564200847579227545673),(132,136905305702511),(133,129758144274604),(134,869289847181066376),(135,66497856770734982150938772),(136,111229809237446944113918052),(137,96722920871109212194504764),(140,105565935485079),(141,8671010164919097647270),(142,1121524965579645097),(145,193141618117443482436774379524),(147,21103340325501089901790989319240097796),(150,4685941425714630352969),(151,76775940112491889243914328),(153,74961924202778092212093123),(154,9372081014211179905148),(155,105563922088088),(156,105563922071704),(157,1342130966160039973),(160,16912810024),(161,22971214066320769101824004),(163,33852800929542432855728158),(167,210015244263455),(170,13208364209916567019555),(172,70124818809618394554597528),(173,11678318759),(174,15436464295),(176,623987674153071902884501618776),(177,1121513418089767048),(180,34155881069794665024528409),(181,14130777953352347508762),(182,255041945107354298127053152260),(183,856686849419560108615469981700),(185,7121298993149453271197),(187,1747438439814627332),(189,38387564232361230203314217),(191,732894659248564759864371519496),(193,212),(197,1769956437951479812),(199,7139687982440575868690553035563033),(200,1121514519010189381),(203,9187514494833447706774),(204,139102516781204),(205,871574470796576251938733629505),(207,13577312605488242360365),(208,5050914273863306605059514070720623),(211,1117013668229980356),(213,4868370110340477774517897425895560),(214,1071984270166909123),(216,8670942609274681401492),(218,105563317329944),(219,15436415081),(221,12986904192492857720863),(223,1071984270166761667),(224,1783467236833591300),(225,8560325179281939660936),(226,1080969474960334912),(229,129758144225455),(230,1058472919582687407),(231,959370087072301209),(232,139652607279199),(236,76473413496160157006807132),(238,1139547609217958041),(239,16711483545),(240,111225344864161332294328365),(242,11215908654132681343016),(243,1139530565444993119),(244,886441239310459064335869993030),(245,11216124835161333661736),(246,38387453452825293060841527),(247,71335294196275858717909156),(248,13023910283277224247344),(249,9334881258197744853140),(250,9408897950511454011564),(252,871582331692271468410621853761),(260,279807093712962675748760789017),(263,213860246470686),(264,623991300118765896945674027067),(265,11437553315291882373142),(276,594281949503896124349699571768),(283,13245226149773696229417),(289,136353804124255),(295,1139543212514050236),(297,36573843294908375208787993),(299,9298240007917838966981),(301,139101912703165),(305,138552223989949),(311,11806208971939909074975),(313,13577668421745246060598),(316,215509513912350),(319,13208922725547043045482),(320,8560081978854747717768),(321,15436030057),(322,17047224511),(323,1121514519010992287),(324,13893107903),(325,67102467394089429211332672),(327,1751936541212688388),(328,1080992568865316964),(329,8043744292020939423832),(330,871582331840025592473989136472),(333,1400689308939542583),(335,14295867589),(336,136903493222553),(343,1896056129751384131),(350,1769950939722170372),(352,225328059175747842285173432324),(354,13691822274),(355,136905372786857),(356,8486502193434690511000),(357,16644571200),(360,12617996333166656823363),(362,12618144951954360098889),(365,279807697733146129391809994793),(366,4685864843627895119897),(367,9408807858725817925782),(368,136905305038960),(370,122610245099694),(371,1139539913240961237),(372,279798025736176287515788148740),(373,7527140877967991996564),(374,1720444884026400827),(375,136903896244377),(376,574462515836017383675710931080),(378,4868308193993707850536561811324987),(379,93700606421165025199521851),(381,13356014728647979868234),(388,279802256865864481424481378329),(389,131948912304215),(390,1121523315103834265),(392,31133234465862214247587872),(394,136904768659609),(396,1080983765860089951),(397,14362075190),(403,1585318751787130912),(404,1585326998124339232),(405,13577312605488242335813),(406,136905372786872),(416,4868253712239013754598837222596633),(417,188186230592479744849797677060),(420,10403119255),(422,210015244378174),(423,1148547113099542726),(424,1071984270166900939),(427,139654889947231),(428,127558852665510),(429,127558852796623),(431,9335119983616101908693),(432,12987016785233059709007),(434,99136086627472196728594502),(438,13134824933800324931652),(440,61146779985817826301106511651669286921),(451,4382532011717853905142556598740806126390181892),(453,14499483151245609754628),(454,264946674236686412472698241028),(455,6652905204122340989096021310603303),(459,75264118741675603613966487),(462,9372081014206616182887),(463,846769649685340313),(470,14228324441),(473,4464580491882179076121),(488,13208377720165559099439),(491,106390158162094171536162889),(493,1117013668229980229),(500,732933047292489057894790905892),(501,4868357726708327935125896393736293),(504,118761685827736),(505,1135043461243666541),(507,1139540462795399356),(509,11438017271274847535206),(512,99136086640991242619002948),(519,70126220802706440843501704),(521,886440030384639507981885308966),(526,1121514519011049624),(527,9372081028507380973679),(528,990912328907735242),(530,38387564200847579495866393),(531,628939433498254900680527896601),(532,140202699579566),(534,139652943790294),(535,122609909481630),(536,1589827299418234953),(537,794832768786544471128739872823),(538,14630756442),(539,136904768676009),(540,314465182945309797647527518233),(543,38386752372952306028978201),(546,7084121736438564184089),(550,8855500098359656382575),(559,115461787854225593566183548),(565,16912261174),(569,92367097438265),(571,9187451444438664585364),(572,4746613736370875427732750191829054),(575,1540279456911253535),(581,11275280489),(584,111225640025578958186094633),(603,9408902456310104449197),(609,9408915925874414665878),(610,127558852730991),(620,16644964457),(621,3416427),(626,628949710179572053143053910104),(629,12987016785231851560985),(639,129665152975591273685917721),(647,132507192090782),(649,871575682120828413507873259610),(650,132507192058014),(651,1661879945720954960),(654,105563317403681),(657,871582331249549624385353719832),(659,314465182982266336189729808409),(660,594280740135255572764123193446),(661,7896071238245738594392),(663,871574472272491429766374293590),(669,103371644043187386374094888),(674,8560081976655522889765),(677,15385093524711979917386),(678,12101573075742046625860),(681,85),(685,1787997229840891988),(692,120410819035293),(697,871585957067777768743332667465),(698,14020088505352482988091),(708,15906414786),(712,1135039063399309484),(725,31435871762646292033511462),(731,64684615583705791896158280),(732,3383639),(733,4685954937063872380966),(734,8053252101),(736,3547457),(738,3252489),(739,4169459615997910245449),(742,1932058535269662739),(744,3514711),(747,3481969),(748,1540340480276627543),(749,28413114401665662056882202),(753,38387564218867476167639113),(754,572004985794387993),(755,3449175),(756,3449113),(758,3514649),(759,3416379),(760,3219739),(762,127558852731048),(763,3416411),(764,76170813101871429049000022),(765,12618608891993600540756),(767,3449129),(768,3481897),(771,3219755),(776,3210026235240525275156),(778,3449143),(781,3547447),(782,3383611),(783,3219787),(784,38386863175029883291574331),(788,986405429940093100),(794,1720444882751332411),(795,140203773485214),(796,1540287703517159497),(797,2064456),(798,136905372663977),(799,105564391800889),(802,3449161),(803,3481929),(809,572013783363952702),(813,12987079833428014211104),(815,4685882870672667426838),(816,76170813101871429049319548),(819,106394770366069990874906716),(820,13577312605488242532429),(823,1720444882482896951),(826,8523395679381676605592),(827,3394610784961766547481),(829,38387564200831634161197094),(830,1058456974851932327),(831,3449189),(832,108505261770028966407053353),(833,1144046262788341919),(834,12885721151),(835,129758144315503),(838,34156102462244348481626153),(839,3481963),(846,3468379743009133297689),(851,15503909063),(854,12987016786332638437449),(855,13208440776058035019846),(859,623994323171292807047171244116),(860,38387859393793702656196664),(863,119855291031606),(864,9298239994720813252720),(866,53173825768897986358560526998975078432),(868,93701122830846773298651174),(869,34155954856781406968406089),(875,11474370266987869167657),(877,13577312605488175194160),(878,130857655943341),(879,911193389232974114674956894310),(881,19647258443769187041361961),(882,118210788769887),(883,309519165960660268824035516457),(884,1481740908562669641),(885,96718677764131257345040425),(887,792356889630184769490227003451),(888,1720444882482847799),(889,8539463960240040179203518294065225),(891,1144046262451822692),(892,12618608857900821184599),(897,13208377722364716572713),(899,12987016785233059700809),(901,136353804386393),(903,76171182144862936817508547),(907,139104396091548),(908,1720514711740301412),(910,111225344855152482161532969),(911,16644243545),(912,118761551593629),(914,9298140916629932441796),(916,111228259463237426821791785),(918,119855156854877),(920,83571004702809),(924,83567246254121),(925,1135012669415194657),(926,9408812373322172489902),(928,846777896559509652),(930,9150269673678358126647),(932,1139543212916703420),(934,10201538649),(936,16107118704),(938,16913399920),(940,871574472272491419320879611990),(944,11438062316067214393456),(948,136905304703000),(951,4685869359322888650774),(953,1720444882751332407),(955,1720444884228071511),(957,38387564218865824484016169),(959,119861129543775),(962,628949711139082004442771554428),(963,128656686538949),(964,1117024664688517339),(966,4464621031974131736617),(968,12987079853769784754256),(970,9372026979813489819738),(978,1135026967227105375),(1021,136904701550745),(1051,1148547663124029642),(1052,12987052825575151968288),(1054,1135039055814860873),(1093,1736825),(1095,136355549855849),(1096,16644751449),(1097,111230325530100529084858472),(1098,105564391546937),(1099,12987079835627641102361),(1100,8120705081),(1102,83569595129889),(1103,1139541012148420756),(1104,1071986469458452675),(1108,12618257548542382628919),(1110,136904634491033),(1111,93700901641088210332770345),(1112,139103053717676),(1114,3383607),(1116,1144050657679835199),(1117,1720444884228038747),(1119,11437445230550160171049),(1120,11437373172956122243097),(1121,3481959),(1123,4685981958111746515017),(1124,13355951676603929239594),(1125,1121518367436087446),(1126,1121523864859771033),(1129,4685968424769855873062),(1131,1540281106178695193),(1132,11544125607),(1133,3383679),(1134,1720444882952609847),(1135,136904768684201),(1137,1148547113099509926),(1138,9187514494833447706776),(1140,210015244476478),(1141,1121523864994226360),(1144,11437553318590484504614),(1145,2804197857371571363849),(1146,3449209),(1147,16107503721),(1148,34155364430348514710855705),(1150,1085498367852232860),(1151,76170222598873494298959937),(1153,1720444883825385534),(1154,3137889),(1156,210015244443710),(1157,12618036868861905264713),(1158,13208440776058035019814),(1159,210019606847582),(1161,981890280406597695),(1163,14966554779),(1164,13355951675504417628234),(1165,14631469146),(1166,1144046254197366884),(1170,15772410063),(1171,1720507014755377246),(1173,11437274092115052650518),(1174,11437373174605591011353),(1175,11437846086651124047894),(1176,105563317805113),(1177,13577312604388730675248),(1178,13577312605488510992457),(1179,1585314902892421152),(1181,4685954937063872184382),(1182,108207494967681377769422948),(1183,981902376712224791),(1184,1121517267924459668),(1189,1720444884228071518),(1192,1035947769586303071),(1193,138553095659610),(1197,14227906614),(1198,2810167),(1199,3449191),(1202,11437274092115052650534),(1204,13208364209916567019561),(1205,11437445232199628939305),(1207,15680241429891399876681),(1209,13577366650333239763017),(1210,4169450608248899690569),(1215,3514721),(1219,210015244443713),(1220,1724930340504141856),(1221,314470926191660845254394208311),(1223,131957302050973),(1224,1720480619295391803),(1225,1720480619295522875),(1226,11585127268431583174682),(1227,111225344864161881848815657),(1228,58034047723726486551330903),(1229,1720444883825385566),(1235,1661879945452453920),(1238,139650862145595),(1240,130857655943342),(1243,1135028616763637933),(1244,17047224383),(1245,92369178271801),(1248,14630469717),(1251,139652608213087),(1252,119861129764959),(1257,11437553315291949621270),(1258,3137857),(1263,131957099675729),(1264,9187559539076192600217),(1266,12986931216290182438985),(1267,34155954888307703603175497),(1269,1121514519010205719),(1270,12987016786332638322713),(1271,108207716049329909171789894),(1272,9372081033454244331689),(1274,128657827389637),(1275,812120101089506725772176728089),(1276,767592345487454656394670039081),(1277,6198790603742216781847),(1284,108205945161900482590728256),(1287,11806479192865622122521),(1288,9150639029325103300719),(1292,572019281995948105),(1293,120960977551519),(1296,1558297154224087069),(1298,13691838661),(1299,12685000875),(1301,1720444882952659003),(1303,257518127749484415953385586710),(1304,1139531116745236628),(1305,990910129816936596),(1308,96718751334932021290401817),(1309,1663173),(1310,11806208975237974138905),(1313,1720444884227596335),(1315,4685968450062046019646),(1318,14362960071),(1320,13872708214694414458945),(1322,1148544913002586302),(1330,1585355585829437528),(1338,74961296594593686068265022),(1341,1720444884228071486),(1342,72544183289049821477699648),(1345,76775645036653101095714920),(1346,111230030895604057850593384),(1348,1540281106246066198),(1351,2064438),(1360,121506840690840),(1361,1121517267924459716),(1362,11678343333),(1363,136904701575337),(1365,13355951676603929239626),(1366,11437553318590417281059),(1367,120960776315033),(1369,127558852591655),(1373,911158025053409130018987515937),(1374,9150666055327893995705),(1375,1058467972988494019),(1376,10470252695),(1377,89464679944441726964629529),(1382,129758144315564),(1384,170986944061534),(1386,1540287703718486089),(1388,127558852591784),(1392,1139541563380416668),(1393,1720492718285643886),(1394,130304477339796),(1395,1135028615018684588),(1398,11476992165),(1399,14094393464880412745822),(1406,16644751446),(1407,14362320982),(1408,16913186902),(1409,11806425149670294888473),(1410,1121518367436087494),(1411,13691789501),(1413,9408807860376494784662),(1414,1067474072261640340),(1415,1139528917520294041),(1419,1071983719337189542),(1421,17046683769),(1422,1143983582705688649),(1424,15436062822),(1425,118211795779737),(1426,846777896626626708),(1427,14094393462682865885246),(1428,120960709206169),(1429,1148547113099706558),(1430,1540297599121809478),(1431,136903963353241),(1433,17047347391),(1438,16913170556),(1439,136353803960409),(1441,1080990368768327751),(1442,5152326321277028183776166408863832),(1444,14130714902957698392089),(1445,1144046261109653599),(1446,1035945570563047519),(1447,117656267817055),(1448,117656268021855),(1449,1144052858179518559),(1452,17047683198),(1454,2064632),(1456,58337681405931763935813792),(1458,96719673888311237862146089),(1460,136904768675993),(1461,70730646814513209069600868),(1462,138554573144173),(1464,84630378686081858195890196),(1465,864783495015989297),(1469,2031674),(1475,15436439719),(1476,108207716346633462725738560),(1479,11585672236972045205530),(1481,696374),(1482,594281948101736400370164080734),(1483,83571004702777),(1489,279807698323495990642088534057),(1490,9372026984762097524910),(1491,1080992568865448047),(1496,115461271246285942704291899),(1497,138546988941375),(1500,14966546581),(1501,28413003779749664155688985),(1502,115759332993862430792024089),(1504,70427898832761641369804948),(1505,120960977551509),(1506,14094366441083625267294),(1509,1024054),(1510,1148544911861473449),(1513,129758144315567),(1514,16643825718),(1515,139104060408012),(1517,93700237486283552082018360),(1519,693311106615396663033671909396),(1520,1720507014486941790),(1521,14094393464882962882622),(1524,9372062999807838183486),(1525,120960977551516),(1528,1035933474257100859),(1530,4612077867333056913433),(1533,13892804757),(1534,12885925952),(1535,990912329042010314),(1538,14094393464882962882654),(1540,111225344864161881983033385),(1544,1396242341208326216),(1545,9371999958215456432232),(1551,16912678936),(1552,767593554413274295213503217719),(1553,93700385132293735796523067),(1554,93700606322072636573409339),(1559,16913317990),(1565,96718234826095758131191840),(1566,210023767457892),(1567,93701122722760382241636374),(1568,8154438278809367543972),(1570,1144019868669952033),(1572,864774695567187992),(1574,129758144315557),(1577,131956831748201),(1583,623979814437963784836619214942),(1585,11438062251187303284774),(1586,3023159),(1588,131957099700278),(1590,1736758),(1599,130857655902378),(1601,1544786355140821024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354443859709b1 0x15e02b80070112 0xcc34e80190efd 0x22640784450256) (w 0xe206ac1f1088d 0x179c16a80df85a2 0x22e436782170c2a 0x15f412c890f102e)) (q (w 0x37a071c7e9110e 0xcfc36786150bce 0x21341218a750cde 0x37e10b80071056) (w 0x90c2cc8527110d 0x1f3c2fa870b109a 0x52e3d987e91002 0x22c5ae800702b2))) (q (q (w 0x60c046804d03fa 0xadc1bb83f082a7 0x205a0acc18305c6 0x56442681530c22) (w 0x60c041808b0f66 0x1fa4400805f05fa 0x176456c4153800e 0x235c3d982311122)) (q (w 0x261c443801910b6 0x186430a85d10d9e 0x8543f4880112ca 0x52a0acc3830486) (w 0x56440b822d0456 0x52e5ae80070292 0x175c25e893510fd 0xdcc30b8bd70e92)))) (q (q (q (w 0x205c41583f112ca 0x13bc15b822b0462 0x21340d682e30bea 0x54c10282150296) (w 0xbf402b81830292 0x1c3f4880100be 0x21fa0a5cb5d0006 0x7b435688870b2e)) (q (w 0x54e1c285e70ce2 0x205c2d186ad10fd 0xf742f3867102a6 0x90c0d38891070a) (w 0x213441587e90306 0xac41718153800e 0x119c23484ef059a 0x52e02f8b5d0296))) (q (q (w 0x60c1fe82c30265 0x16a2099c05f05fa 0x1343a4804903ea 0x2f5c1588ae508ca) (w 0x56600181830702 0xc041c2895d0071 0x21e410b8891059a 0x51425c87cf15b2)) (q (w 0x22c442d81a5035e 0x205c133815907ea 0xaa440082fd0306 0x8040fd87e900be) (w 0x2d7409982430296 0x54a01cc383000e 0xb3415888870086 0x6bc56c84b90b32))))) (q (q (q (q (w 0xffc45882eb034a 0x7ec02f800705fa 0x4cc1c1814b0402 0x2d740c180390b46) (w 0x2f5c030801682a7 0x4cc0a5803902a6 0x1840ac403996ba 0x17d40a288b117ae)) (q (w 0x7ec1008039109a 0x60c02f81330296 0xe65ae800705fa 0x1f820a5c5d70cb9) (w 0x1f620a9c8531152 0x1e743dc831b02d2 0x5663f087d70fce 0x1fe028807f1029))) (q (q (w 0x14bc1c282cd08c9 0x18542f3897f05ee 0x271c48786cf0da6 0x6be019839b0002) (w 0xdb20e9c3f50841 0xc5eb8205097a 0xae4161837706e6 0x118c33f805f056e)) (q (w 0x243c29581ab0d9e 0xbf40e989c7035e 0x1a42d0859f00ae 0xd446f839b0466) (w 0xe42ca80330306 0x197c00780268357 0x14bc51084bf1192 0xbdc28982950552)))) (q (q (q (w 0x17dc26d897f00be 0x1b4c33f86150bde 0x13bc28d86cf0d9a 0x271c0d7890f0a56) (w 0xe6c034800100ae 0x16544dc803311be 0x60c2d081ab067a 0xf4a0d7c0390b3e)) (q (w 0x6bc1fa8015124a 0x167c17e81830356 0x24940e941ab8072 0x60c1fa80ef07a6) (w 0x19c0ad8358835f 0x175c49a82f683db 0x7c636786d10c2a 0x1fc1b485171269))) (q (q (w 0x42cf85b702b2 0x7d6185884a80ff 0x1fc62684bf07d5 0x8140d082f50a56) (w 0x159c2bb8033138e 0x1c1bf839b0b2a 0x42d0859f00ae 0x6ac02f8ad90562)) (q (w 0xf7417e8039035e 0x1fe0c183fd0006 0x1fc0fe83750ad5 0x2e203fc0390306) (w 0xcc4c9815903e2 0x4c2ca84bd0212 0xe0404681ff0afa 0x60c2cf805700fe)))))) (q (q (q (q (q (w 0x2b6415880010b42 0x17d401c81ab00be 0x11e4405407f8356 0xc5403f41a1908a) (w 0x22c203fc0390306 0x1eaa0d5c57d0366 0x160c01941b3888a 0x1042aa829283e3)) (q (w 0xef41cd80190b3a 0x7de0c183b71602 0x179c2aa872d00b9 0x2c044e3838509ca) (w 0xe142aa8b5280bb 0x13c36785e700a6 0x8145728aed089a 0x18a4210825506ea))) (q (q (w 0x7dc01985a700ba 0x7b40008ad9059a 0xef41cd800705fa 0x1d540c183b71602) (w 0x13e03f8039065a 0x2fac5528a271881 0x60c00a85690972 0x1a1c0f8405d865a)) (q (w 0xe142f386cf124e 0xcc02f82b7059a 0x1744e38b010736 0x1fc2d3840f0022) (w 0x13c1de8035065a 0xe40c183b705fa 0x1eac07287e08023 0xef402085550e5a)))) (q (q (q (w 0x13e0c183b71602 0xcb43aa81f70021 0x169a008c03900fe 0x8bc3aa804f0032) (w 0x4d400c816080bb 0x8bc119805d0056 0x60c1de83b70736 0xcb40fb875480bb)) (q (w 0x2ecc32f40e580ba 0x1ed43f5885d0136 0x1eac04987e082c3 0x2c02049c5551046) (w 0xf4a0b0c03302c2 0x24c0b0842106b6 0xbf4008837301ca 0xef41db8b010736))) (q (q (w 0x1fc02e832d0306 0xac04040118072 0x1eaa02ec235045e 0x24e2aa87e10146) (w 0x18cc38e85710225 0x208c27f83690d42 0x15543d587c7101e 0x2b0a051c7550306)) (q (w 0x1a84301871d0896 0x20b40c1883d09fe 0x1f4440c88690eaa 0x8d402e80a30f6a) (w 0x442b58aa7045e 0x4602b803900fe 0xe642283690111 0x25bc30b405d8fc2))))) (q (q (q (q (w 0x52c544407f925a 0x26c03f880d126a 0xf0c104407f874e 0x210c40587c302d2) (w 0x17602b805d00fe 0x201c46b814b132d 0x207c41088230f7e 0xe845dd405d80ba)) (q (w 0x212c0fa88151052 0xe1c13c405d80ba 0x3541f285c1024a 0xbfc180868d0d46) (w 0x24d420382db03c6 0x1e9c3d783a106d2 0x1da43d4879b0f46 0x1eac37087a11892))) (q (q (w 0x564084805700ba 0x2262b2801080ff 0x1e8a06ac6a707e1 0x15c02e853706d2) (w 0x22c41af405d82b2 0x17427786dd0966 0x1b4430a85d705ee 0x18fc03f890f0d9e)) (q (w 0x16840b1800105fa 0xcc4e380370306 0xdec1ee870680bb 0x12cc15881a1004a) (w 0x1fe25e818308da 0x31342ad84bf1841 0x64c10280cf0382 0xf7445883790796)))) (q (q (q (w 0xadc161800317ae 0xdbc02f807f08ba 0x17419284bd0ada 0x1b4c4bf86cd0bee) (w 0x4364814905ee 0x83449f80070b7a 0x271c48786cf0c2a 0x125c0ac863f0066)) (q (w 0xbf40d785951372 0x2242d0816301aa 0x4424d80370306 0x208c5a7843880bb) (w 0x1fe3d587c70fc2 0x20b45a983a709c9 0x1fc2aa80898f6a 0x16740198b010002))) (q (q (w 0x24c47f881880ff 0x107203fc75500fe 0x1fc072c05f05c6 0x125c02e82a10306) (w 0x17600881830936 0xfd45ff407f96ba 0x166409741138306 0x1fa41218bbb102e)) (q (w 0xbf403f88010226 0xe0c003805d0f66 0x49602e83830e16 0x1c09280d51099) (w 0x8c4592412580ba 0x85c0a4809e825f 0x150c443881708da 0x1f3c25185970b46))))))) (q (q (q (q (q (q (w 0x22c40018a25025e 0x1fa4557837f07fa 0x4940458a3110b6 0x1c0c1805d00fe) (w 0x9c406f405d8022 0x168c44388170fd2 0x4bc3e784a30b2e 0xf741fe88b10006)) (q (w 0x1fe0c1808b000e 0x128c2cb854701c5 0x37e415884d0f9e 0x2f5c1a7812f09d1) (w 0x4cc1c082b10006 0x126404585a900be 0x90c17e807f01be 0xe6c0c183bd0772))) (q (q (w 0x38e008800700ba 0x49612c80610af9 0x4403f80df01c6 0xef41dc82430736) (w 0x2d7402e8183000e 0x1fe02e8183077a 0x37e03f83bf00b9 0x24449a8c651255)) (q (w 0x2f340398b0b09de 0x18440b85a90432 0x93c25e887f0946 0xddc161800317ae) (w 0xadc3f48b5d06e6 0x1a9c415805f1002 0xbf40c187b301be 0x1740088057000e)))) (q (q (q (w 0x4402e856300fe 0xa140ea82e48023 0x168c3a4854917d2 0x6043f4878904ea) (w 0x52436684db095e 0x21e42dd85031336 0x221c008887100ae 0xf4c40084050032)) (q (w 0x15e425e83f505fa 0x50a02ec183000e 0x113c0aa8539033a 0x17bc2eb82410642) (w 0x262c0af867f12be 0x1b3c36686d104ea 0x13e42c187e900da 0x135c009887f01ba))) (q (q (w 0x15c25e857900ba 0x221c00888710e22 0x10141ec80cd0032 0x1c1e9880110ce) (w 0xbf45e183810572 0x28aa02ec18307ea 0x91c12c881702d6 0x221c400805d0afa)) (q (w 0x10141ec80cd0032 0x1c17e83f507a6 0x26da02ecb5d0306 0x90c2d540618096) (w 0x20ac1cd83b9109a 0x15c0038183155e 0x186c457880080ff 0x104c27786dc81bb))))) (q (q (q (q (w 0x54402b82fd12d2 0x37e003801110e2 0x165c06f80dd0d15 0x216c10b809f110e) (w 0x2d743f4815100ba 0x376003801110e2 0x1b442cc88bb110d 0x168c43f80df1186)) (q (w 0x4443880dd102e 0x1f3c5ae805d10b6 0x160a06ec0070fd2 0x1c17e818301ce) (w 0x243446186d116ba 0x21c40a8886709f2 0x302206fc0070022 0x3a44af844b0d36))) (q (q (w 0x44438805712d2 0x78c00387e910ce 0x23411d874081c7 0x12cc2bc807900fe) (w 0x38c27784f110f2 0x37c4438599102e 0x1f3c3f4815105fa 0x22c4003801110e2)) (q (w 0x37e0c18b5d01ba 0x1fc40b863f013d 0x21fc2cb85a3110e 0x54406e88b101be) (w 0x4443881830fd2 0x1f3c5ae805d10b6 0x1094415407f800e 0x224a04fc00707ba)))) (q (q (q (w 0x1ecc04f857d097a 0x160c36885d700ae 0x13e402e885b0816 0x1c0088871110e) (w 0x213204fcb5d04b2 0x27c587882b118e 0x2d7400888710306 0x1c443807f10ce)) (q (w 0x63a04fc52d0b52 0x23642a240dd86d2 0x12f415c8c7f089e 0x1e426f808d113e) (w 0x13bc27881d710f2 0x19fc2eb85371266 0xda406e86710ce6 0x20ac24f80350e3e))) (q (q (w 0x4443880570306 0x219c5ae805d10b6 0x1ecc25e852d00fe 0x37e0038817000e) (w 0xd944998371088d 0x1ba42eb867105f2 0xb6431c865d0bce 0x90c415889106d2)) (q (w 0x205c06f8b0f109a 0x4443880570306 0x219c5ae805d10b6 0x166425e800700fe) (w 0x4ba06fc09f16ba 0x38e04588b10af6 0x197432383db0801 0x2134071882b0c72)))))) (q (q (q (q (q (w 0x444388057161e 0x1c03f805d10b6 0x21e2074c18316ba 0xbf427784f10966) (w 0x1c008887101be 0x5e4101817c8267 0x115c36d814903ae 0x19cc4af85d70266)) (q (w 0x127c01a80dd0ce2 0x4443880570762 0x14b403f805d10b6 0x1ecc04f8599102e) (w 0x2d742be800701d2 0x37e003882b01be 0x200413386c512c9 0x19c433c86150b82))) (q (q (w 0x20ac24f803509d6 0x22c40a287e90432 0x1ecc09580df07ba 0x27c2cc881701d2) (w 0x1c00881830a5a 0x49a04fc07f16ba 0x18544bf8097064e 0x1fa436786d30432)) (q (w 0x102c3888801121e 0x1c7c40b812b10b6 0x20ac09685a30f66 0x221c205801110e2) (w 0x2d7404f887f0b2e 0x15c003805d10b6 0x2c3c45c8be880bb 0x1fc008887100ba)))) (q (q (q (w 0x27c43f85a30b2e 0x1e5ae8183000e 0x2d1202ec1b90685 0x1fe3b488290762) (w 0x10f4013807d0b99 0x207c0c4828f01a2 0x12bc0bb82e902de 0xc0c1808a2103c2)) (q (w 0x3c29c89350a6e 0x19fc36980c9150a 0x136c2fb85ef0bce 0x1b442eb86690d9a) (w 0x3014367895f127a 0x9fa007c057138e 0x1fc000800f097e 0x1b3c4af893d1712))) (q (q (w 0x4240088057180a 0x3bc4e380330b3e 0x3e00385a1000e 0x2dac504877b187d) (w 0x185461189b90c7e 0x10140488bb10d9e 0x11541668391072a 0x40c183b70212)) (q (w 0x244a013c0330a52 0x1b442c185850816 0xcc08480271186 0x3bc00880571506) (w 0x60c00785a100d2 0x1a40ee80070b3e 0x3e0038183001e 0x1f9c3e686d71849))))) (q (q (q (q (w 0x8dc381402790de 0x1c2ca800e80fb 0xaf401f8304801f 0x34c06882790c3e) (w 0xd1415681bd027a 0x115c22a823f0482 0x1b3c366895f0bde 0xe940fc403f80ae)) (q (w 0x1f240348847169a 0x1b544bf85c11606 0x1fe3d6859f0da6 0x18d41db811310a9) (w 0x167c408807f164e 0x30fa03fc0010306 0x18fc004892f16ca 0x1a41db83950122))) (q (q (w 0xcc00085a10b3e 0x1be2004c1830b2a 0xec4297409f874a 0x179c04f881f0193) (w 0x244e386d312fe 0x15c4af8455059a 0x1b3c30a86d50b82 0x168403f84f90b0a)) (q (w 0x1654008803305fa 0x92401e40d3800e 0x1b8401f8a210cd2 0x271c06987a90f56) (w 0x1b342fb8001094a 0xab41a286d10bae 0x257c22a82cd0012 0x185436a85c100ae)))) (q (q (q (w 0x1fc27c85850d9e 0x165401982fd0b42 0x3e0088007001e 0xe6c20286f90a5d) (w 0x60c1fa811307a6 0x1e8446b87d6807b 0xf4007880d1016 0x25fc2f386150012)) (q (w 0xb3436a85c10da6 0x1614367895f08aa 0x168403f84f900ae 0x165401982fd0022) (w 0x16544d64009800e 0x1c00485a10002 0x167c0348b428013 0x257c22a8027001f))) (q (q (w 0x205402b82ed0d9e 0x4008886f0b42 0x167c00485950066 0x2d2a01ec0070306) (w 0x318a01fc405160a 0xfc51586cf0c2a 0x114c00787cd0446 0x41358769059a)) (q (w 0x21bc01e85a1102a 0x242ca80330022 0x3e00381830b3e 0x1a442586531051) (w 0x1f9a01ec59f0306 0x185c461845902a2 0x3c01e87cd0ec2 0x42ca803304d6)))))))) (q (q (q (q (q (q (q (w 0x15c004881510de 0x1c2d0859f0022 0x7740718aae8013 0x24007c183077a) (w 0x14b42504009800e 0xf60c18235119a 0xf43aa85a50179 0x3d45e0403d8306)) (q (w 0x1842018ae7007f 0xcd411a88cd05de 0xf41de837d06fe 0xbaa03fc1830116) (w 0xcd403f8b07007e 0x233401e837d06fe 0x60c1de82350116 0x240038011007b))) (q (q (w 0x1fe12686e2807f 0x57c000802703c6 0x41088181051a 0x15c17e84b309de) (w 0x1c146815f0022 0x2a8c47f40278012 0x13b403f8591066e 0x60401380010352)) (q (w 0x1c0af803f0306 0x9e004875503c6 0x155439686e70001 0x13bc25d407f897a) (w 0x12f403f88691746 0x54433d80330032 0x9c61784b90e72 0x1c00882fd0eaa)))) (q (q (q (w 0xca013c03f0012 0x1fe0a888f10b36 0x8fc20e824d0cc1 0xcc13884bb0302) (w 0x166c000828d0306 0x25a422c84ef059a 0x184c30b85ef1186 0xbf4617815100fe)) (q (w 0x24003801100ae 0x9c01f873902be 0x1ec36b88f0804f 0x166c61781510066) (w 0x24003801100ae 0x1ee013803f0e72 0x30bc5b6868112d1 0x9c03d81090eaa))) (q (q (w 0x24003801100ae 0x234c13a8000804f 0x5443d5891d043a 0x442ce8033185e) (w 0x155401f8009000e 0x1ee0138555101e 0xcc20f8bb311a5 0x21cc10e81510b3a)) (q (w 0x4403d87b51032 0x9c01f8009000e 0x1fe2d2881880f7 0x1fc2aa85a5101d) (w 0x24003802700f6 0xedc31e8140804f 0x9c00480070306 0x4d42aa81b280f7))))) (q (q (q (q (w 0x1ec580859b0066 0x169401f8009000e 0x1cb4212407b800e 0x25ba03fc55503a2) (w 0x160c21286d10ade 0x247403f82c9080a 0x1eac1db859d0066 0x1fe2aa88230306)) (q (w 0x19c43bf872d13d9 0x14c01985e70032 0x1fc58082d91432 0x15543d588230762) (w 0x1a029cc2f0eaa 0x67c1a1407f8b3a 0x257c2eb83d10db6 0x1b3c368832307ca))) (q (q (w 0x21741ab845f084a 0x1c54617802700ae 0xda4434803f0f6a 0x107c00380330eaa) (w 0x34e008807b0012 0xf7455180a9032d 0xb242118405084a 0xcc1ce83b701a6)) (q (w 0x14c3da882d00fe 0x60c1468755185e 0x24003801100ae 0xe72029c07b007e) (w 0x1fe0c189f1076e 0x2a8c0418b71032d 0x289420e40d39282 0x7a2074c33501bf)))) (q (q (q (w 0x232c166842917a6 0x20c05b8091072a 0x1842c880e906fe 0x19c42f4895f01a6) (w 0x13c02080dd109e 0xec403f801910ba 0x15c17e81830e76 0x30bc03d8755000e)) (q (w 0x20b401381410022 0x206401f87b50432 0x2008c0530012 0x19e42e08041941e) (w 0x641d8885301ba 0x208c01c83b713e2 0x442aa880f0f56 0xfc0c187550282))) (q (q (w 0x1ec0048053004e 0xe5c0cb4007800e 0x9e21887068023 0x24340cf805d0db5) (w 0x2a3a01cc95f0bae 0x117a003c009000e 0x191c46d86730f22 0x261d889f70c82)) (q (w 0x27c37c83a10f45 0x207c5fa8806807f 0xc42027c7d90f46 0x1cb440788530256) (w 0x6141c640538aaa 0x15e06780d1030e 0x10ba02ec21d117d 0x2b52033c06700c6)))))) (q (q (q (q (q (w 0x1fe1b4807b9906 0xcc4e386211019 0x21742ca85a10002 0x20841d08369086a) (w 0x254a04fc8591086 0x27e429809f0b3e 0x214c04f806912a5 0x100a04fc9c11066)) (q (w 0x2de1db8aa30e42 0x2082069c2391199 0x2032074c853118e 0x1684000803305ba) (w 0x210c21a885d0b2a 0x1f7c119849b11d6 0x1654074803281eb 0x1e52074c55d00a2))) (q (q (w 0x44e1c184270b4a 0x24dc49981bb05d1 0xda426686710d36 0x203442c812b01e2) (w 0xfbc089859d0b36 0x1c04074885d07da 0x11d43ef83b1013e 0x214c41080f510aa)) (q (w 0x3c64728aa281d3 0xf7407a80e91086 0x2a8a04fc0b1013e 0x16544a940e984ae) (w 0x1a442e40f590a6 0xcc46385551086 0x2154410885301ea 0x34c24e8859061a)))) (q (q (q (w 0x27e48d809f0f52 0x34e0a789d504dd 0x23e458184331085 0x9c415080010f52) (w 0x20cc04f87c5042e 0x1f7c40680331382 0x27e42989530b42 0x157404f805112a5)) (q (w 0x27e07a805190a6 0x30f207ac4f912a1 0x214c3828823005a 0x15b42a8886503ce) (w 0x216c2058424805b 0x21fc41588710f66 0xb638f83dd005a 0x200207ac0f50631))) (q (q (w 0x160c5ac406d80da 0x2a841dc89c71312 0xdfc153839b0242 0x7bc0e3820103f6) (w 0xacc1aa80050396 0x12d425c84ef0d06 0x16642d085a300be 0x15f445883dd07ee)) (q (w 0x8b40e7411384b2 0xb607a802c8243 0x23d403689bb0ac1 0x2d640168be10d9e) (w 0x48438f8035021a 0x44c0d2818d02ba 0x12941fb857d1162 0x3ac2cc85a10b46))))) (q (q (q (q (w 0xd24372402d84b2 0xac41df80fd00de 0x17c10a822b0546 0x234102838106fa) (w 0x2e941cc406f8e3e 0x3f417883491362 0x5f433e815c81d7 0x8ac1df80eb054a)) (q (w 0xac4159801706fa 0xd40378381058a 0x36a00bc08d093e 0x5cc599811503a6) (w 0xe0406082b302e2 0x4c400e805f015e 0x8c1cf822d161e 0x137426f808d002e))) (q (q (w 0x964016857700f2 0x5e2d185a10b32 0x7640a821b0fcd 0x8e39489350f7d) (w 0x2bfa016c5511045 0x1be00c809f080e 0x1be0378b510065 0x101c0198019013d)) (q (w 0x1c52340798822 0x30603c8846815f 0x207a015c02b0659 0xc3405e40eb8336) (w 0x2f601e828d167a 0x10a400280a71195 0x16442598bd30a3e 0x2dc551804b0662)))) (q (q (q (w 0x4431b404b8032 0x2062025c04b04ae 0x206205ec0bd0b3a 0x238c0a4859d02fe) (w 0x180432382f9059a 0x21a424283b1107a 0xec3e8802f1102 0x19cc2ce866681eb)) (q (w 0x1ed441680f5021b 0x2f408640f5817a 0x3d40848b6d12de 0x22044168869090a) (w 0x2a8c3d240f590e6 0xec28c8c5f04ae 0x2f443488810032 0x3d41ee88730306))) (q (q (w 0x25fc06e8aaa8077 0x14dc34c86a109b6 0xec43d810916da 0x6404f859d1032) (w 0x12143da83b1107a 0x220441680bd10d2 0x1e9403d884e8077 0x2de12b80b680f7)) (q (w 0x3d608484ef0032 0x3d4086c3310965 0x6407480610b22 0x2da07ac10909de) (w 0x12f400c80e9021a 0x18456640b796da 0x445828aa300ea 0x147c29080050852))))))) (q (q (q (q (q (q (w 0x6425e8b6d016e 0x13ac1ee80f08023 0x4429b86a112fe 0x12143da883d01ea) (w 0x1144440882d10d2 0x2f40c188190076 0x20f400c873b00f6 0x20b405e87b50762)) (q (w 0xee2cd859d0076 0x109203ac1c902b5 0x14424980090322 0x1ee1ce88808013) (w 0xf6150830d0079 0x25fc22084050591 0x107416686af0d12 0x21a444480f107ba))) (q (q (w 0x1ed41d8888106d2 0x21cc03d83b7007a 0xe203dc63b0076 0x1b3c36883e507c2) (w 0x20f41ab845f084a 0x222438a828d105a 0x11c420f803d0f6a 0x144434888110e6)) (q (w 0xe60af803b00f6 0x1e14028c3b713e1 0xe403d803d0076 0x20f41ab80088073) (w 0xf43da88890f0a 0xec03d88731102 0x2631d80390fa2 0xec0af803d0111)))) (q (q (q (w 0xa6c4e94039909e 0x1854559821280f7 0x1bc43b786cf059a 0xec44480011766) (w 0x1fac04d87eb0936 0x1ed41d280390fa2 0xe64278009007a 0xe4004803d01c9)) (q (w 0x2041db81348013 0x1694004803d0076 0x53446940098012 0x240c140398a02) (w 0xee00382fa8013 0x1f5c408807d0f79 0x4e201ec813102a 0x54c422407d81e6))) (q (q (w 0x15602a860e8103 0xa62044c0070959 0x26e1b1843b0716 0x2de0ab826d0415) (w 0x1205ec0070791 0xe0449282b1039a 0x1c72074c317157e 0x3ce1b484ff0d42)) (q (w 0xef455780e308d5 0x60c15081830fc2 0x44e2d08a8e81eb 0x1f5c095807f0fb1) (w 0x167c3f387e30b42 0x1a43ee83a50636 0x2a3c07a879d18da 0x2a3c0348c6c80ff))))) (q (q (q (q (w 0x16544c387ec822b 0x4ac223866d11b6 0x2f2c3f585a10fae 0x1e743ee83a506d2) (w 0x1f6408a831b01ea 0x45416387e6822b 0x167c547407f80fe 0x10140548392822b)) (q (w 0x1f640ac8169076e 0x1f843eb80f50f3a 0x4543f3807f0f72 0x3a208acb930fb6) (w 0x44c08a40e99786 0x167c01587ea822b 0x562096c7e7024f 0x14b403f80f50b42))) (q (q (w 0x2f2c3f5812d0263 0x26e45a48990825b 0x1ee407a879d0faa 0x4ce3eb87ed00fe) (w 0x10145818b2b1371 0x3cc0b4863318d2 0x3d43ce828709fe 0x44c3eb812d022a)) (q (w 0x1ee409387e70926 0x256c3f087d900fe 0x3c4098407f8fc2 0x1f9c0c1807f01ea) (w 0xfd45e587eb0b3e 0x1fe5e587eb0306 0x1fc35f81130265 0x1fac2cf87e70afe)))) (q (q (q (w 0x16543f6407f9796 0x2f5403fca8f00fe 0xa442d40f38fc2 0x67c0f24029813e) (w 0x3d60198886813f 0x2f2089c0011001 0x18ea08ac5f707c6 0x307c5808c2f00a6)) (q (w 0x49e1db847680a7 0xdec39283390219 0xdfc1618402821b 0xda428e412d86fa) (w 0xdfa098c4410886 0x37e1db812701be 0x4ce36685f70179 0x2203bc0770305))) (q (q (w 0x16745fe41358aaa 0x25ac08a86128283 0x50400080190052 0x50e2ca80088283) (w 0x7f406f41418282 0x12842ca88eb0096 0x1bc0a141498b36 0x52e0a0815f0292)) (q (w 0x85c004859f0451 0x4405806f04ce 0x25cc611414d82be 0x186c34d8c251822) (w 0x314c22d868b12be 0x24166859b0212 0x40a68595160a 0x504202815102be)))))) (q (q (q (q (q (w 0x2c020a0c59d0296 0x283c3b4414b8b2a 0x175c2e08935029b 0x42ba86c30d8e) (w 0x11ec2e0814c829f 0x2db42ba814f0d8e 0xf8c00481090002 0xa40048bfd0012)) (q (w 0x16742ca859b0032 0x12bc02b8240829b 0x1aec347861d1232 0x99c12685750d86) (w 0xf8c260859d100e 0x1bd441480690012 0x4240a687bf104e 0x64014814b0b36))) (q (q (w 0x12a02bc1410002 0xcc4566404b80d2 0x37c2c880f90806 0x1a402580f100c2) (w 0x12e00c859b0292 0x264202bc0570296 0x9340378a3913aa 0x1e9c10c80011016)) (q (w 0x10400440619016 0x225c0a340418b3e 0x18044bf816502ce 0x185c30c850b0a12) (w 0x54402e802f11a6 0x201c3de83b10902 0x14b400082750082 0x10cc07883dd183e)))) (q (q (q (w 0xbe01982a10b3e 0xbe01782a10c7d 0x27e44e989fb17b5 0x1fa020c00100fe) (w 0x167c617859b005e 0x1dcc014402f8306 0x18ac21988db00b6 0x28f44f087ac80b7)) (q (w 0xbc43781e300b6 0x1fc10b800117e2 0x50a02dc7c91022 0x16c07a88610aaa) (w 0x5a4430405b8aba 0x146034805080bb 0x2207cc0070a95 0x5062cf802b8056))) (q (q (w 0x46e1db811b00bd 0x1a620a1c59501e9 0x24c00440f981f2 0x162049c7fb0706) (w 0xe844f282d508fe 0x28843d086e10172 0x25fc17b808111ae 0x18542f385f70bae)) (q (w 0x1b3c36686d10da6 0x24c2ca80330de2 0x1fec03c83830002 0x1660a0807f0052) (w 0x23dc2eb80230ea9 0x2db40848ae30da2 0x64019801501de 0xc5c50d80e88103))))) (q (q (q (q (w 0xf7435680b88127 0x18544bf82f70126 0x264402f86cf0da6 0xe0c000808100fe) (w 0x6401987fb00f2 0x1660c1814100b2 0x17dc49589eb0791 0x4317862d0c2a)) (q (w 0x1e6c37586ee8103 0x9340038081141e 0x241f1807f0002 0x22040c63f0306) (w 0xac0e280a38146 0xa40c188eb0102 0x2da401585a70032 0xac0514081886e))) (q (q (w 0x28e040849b08de 0xb8441a84cd0d6d 0xa41f180a302c6 0xac00485570032) (w 0x169c040849b006e 0x1640048aff0056 0x236c46e807e8057 0x212c000852f0cda)) (q (w 0x2724173811c8103 0x1643fd8081080a 0xcc553839b0b3e 0x28e2040c02b0b2a) (w 0x8640958c3b0246 0x20604081828147 0x8440f813b1585 0xd3413c85f10c0e)))) (q (q (q (w 0x17bc46d89d314f6 0x18b431585ff0c2a 0x34c581843f0c5e 0x85c135803903c6) (w 0x167c425800100fe 0x1fec0c140219016 0x2043e180210f4e 0x15740a180590056)) (q (w 0x12fc5ca40218056 0x941b4853d16e6 0x2bba012c8f70046 0x102c012869711b6) (w 0x167c3fd80ef0052 0x1654019802100d2 0x11842fa40258056 0x1fec012811b07e2))) (q (q (w 0x840158069076e 0x20740bd87c0804b 0x940c140399012 0x1660728182804b) (w 0xac2cf802505c2 0xe441d40258042 0x148c09883408073 0x1b4c4bf803907be)) (q (w 0x102c1d680010b06 0x16401040398052 0x1d458b805e80b3 0x11c04381f280eb) (w 0x16411a807515c2 0x13bc08484c50936 0xac2cf8021004a 0xeec1de85fa8043))))))))) (q (q (q (q (q (q (q (q (w 0x102c00489f10aae 0xcc01088ad0052 0xae0718b2e804b 0x1b3c2f3800f0049) (w 0x22b4014840b121e 0x3e019802103be 0x6c2012c1290109 0x5d4023c20504c6)) (q (w 0xef40458595006e 0x3c0c18163119a 0x130c31b400f846a 0x164387810c80b3) (w 0x12c02f80ab01b2 0x84023807d011a 0x11e2cd8019001e 0x11c1cd83b700a5))) (q (q (w 0x2400c800f0042 0xe6c0298008808f 0x14e00c800f0042 0xdf451d85911599) (w 0x12840a2820106fe 0xedc02940758ad6 0x166c010804700ea 0xe843798670808f)) (q (w 0x1b042fc806f0ae6 0x11c119804b009e 0x400c80290b36 0x11e004800f0042) (w 0x26e431f8ad10081 0x8400780418066 0x2662025c00900de 0x3c02589f10736)))) (q (q (q (w 0x24023803300de 0x12c030807e8097 0x11c0198009001e 0x12c028802e8097) (w 0x11e01080470b4e 0x2094437805d0f59 0x28a025c8110f92 0x2d3c37e87a70cd2)) (q (w 0x1e420a841701c2 0x3243d340538002 0x13e423d8053013a 0x25fc2e082f707f6) (w 0x1b4c36a86150bae 0x2e459386cf0da2 0xcc010807f1372 0x167c00780538002))) (q (q (w 0x23aa02ec0470b2a 0x1a425080df03fa 0x84023859f00ba 0x24142c3400f801e) (w 0x17644e880e808f 0x13aa007c00f0305 0x19b43cd87bf07ba 0x104038815101e2)) (q (w 0x234c01e80390a52 0xcc4dc8a830816 0x842cf8c530212 0x18fc00780ef0052) (w 0x1b0201cc59500fe 0xe0c03c804f0d96 0xf8c000807f00ae 0xf600480190052))))) (q (q (q (q (w 0x60a020c3a50f45 0xf601c8021007a 0xf402d80c10095 0xf601c85a70042) (w 0x2401e802f1825 0x6dc010800f0072 0xbe01e859b0042 0x20443d68bf5108d)) (q (w 0xf600c80288073 0x12e2b68bf5183d 0x11d401989b91275 0x204c53e880f0b36) (w 0x11402782d90096 0x8403f8039001e 0xe62b68b010002 0x242cf859500a5))) (q (q (w 0xec440f40398072 0xe403b802e808b 0x13e02881828097 0x175c34780891509) (w 0x2ff41f185750d86 0x23ac004801108de 0xa4027818300d2 0xe40258109002a)) (q (w 0x84000802f0466 0x3ec096400f801e 0x5d4015820500be 0xef404582ef006e) (w 0x3c11a8163119a 0xe84020400f8306 0x4402287a68023 0x862d0800e8023)))) (q (q (q (w 0xae00785a10c75 0xaa017c5a5001d 0x168400440398ca6 0x6408a80288083) (w 0x24037890b0cb2 0xac1d383830b2a 0x12e23a85aa808b 0xcc01c827500fd)) (q (w 0xd5a01cc001008a 0x2403788eb016a 0x10140078183045e 0x1d52022c00f0b42) (w 0xac07883dd084a 0x2c4228802f0306 0xcc0108b01008a 0x3c2ce84510072))) (q (q (w 0x13e2ce800e8073 0x1da401583a1020d 0x13c0228033005e 0x482022c4510072) (w 0x49c01b8175160e 0x2c0460f808b018e 0x11405985a10ad6 0x3c0c1822f0072)) (q (w 0x3c03780408073 0xa435380b48083 0x2c142ce80330816 0x8bc202804111d6) (w 0x352020c183001e 0x2c840c183b70ff6 0x3c2d080090072 0xe601c8b20808b)))))) (q (q (q (q (q (w 0x8601c80210011 0xe600785a10269 0x60c010809300bd 0x540828110809f) (w 0xbc00c80330042 0x13c00785a10012 0x175c4bf844107ba 0x1fc46e86d10da6)) (q (w 0x6401980410002 0x843fd80450022 0xe401583690306 0x3c2d08754802b) (w 0xf5a00ac015005e 0x114015884b0022 0x5401480210ff6 0x161c369897f0012))) (q (q (w 0x1684020800104ea 0x1fc017800f0306 0x235c35687688033 0x54014802b07c6) (w 0x25fc36785e70012 0x413a85870da6 0xbc00785a10082 0x3d2000c01900fe)) (q (w 0x157400780010b3a 0x2d72004c2cb0003 0x1d1440b400f8002 0x5600089310fd2) (w 0x224200cc05d0891 0x444740218002 0xbe00084a28057 0x127a019c00110cd)))) (q (q (q (w 0x443840398002 0x11600087b28083 0xefa027c0011099 0x441540518002) (w 0x15e000887e80a7 0x21e202dc0010fd1 0x42d440618002 0x1be000881680d3)) (q (w 0x1f3a038c0010e21 0x411d40758002 0x1e6000871e80ef 0x2bf203ec0011579) (w 0x45bd407f8002 0x2160008b8e8103 0x69a043c001167d 0x445c40898002))) (q (q (w 0x27600088ae8127 0x32a051c00107e5 0x426c40b18002 0x1b6000806c8167) (w 0x90a05ac00101cd 0x450840b98002 0x3060468b0c8003 0x15a063c7310065)) (q (w 0x8ac175401d803a 0x32e00385da8193 0x15a062c0870189 0xec406e40d38ea2) (w 0x21e0438bde81bb 0xa206fc30f0051 0x108c01440e5862e 0x3a61fc802881cf))))) (q (q (q (q (w 0xa2077c3f50051 0xf4c01440f187aa 0xa61ec802881f7 0xc72082c3c10859) (w 0xf0406d41078782 0x3661e080d881b7 0x21a008c0110eb1 0x2b40f54087802a)) (q (w 0x16c10b8074815b 0x2794012410988e6 0x2a086c369088e 0x1124206840907ca) (w 0xbcc19588f31072 0x67c24883af05f2 0x2e1b4853d03b6 0x112419483e505d1))) (q (q (w 0x4ac19580308223 0x2942e28111004a 0x2c16b810d081a 0x124429b853d03b6) (w 0xca005c369075e 0x960308057097e 0xc601285970145 0x9e415d82cf055d)) (q (w 0x61c0c480d10582 0x62c11f82410952 0x18d2052c4c90996 0x33c04a410d8d9a) (w 0x141c25383cd01a2 0x3441e740958a0a 0x2541f2818b04f2 0x102c2828507094e)))) (q (q (q (w 0x29402940958bee 0xf241f283cf047a 0x136c2fb85ef0962 0x132c04a858b0d9e) (w 0x102c03880610992 0xc407a806f04d6 0x3d4037810d000e 0x35a003c1130062)) (q (w 0x18402080010176 0x2961978bd6812b 0x2ee36685ef0109 0x2d4089826b0b0e) (w 0x2940778029019a 0x3bc2be82470702 0x3c206bc0f500de 0x4364fa878717f6))) (q (q (w 0x44607d8bb90051 0x45602280151471 0x1704045824700de 0x39c02789090daa) (w 0x3d4037811304d6 0x243c00a8bbc81cf 0x39c21783b9008a 0x1bc07a840506a6)) (q (w 0xe62073c113048e 0x2ec484411b8d4e 0x334560811b009e 0x4341bd80e701e2) (w 0x91c06b80f70222 0x44c13580ef0afa 0x14a05dc0f500de 0x39e07a804f012a))))))) (q (q (q (q (q (q (w 0xdec07383b90229 0x17041238111021a 0x18402089030daa 0x3d4037811304d6) (w 0xa4066808481cf 0x17bc0738381014a 0x2ec02089030d9a 0x15f4123811304d6)) (q (w 0x12f4037800701de 0x6c030803101ea 0x28c01285a30146 0xbf407d40078aa6) (w 0x1e0038032804b 0x8416889e50581 0xc60298071009e 0x902042c2750225))) (q (q (w 0xada051c447078a 0x37c07d40e785c6 0x290c02a80ac81ef 0x10542c0853d033e) (w 0x27c36d4055882e 0x101407d409f86d2 0xa448b80fa815b 0x102c02389ec821b)) (q (w 0xe02023c3dd01de 0x15fc03441119476 0x4c0768110822b 0x29ec42440ed81de) (w 0x46c5f1411183ea 0x3bc078898f1582 0x3ec07880ed0222 0x3bc2be84050822)))) (q (q (q (w 0x442076c58711d2 0x37c5608ba70236 0x242420280fb01e2 0x96c12e85870b0a) (w 0x23a4077811501da 0x3ee0fe81c281db 0x2184148800b1045 0x34004855110ca)) (q (w 0x175c32385ed12fe 0xac2b086b10d66 0x25fc06e89188223 0x24d434c86a109b6) (w 0x104022805309e2 0x1bc02b8061000e 0x4762a88290822b 0x426084889500dd))) (q (q (w 0x252091c1990005 0x150415884d708ca 0xe042be80690a8e 0x48c097805f1162) (w 0x2264019804f00a6 0x424587808b0012 0xc6a093c57f002a 0x4b605c80e10436)) (q (w 0x20da09ac8990011 0xe0425e80071476 0x1c1c22383dd1576 0x4ee0298369007a) (w 0x102097c25f025d 0x81c4c7804b069e 0x16c02780530b2e 0x4d402680f50066))))) (q (q (q (q (w 0x17c19b82b1024e 0x28ec010812d0afa 0x22c09788b10702 0x12e00a8109161e) (w 0xe04025829f0005 0x424045812f1162 0x4ec020404b802a 0x175c32386710a9a)) (q (w 0x74059865d0bce 0x8409685970712 0x4bc45883810572 0x14c027806f0116) (w 0x12c00a8109161e 0x49c07a4015826a 0x2ba00ac135002a 0x1c5c03440018002))) (q (q (w 0x15443d5401d811a 0x426028837c8097 0x1c5c06081ad0001 0x91c2be824f0e92) (w 0x2ca4022812b0532 0x1b542e0800700c2 0x35c2a3835a8003 0x2540148117000a)) (q (w 0x22c1c080531476 0x41403385e5008a 0xcc00a8001009e 0x9c420285870afe) (w 0x46a033c05b00de 0x240c07880410692 0x9c403080010ee6 0x1bc00a8b2900b6)))) (q (q (q (w 0xb0405d400180ce 0x254168813d030a 0x14c0108995047e 0x44c18f824711e2) (w 0x1c400a8bd70afa 0x2e4138857f0066 0x17bc36785e70c2a 0x4027866f0d9a)) (q (w 0x19e030806f00b6 0x22c1c081bf0b11 0xcc02980950177 0x19c2a38541009e) (w 0x402785e5008a 0x4ca000c06f00b6 0xf7407787730816 0x16c037800100cf))) (q (q (w 0x402180ae8003 0x18402d806f04e2 0x269c49a4001800e 0x14c059807906d2) (w 0x374555409580ae 0x1a6435084db12fe 0x4642c940af926a 0xba06bc4291616)) (q (w 0x6b417180d7179a 0x45405784ef00be 0xcc03780530166 0x15c030803d000e) (w 0x407a80450b2e 0x1a741b48052815f 0x4ac057804f0172 0x15c02d806f008a)))))) (q (q (q (q (q (w 0x2be00080f50b2e 0x2b9206bc0f91269 0x1624158804d00fa 0x15f4026c381066e) (w 0x14fa03ec08b0b2e 0x9e41748387017e 0x99c06580d1019e 0x91c0018113063e)) (q (w 0x13bc27b84f500fa 0xda44ba804101ae 0x16c03880530166 0x2e42cb80570066) (w 0x2bc01e8b29009e 0x18403780150092 0x407a8597000e 0x1042fa804e80fb))) (q (q (w 0x257c4bf87030e0e 0xbc499869b0d42 0x23dc01e805b00a6 0x4bc02b807503c6) (w 0xf7445880af0116 0x1c030806f00fa 0x600080f50b2e 0x1dcc06680df0051)) (q (w 0x18ac2f788db0482 0x44c1238a390c5a 0x19c02d8bd70afa 0x16c0378015008a) (w 0x24c07a800109ae 0xc408040298b2e 0xa5c09e8129032a 0x82c4ca823f0532)))) (q (q (q (w 0x179c2f7897f0b82 0x1b4c36a80a10c2a 0x261c03d86cf0d9a 0x44c123804f0172) (w 0x22c02d857d1466 0x28ec591803080cf 0x2b842598181048a 0x2ab4089809d0a1a)) (q (w 0x18542f385ef12fe 0x1d436786cd0da6 0x38c3b9840b0326 0x19c07788b107fe) (w 0x135c07a80930052 0x16c03780150b2e 0x82a014c001094a 0x19c430a8645071e))) (q (q (w 0x1e40598447012a 0xc602b805306d2 0x19e1a4810f0151 0x14401884050732) (w 0xac41a7837d0082 0xe0415c85891476 0x4c2be808d097a 0x25fc051403180b6)) (q (w 0xc2431686330bde 0xda401882470532 0x4ac02b805300f2 0x44c02d8267008a) (w 0x1a40378015007a 0x5e2018c0290002 0x23a03dc039170e 0x1ec595867505c6))))) (q (q (q (q (w 0x6ac0c6842900be 0xa7403a81d7028a 0x13ac33c85c11606 0x99c0958053006a) (w 0x15c33b804f0226 0x15dc02d803d008a 0xc41ee88b10af6 0x4034806f002a)) (q (w 0x5b451740318052 0x171c16c85ab09f6 0x28ec158834f0082 0x17c1c082a90572) (w 0x14c059802106d2 0x2e402b805b00e2 0x12f40458a33009e 0x14641a840718afa))) (q (q (w 0x42c1c0407b906e 0x22c038825f0af2 0xac425b873c80e3 0x2c8c1dc8a3b058a) (w 0x13bc1a8883680fb 0x13c01382db0082 0x15c029802f00fa 0x15dc0718075007a)) (q (w 0x1c41ee88b107fa 0x403780690062 0x178c07a40018052 0x15f40608012804f) (w 0x7600e83808053 0x2b2018c2830ac1 0x1aa446d8bc511d2 0x2c6c037c9b90062)))) (q (q (q (w 0x150451d82c5035a 0x1a400e84e10a8e 0x2ca403c80150afa 0x26e4474401d8002) (w 0x1c635488db0132 0x9e2047c0790062 0xa6414e838b0372 0xf8432d8965012e)) (q (w 0x208c3f0805d0ff2 0x342a880bd0f56 0x17a430a85f712fe 0x1b3c36686d30162) (w 0x1e44dc88e90816 0x25615883f08127 0x22405d8a3b00dd 0x151c0108001002a))) (q (q (w 0x1c5c04681090a82 0x2c6c00e857d00d2 0x23a458d401d8002 0x212c1388a7a80df) (w 0x2bba04bc8490fba 0xbdc3ff409d8832 0x236c04e80968143 0x25e05985610d52)) (q (w 0x4240418551010d 0x842b086b30bda 0x1e3429d40878166 0x2b645c48c110ec2) (w 0xac4203812f005e 0xcdc2c4807f09d2 0x22d435888c3097a 0x842b086a90b72)))))))) (q (q (q (q (w 0x21c04580890166 0x165c01e8001002a 0x295203fc01d0afa 0x39c19981070512) (w 0x3ea043c03d00be 0x8a04ec0350402 0xe404e8761023a 0x1ac42eb8381010e)) (q (w 0x1e42b086a9116a 0x8e25e80b31652 0xe64048892b0011 0xddc088804d0b1a) (w 0x20415883f101e6 0x1aa445a80230b12 0x1fc59480790ac2 0x12401e8001002a))) (q (q (w 0x742be85970166 0x15f426b8068803b 0x36c07e4023803a 0x19c5858063026e) (w 0xa408483810562 0xa601e8013011a 0x16241588a3b069d 0x18e443040498afa)) (q (w 0x1242a88823108a 0x158435485b9007a 0x540118b290042 0x15f426b80b30002) (w 0xa45948089003a 0x2200ec01d0046 0x312011c099012e 0x102c42840298aa2)))) (q (q (q (w 0xfc008403d880e 0x1acc2dc897f007a 0x4603c80310d52 0x1441bf80830051) (w 0xecc00440298002 0xf4232846f0096 0xa1406c811f0a2a 0xa416280ab0562)) (q (w 0x5408280230022 0xff407783dd0002 0x741ff813900f2 0x8e2058b1a8023) (w 0x41c03283530ce9 0x5402f808f01ce 0x741fe80ef0002 0x25416240298022))) (w 0xff4008802906e6 0x11803a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516674680),(1,16980213949),(2,13825851550),(3,15704457325),(4,1572928),(5,4103816288603061617950419410713982091032797188),(6,1261091464453488645),(7,252),(8,76776124651989673306456216),(9,1139539913106489500),(10,139102516674617),(11,1139539913777782977),(12,106392556360413796958404688),(13,14228062292),(14,1139531666299551932),(15,13577348635934931648585),(16,1753177),(17,139646097678427),(18,122060555370571),(19,628909811901007721523867009097),(21,16108011625),(22,991304),(23,16108036264),(24,1693479911849394232),(25,983140),(26,1245321),(27,1376393),(28,16108036326),(29,1630372891680661605),(32,15436021862),(33,1080992561953177711),(34,10201530392),(35,626464460888821122041110839321),(37,10201538584),(39,14362280022),(40,14564376728),(41,983112),(42,63478101039934802716114156096370237480),(43,16107110512),(44,9408915967106167816342),(45,983094),(46,105563317633057),(47,194),(48,15704457322),(52,17047617728),(53,210015244632155),(54,9372026979810133606494),(55,1720514703753175102),(56,207274989060187),(57,71939609631215273861562516),(58,11275272232),(59,105565532782744),(60,1245273),(61,9408902456312118173910),(62,631420755329839308994914918553),(66,69827041943607),(73,628931574004696903936081666104),(76,2080894),(77,65304815899240251696522036254498816004),(79,61150653938433338437306027396468949032),(80,11438062307271121240176),(82,1139540462862426309),(84,10604445847),(85,14362542231),(89,1966185),(90,9335011879076861247583),(91,11437445232199427612719),(92,14362280031),(97,534855083818340935043606806664),(99,10201366617),(100,918840438198337684),(105,1966192),(106,127008090284184),(108,10470252635),(112,117660629852224),(113,1139532216055177369),(114,129206240960602),(116,139103053652058),(117,106393368017160187004239937),(118,14094452014975512731710),(119,139103053717594),(121,54),(122,17046683768),(123,1058467972988379226),(129,12986922203042607013913),(130,139652943757403),(134,120959836323930),(137,983098),(144,959372836119806105),(145,139102516650132),(146,1139537714083274921),(151,1139505824823189652),(152,106392556360420943918235736),(156,105563922071704),(174,15436464295),(193,212),(218,105563317329944),(225,8560325179281939660936),(236,76473413496160157006807132),(263,213860246470686),(297,36573843294908375208787993),(313,13577668421745246060598),(316,215509513912350),(320,8560081978854747717768),(322,17047224511),(325,67102467394089429211332672),(354,13691822274),(367,9408807858725817925782),(381,13356014728647979868234),(432,12987016785233059709007),(473,4464580491882179076121),(488,13208377720165559099439),(500,732933047292489057894790905892),(504,118761685827736),(581,11275280489),(621,3416427),(629,12987016785231851560985),(647,132507192090782),(732,3383639),(736,3547457),(747,3481969),(753,38387564218867476167639113),(758,3514649),(762,127558852731048),(768,3481897),(778,3449143),(795,140203773485214),(803,3481929),(834,12885721151),(860,38387859393793702656196664),(877,13577312605488175194160),(879,911193389232974114674956894310),(891,1144046262451822692),(899,12987016785233059700809),(908,1720514711740301412),(928,846777896559509652),(934,10201538649),(936,16107118704),(944,11438062316067214393456),(955,1720444884228071511),(966,4464621031974131736617),(1093,1736825),(1104,1071986469458452675),(1112,139103053717676),(1114,3383607),(1120,11437373172956122243097),(1121,3481959),(1133,3383679),(1134,1720444882952609847),(1140,210015244476478),(1146,3449209),(1147,16107503721),(1150,1085498367852232860),(1171,1720507014755377246),(1173,11437274092115052650518),(1178,13577312605488510992457),(1189,1720444884228071518),(1204,13208364209916567019561),(1215,3514721),(1244,17047224383),(1245,92369178271801),(1263,131957099675729),(1267,34155954888307703603175497),(1271,108207716049329909171789894),(1318,14362960071),(1320,13872708214694414458945),(1330,1585355585829437528),(1388,127558852591784),(1392,1139541563380416668),(1398,11476992165),(1414,1067474072261640340),(1415,1139528917520294041),(1422,1143983582705688649),(1425,118211795779737),(1430,1540297599121809478),(1447,117656267817055),(1456,58337681405931763935813792),(1483,83571004702777),(1515,139104060408012),(1517,93700237486283552082018360),(1544,1396242341208326216),(1570,1144019868669952033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2223197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1ba014c55100b9 0x158435488db1372 0x2944016403d8042 0x4bc24580710012) (w 0x3bc00080110116 0x382008c01d1162 0x284098840701d6 0x1aa445a80ef07ba)) (q (w 0x1e42b086b312fe 0x5400e85970166 0x13ac432402d8002 0x15443d5880f1046) (w 0x1e42b086b312fe 0x2cc1ee8001002a 0xfe00e80110b2e 0x1d845ed87071821))) (q (q (w 0x1f0c25f878c8093 0x211440f880b1096 0x2b641668b2d1092 0x22d42dc897f0092) (w 0x842b086a90d66 0x3bc1ee8001002a 0x22c4097802f0166 0x442cb803f0116)) (q (w 0x10140ec404d803a 0xee416282b10722 0x165c01f804d1646 0xff41ee80010022) (w 0x6340024011803a 0x143c47e8ae10626 0xa1406c811e800b 0x1a400281390156)))) (q (q (q (w 0x3bc08288b107fe 0x3114221403f80be 0x236c4bf802311d2 0x26e401886a90d66) (w 0xf74000801501aa 0xfc1ba807901de 0x1ca011c01d0022 0x13602f850d05c6)) (q (w 0x2dc204809b04f1 0x201424483b30206 0x21ac3db87ed10ea 0x23a4006882f1036) (w 0x22d42f6897f0b82 0x1aa435986b511b6 0x18c07f804d0062 0x544dc805f000a))) (q (q (w 0x22c407783dd0002 0xfc1ff807900d2 0x8e00e80110046 0xb1400280a70185) (w 0xdc01e8b230772 0x8c045812f0916 0x3bc000801500d2 0x22c400883fd07fe)) (q (w 0x27bc00c4005803a 0x34c60883690dbe 0x12cc01c84ef0386 0x7f416682b505c6) (w 0x17c016820107e2 0x22c426f83dd06ea 0x230c2eb80350022 0x25fc35488b50d62))))) (q (q (q (q (w 0x2cc03c85610d66 0x5400e80050b2e 0x16445040238002 0xb602880ab06fe) (w 0xb8c570818d00e5 0x2b82018c05f0a32 0x2a431b82df031a 0x24ac27587fe806f)) (q (w 0x1acc4bf86a9116a 0x205436d828a807b 0xf635885d7007a 0xf4403892b0fe1) (w 0x244079820d036a 0x12d4277858f00b2 0x15fc25281d70346 0x27a01ec6a9116a))) (q (q (w 0x83c00589690c16 0xd841b4801907a2 0x12d42778c1104e6 0x81409f81a507d2) (w 0xf414080770ec2 0x18c07f842b02ba 0xb40188039006e 0x3bc1ee805f01b2)) (q (w 0xd400888b109be 0x18042eb83ff0272 0x22d435888c30c8e 0x17b4006897f0d52) (w 0x165c05985610d66 0x7403c8001000a 0x122005c023002a 0x1acc45a897f00f6)))) (q (q (q (w 0xbc01085610d52 0x2c045812f00fa 0x137c00285970166 0x3bc45883fd0022) (w 0x400a801d07ba 0x2e58e882e800b 0x7fc1c080a50219 0xff403484e104c2)) (q (w 0x206a001c0050006 0x236c474882f04a6 0x1e42b0804b0d52 0x2c0498008801b) (w 0x400a8003001a 0xe00289b9048e 0x1a12005c0290531 0x1704005400d8aa2))) (q (q (w 0x1e405985610d6a 0x54123800d0012 0xc2cb80050002 0x404581228003) (w 0x3a407b4001800a 0x40c14003880a 0xbec20280248003 0x1544ef80ef1296)) (q (w 0x249c38c80ed0816 0x1aa426d85d711b6 0x414686ab0d62 0x1582002c0b302be) (w 0x14004c551172e 0x2d82002c0b30ea2 0x23a4132858114ca 0x1acc46d897f00d6)))))) (q (q (q (q (q (w 0x3bc45880090d52 0x964115812507ba 0x400280170166 0x17d2002c88b0e9a) (w 0x23745a78009805e 0x1aa435c88db10c2 0x31c3fc856104ea 0x26ec47b85510fc2)) (q (w 0x492002c751000a 0x2e000801701c6 0x137c25c85f51499 0x1d04576802f15b2) (w 0x22c09080170016 0x36000822d04b2 0x1f1a008c0050306 0x12f410f857d01c6))) (q (q (w 0x222c1d7801f0ac2 0x175c12c80b31046 0x1c6436786d111ea 0x15443f080110dee) (w 0x163a880050002 0x96404680ef0025 0xdd41f840118002 0xff41ff82e30192)) (q (w 0x4e000812500be 0x2002c0050131 0x166400240158b32 0x2c3c00940058002) (w 0x4e0008183002e 0x420580ef0249 0x14c05985e28033 0x6400ec03300ae)))) (q (q (q (w 0x184000859901ea 0x660c180050026 0x1a6417e84db05f5 0x14c00e8935016a) (w 0x76002803300ae 0x10c0c180190056 0x3d4009800700c2 0x4e00080050b32)) (q (w 0x4c00cc5a30001 0x49404280468027 0x60c00280570002 0x3d4029805b008a) (w 0x60a00fc015000a 0x9a005c01f0016 0x14c00580610b32 0xcc02b80010166))) (q (q (w 0x2e00280130172 0x1ddc36684db0075 0x6c05c89e6803f 0x15c0008053002e) (w 0x2c0028041009e 0x2e00980050066 0xcc009801f009d 0x1402b800b00c2)) (q (w 0x2c00a80f48017 0x72005c019000a 0x1c03080f509e6 0x64002805711ee) (w 0x1e0c180150016 0x8744608009009d 0x2c036827500ea 0x16c46e86cf0c2a))))) (q (q (w 0x168c00280f50226 0x32004c0150002 0x2c32005c0010b46 0x440778bd701ca) (w 0x242058003016a 0x1407a800b008a 0x60c00a80070b46 0xf0002)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4087 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u90 (R u89 Z1303 89) 90),(R Z2377 u112 112),Z3512⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4163,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1570,Z2657,Z3784⟩,⟨(R u7 Z688 7),Z1866,Z2815,Z3921⟩,⟨Z1004,(R (R Z2168 u105 105) u122 122),Z3231,(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4104 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1385,Z2420,Z3595⟩,⟨Z490,(R u128 Z1628 128),(R (R Z2696 u100 100) u114 114),Z3831⟩,⟨Z739,(R u6 Z1909 6),Z2847,Z3942⟩,⟨(R u6 Z1077 6),(R u48 Z2228 48),(R u128 Z3303 128),Z4019⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4122,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1451 u25 25) u61 61),(R (R u48 Z2456 48) u64 64),Z3652⟩,⟨Z574,Z1718,Z2755,Z3876⟩,⟨Z858,(R u7 Z1967 7),(R u128 Z2887 128),Z3960⟩,⟨(R u71 Z1139 71),Z2276,Z3339,Z4037⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4147 u114 114),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u90 Z1526 90),Z2630,Z3724⟩,⟨(R u6 Z641 6),Z1784,Z2793,Z3903⟩,⟨Z957,(R u48 Z2019 48),(R (R Z3077 u59 59) u64 64),Z3980⟩,⟨Z1178,(R u48 Z2331 48),Z3415,(R (R Z4070 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4091,Z35,Z35⟩,Z1339,(R u48 Z2384 48),Z3522⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,(R Z1584 u93 93),Z2661,Z3791⟩,⟨(R u7 Z706 7),Z1881,Z2823,Z3927⟩,⟨Z1022,(R (R Z2193 u41 41) u59 59),(R (R Z3235 u61 61) u64 64),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4109 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1395,Z2425,Z3613⟩,⟨(R (R Z521 u73 73) u91 91),Z1640,Z2710,Z3858⟩,⟨(R u48 Z755 48),(R u6 Z1921 6),Z2856,Z3946⟩,⟨(R u70 Z1093 70),Z2233,(R u128 (R Z3315 u112 112) 128),Z4023⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4127,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1483,(R (R u48 Z2461 48) u64 64),Z3658⟩,⟨Z578,(R Z1744 u114 114),Z2759,Z3880⟩,⟨Z898,(R u7 Z1976 7),(R u128 Z2900 128),(R Z3966 u114 114)⟩,⟨(R u71 Z1148 71),(R (R Z2297 u41 41) u61 61),Z3373,Z4042⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4151 u114 114),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1537,(R (R Z2644 u113 113) u123 123),Z3749⟩,⟨(R u6 Z650 6),(R Z1797 u100 100),(R Z2802 u114 114),(R Z3909 u91 91)⟩,⟨Z977,(R u48 Z2028 48),Z3098,(R Z3986 u91 91)⟩,⟨Z1187,(R u48 Z2341 48),Z3434,(R Z4074 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4096,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1347 u59 59),(R u48 Z2388 48),Z3572⟩,⟨Z474,Z1595,Z2665,Z3806⟩,⟨(R u71 Z721 71),Z1889,Z2836,Z3933⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),(R (R Z2217 u105 105) u123 123),(R u128 Z3247 128),Z4010⟩⟩,⟨⟨⟨Z162,Z4113,Z162,Z162⟩,(R u90 Z1415 90),(R Z2431 u112 112),Z3617⟩,⟨Z527,(R u65 Z1670 65),(R (R Z2726 u49 49) u61 61),Z3862⟩,⟨Z777,(R u70 Z1940 70),Z2865,(R Z3952 u93 93)⟩,⟨(R u70 Z1103 70),(R u48 Z2241 48),Z3319,Z4028⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4131,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1506 u26 26),Z2594,Z3690⟩,⟨Z596,Z1748,Z2766,Z3884⟩,⟨Z907,(R u71 Z1997 71),(R u58 (R u57 Z2948 57) 58),Z3972⟩,⟨(R u71 Z1155 71),Z2304,Z3380,Z4046⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4155,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1541,Z2648,Z3760⟩,⟨(R u70 Z668 70),Z1809,Z2807,Z3913⟩,⟨Z989,(R Z2139 u41 41),(R u58 Z3176 58),(R Z3991 u100 100)⟩,⟨Z1194,Z2354,Z3443,(R (R Z4078 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4100,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1381,Z2394,Z3578⟩,⟨Z481,(R Z1610 u64 64),Z2680,Z3827⟩,⟨(R u71 Z729 71),(R Z1900 u69 69),Z2843,Z3937⟩,⟨(R u6 Z1065 6),(R (R Z2222 u105 105) u123 123),(R u128 Z3294 128),Z4014⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4118,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1421,(R u48 Z2439 48),Z3625⟩,⟨Z551,Z1693,(R (R Z2751 u113 113) u125 125),Z3868⟩,⟨(R Z791 u112 112),(R u70 Z1951 70),(R Z2881 u64 64),(R Z3956 u100 100)⟩,⟨(R u7 Z1116 7),Z2253,Z3331,(R Z4033 u91 91)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4136,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u90 Z1520 90),(R (R Z2618 u49 49) u59 59),Z3718⟩,⟨(R (R (R Z631 u69 69) u73 73) u93 93),Z1754,Z2782,Z3897⟩,⟨Z931,(R u71 Z2003 71),(R u58 (R u57 Z2954 57) 58),Z3976⟩,⟨Z1170,(R (R Z2327 u105 105) u125 125),Z3386,(R (R Z4065 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4159,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1550,Z2652,Z3764⟩,⟨(R u70 Z677 70),Z1824,Z2811,Z3917⟩,⟨Z1000,Z2161,(R u128 Z3199 128),Z3995⟩,⟨Z1213,Z2363,Z3472,(R (R Z4083 u93 93) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4088 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 Z1306 90),(R Z2379 u112 112),Z3514⟩,⟨⟨Z421,Z4164,Z421,Z421⟩,(R (R Z1581 u91 91) u93 93),Z2658,Z3786⟩,⟨(R u7 Z694 7),Z1869,Z2817,Z3922⟩,⟨Z1009,Z2170,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4106 u100 100) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1392,Z2421,Z3596⟩,⟨Z493,(R u128 Z1632 128),(R (R Z2699 u100 100) u114 114),Z3832⟩,⟨(R u48 Z746 48),(R u6 Z1914 6),Z2849,Z3943⟩,⟨(R u70 Z1086 70),(R u48 Z2229 48),(R u128 Z3305 128),(R Z4020 u100 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4123,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1453 u25 25) u61 61),(R (R u48 Z2458 48) u64 64),Z3653⟩,⟨Z575,Z1724,Z2756,Z3877⟩,⟨(R Z866 u26 26),(R u7 Z1968 7),(R u128 Z2890 128),Z3961⟩,⟨(R u71 Z1142 71),Z2278,Z3341,Z4038⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4148 u114 114),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1531 u93 93),Z2639,Z3735⟩,⟨(R u6 Z642 6),Z1786,Z2794,Z3904⟩,⟨Z973,(R u48 Z2022 48),(R u128 Z3095 128),Z3981⟩,⟨Z1181,(R u48 Z2332 48),Z3427,(R Z4071 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4092,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1344 u25 25) u59 59),(R u48 Z2385 48),Z3545⟩,⟨(R u90 Z463 90),(R (R Z1586 u91 91) u93 93),Z2662,Z3792⟩,⟨Z709,Z1883,Z2824,Z3928⟩,⟨(R Z1027 u5 5),(R (R Z2194 u41 41) u59 59),(R (R Z3236 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4110 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u90 Z1412 90),Z2427,Z3614⟩,⟨(R (R Z524 u73 73) u91 91),(R u1 Z1644 1),Z2716,Z3859⟩,⟨(R u48 Z758 48),(R u6 Z1924 6),Z2857,(R Z3949 u91 91)⟩,⟨(R u70 Z1095 70),(R u48 Z2234 48),(R u128 (R Z3316 u112 112) 128),(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4128,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1484,(R u58 Z2559 58),Z3660⟩,⟨Z579,(R (R Z1745 u100 100) u114 114),Z2760,Z3881⟩,⟨Z900,(R u7 Z1977 7),(R u128 Z2902 128),Z3967⟩,⟨(R u71 Z1150 71),(R (R Z2299 u41 41) u61 61),Z3375,Z4043⟩⟩,⟨⟨⟨Z315,(R Z4152 u114 114),Z315,Z315⟩,Z1538,(R Z2645 u123 123),Z3756⟩,⟨(R u6 Z653 6),Z1803,(R Z2804 u114 114),(R Z3910 u91 91)⟩,⟨Z978,Z2034,(R (R Z3102 u122 122) u123 123),(R Z3987 u93 93)⟩,⟨Z1189,(R u48 Z2342 48),Z3436,(R Z4075 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4097,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1348 u25 25) u59 59),(R u48 Z2389 48),Z3574⟩,⟨Z477,Z1599,Z2666,Z3817⟩,⟨(R u71 Z723 71),Z1890,Z2837,Z3934⟩,⟨Z1057,(R (R Z2219 u105 105) u123 123),(R (R Z3263 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨Z164,Z4114,Z164,Z164⟩,(R u90 Z1416 90),(R Z2432 u112 112),Z3618⟩,⟨Z533,(R u65 Z1673 65),(R (R Z2747 u113 113) u125 125),Z3863⟩,⟨(R Z787 u112 112),(R u70 Z1941 70),Z2875,Z3953⟩,⟨Z1105,(R u48 Z2242 48),Z3320,Z4029⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4133 u114 114),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1507 u26 26),Z2613,Z3708⟩,⟨Z599,Z1749,Z2778,Z3885⟩,⟨Z909,(R u71 Z1999 71),(R u58 (R u57 Z2949 57) 58),Z3973⟩,⟨(R u71 Z1156 71),(R (R Z2323 u105 105) u125 125),Z3382,Z4047⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4156,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1544,Z2649,Z3761⟩,⟨(R u70 Z670 70),Z1820,Z2808,Z3914⟩,⟨Z990,Z2154,Z3178,(R Z3992 u100 100)⟩,⟨Z1200,Z2360,Z3445,(R Z4079 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4101,Z88,Z88⟩,Z1382,Z2399,Z3579⟩,⟨Z484,(R Z1611 u64 64),Z2682,Z3828⟩,⟨(R u71 Z730 71),(R Z1901 u69 69),Z2844,Z3938⟩,⟨(R u6 Z1069 6),Z2223,(R u128 Z3295 128),Z4015⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4119,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1426 u91 91),(R u48 Z2444 48),Z3632⟩,⟨Z552,Z1696,(R (R Z2752 u113 113) u125 125),Z3873⟩,⟨(R u1 Z798 1),Z1952,(R Z2883 u64 64),Z3957⟩,⟨(R u7 Z1118 7),Z2259,Z3333,(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4137,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1522,(R Z2619 u59 59),Z3719⟩,⟨(R (R (R Z632 u69 69) u73 73) u93 93),Z1760,Z2783,Z3900⟩,⟨(R (R Z945 u81 81) u91 91),(R u71 Z2004 71),(R u58 (R Z2972 u26 26) 58),Z3977⟩,⟨Z1172,(R (R Z2328 u105 105) u125 125),Z3388,(R Z4066 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4160,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1552,Z2653,Z3775⟩,⟨(R u70 Z679 70),Z1825,Z2812,Z3918⟩,⟨Z1001,(R (R Z2164 u105 105) u122 122),(R u128 Z3200 128),Z3996⟩,⟨(R u90 (R u89 Z1297 89) 90),Z2365,Z3491,(R Z4084 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4089 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R u90 Z1321 90) u122 122),Z2382,Z3515⟩,⟨⟨(R Z447 u26 26),Z4165,(R Z447 u26 26),(R Z447 u26 26)⟩,(R (R Z1582 u91 91) u93 93),Z2659,Z3787⟩,⟨(R u7 Z697 7),(R Z1875 u5 5),Z2820,(R Z3925 u114 114)⟩,⟨Z1013,(R (R Z2191 u41 41) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4107 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1393,Z2422,Z3602⟩,⟨Z495,(R u128 Z1633 128),Z2700,Z3845⟩,⟨(R u48 Z749 48),(R u6 Z1915 6),Z2850,Z3944⟩,⟨(R u70 Z1089 70),(R u48 Z2230 48),(R u128 Z3308 128),Z4021⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4125 u114 114),(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1454 u25 25) u61 61),(R (R u48 Z2459 48) u64 64),Z3654⟩,⟨Z576,(R (R Z1742 u100 100) u114 114),Z2757,Z3878⟩,⟨(R u90 Z882 90),(R u7 Z1971 7),(R u128 Z2894 128),Z3962⟩,⟨(R u71 Z1144 71),Z2280,Z3353,Z4039⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4149 u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1534,(R (R Z2641 u113 113) u123 123),Z3737⟩,⟨(R u6 Z647 6),(R Z1794 u100 100),(R Z2800 u114 114),Z3905⟩,⟨Z975,Z2023,(R u128 Z3096 128),Z3982⟩,⟨Z1184,(R u48 Z2333 48),Z3432,(R Z4072 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4093,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1345 u25 25) u59 59),(R u48 Z2386 48),Z3546⟩,⟨(R u90 Z466 90),Z1587,Z2663,Z3801⟩,⟨(R u71 Z714 71),Z1884,Z2833,Z3931⟩,⟨Z1034,(R Z2195 u59 59),(R u128 Z3245 128),Z4008⟩⟩,⟨⟨⟨Z141,(R Z4111 u100 100),Z141,Z141⟩,(R u90 Z1413 90),(R Z2429 u112 112),Z3615⟩,⟨(R Z525 u91 91),(R u1 Z1653 1),(R (R Z2721 u49 49) u61 61),Z3860⟩,⟨Z760,(R u6 Z1925 6),Z2859,(R Z3950 u91 91)⟩,⟨(R u70 Z1099 70),(R u48 Z2236 48),Z3317,Z4026⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4129,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1485,Z2560,Z3663⟩,⟨Z580,Z1746,Z2764,Z3882⟩,⟨Z903,(R u7 Z1978 7),Z2908,Z3968⟩,⟨(R u71 Z1152 71),(R Z2300 u61 61),Z3376,Z4044⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4153,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1539,(R (R Z2646 u113 113) u123 123),Z3758⟩,⟨(R u70 Z664 70),Z1805,(R Z2805 u114 114),(R Z3911 u93 93)⟩,⟨Z981,(R (R Z2062 u100 100) u112 112),Z3158,Z3989⟩,⟨Z1190,(R u48 Z2343 48),Z3437,(R Z4076 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4098,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1375,(R u48 Z2390 48),Z3575⟩,⟨Z478,Z1604,Z2667,Z3823⟩,⟨(R u71 Z726 71),Z1892,Z2838,Z3935⟩,⟨(R u6 Z1060 6),(R (R Z2220 u105 105) u123 123),(R u128 Z3291 128),Z4012⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4116 u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u90 Z1417 90),(R Z2433 u112 112),Z3619⟩,⟨Z549,(R u65 Z1679 65),(R (R Z2748 u113 113) u125 125),Z3864⟩,⟨(R Z789 u112 112),(R u70 Z1949 70),Z2878,Z3954⟩,⟨Z1110,Z2243,Z3321,Z4030⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4134,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u90 Z1518 90),(R (R Z2615 u49 49) u59 59),Z3710⟩,⟨(R Z602 u5 5),Z1751,Z2779,Z3886⟩,⟨Z913,(R u71 Z2000 71),(R u58 (R u57 Z2951 57) 58),Z3974⟩,⟨Z1158,(R (R Z2325 u105 105) u125 125),Z3384,(R (R Z4063 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4157,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1547,Z2650,Z3762⟩,⟨(R u70 Z674 70),Z1821,Z2809,(R Z3915 u100 100)⟩,⟨Z993,Z2156,(R (R Z3182 u61 61) u64 64),Z3993⟩,⟨Z1202,Z2361,Z3446,(R Z4080 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4102 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1383,Z2401,Z3589⟩,⟨Z486,(R Z1612 u64 64),Z2691,Z3829⟩,⟨(R u71 Z732 71),(R Z1902 u69 69),Z2845,Z3940⟩,⟨(R u6 Z1071 6),(R u48 Z2224 48),(R u128 Z3297 128),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4120,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1436,(R u48 Z2446 48),Z3641⟩,⟨Z553,Z1705,Z2753,Z3874⟩,⟨(R u1 Z804 1),Z1958,(R Z2884 u64 64),Z3958⟩,⟨(R u7 Z1122 7),Z2265,Z3335,Z4035⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4138,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1523,Z2626,Z3721⟩,⟨Z633,Z1772,Z2787,Z3901⟩,⟨(R (R Z950 u81 81) u91 91),Z2011,Z3052,Z3978⟩,⟨Z1174,Z2329,Z3405,(R Z4067 u91 91)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4161,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1553,Z2654,Z3776⟩,⟨Z682,Z1852,Z2813,Z3919⟩,⟨Z1002,(R (R Z2166 u105 105) u122 122),(R (R Z3209 u122 122) u125 125),Z3997⟩,⟨(R u90 (R u89 Z1298 89) 90),Z2372,Z3508,(R Z4085 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R Z4090 u100 100),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1330,(R u48 Z2383 48),Z3519⟩,⟨⟨(R u90 Z459 90),Z4166,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R Z1583 u91 91) u93 93),Z2660,Z3789⟩,⟨(R u7 Z703 7),(R Z1876 u5 5),Z2821,(R Z3926 u114 114)⟩,⟨Z1019,(R Z2192 u41 41),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4108 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1394,Z2424,Z3603⟩,⟨Z507,Z1634,Z2703,Z3854⟩,⟨(R u48 Z752 48),(R u6 Z1920 6),Z2855,Z3945⟩,⟨(R u70 Z1091 70),Z2232,(R u128 (R Z3314 u112 112) 128),Z4022⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4126,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1481,(R (R u48 Z2460 48) u64 64),Z3656⟩,⟨Z577,(R (R Z1743 u100 100) u114 114),Z2758,Z3879⟩,⟨(R (R Z894 u81 81) u114 114),(R u7 Z1974 7),(R u128 Z2896 128),(R Z3965 u114 114)⟩,⟨(R u71 Z1146 71),Z2285,Z3372,(R Z4041 u114 114)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4150 u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1535,(R (R Z2642 u113 113) u123 123),Z3739⟩,⟨(R u6 Z648 6),(R Z1795 u100 100),(R Z2801 u114 114),Z3906⟩,⟨Z976,(R u48 Z2025 48),(R u128 Z3097 128),(R Z3985 u91 91)⟩,⟨Z1186,(R u48 Z2340 48),Z3433,(R Z4073 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4095 u114 114),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1346 u25 25) u59 59),(R u48 Z2387 48),Z3550⟩,⟨(R Z469 u73 73),Z1593,Z2664,Z3803⟩,⟨(R u71 Z717 71),Z1886,Z2835,Z3932⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z2201,(R u128 Z3246 128),Z4009⟩⟩,⟨⟨⟨Z161,(R Z4112 u100 100),Z161,Z161⟩,(R u90 Z1414 90),(R Z2430 u112 112),Z3616⟩,⟨(R (R Z526 u73 73) u91 91),(R (R Z1661 u41 41) u49 49),(R (R Z2722 u49 49) u61 61),Z3861⟩,⟨Z768,(R u70 Z1938 70),Z2863,(R Z3951 u93 93)⟩,⟨(R u70 Z1102 70),(R u48 Z2240 48),Z3318,Z4027⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4130,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1496,(R Z2564 u49 49),Z3670⟩,⟨Z590,Z1747,Z2765,Z3883⟩,⟨Z905,(R u71 Z1993 71),(R u58 (R u57 Z2947 57) 58),Z3971⟩,⟨(R u71 Z1153 71),(R (R Z2302 u41 41) u61 61),Z3378,Z4045⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4154,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1540,Z2647,Z3759⟩,⟨(R u70 Z667 70),Z1806,Z2806,(R Z3912 u93 93)⟩,⟨Z986,Z2117,(R u58 Z3175 58),Z3990⟩,⟨Z1191,(R u48 Z2345 48),Z3439,(R Z4077 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4099,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1380,(R u48 Z2392 48),Z3577⟩,⟨Z480,(R Z1609 u64 64),Z2678,Z3826⟩,⟨(R u71 Z727 71),Z1895,Z2839,Z3936⟩,⟨(R u6 Z1063 6),(R Z2221 u123 123),(R u128 Z3292 128),Z4013⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4117,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1419,(R u48 Z2436 48),Z3620⟩,⟨Z550,(R (R Z1687 u105 105) u113 113),(R Z2750 u125 125),Z3866⟩,⟨(R Z790 u112 112),(R u70 Z1950 70),(R Z2880 u64 64),(R Z3955 u100 100)⟩,⟨(R u7 Z1113 7),Z2252,Z3327,Z4031⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4135,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u90 Z1519 90),(R (R Z2616 u49 49) u59 59),Z3716⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z1752,Z2781,Z3896⟩,⟨Z916,(R u71 Z2002 71),(R u58 (R u57 Z2952 57) 58),Z3975⟩,⟨Z1163,(R Z2326 u125 125),Z3385,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4158,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1549,Z2651,Z3763⟩,⟨(R u70 Z676 70),Z1823,Z2810,(R Z3916 u100 100)⟩,⟨Z998,Z2158,(R u128 Z3198 128),Z3994⟩,⟨Z1207,Z2362,Z3467,(R Z4081 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4103 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1384,Z2419,Z3591⟩,⟨Z487,(R Z1613 u64 64),(R (R Z2694 u100 100) u114 114),Z3830⟩,⟨Z735,Z1905,Z2846,Z3941⟩,⟨(R u6 Z1073 6),Z2225,(R u128 Z3301 128),(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4121,(R u6 Z260 6),(R u6 Z260 6)⟩,(R (R Z1450 u25 25) u61 61),(R u48 Z2450 48),Z3651⟩,⟨Z556,Z1707,Z2754,Z3875⟩,⟨Z845,(R u7 Z1962 7),(R Z2885 u64 64),Z3959⟩,⟨(R u7 Z1130 7),(R (R Z2274 u100 100) u112 112),Z3337,(R Z4036 u100 100)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4139,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u90 Z1525 90),Z2627,Z3722⟩,⟨(R u6 Z635 6),Z1783,Z2788,Z3902⟩,⟨Z951,(R u48 Z2016 48),(R u58 Z3066 58),Z3979⟩,⟨Z1176,(R u48 Z2330 48),Z3408,(R Z4068 u91 91)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4162,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1569,Z2655,Z3778⟩,⟨Z686,Z1860,Z2814,Z3920⟩,⟨Z1003,(R (R Z2167 u105 105) u122 122),Z3211,Z3998⟩,⟨(R u90 (R u89 Z1301 89) 90),Z2374,Z3510,(R Z4086 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
