import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2114708 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 14161600707) (lf 8523735119)) (node (node (lf 139273) (lf 14228267092) (lf 139273) (lf 139273)) (lf 4228259887) (lf 5302214727) (lf 17248919741)) (node (node (lf 1253401) (lf 139653681234026) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 14966964382) (lf 3408159)) (node (lf 88521290514576) (lf 846779546229620890) (lf 131407277777095) (lf 3424597))) (node (node (node (lf 565253) (lf 12483338298) (lf 565253) (lf 565253)) (lf 128104447402149) (lf 125908377182403) (lf 1144045712696787118)) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 1744981) (lf 140203773386943)) (node (lf 3959676955) (lf 105015642742935) (lf 7181459523) (lf 3244331)) (node (lf 11476983971) (lf 851282596235411612) (lf 7047274537) (lf 3408225))) (node (node (node (lf 684626317392527492) (lf 10201653272) (lf 684626317392527492) (lf 684626317392527492)) (lf 10994520702001000833058) (lf 4765294601) (lf 1007667)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 121510330671253) (lf 3449251)) (node (lf 10537361557) (lf 3825541145) (lf 13134604255219359170628) (lf 3506487)) (node (lf 99517145063587) (lf 140200551866551) (lf 13355938164155175485482) (lf 3506535))) (node (node (node (lf 253969) (lf 15704580202) (lf 253969) (lf 253969)) (lf 4094042157) (lf 128656686547147) (lf 974903)) (node (node (lf 1677910035) (lf 128655343566906) (lf 1677910035) (lf 1677910035)) (lf 93089501971846011145191444) (lf 190223699640394) (lf 3293455)) (node (lf 10805829783) (lf 34638576050203) (lf 1062977070778040516) (lf 3375433)) (node (lf 30239724216359) (lf 11806195463340117327904) (lf 15906726117) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 1187845) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 8338874188302428700867) (lf 61030076833839)) (node (node (lf 1319057) (lf 15436226662) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 13893198023) (lf 17181802684)) (node (lf 10330428900450345582600) (lf 34638441930775) (lf 23623073824) (lf 3227941)) (node (lf 2617548835) (lf 4094124077) (lf 131407143297191) (lf 3359063))) (node (node (node (lf 1613957) (lf 15301910628) (lf 1613957) (lf 1613957)) (lf 128104447385737) (lf 1026937276964839556) (lf 202317522337840)) (node (node (lf 14161207443) (lf 139648178307096) (lf 14161207443) (lf 14161207443)) (lf 401453) (lf 1531287651155091476) (lf 140203706269886)) (node (lf 102814874558611) (lf 855785096552431766) (lf 15369789635) (lf 3522861)) (node (lf 15235113123) (lf 4228341791) (lf 860201) (lf 3514795))) (node (node (node (lf 630801) (lf 12080701492) (lf 630801) (lf 630801)) (lf 102815948431523) (lf 180326886850568) (lf 1859763)) (node (node (lf 99516339658901) (lf 16644472884) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 990909030104334484) (lf 3383707)) (node (lf 12684894365) (lf 136901614297269) (lf 13134604253569890156580) (lf 3391803)) (node (lf 99517413531813) (lf 140200551833759) (lf 131407546245323) (lf 3539307))) (node (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11611234469) (lf 5167996997) (lf 136904835801273)) (node (node (lf 2080563219) (lf 126458065109076) (lf 2080563219) (lf 2080563219)) (lf 93091568025198314593222676) (lf 1558312547454107674) (lf 3277077)) (node (lf 12819095707) (lf 105016045559987) (lf 1062977070777794724) (lf 3490121)) (node (lf 56628540203047) (lf 1441184869865881632) (lf 15906726061) (lf 3342709)))) (node (node (node (node (lf 1335443) (lf 10201636888) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 55530505150531) (lf 131407411994799)) (node (node (lf 1543675923) (lf 2031761) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 16040714439) (lf 1720444884832141422)) (node (lf 6789122479188201341064) (lf 34638307581975) (lf 1859683) (lf 3375401)) (node (lf 3422871587) (lf 4094074909) (lf 1071984270166769830) (lf 3490135))) (node (node (node (lf 581639) (lf 15704563818) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 843847) (lf 974965)) (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 119311307530437) (lf 3187075)) (node (lf 102265051635858) (lf 31339772813353) (lf 15504007331) (lf 3424565)) (node (lf 55528088969251) (lf 8523341879) (lf 136904835899561) (lf 3424613))) (node (node (node (lf 1679505) (lf 12483354682) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 5302214723) (lf 7852564533)) (node (node (lf 6641530511650192507012) (lf 125356540198966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388627) (lf 22952198166) (lf 3195149)) (node (lf 14832607389) (lf 101716973658265) (lf 128108474425509) (lf 3522875)) (node (lf 6641602578041397330052) (lf 1144019321196232862) (lf 131407411962027) (lf 3408241))) (node (node (node (lf 1302663) (lf 11275477032) (lf 1302663) (lf 1302663)) (lf 12685025453) (lf 14832738507) (lf 136904768684216)) (node (node (lf 87421443301523) (lf 126459138850916) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995749) (lf 761933) (lf 3408153)) (node (lf 14966841503) (lf 103916399583387) (lf 108203214782563847118798918) (lf 3244363)) (node (lf 100616656707747) (lf 5033746499) (lf 1957999) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 12080685108) (lf 1089541) (lf 1089541)) (lf 89464347826477860678582280) (lf 6778691653) (lf 140203773452463)) (node (node (lf 3422773267) (lf 98966247473176) (lf 3422773267) (lf 3422773267)) (lf 16040452267) (lf 14027423888) (lf 1720444884563640382)) (node (lf 7969822190145161560200) (lf 93696104730989123407757334) (lf 6778806307) (lf 3506473)) (node (lf 11208532131) (lf 12685107373) (lf 7047274597) (lf 3440987))) (node (node (node (lf 1630343) (lf 17046741118) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 127007486173379) (lf 1007735)) (node (node (lf 46732801155093) (lf 16644374568) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 117112149942421) (lf 3260675)) (node (lf 6241394717) (lf 31339772715033) (lf 1876069) (lf 3359031)) (node (lf 55528357437477) (lf 69823216705583) (lf 1925227) (lf 3359079))) (node (node (node (lf 1417373) (lf 15301927012) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 129206509478091) (lf 1040503)) (node (node (lf 7822230220957885309060) (lf 139650191573046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1482805) (lf 136903762026649) (lf 3162383)) (node (lf 2080595991) (lf 833265998702641304) (lf 130307766132933) (lf 3473729)) (node (lf 8412526040113757855876) (lf 4228325409) (lf 1071986469458690218) (lf 3506545))) (node (node (node (lf 1695903) (lf 12215001142) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 15906480325) (lf 1007723)) (node (node (lf 711652314142883974) (lf 128658296356966) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916265447573) (lf 14832804045) (lf 3522841)) (node (lf 2214846489) (lf 102816351084699) (lf 108203214782563847118569510) (lf 3440975)) (node (lf 127005875314855) (lf 13624713411) (lf 7449960495) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1105925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 15235342531) (lf 8523735087)) (node (node (lf 270353) (lf 15301640209) (lf 270353) (lf 270353)) (lf 3154468903) (lf 7449731143) (lf 17248788669)) (node (node (lf 10330428900450345598996) (lf 17047683198) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 846776247694688404) (lf 17047478430) (lf 3522847)) (node (lf 88521290481808) (lf 855786745484361882) (lf 131407277777063) (lf 3473749))) (node (node (node (lf 1122437) (lf 14227767301) (lf 1122437) (lf 1122437)) (lf 128105521160359) (lf 125908377247941) (lf 1144045712428351662)) (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (lf 401455) (lf 51132995510293) (lf 140754603065566)) (node (lf 3959644179) (lf 855785096552530086) (lf 7181459491) (lf 3309867)) (node (lf 12013854883) (lf 1564735) (lf 860261) (lf 3440993))) (node (node (node (lf 756683911430455428) (lf 11274616839) (lf 756683911430455428) (lf 756683911430455428)) (lf 10994736874783114616866) (lf 180326886850628) (lf 811059)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 990910679573217476) (lf 3482023)) (node (lf 12684861595) (lf 11511025036863824265240) (lf 13134604255219359170596) (lf 3522871)) (node (lf 125905424130211) (lf 140200551866543) (lf 13355992209000575352874) (lf 3359083))) (node (node (node (lf 385041) (lf 2031623) (lf 385041) (lf 385041)) (lf 4094009381) (lf 128656552321218) (lf 141303956185305)) (node (node (lf 30238650343447) (lf 16644522042) (lf 30238650343447) (lf 30238650343447)) (lf 93091568025198314593337380) (lf 190221686226970) (lf 3326223)) (node (lf 12819112095) (lf 94905178124558541550665770) (lf 1062977070778040484) (lf 3408201)) (node (lf 56628540153895) (lf 1441185969646010416) (lf 130307900350669) (lf 3473779)))) (node (node (node (node (lf 1204359) (lf 1089553) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 1613893) (lf 110621361574202983892762670)) (node (node (lf 1450129) (lf 15704342545) (lf 1450129) (lf 1450129)) (lf 91277957943850287122169894) (lf 14966972619) (lf 17181671612)) (node (lf 119307280507017) (lf 31339772698647) (lf 23623073824) (lf 3211559)) (node (lf 2885984291) (lf 33539064504365) (lf 1071984270166999238) (lf 3408215))) (node (node (node (lf 73735) (lf 15435874309) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 1630279) (lf 24696963120)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 401449) (lf 1531287650685190164) (lf 17249067257)) (node (lf 102815008776339) (lf 855784546461073558) (lf 15369789603) (lf 3506479)) (node (lf 8338730055520019054755) (lf 8523341883) (lf 136904835916005) (lf 3539297))) (node (node (node (lf 9887797121271134814212) (lf 12214255623) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204227498147) (lf 180326886834184) (lf 1728691)) (node (node (lf 117108525703317) (lf 139650057355316) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 990910679573102740) (lf 3178761)) (node (lf 14832378013) (lf 101717107875993) (lf 13134604255219358924836) (lf 3440955)) (node (lf 125905692598437) (lf 860289795624386718) (lf 131407546245291) (lf 3285391))) (node (node (node (lf 1302673) (lf 10200743953) (lf 1302673) (lf 1302673)) (lf 12684992683) (lf 6241755205) (lf 140754200363224)) (node (node (lf 3691175955) (lf 128657088397396) (lf 3691175955) (lf 3691175955)) (lf 103916265447603) (lf 190223699492890) (lf 3162391)) (node (lf 14966579355) (lf 105016045559979) (lf 1892455) (lf 3539273)) (node (lf 88859811084653856798556166) (lf 1597507) (lf 15906676941) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 11274616837) (lf 1597587) (lf 1597587)) (lf 89464347826477860678582308) (lf 55531042021443) (lf 140203773485263)) (node (node (lf 1812111379) (lf 17046683665) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 16040845519) (lf 14093884496544902529086)) (node (lf 7969714099905612644488) (lf 93696104730989123407855654) (lf 6913040483) (lf 3408169)) (node (lf 6644097059) (lf 103916399665325) (lf 1071983720075411622) (lf 3539287))) (node (node (node (lf 1122439) (lf 2031621) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 5302181955) (lf 1007733)) (node (node (lf 29139004465171) (lf 125355600674856) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 119311307530389) (lf 3195139)) (node (lf 1286173) (lf 31339772813337) (lf 15772442819) (lf 3473717)) (node (lf 29140078338083) (lf 8523341871) (lf 128108541542568) (lf 3457381))) (node (node (node (lf 1286277) (lf 14227767303) (lf 1286277) (lf 1286277)) (lf 129205167022243) (lf 7181295691) (lf 7852433461)) (node (node (lf 7822122132367603810436) (lf 126456051843126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824099) (lf 188024407769110) (lf 3244301)) (node (lf 8117414157133615939732) (lf 136901614280873) (lf 130307497681093) (lf 3375425)) (node (lf 8412490009117514285188) (lf 1144019320927797406) (lf 131407411765419) (lf 3441009))) (node (node (node (lf 1433735) (lf 12080021521) (lf 1433735) (lf 1433735)) (lf 15906250925) (lf 15906480331) (lf 8523833451)) (node (node (lf 100615582834835) (lf 128658162139236) (lf 100615582834835) (lf 100615582834835)) (lf 103915996995733) (lf 761885) (lf 3424537)) (node (lf 8191210140627843104918) (lf 105015911276715) (lf 108203214782563847118798886) (lf 3260747)) (node (lf 127004935774371) (lf 6644359235) (lf 7449960551) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 12214255621) (lf 73733) (lf 73733)) (lf 89464347826477860678565896) (lf 55531042086981) (lf 1144045712696983758)) (node (node (lf 10109040946669330530323) (lf 100065759117336) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12819226791) (lf 14295916739) (lf 14093884496544902529086)) (node (lf 1269787) (lf 101717107957927) (lf 7181492323) (lf 3522857)) (node (lf 11476967587) (lf 12685107357) (lf 57731273498665) (lf 3490139))) (node (node (node (lf 1122313) (lf 1187847) (lf 1122313) (lf 1122313)) (lf 58827026554915) (lf 113263053914246) (lf 974947)) (node (node (lf 46732801187861) (lf 139649252048936) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 121510599237829) (lf 3293443)) (node (lf 4093878293) (lf 3825639465) (lf 55531981545509) (lf 3408183)) (node (lf 55528894308389) (lf 69823216705567) (lf 61030076801099) (lf 3408231))) (node (node (node (lf 1679517) (lf 15435874311) (lf 1679517) (lf 1679517)) (lf 3288703019) (lf 129206375243971) (lf 8523800631)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 31339638579221) (lf 14564360344) (lf 3211535)) (node (lf 4228112411) (lf 1116994424628740264) (lf 130307766132901) (lf 3506497)) (node (lf 1368103) (lf 4228259873) (lf 1071986469458493610) (lf 3539313))) (node (node (node (lf 1695919) (lf 12482723857) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 15906611405) (lf 8255266875)) (node (node (lf 819738705199775878) (lf 16644882534) (lf 819738705199775878) (lf 819738705199775878)) (lf 103915996881045) (lf 14832803997) (lf 3244315)) (node (lf 270367) (lf 855787295844221098) (lf 108203214782563297027211302) (lf 3539279)) (node (lf 100617059360931) (lf 14161584323) (lf 8523735143) (lf 3441023))))) (node (node (node (node (node (lf 1204357) (lf 1089543) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 14161633475) (lf 69826438324327)) (node (node (lf 401425) (lf 15302008932) (lf 401425) (lf 401425)) (lf 7449468971) (lf 1504262753983479878) (lf 15906611389)) (node (lf 10330428896601853558792) (lf 846777897163456660) (lf 2883676) (lf 3391779)) (node (lf 88521156264080) (lf 1548349) (lf 128108608413863) (lf 3490133))) (node (node (node (lf 1220741) (lf 14228168788) (lf 1220741) (lf 1220741)) (lf 128104447402121) (lf 954875284410613892) (lf 7449944113)) (node (node (lf 10403111059) (lf 128653061865496) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 1531287651155091524) (lf 140754603065534)) (node (lf 10404224882845128286226) (lf 855785096552530070) (lf 15504023779) (lf 3391789)) (node (lf 15235080355) (lf 4228341815) (lf 7047258153) (lf 3473761))) (node (node (node (lf 237585) (lf 11275395112) (lf 237585) (lf 237585)) (lf 10994736881380318609451) (lf 180324605132808) (lf 13651140118578578866226)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 990910679573217428) (lf 3514795)) (node (lf 14832345243) (lf 101717107974313) (lf 13134550210374361710628) (lf 3178809)) (node (lf 125905692565667) (lf 140200551866527) (lf 13355992207350703931434) (lf 3391851))) (node (node (node (lf 647185) (lf 2031751) (lf 647185) (lf 647185)) (lf 11068316686594672508964) (lf 128656686538946) (lf 141303956185273)) (node (node (lf 2080579607) (lf 139650460008506) (lf 2080579607) (lf 2080579607)) (lf 93091568025198314593337364) (lf 190223699640346) (lf 3424531)) (node (lf 14966595743) (lf 94905178124558541550665754) (lf 1044961022799544484) (lf 3424585)) (node (lf 56628003266595) (lf 1441185969646010400) (lf 130307900350637) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 1187973) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 5704818755) (lf 140203773485287)) (node (node (lf 1712273) (lf 15704662122) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 16040714443) (lf 15839494332)) (node (lf 119309428007063) (lf 65424767508503) (lf 2883616) (lf 3260711)) (node (lf 6644080675) (lf 33539064504349) (lf 1071984270166999206) (lf 3424599))) (node (node (node (lf 188423) (lf 15436128358) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 581699) (lf 202317522337840)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318457409680) (lf 12544308438262509764628) (lf 17249059064)) (node (lf 86871888846994) (lf 1515577) (lf 15772475619) (lf 3375413)) (node (lf 1351717) (lf 4228309039) (lf 128108608659625) (lf 3375461))) (node (node (node (lf 1286289) (lf 12214919222) (lf 1286289) (lf 1286289)) (lf 129205167038635) (lf 1663051) (lf 15168323762)) (node (node (lf 117110136316053) (lf 102266795671606) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 22952198214) (lf 3227913)) (node (lf 12684861589) (lf 136901614297257) (lf 130307766132963) (lf 3473723)) (node (lf 125906229469349) (lf 1144019321196298414) (lf 130307900334251) (lf 3342703))) (node (node (node (lf 1433745) (lf 10201735192) (lf 1433745) (lf 1433745)) (lf 15906218155) (lf 1495245658989871172) (lf 140754200363192)) (node (node (lf 3691241495) (lf 16644735060) (lf 3691241495) (lf 3691241495)) (lf 101716973740197) (lf 1810525) (lf 3277079)) (node (lf 12819095703) (lf 105016045559963) (lf 56631493189671) (lf 3162443)) (node (lf 88859811120685952352403462) (lf 5033730115) (lf 15906676909) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 11275378728) (lf 1597603) (lf 1597603)) (lf 89464347790445215167578120) (lf 5704884293) (lf 140203773485231)) (node (node (lf 3422724115) (lf 17046839422) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 8781650092566125297862) (lf 1720444884832141374)) (node (lf 7969822186296669536392) (lf 93696104730989123407855638) (lf 7181475939) (lf 3424553)) (node (lf 6644129827) (lf 103916399665309) (lf 1908841) (lf 3359067))) (node (node (node (lf 1237127) (lf 2031749) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 6912794691) (lf 958563)) (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 121510330785989) (lf 3219847)) (node (lf 1946378261) (lf 3825655849) (lf 15772442787) (lf 3506485)) (node (lf 55528894275619) (lf 8523341855) (lf 136355080093864) (lf 3506533))) (node (node (node (lf 1417349) (lf 14228185172) (lf 1417349) (lf 1417349)) (lf 837765199746654370) (lf 7181262915) (lf 1675403389523623988)) (node (node (lf 7822230218758660702340) (lf 128655075131446) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824083) (lf 188024407769110) (lf 3260685)) (node (lf 1302559) (lf 136901614280857) (lf 130307497681061) (lf 3408193)) (node (lf 8412526037914533249156) (lf 4228358177) (lf 129207851638955) (lf 3457393))) (node (node (node (lf 1695879) (lf 12080783412) (lf 1695879) (lf 1695879)) (lf 12684992677) (lf 14027432133) (lf 1040507)) (node (node (lf 100615985504407) (lf 16644866148) (lf 100615985504407) (lf 100615985504407)) (lf 99517816152213) (lf 6241820749) (lf 3473689)) (node (lf 1318945) (lf 105015911276699) (lf 108202919607636519910162470) (lf 3391821)) (node (lf 100617059377319) (lf 6644392003) (lf 8523735147) (lf 3359103)))) (node (node (node (node (lf 172037) (lf 12214902838) (lf 172037) (lf 172037)) (lf 101716168335525) (lf 117111747289283) (lf 1144045712696983726)) (node (node (lf 10134659219) (lf 102264782405656) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 14295916691) (lf 141304358887647)) (node (lf 3959660571) (lf 105015777091751) (lf 6913024067) (lf 3162411)) (node (lf 12013838499) (lf 12685058221) (lf 860263) (lf 3318163))) (node (node (node (lf 2751668233) (lf 1187975) (lf 2751668233) (lf 2751668233)) (lf 58827831894059) (lf 126457193447558) (lf 974899)) (node (node (lf 83418980732527781374738436) (lf 100067638165556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691405347) (lf 121510599237781) (lf 3350935)) (node (lf 6241624093) (lf 3825639449) (lf 57731139018789) (lf 3424567)) (node (lf 55528894341157) (lf 105015911309487) (lf 13355992209000575549514) (lf 3424615))) (node (node (node (lf 1679533) (lf 15436144742) (lf 1679533) (lf 1679533)) (lf 3020251173) (lf 129206509461699) (lf 974951)) (node (node (lf 17044108140563) (lf 125356808634426) (lf 17044108140563) (lf 17044108140563)) (lf 33538661720085) (lf 16644776088) (lf 3244303)) (node (lf 10551816850933027127318) (lf 1116994424628641944) (lf 128108474179749) (lf 3522881)) (node (lf 30239321546787) (lf 4094107681) (lf 1062978719843958954) (lf 3359091))) (node (node (node (lf 927837191354318982) (lf 12483436602) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 8707854109071898132676) (lf 1007675)) (node (node (lf 819742003801809030) (lf 139653412798566) (lf 819742003801809030) (lf 819742003801809030)) (lf 846777897163571364) (lf 121510263619740) (lf 3277083)) (node (lf 270365) (lf 855787295844221082) (lf 131407277777123) (lf 3375445)) (node (lf 127005338427555) (lf 15235326147) (lf 7449927759) (lf 3473791))))) (node (node (node (node (node (lf 1335429) (lf 1106053) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 15235375299) (lf 61030076833871)) (node (node (lf 1187977) (lf 15435874321) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 14027448519) (lf 17181802716)) (node (lf 10330428900450345598984) (lf 1499191) (lf 23623073824) (lf 3457315)) (node (lf 1335331) (lf 4094124085) (lf 131407143526567) (lf 3539285))) (node (node (node (lf 1351813) (lf 15301640197) (lf 1351813) (lf 1351813)) (lf 128105521160357) (lf 1026932878448541828) (lf 24696963176)) (node (node (lf 12013723795) (lf 16644243480) (lf 12013723795) (lf 12013723795)) (lf 3288703017) (lf 1531274456545656852) (lf 140754602934462)) (node (lf 102815008792731) (lf 828762948696850582) (lf 15772459235) (lf 3457325)) (node (lf 12013887651) (lf 4228341807) (lf 7047258153) (lf 3490145))) (node (node (node (lf 368657) (lf 12080021511) (lf 368657) (lf 368657)) (lf 102816082665643) (lf 1477237857080344584) (lf 1859795)) (node (node (lf 117110136283283) (lf 128654940913716) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 972894631594852500) (lf 3547567)) (node (lf 10805813397) (lf 101717107974297) (lf 107598678058756990325784612) (lf 3359035)) (node (lf 125906229436579) (lf 140200551833775) (lf 131407546245347) (lf 3457387))) (node (node (node (lf 385055) (lf 17046683655) (lf 385055) (lf 385055)) (lf 11879686315) (lf 1679437) (lf 141303956054201)) (node (node (lf 3691192343) (lf 125358553464916) (lf 3691192343) (lf 3691192343)) (lf 93091568007182266614972436) (lf 1558312547454107674) (lf 3178773)) (node (lf 10671579287) (lf 94905178124557991190806554) (lf 1062975421309026468) (lf 3457353)) (node (lf 56628540137507) (lf 1441185969377509408) (lf 15906726093) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 10200743941) (lf 1597575) (lf 1597575)) (lf 31338833174537) (lf 6778560579) (lf 131407411994831)) (node (node (lf 1204243) (lf 2031633) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 14966972615) (lf 2089087)) (node (lf 119307817394325) (lf 30239992635415) (lf 23623073824) (lf 3309863)) (node (lf 2886000675) (lf 4094074925) (lf 1044962122311188646) (lf 3473751))) (node (node (node (lf 319495) (lf 15704342533) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 647239) (lf 24696913968)) (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 97318457376912) (lf 121510599237843) (lf 3162371)) (node (lf 102265185861787) (lf 3825655861) (lf 15504007363) (lf 3391797)) (node (lf 29139809902627) (lf 4228309023) (lf 136904835915945) (lf 3391845))) (node (node (node (lf 1417361) (lf 12482723847) (lf 1417361) (lf 1417361)) (lf 102816082649251) (lf 7181279307) (lf 7852564565)) (node (node (lf 117110136348821) (lf 116560447045686) (lf 117110136348821) (lf 117110136348821)) (lf 12282388643) (lf 22951804950) (lf 3178765)) (node (lf 14832345237) (lf 136901614297241) (lf 128108474425541) (lf 3506491)) (node (lf 125906229502117) (lf 1144019321196298398) (lf 130307900137643) (lf 3375473))) (node (node (node (lf 1695889) (lf 11274616849) (lf 1695889) (lf 1695889)) (lf 11879686309) (lf 13758980293) (lf 140754200232120)) (node (node (lf 84022336846697872777953286) (lf 139652204838996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101716973740181) (lf 761941) (lf 3375385)) (node (lf 14966579351) (lf 103916399648939) (lf 61029808136231) (lf 3195211)) (node (lf 96218610196643) (lf 6644342851) (lf 1067481769849749676) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 12080021509) (lf 873787397950718084) (lf 873787397950718084)) (lf 89464347826474012186542088) (lf 6778626117) (lf 140203773452495)) (node (node (lf 1812127763) (lf 92369177608216) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 14027440272) (lf 1720444884832075838)) (node (lf 7969822190145161576584) (lf 93696104703966975552176150) (lf 6778806339) (lf 3457321)) (node (lf 87650737709102135901454371) (lf 12685107381) (lf 7047274597) (lf 3391835))) (node (node (node (lf 1368199) (lf 17046683653) (lf 1368199) (lf 1368199)) (lf 32438747504683) (lf 6912860231) (lf 958515)) (node (node (lf 29139004497941) (lf 128654135607336) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 121510330785941) (lf 3227907)) (node (lf 2214830101) (lf 3825655833) (lf 8634112179769926238370) (lf 3522869)) (node (lf 29140078370853) (lf 69823216705591) (lf 136355080077480) (lf 3539301))) (node (node (node (lf 1679493) (lf 15301640199) (lf 1679493) (lf 1679493)) (lf 1053937981860438178) (lf 12175328513094859710530) (lf 8523800679)) (node (node (lf 7822230220957683957892) (lf 16644489270) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 6863008549520194945170) (lf 188024407769110) (lf 3293453)) (node (lf 4228128799) (lf 136901614182553) (lf 125909316706469) (lf 3440961)) (node (lf 8412526040113556504708) (lf 4228325425) (lf 1071986469458690250) (lf 3482023))) (node (node (node (lf 1433759) (lf 12214255633) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 14832738501) (lf 8523833403)) (node (node (lf 100615985488019) (lf 139653278580836) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447589) (lf 6241820701) (lf 3490073)) (node (lf 2214846489) (lf 105015911211163) (lf 108203214755541699262988326) (lf 3490125)) (node (lf 127005338443943) (lf 13356277955) (lf 7449960527) (lf 3383707)))) (node (node (node (node (lf 303109) (lf 12482723845) (lf 303109) (lf 303109)) (lf 92919941079177) (lf 125907840311491) (lf 1076488969238724782)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 116562394103954) (lf 141304358887615)) (node (lf 2080595987) (lf 105015642841255) (lf 6913024035) (lf 3195179)) (node (lf 15235063971) (lf 12685058205) (lf 7047274537) (lf 3375457))) (node (node (node (lf 79790579942186610048679940) (lf 10200743943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831861283) (lf 7047012421) (lf 1007715)) (node (node (lf 99516071190675) (lf 102266661453876) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 119311307415701) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 31339638497305) (lf 64328208785445) (lf 3473719)) (node (lf 88253503491431971867082756) (lf 105015911309471) (lf 13355992209000575549482) (lf 3457383))) (node (node (node (lf 918828892453732484) (lf 15704342535) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 113263389532354) (lf 7986798647)) (node (node (lf 30238247673875) (lf 126456320278586) (lf 30238247673875) (lf 30238247673875)) (lf 64325524299813) (lf 6241738779) (lf 3260687)) (node (lf 10805829787) (lf 1531963) (lf 130307497435301) (lf 3547567)) (node (lf 56627600613411) (lf 3825606689) (lf 1071985919098699946) (lf 3391859))) (node (node (node (lf 1187857) (lf 14227767313) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 1695823) (lf 17248919773)) (node (node (lf 819742003734659206) (lf 16644915306) (lf 819742003734659206) (lf 819742003734659206)) (lf 846777897163571348) (lf 17047478478) (lf 3391773)) (node (lf 270361) (lf 855787295844155546) (lf 128108608643239) (lf 3391829)) (node (lf 127005875298467) (lf 13624729795) (lf 7449927727) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241647a859711f5 0x5c483c1c10601 0x192c24d849d019a 0x5c21084c69213) (w 0x242e0e382cb05ea 0x1a2486c1f90b1d 0x1fc436d490f8db6 0x15c2488c0690d66)) (q (w 0xedc34949138cba 0x192448649158cb6 0x17a42f3805e922f 0x246e3dc85709233) (w 0x1ce248ec6ab0d49 0x1fbc367491f8fee 0xc490c04b0d5e 0x1abe35780029247))) (q (q (w 0x15ca492c6b1016a 0x1ad436849278be6 0x1b4636d86b58096 0x177c13c847300bd) (w 0xb5400b46db8bb2 0xe6c48c492985a6 0xc0de89209257 0x15842d881d09243)) (q (w 0x1b243be492d8ace 0x24c6296864c925f 0x1e22499c5cd0c99 0x78c1894935925e) (w 0x24e620c84a4926f 0x1eca49dc0e70629 0x6b42b3493d8d86 0x250605784a8927f)))) (q (q (q (w 0x7a4488c9110005 0x1f5c3df494383ce 0x250a4a3c73f128b 0x19324a4c0ed01d6) (w 0x11cc343494b8a56 0x1ee43fb8710929b 0x78c0dd85730426 0x165c31f86390556)) (q (w 0xa7c03e494f865e 0x1f0e3fb87c292a3 0x163a4a9c5150b79 0x16fa4aac1f30b5e) (w 0x94c2ef49578a2a 0x1864248807c92b3 0x2546248895092b7 0x15942b184790849))) (q (q (w 0x9f613e824092bb 0x19124a6c4711299 0x5840c0495f8cf2 0x72402181150232) (w 0x13ec27c830500be 0x258606683550d06 0x151a4b1c5130a85 0x17a4b2c64f0832)) (q (w 0x1fdc3dc496788ee 0xb141a4832692d3 0x197421b84cc92d7 0x1e343f687fa92db) (w 0x25c62f0868892df 0x111c3b4c6c50ed1 0x25d62d5866a92e7 0x1d1a4bbc7690e31))))) (q (q (q (q (w 0x18dc17447478d92 0x144c2a342e185c2 0x25e63f687d285d3 0x1cca4bdc7f70fe9) (w 0xd4c338497d927a 0x26064bd876092ff 0x1cd24c1c7f30efd 0x261e3c289858f52)) (q (w 0x26263d987d70f05 0x1b143c2498b8956 0x1cde3638736931b 0x12aa4c7c5f10b19) (w 0x17a4c8c021003a 0x107426149938bda 0x1cb43fb87dc932b 0x1b0c38b49978c8a))) (q (q (w 0xb141a483249333 0x267625588229337 0x20aa4cfc42300bd 0x204c4d0c43103f2) (w 0xe5c1be49a3888e 0x1b243fa8694934b 0x86a4d4c72d134f 0x7c00d89ab8556)) (q (w 0x1fdc3a949ad8b2a 0x15ea4d8c739135f 0x25a43cf49b38c0a 0x1bde3d486f6936b) (w 0x112a4dbc7f30f5d 0x26e6010801b0b2a 0x1d544ddc7f30e5d 0x26fe1a4866e937b)))) (q (q (q (w 0x1e8a497c92f0fe9 0x27063c0850f0d82 0x1e7a4e1c29b00f9 0x271e34889c592f6) (w 0x1a524e4c6170d45 0x1aac41b49cb8cb2 0xb341e0837c939b 0x165410b89a2939f)) (q (w 0x25ac1a481db0cda 0x268e010801f0036 0x272a4e8c1f90b19 0x14324e9c6c90fea) (w 0x275e36489d58f3e 0x276e34a89d98fea 0x260434949dd8cb2 0x151431a854a9303))) (q (q (w 0x152e4c888228a8b 0x209c21885130aed 0x76c0fc85b11056 0x144c2b849df8b2a) (w 0x13324f1c5fb13c3 0x25cc3e049e58862 0x25ce32e89df0862 0x7e4336882b0b2a)) (q (w 0xd0440b881312d6 0xcb4010801b067a 0x8400f82e893bf 0x279e4bd87ac85d3) (w 0x1c6a38ac7ed0e29 0xd24338471b8d8e 0x27ae2d4821a93d3 0x129a4dcc7631371)))))) (q (q (q (q (q (w 0x27b6010801d09de 0x16742fd89810895 0x260632b80210036 0x27be3bf87f30f41) (w 0x1432253c9c1094d 0x1bcc36089f18f46 0x27ce00d801d0212 0x27ca4fac6490bb1)) (q (w 0x269c38849f382fe 0x85e40982170cb2 0x269e3dc87f70ec1 0x6c2d789731055) (w 0x1a424b9c5950042 0xcf440b49e793ce 0x1aac4c0883693ef 0x204c0fc882b0746))) (q (q (w 0x27e64cd896b0682 0x1cbc35f87a10a19 0x277c4fc89f693f7 0x39c40d80db13e6) (w 0x1aac33a883693e7 0x1c5c3b389a293ef 0x268e0bf81088e2f 0x6c38b86c30dea)) (q (w 0x1c5e4fb89df003a 0x1cbc35f86f11345 0x7c00e801b05ce 0x1c5c40b86410c66) (w 0x1c5c40b833d1036 0x36c073881b13e6 0x1a435e86e28e2f 0x1b8e293864c8d7b)))) (q (q (q (w 0x15e24d1c4310ae1 0x1c5c41949df83b6 0x27ce0ba81168e2f 0x1ecc34986c30ff9) (w 0x209c41582e90bf6 0x27de2ca85b10b5e 0x206a4fcc9690f59 0x27f61d183b11336)) (q (w 0x26aa4ffc82b1302 0x280600f801b0b3e 0x19ba501c9ad1025 0x25ac40d4a0586aa) (w 0x264449789ca940f 0x19c4504c4d91046 0x203c1aa80db13fa 0x1e842824a0b8e2e))) (q (q (w 0x1dfc507c6bf141b 0x273650589cc9423 0x26e2505c0430229 0x209c41582e9136e) (w 0x284e2ca85b10b5e 0x264441180cd1415 0x282e38986bf0efe 0x284c40982ab0436)) (q (w 0x200c00f801b0032 0x203c1aa80db1012 0x273433185950e2e 0x1dfc35f89b8942b) (w 0x136441189911373 0x2866336866f142f 0x1c5c4078355142a 0x286e3fb8788942b))))) (q (q (q (q (w 0x27b250ec9350999 0x19b426c88231372 0x26e638b880f06aa 0x131250fc3550ce1) (w 0x454021890912c2 0x20244018019019a 0x1c5c407835501b6 0x16ac4ff88369213)) (q (w 0x208c32788270d56 0x36c50f89099212 0x258650a8717101e 0x76c0fc83131035) (w 0x16a421588130b1e 0x1d8439e844b088a 0x20ac36486c10a4a 0x1a544c087f50ff6))) (q (q (w 0x209c355883713fa 0x136433188230c9e 0x36c010801b12c2 0x18dc3188717101e) (w 0x1fb43c646c1942a 0x27fe4b784cc92c3 0x287e2188a159396 0x203c36089b91409)) (q (w 0xec434a46c18e2e 0x1fdc3d649b98cb6 0x743bf84aa9443 0x26e441b4a238042) (w 0x1cb436487f50d56 0x206c512c2b305ce 0x203c00f801d069e 0x289e36088170e2e)))) (q (q (q (w 0x205c00f801d1449 0x27dc10b4a258d82 0xc9419383a303b6 0x165406d801f0036) (w 0xeac4e942178cb2 0xb34173881f0e5a 0x1aac41b82170562 0x205c00f801d0ce2)) (q (w 0x289440d8a270d82 0x28241ea850c842f 0x1aac39a883705c2 0x1e1435f86c50f42) (w 0x136441189911446 0x203c00f801d042e 0x20cc36088170e2e 0x1b2438889ea842f))) (q (q (w 0x204c4dc82ab0fea 0x6c1a783571036 0x286c3884a23803e 0x20ac2188a01099a) (w 0x28962d885ab1026 0x289e2b0867f0985 0x20dc5118a250ce1 0x208c41384d90d56)) (q (w 0x85c31886530ca2 0x1b0440b8717101e 0x1ecc2a242179066 0x152a511c7330d86) (w 0x26b4335854b89b2 0x1afc36287130f0a 0xacc173872f0e6a 0xd3c1ab881b1026))))))) (q (q (q (q (q (q (w 0x112a512c01f003a 0x2862514c6bf0ec6 0x7c2a24a25944a 0x289440b4a2b8042) (w 0x289638b880f0d82 0x78c36487b90aed 0x26b441587110862 0x204c33585950b56)) (q (w 0x13641a783571036 0x13643378717101e 0x194c3288823104e 0x85c51286310c6a) (w 0x1c5c40786c1102e 0x58c0c042179066 0x10c08b8115028e 0xba44fc85768d83))) (q (q (w 0x209c41585130862 0xcd440985b10b5e 0xc362ca830d0616 0x204c1558a0b0429) (w 0x206c4b581db12e6 0x7c00d8019061a 0x203c06d88091006 0x273433185950e2e)) (q (w 0x205c10b8833065a 0x28241ec850c842b 0x1afc3d086ab106e 0x203c338854b0efe) (w 0x27da1ecc32d0e2e 0x17ec32b862d07ae 0x1afc3e886ab106e 0x209c41582e90f5e)))) (q (q (q (w 0xcec40985b10b5e 0x20cc10a83d90b2a 0x17c43154215842e 0x143421583df0b16) (w 0x1d843cf87cf088a 0x20ac3fa85250d92 0x20dc4fe89811396 0x193c40b88270d56)) (q (w 0x19c426c88230ca6 0x203c06d80210036 0x2422174c32d0e2e 0x204a1ebc66301b6) (w 0x194441385b10676 0x85417483d7102e 0x19b210ac2171066 0x1e2426642e9865a))) (q (q (w 0x76c19343d78d92 0x285c196866e87b3 0xba638b880f05d2 0x15dc0ed830b140d) (w 0x112c3b086c90f72 0x209c2d5882b0862 0x208c329864f102e 0x19b4337859509b2)) (q (w 0x203c06d80210036 0x18d4318832d0e2e 0x20cc10b821505d2 0x1c4c15589ea842b) (w 0x204c173872f0d7e 0x6c1aa8357102e 0x1c5c407801f003a 0x20cc10a86410c66))))) (q (q (q (q (w 0xba63558832842f 0x20ac484c52d0b15 0x1a6421584310be2 0x27f4339882f099a) (w 0x1e243fa82e9106e 0x208c255877d0d92 0x8400e867109b2 0x18cc38b880f01b6)) (q (w 0x20be41982150c72 0x19c44c0c4d91339 0xb9c39a86c50f0a 0x7410b882f102e) (w 0x1c5c4078021003e 0x85432086331066 0x20ac5008812842f 0x151c41385ab0b62))) (q (q (w 0x1afc36187130f66 0x7c3bf87830f67 0x10a4cec5950042 0x208c06681151426) (w 0x8400e80190956 0x203c06d88091006 0x267433286630e2e 0x854319863f042e)) (q (w 0x1ecc399499d9066 0x267440b82e70e5e 0x7c00e82170b2a 0x190431f86330042) (w 0x19b210bc833042a 0x1e144c047b386aa 0xb9c39a86c50cd6 0x7c00e87b3102e)))) (q (q (q (w 0x260632086330042 0x19bc38983571405 0x205c173872f0d7e 0x744c08a17140a) (w 0x85c3208633003e 0x8544198717101e 0x25ac4b986c0842f 0x198c186881b1336)) (q (w 0x20244018019105e 0x18cc38b880f01b6 0x20cc10a8217065a 0x13344d08326861b) (w 0x1b2440f8789059a 0x152c41b877d0cee 0x1c5c407867105d2 0xcec40986390c66))) (q (q (w 0xc3440b832f1036 0x20cc10a8217065a 0x28a43d742e981b6 0x16542d888270a8e) (w 0x205c19d881305d2 0x8400f801b061a 0x85410b863f0c66 0x1b143da42e99066)) (q (w 0xc3625587850a92 0xcb417486331431 0x203c4198215042e 0x9d402f42158e2e) (w 0xba61db89ca842f 0x1d9a2a5c42b0b25 0x19d44dc46c18fae 0x16642d388b48e5f)))))) (q (q (q (q (q (w 0xcfc01e81089007 0x25ce2928564905f 0x16842d3882d1052 0x26062ca80270052) (w 0x26762d485a31165 0x117a4d0c4770849 0x7e411849ad929a 0x1db63f7876c939b)) (q (w 0x150a4f5c3ab0d2d 0x113c49149f792fa 0x138408e812308aa 0x27e611c823f09ca) (w 0x27f632684051359 0x15044c4c9890949 0x280e05c82e49403 0x1502357c6b10d5d))) (q (q (w 0x10642a046b19316 0x282605c84a8940f 0x12a505c5a3140d 0xe1c1f246cf8d9e) (w 0x285e1a982329427 0x246a50cc2b30629 0x189c3e787f70cba 0x165c512c4311237)) (q (w 0x28b64d384429453 0x28a2517c5010d45 0x28a644685150be6 0x134a518c0e7062d) (w 0x1b440344a3381ce 0x1ace3f886b28da3 0x1944159866112bd 0x7e41a9887910ea)))) (q (q (q (w 0x22442d7822d0466 0x22c0438a291112 0x1f7c0d6888d0a2a 0x18bc4bc86f292bf) (w 0x21e407382ab020e 0x1a1a4bcc32d0692 0xe5c1e88a298d56 0x3e44cd806d00d6)) (q (w 0xc0417e84bd018e 0x1ac41e8349058a 0x19ec43e4a3589b2 0x28de15882c70c8a) (w 0x19124bcc17f12f1 0xe5c43e867b0576 0x198451b897905fa 0x13c2f78a3510f2))) (q (q (w 0x223428a853900a2 0x6ec43a87df035a 0x21b401e853d0a7e 0x21c420c888109b2) (w 0x198443c453f92be 0x28d61628a3712f3 0x1bd436187670895 0xf40bf8107146f)) (q (w 0x21e419680e70b4e 0x28e61aa886d0692 0x28d425580af0601 0x150251ac5150c9e) (w 0x1bba51dc88d0a2a 0x41c51ec7390fee 0x5fc1d280e7062a 0xb1443e88790682))))) (q (q (q (q (w 0x28fe1828301072e 0xd040bf8a370211 0x18c431b8a3f015e 0x21b42d3803d1476) (w 0x223451a888109b2 0x1dfc0d6853f1472 0x6ec43a87df0f5e 0x5a29fc95f10e2)) (q (w 0x13223bfc2c90596 0xc524afc4ed0816 0x21e40738a35874a 0x111a51bc2b1058a) (w 0x224251cc40f085a 0x18142b9453f8a7e 0x21c1a682329477 0xaac3174a418116))) (q (q (w 0x16bc32e88889487 0x25e2522ca4310e2 0xb1417e49799482 0x290c4384a478692) (w 0x6b452289791493 0x224429f86bf0fa2 0x249c44449798b46 0x8cc0ed85950b5e)) (q (w 0x291604580870456 0x28c2525c2bb0629 0x21e443681db0566 0x21c41a68357045a) (w 0x6b404580870376 0x412526c669065a 0xe5c1814a4f807a 0x39c52780af14a3)))) (q (q (q (w 0xcb437881ad058e 0xd2443c835310e2 0x293443a835510da 0x14fc35f873b12f2) (w 0xaec49d4a539122 0x21b4529887d074a 0x21d41a4835510f2 0x1afc39d832d149a)) (q (w 0x29364bc88910a7e 0x4441f0817f10d9 0xc5418980db0416 0xe1443c8335074a) (w 0xc0418282b1058a 0x294e0d68089010e 0xd04084821107c1 0xe1419283a302fe))) (q (q (w 0x36c07382fd10f2 0x6b41a08a4f146e 0x21c443e8a53015e 0x10642d386b08423) (w 0x21b426c88810c9e 0x21f452980af0422 0x291443881bb10ea 0xbf2108c515035a)) (q (w 0x21d410882c7072e 0x293452288710376 0x1d543dd889112f2 0x14fc35f86f10e76) (w 0x8464468515035a 0x22542fa86590d21 0x18142b8453f8d56 0x12f42f786868d7f)))))))) (q (q (q (q (q (q (q (w 0x14e4028804f09b6 0x1fd40bf89d692f3 0x40444689790a7e 0x25e633c888c8a7f) (w 0x14fa363c6c70eb9 0x1a5229fc89112f2 0x12f427e49798756 0x28de0bf850c93af)) (q (w 0x275e028804d13ad 0x19b2522c1ff0b25 0x13644484a4d86a6 0x294e1c2868c949f) (w 0x220432784190619 0x2bc29f886d149e 0xc36108888d0a2a 0x150a29fc34d064d))) (q (q (w 0x279e28a85f513ce 0x1cb252ac5f50d21 0xd344e64a579436 0x296e045808714b3) (w 0x1a1c2768a0f0f5d 0x13c29c80510bde 0x223428a85430cc6 0x8444f347af8422)) (q (w 0x225432c888d0ce6 0x283e155862893cf 0x1ac1cb89bf0795 0x1e242684a5d80da) (w 0x1df433080e70d92 0x203405180d68d93 0x2a407c4a5f809a 0x1342530c06b107a)))) (q (q (q (w 0x2ac0964a6381ce 0x299e035804d14cb 0x862534c6531411 0x19845314a6b8556) (w 0xf40dd89aa94c7 0x29be0dd82e094db 0x129250eca1d0951 0x10c420c84cd126a)) (q (w 0x16543d74a718cba 0x1e2c3f987de8f5f 0x1e443d4874094e7 0x18bc36287d894eb) (w 0x1bc03585008d8b 0x29e629685d694ef 0x17ec2fa8889111a 0xb8c4be896494f7))) (q (q (w 0x1ef253ec64f0376 0x29fe3fd87bd8fda 0x1fec39ec7ed0e79 0x26e4541c3131503) (w 0x78c2b94a858762 0x2a2605c82e6950f 0x952545c17f0a11 0xb3412a4a8d859e)) (q (w 0x5429985df0c9a 0x2952547c06d009e 0xb341be4a558ce6 0xe0a548c87d10f2) (w 0x288439c4a938ba2 0x19440dd89628e73 0xd6c066835c9443 0x2a5e0638302952b))))) (q (q (q (q (w 0x18a454cc5f10d49 0x1b143d34a9b8746 0x1b0c3ea862e8d8b 0x2a7608d84e48d87) (w 0x15c254fc2b305c5 0x2a8e2f98aa18a36 0x462552c5af10e1 0xb1c1be4aa7819a)) (q (w 0x2aae3fb87ce9553 0x2abe3138aad8fea 0x19041894ab18d22 0x2ad650d879e9567) (w 0x5fc5318ab78a12 0x2aee26c886d1573 0x21c1aa84d9154d 0x16042044abd8112))) (q (q (w 0x1ea43d345818ac2 0x2b064e28508957f 0x21c41a68abb10f1 0x2b0e2ca85a90cda) (w 0x1d6c43e8a1310e9 0x21e43d483c10692 0x5fc2838abb0f4e 0x28fa283c32d0746)) (q (w 0x18c4328887505e2 0x1ebc344803d0562 0x22142f788710c9a 0x18342d585af0afa) (w 0x1aac336804f00a2 0x21c42d8888485e3 0x11242b8803d0a26 0x1e3c3eb87670f7e)))) (q (q (q (w 0x222432e8431099a 0x2b0c283866d05e2 0x1aac35186a70be2 0x177c4948a8c85e3) (w 0x22242968a8f0c9a 0x10c422685f1111a 0x13843488a5510f2 0x1e5c3ff8a63099a)) (q (w 0x1fb43f987a90f1a 0x14143d187a10f4e 0x1b4027880d107a 0x141e44a86590cea) (w 0x13b4436889105e2 0x275c52784af14ee 0xbc6026805109fa 0xc4a257c6dd00d1))) (q (q (w 0x15822bec3151292 0x14542a146dd8b5a 0x4400a849e8ecf 0xec453a83148f5f) (w 0x1efe073833714c6 0x10c44ebc9ff0d21 0x1a4a527c5fb147f 0x26141724a8d8756)) (q (w 0x16b42b247858f0a 0x17724c2c525039a 0x14400a819b08be 0x149430f4a8f80de) (w 0x2aee036806f0a4e 0x19fc2f089750c3d 0x25d2561c06d00de 0x188430f8ac58d56)))))) (q (q (q (q (q (w 0x1772563c06d00de 0xe841b5836913fa 0x1aac34486a714ba 0x27f6027804d00de) (w 0x19342ee892904a9 0x13f421084b508be 0x16ac2b08563151e 0x2b0c56389fd0c46)) (q (w 0x1bc0288abb1122 0x13c026880d107a 0x24a61788a7700da 0x95449682c70c99) (w 0x117c00a83f9080a 0x178429385d90bae 0x13c406806f00a2 0x10c422149fd80da))) (q (q (w 0x1fb43b28a5d8b3a 0x2aee3fd840b151f 0x5c060850710d9 0x191c294852b098e) (w 0x1aac406883d0ac2 0x2aec52a45078cd6 0x74255dc8890cae 0x193410e81a31216)) (q (w 0x2aec292858d0ac6 0x225427e8507096a 0x19c433586ab0cfe 0x203441e805109da) (w 0x2234178804f009a 0x1f52283c92913fa 0x1ff4316890b8fae 0x1a44561c2ab1577)))) (q (q (q (w 0x1aac44a8657158f 0x165456388949593 0x225432b85b110e2 0x21c42f98ac90d46) (w 0x16542d585b11112 0x27f444686790a0e 0x1332283c92914ee 0x2abc52a49298856)) (q (w 0x2242563c5f513fb 0xeac54845078a0e 0x1632548c3a30762 0xe8c1914ac98b56) (w 0x2b3655e88749597 0x2a42567ca7f0d21 0x1ffc27289cb0236 0x1e9c3f987a90f2e))) (q (q (w 0x1a0c27685050f42 0x1e9e35588950cea 0x1f3a53dc5f114f5 0x21c4155862f13a6) (w 0x274e33585950b5e 0x2b463eb87d50c4d 0x2b4e2fd8aaf0d29 0x274c44485970cae)) (q (w 0xb34499837a93a7 0x2a4443c887d14ce 0x274c1d183b10756 0x13c02886890bde) (w 0x1422499c675110a 0xfa43ae875f0f56 0x21b4438817f0556 0x19bc196834f069a))))) (q (q (q (q (w 0x21b41ab88708ebb 0xf941f1817f0556 0x1e7c28249d3865a 0x1fd63fa87f71523) (w 0x1d7443c8ad59372 0x13b433a8933070a 0x1d763d3850705e2 0x1d62499c9f90b7d)) (q (w 0x274c3138ad79216 0x18342f78689070a 0x16541d1804f00a2 0x1e9428749d38be2) (w 0x21b43ea817f0fae 0x16542d983570c4e 0x274c2f8866b0cde 0x1a8c353866f0cd6))) (q (q (w 0x13b43d3875d112a 0xbc628382f114ee 0x1e3a283c3970795 0xbc4448475d928a) (w 0x20f43bf864c85e3 0xb1432647a7901a 0x223253bc52513a7 0x17ec2fa88890a5a)) (q (w 0x2b6e339869295b3 0x1d0a56ec9450ae1 0x31c17f47438ebe 0x1d963f6876495bf) (w 0x1bca56ecadd0ff9 0x1fb43d846f38fda 0x2b8630686a28f63 0x1dfa3c0c7ed0f01)))) (q (q (q (w 0x15023bfc80d107a 0xacc49d4ae38b2e 0x2b9e35586a295cb 0x1332574c9470625) (w 0xf041954aeb8eba 0x2bbe15a82e295db 0x3bc36f87cb0dd9 0xa426446df80d2)) (q (w 0x29cc2664af1804a 0x25f41714a738c8a 0x1b663f786d895e7 0x2bd6289851511f1) (w 0x2bce0dd8af31441 0x2bde329865111cd 0x2be615a82b31199 0x131a57dc93911b5))) (q (q (w 0x270a57ec0250052 0x2ba42b849c3806e 0x158a574c65f03c6 0x1f7c3224aff8386) (w 0x2c061d283128fbf 0x2c1619a8b038576 0x2574583c0290ac9 0xbf40a680d292bb)) (q (w 0x16743134b098602 0x1741d04b0b8be6 0x13e402f4b0d80b6 0xefc5324b0f89f6) (w 0xb34326837b0702 0x2b7656e869294cb 0x1e2248acaaf1229 0x5fc53183e5135e))))))) (q (q (q (q (q (q (w 0x1dc1e64789866e 0x13b428443cd879e 0x16c02c85ee879f 0x2c460ff832a935f) (w 0x2362589c65911f9 0xd9258ac6610cb2 0x283a58bc2bb076e 0x7e41914b198b4a)) (q (w 0x195c2fd85729637 0x17842ec4b1d8a26 0xdec0a186da963f 0x2aac3dc46db8706) (w 0x1342555c6270f73 0x1e363fd87ed0f1a 0x1432590c5b10cd9 0x94c1bd4b2382ea))) (q (q (w 0x2c9e3028690964b 0x197c0f3851f0ae5 0x2cae073889e9653 0x75a596c25706f5) (w 0x9fc1894b2f8336 0x27d41bd4b318502 0x1ace359800293eb 0x1352599c51311cd)) (q (w 0x39c199831714ea 0x189a59ac2b30cc2 0x1f5c3d24b378f9e 0x18bc28687d58faa) (w 0x12c3ce86d69673 0x2a862188aa08daf 0x175a59dc26d04ad 0x1b640344b3d88b2)))) (q (q (q (w 0x2cfe126837a8db3 0xdf25a0c16b06f9 0x11bc2b04b43828a 0x1f125a2c5e30bae) (w 0x1fb439847c58fe6 0x76c215858e8e63 0x1f1e3eb87c6968f 0xf925a4caad0d25)) (q (w 0x2c6a5a5c17f067a 0x99c1564b4d859a 0x2d462d88670969f 0x7520e8c02703a1) (w 0x9c0e941d5804e 0x75e01381d683a7 0x109a214c0290851 0xdc10244278052))) (q (q (w 0x81e01b8206840b 0x7620c0c0890301 0x22c15641d9804e 0x36601280d8855b) (w 0x3fa212c0290849 0xdc10140ff806a 0x3ee01a80fa8407 0x3e207ec03501f9)) (q (w 0xe44a840f9806a 0x9f612d827c92a3 0x612020c0330081 0x2240c141858112) (w 0xabe04582ae8307 0x34a06bc02501ad 0x9406a40d3804a 0x34601280d081ab))))) (q (q (q (q (w 0x10a24cc08d0931 0xe421e40438066 0x10ee01c843a887b 0x296a046c08d092d) (w 0xa44d044978b5e 0x296e0458b4e9343 0xfa597c269165d 0x14c44aa403f8036)) (q (w 0x7b601781ec92ab 0x3ba0f5c02f03d5 0x7c0df40ef805a 0x2f600e80bc837f) (w 0x28824adc03912b5 0xb1c4d24a218b36 0x2c461678b10934b 0x26ca58ec5971639))) (q (q (w 0x19dc17449b38a36 0x27ae33b89ea969f 0x28ca4f1c65713c5 0x149c5a24b538cc2) (w 0x29c63278a70968b 0x25224a1c02f1285 0x14bc2c04949805a 0x2bce3288af28b03)) (q (w 0x29f2542c65b1509 0x19843df4a7d8b4e 0x27e633d89f88f7f 0x25622bec65f0af9) (w 0x1adc00149598a6a 0x1ae635c80028d6f 0x12a001c6bb0005 0x1b4c02546bb8daa)))) (q (q (q (w 0x1a637080688097 0x4fa04dc6e50135 0x1c040ae413f8dfe 0x576381815c8da7) (w 0x65a36ac705032d 0x1c9413241978e0e 0x1b9639382648dc3 0xa2a132c72904c9)) (q (w 0x1ddc236428b8e56 0x11b63ba846c8dff 0x1212380c7790909 0x1f8c32244858ef6) (w 0x1c163ee86448e07 0x1912383c7e10c89 0x1f9c32247258fca 0x19563f486548c8b))) (q (q (w 0x1b920cbc7d7032d 0x1ea43c846e58fae 0x1ca63d4879a8e4f 0x1be237fc7a90dfd) (w 0x1d7c3a846f98ebe 0x5763af815c8e57 0x1e52132c75f04c9 0x1fdc38247518fee)) (q (w 0x1d263f987488e0b 0x4fa3afc7f30f2d 0x1fcc36a413f8fe6 0x1b863f986e08dab) (w 0x1f7a236c7f308d9 0x1fb404d47758fe6 0x1c1e3f687068137 0x1c72375c7ef0dd5)))))) (q (q (q (q (q (w 0x1fc438f471d8fde 0x1dbe3f8876e8e3f 0x1c22366c7eb0d99 0x1fac35b47098fd6) (w 0x1c363e5870c8d6f 0x1ae23b9c7cb0ee5 0x1f2c35d46b98f96 0xe3ce80028d77)) (q (w 0x5a034c79d00d1 0x1d400b4035806a 0xce019801680eb 0x5a01bc037002d) (w 0x1c400b40398072 0x1ce039801680e3 0x5a3bbc83d002d 0x211400b477990a2))) (q (q (w 0x1e4642c80168ef7 0x5a3cac85d002d 0x212400b47979082 0x1e7643080168f37) (w 0x5a3d4c869002d 0x213400b47cb90ca 0x5e42a80168faf 0x1f2005c00b00f9)) (q (w 0x3c03e400d801a 0x1f6403807c801f 0xfe040802b007d 0x10a020c0230081) (w 0xa3452d40438046 0x1f760138b2e851b 0x1dda019c0230065 0x203403e4777901a)))) (q (q (q (w 0x1de6410877880fb 0x1e423bdc8150ef5 0x20b43ca47919052 0x1e5e40887968f2b) (w 0x1e723cdc8190f35 0x20e43d4479d9062 0x1f2e41a87ca8f53 0x5a3ebc81d0fad)) (q (w 0x195c4d94017904a 0x1f862cb89e28fbf 0x18ba3f1c59b15e5 0x6e44b147e58fa2) (w 0x1fa64d883e28fcf 0xe9419a81e30626 0x9a40e847eb8576 0x5fc1a083e88fdb))) (q (q (w 0x1fae32f87ea8fdf 0x1fc62eb826d0bbd 0x1fce1d2833507c5 0xad419d81bb05c5) (w 0x201e21384c28fef 0xc0417f827503a5 0x228241ec0c7101b 0x22f2420c8d1069e)) (q (w 0x1fb2422c899069e 0xdc2c947ed8336 0x9418248498072 0xb2c41e484d804e) (w 0x1274326483d8022 0x53c26148518596 0x117c2ef4855898e 0x1400382d690b3))))) (q (q (q (q (w 0xd0419a889a90bb 0x22b419b889690c3 0x65c39f486190c2 0x7740d8823f062e) (w 0x10a0cbc2bb0a2a 0xb240e94865810e 0x162a434c2ff060a 0x5bc07f49b18a5e)) (q (w 0x278e53a83169367 0x3e252dc64109a2 0x14cc3264af382de 0x1e427f4b2f8936) (w 0xb2432644ff8a06 0xc025aac5350a07 0x11225abc027004a 0x9c5834b59807a))) (q (q (w 0x2d6e4dc88cc960f 0x16f25aec30d1109 0x295446a4b5f8be6 0x195c4694b6185d2) (w 0x2d8e5ad897905d2 0x28ee28d86571475 0x3f25b2ca43112d 0x1fc412a4b6782de)) (q (w 0x1ec2458b698bbe 0x2db6211856696d7 0x1b6a5b7c16b0259 0x25e45ad46db84a6) (w 0x2dc615d831296b7 0x1fda5b9c67716b5 0x19d45ad47f7870e 0x243c3b7845696eb)))) (q (q (q (w 0xeac4d487f696ef 0x2de627785049353 0x2dee27a841b0949 0x13bc5bec9831271) (w 0x2e062778b7f941a 0x1fe25c1c4190a89 0x2e1e1748b858eea 0x2de25c4c4db0cdd)) (q (w 0xee436f4b8b8f42 0x1e7c4bd869505d2 0x133426884810a0a 0x286c3cf8b7885d3) (w 0x2e405a812105d2 0x1d7c25484e509c2 0xba62778b8b1306 0x2e0442b888311ee))) (q (q (w 0x239c4d488b0971b 0x23025c6cb8d11de 0x166c3f34b8f9716 0x13bc5be8b8e9723) (w 0x19f45c688c11186 0x2e361a7866c96fb 0x23ba5c7c65911ed 0x2e3c5c08b938cb2)) (q (w 0x2e2c46d4b7d96fa 0x2e3c4c18afa971f 0x2bee46d88dd09de 0x1f0c4994b7d96fa) (w 0x1a9c5be4b8f8ea2 0x2e5655f850496fb 0x13bc5cbc7f50d29 0x19f45c088f71733))))))))) (q (q (q (q (q (q (q (q (w 0x22c44d488c09737 0x19f45cd88ef11ce 0x2afc5bc88ec9737 0x2e6c57d4b9d8ffe) (w 0x23a430688ea9737 0x14125cfc5130a2a 0x1cb43fb4ba189da 0xad45738b9f0e0a)) (q (w 0x2e7e5c088b11182 0x242c2f8843f0c4d 0x13bc2528b790f4a 0x2e9650d8a909747) (w 0x260c5d18ba7899a 0x239c57384ef1716 0xaac3f54b9f973e 0x23d45c088ec9747))) (q (q (w 0x237a5cfc67d173e 0x2bea5d4c60d14e2 0x2df41d18b9b173e 0x169c15587e495f7) (w 0x2df6041850c8fcb 0x23625cdc35f16e9 0x26ec3fb4b9f874a 0xaac1f147e58fca)) (q (w 0x138422685dc9757 0x2f419682e4975b 0x1abc26c86e70cde 0x2d2c08e8123112e) (w 0x1cc43a486c706ca 0x272c3fd87f91002 0x145c28c83ab070e 0x210c40982b50942)))) (q (q (q (w 0x2ec63fc8978975f 0x22ec5d78bb38eea 0x1f9633e82b50fca 0x1adc2418285095d) (w 0xd8c09081231632 0x205c345838506ca 0x248a142c873108e 0x2e8414244838246)) (q (w 0x1d244858abf099a 0x1fe43fe87ff12c2 0x14641d589cb0ff6 0x2112142c6430a2e) (w 0x36c45e8325146e 0x2afc26882b10576 0x1fec3ff89610e0e 0x22ac14283ab1396))) (q (q (w 0xa1633e87e51196 0x1f9626c834f0cdd 0xa9435b87210485 0xd8c1f181230542) (w 0x26ec3a3875506ca 0x1fdc19d83870e5a 0xe8c4d4883710ce 0x145428c8517056a)) (q (w 0x21145d788ba908b 0x1a543fb88ba908b 0x1c143ba872d0ff2 0x21161d182b5108a) (w 0x1b925d7c5a51485 0xe2415286e58472 0x242c5d74bb58372 0x272c5dcc7fd176f))))) (q (q (q (q (w 0xe8c42288cb1156 0x1ba2142c67d050a 0x22e2422c0bd0d72 0x26a633e89031352) (w 0xee61dd83b90da1 0x2bec14289a91191 0x19ba142c4ff06be 0x82c26c83131082)) (q (w 0x2d2c57783e31142 0x1b1c1d5833b070e 0x1fec40087310e7a 0x23dc15a88f512f2) (w 0x2bec14288b31186 0xa1627f867d06be 0x2eca1ddc5250ac1 0x25e2420c2b50cfa))) (q (q (w 0x165431349a98cfa 0x126c210840895f7 0x2eee2d486269767 0x2ef63fe890b0bea) (w 0x1c7435785210485 0x6dc15080bd0dce 0xf8c08e81230316 0xb941b2836315de)) (q (w 0xeac19d83871696 0xad4250883310c6 0x1b1c5d887491376 0x210433e89a91002) (w 0x62e46489031172 0x210629285ab0b15 0x21125d8c4910875 0x24401883f3023a)))) (q (q (q (w 0xd945a5801f035e 0x2bbc17284cd09a2 0x258438387490d8e 0x1fec3fc88010e62) (w 0xeac19d83871396 0xb925dfc2b50942 0x1bb405e80ef065e 0x48c35786b90dce)) (q (w 0xfcc0ca8121023a 0x13441b183651696 0x1c1c3a486c7099a 0x1fe4400873112c2) (w 0xeac1c389cb0ff6 0x12845df88131086 0xedc18a46ed856a 0x1bb633e86ec977f))) (q (q (w 0xcec5d5c3871755 0xf8a5e1c3ab1783 0x28925e2c2ab0676 0x10c44624bc78a36) (w 0xa843684bc98b56 0xf9427984f104c2 0x394217850907ce 0x1364196889902fe)) (q (w 0x211c40b866b0cda 0x13342688bc910e6 0x20044b08abf0d8e 0xeac4e587fb0ffe) (w 0x98633e86ed1156 0x14142f084ed0d0d 0x286c28d879f1202 0x23f421884cd14e6)))))) (q (q (q (q (q (w 0x12ec34346ed8b56 0x27c25e5c5e10ac2 0x1bfc1454bcd82fe 0x76c1d382a1047a) (w 0x102c278844f0be2 0x1b3c420858f121e 0x10bc35986af0aca 0x2dc0d681b70856)) (q (w 0x148429180e501c2 0x41c4178aef099a 0x1bcc39889610e0e 0xf45e58901179a) (w 0x19ac26c88a902fe 0x224c43388370a4a 0xad4376833b070e 0x1a2413a8b0e816f))) (q (q (w 0x149c2f085630d0e 0x146c2188a728517 0x23f414589010543 0x225441c86ed016e) (w 0x98445d88cb056a 0x1b1c40040b78cfa 0xa2e4e58b4b04c3 0x2de14280b70315)) (q (w 0x23a4443885b05d1 0x13bc254418b8b56 0x62e527818a85d3 0x2e9a37fc96f0d21) (w 0x23045e4882f89de 0x1fd44bc418b8316 0x25724bcc8e909de 0xd3c10180150332)))) (q (q (q (w 0x19ac336829d09b6 0x25e429288410b1e 0x2dd24bcc4cd0856 0x19ac33684db069e) (w 0xd7c4bc87270ffe 0x54427e49798cfa 0x1a242b084771793 0x2f2e29385e10d0e)) (q (w 0x25e633e8a4f12f1 0x2f3620581ad12e5 0x62e33e818b12f1 0x17ec4bcc9c70a09) (w 0x2f3e4fc8362938f 0x2bba5e8c74b0f32 0x1e0439884a5179a 0x23641d2838717a2))) (q (q (w 0x224c4338837069e 0x19b426d832d056a 0x23bc27788fd0cd6 0x1bb45e589010542) (w 0x19f40c588cb056a 0x1a244a68bc88317 0x17842eb86ed8d0e 0x17d447f4bd38a4e)) (q (w 0x1a442f88bd317ab 0x240c33e818b173a 0x2de14280b70316 0x62e00e801f05cd) (w 0x1774210848d1359 0x9d413585670bb2 0xa162f685270d12 0x1a1a4d6c1e31475))))) (q (q (q (q (w 0xa162f08285161e 0x7425cec2ab0fdd 0x2f4e2b2856104ee 0x1dd25ebc4f10a09) (w 0xd3c46c4bd98a42 0x2f6e3f787f31152 0x1b425eec17f020d 0x25ca5efc88710b6)) (q (w 0x2f8e2058be18b56 0x1c1c3af85bb09c1 0x2f9639588008b77 0x1a225f3c27503a1) (w 0x6ec2a24be99232 0x2fb601e844a97d7 0x2fbe007800b006d 0xe345f8c0bb05c9))) (q (q (w 0x39c44b438d856a 0xe1c0bd83e497e7 0x2d2c4de82e497eb 0x6dc5774bf78172) (w 0x17d4479438b8716 0x2fee1f7877497f3 0x2ff638287ad0a85 0x2fda3c2c7850951)) (q (w 0x68412a4bff870e 0x300e29385629803 0x301628c85170d65 0x301e27683850d15) (w 0x2312604c5f5118d 0x14544634c0b8bf6 0x303e4a28702981b 0x130a608c0b50951)))) (q (q (q (w 0x6bc4914c138842 0x305e577838b182b 0x1cd639a86f70209 0x7400d87170209) (w 0x306604884d08e2f 0x110a60dc00d0f95 0x343cd4c1d8d82 0x307e43a800b001e)) (q (w 0x2efa610c17f07c9 0xfc2244bbf8576 0x83610685789847 0x159a5ffc2b517fd) (w 0x2afc2864c258bc2 0x30a62f0868c984f 0x30ae018802b0891 0x342616c1410991))) (q (q (w 0x2b2617c141013e 0xf42234c3182d6 0x152e0ed854a9867 0x193261ac11d09c9) (w 0x30e61678c378a6a 0x30ee28281390a19 0xeac61ec3871695 0x23fc28a88f4987f)) (q (w 0x30d62798c349883 0x189a621c6ad016d 0xa9c3144c458bf6 0x31263f685dc988f) (w 0x2afc5bc4c4b8ace 0x219408c4c4d8ffe 0x2f5c0bc86d0989f 0x1b1c61f41798a1a))))))) (q (q (q (q (q (q (w 0x90a628c9a91002 0x1b9c38e86af17b2 0x1b1c5e14243817a 0x27ca373c9a91002) (w 0x1344286871d81b6 0x36c26849f390ca 0x63c12e824297b3 0x2a1457782e50506)) (q (w 0x48c08e8363065e 0xe1c1d5874906ca 0x27ca121c2b50cee 0x136412188ad069e) (w 0x2afc3638c3f112e 0x1ffc400873112c2 0x19dc34a87fb0ff2 0x310c1d588431026))) (q (q (w 0x602121c4a10dce 0x97608a8117028e 0xa0e1d586771731 0x22c24f9c33d17fd) (w 0x90e37382430506 0x280a5ccca1b0ec1 0x10942b34a03867e 0x310e2058bec97ff)) (q (w 0x1332629c5250b69 0x315e3578c55885a 0x1c1462cc5210d6d 0x316e28284f50096) (w 0x18aa62ec2431205 0x2f42f887ef15ae 0x1ae447e86e91082 0x1334290851b0856)))) (q (q (q (w 0xaac43388370e0a 0x306433d8aef035e 0xad419d82e51436 0x1d946214c19870e) (w 0x22a43f785a90eae 0xaac26484c509b2 0x5d426c8c4e9887 0x1fbc1f48bdb1152)) (q (w 0x17c0998c190ea6 0x17ac2f085ed1202 0x128415588951072 0x22ec19d82e5015e) (w 0x110a60cc387056a 0x317e2668c4f9732 0x102c47e8c618862 0x158c2b385950b56))) (q (q (w 0x1412621cc430c8e 0x158c2ca8c638d8a 0x6b415a87050a22 0xaac1c38a9115de) (w 0x1b1c3d54c658676 0x13b433e8c6498cf 0x2bc0d68c191886 0xe1c15a82e515de)) (q (w 0x135260cc8bb0676 0x45c47e80db0862 0x136433888650b56 0xfa45ed88a902ea) (w 0x26ec50d87550fde 0xcec1c38c190e5a 0x46260cc8bb0556 0x2f6c45481750086))))) (q (q (q (q (w 0x22ec44a87ef07d2 0x1dd43c58c568087 0x13d43678c170a42 0xe2c4498867106e) (w 0xad417280b5071a 0xcec1c38aef035e 0x129260bc67b1176 0x146c3c088fd17c6)) (q (w 0x20dc62d87050f46 0x305c548889310ce 0x6b405a838b0cf6 0xad41728aef035e) (w 0x22ec19d838d070e 0x46455f8b228717 0x199402188650eb6 0x178429385630cc6))) (q (q (w 0x22a4155838b1202 0x2bc60c88ef1406 0x2bbc0d682b505ca 0x10e45d833b070e) (w 0x10ac218884111f9 0x16a431685f1099a 0x1ccc396890b1436 0x10e45d82ab0086)) (q (w 0xca21c5c6cd0095 0x76c46c83a317b2 0x84c3f98bdb07c6 0x26ec4cc8a1b0eaa) (w 0x1fdc2d287330e5a 0xe1c02188f70376 0x10e45d82ab0676 0x31721c6c5a90c5d)))) (q (q (q (w 0x10e12180b70086 0x109a05bc3ab1841 0x15ca501c3f908de 0xf9a0efc51f03be) (w 0xe32548c34102fe 0x242c455838d8556 0xeac33b86950ffa 0x18ba021c0431196)) (q (w 0x106c5f542a7854e 0x249649286ce97b7 0x134a5f1c51b0ee9 0x159a60bc031005a) (w 0x149c2f080270052 0x30863d885429833 0x18b24c9c5eb1325 0x24f43814c43810a))) (q (q (w 0x316e4b08a6298af 0x1d9a4c3c9870955 0x122421d4c5d8376 0x169462e4c6587fe) (w 0x31ae13c83a098d3 0x1c92636c2a307c5 0x1cd44074c6f931a 0x7400d82150316)) (q (w 0x180421789d68e6b 0x9401484ca98e3 0x34007803498e7 0x2da63248b6898eb) (w 0x267a493c51b124d 0x267e26284c702a2 0xb8c63bc6430a85 0x2c415c82e498f3)))))) (q (q (q (q (q (w 0x7e41a6822e98f7 0xc54143831698fb 0x14bc298879c98ff 0x320e1a483229903) (w 0x321628c82b70ee9 0xc8c19383c901f1 0x321e32e857703b6 0x1c1a490c1b51241)) (q (w 0x1502644c519056e 0xf041bd4c8b98ae 0x323e5568b18991b 0x31e2648c64305c5) (w 0x317263cc7b10e62 0x315e328851518ae 0x2c64649c9b70fa1 0x325e0e68562992b))) (q (q (w 0x2aa41c082971675 0xdf413583829933 0x17c23c86869937 0x1d0c3224c9d961e) (w 0xe641cd8c9c993f 0x158c0a88216993b 0x259a10bc6890d0e 0x1a24343839d073e)) (q (w 0xe741cf805e92cf 0x10d421b89109943 0x32965cc84489947 0x86408383db0631) (w 0x1e4c4cc86f90e86 0x168401e8b530f1e 0x78c073865d0862 0x269e4d38448994f)))) (q (q (q (w 0x1974269875d0aed 0x32ae06682fe9953 0x178e2f285e300bd 0x244a2f2c1bd0ecd) (w 0x19744f247678be6 0x5b40b181109227 0x2b9c353829f0796 0x5960b28180995b)) (q (w 0x1465689b30222 0x32b635580250046 0xf92657c1630d4d 0x39c18a873d0eae) (w 0x5fc19b86611963 0x20841d283850562 0x32ce40e885d109a 0x32d63a0872714c5))) (q (q (w 0x32de33080e7062a 0xe9440c82c70ef1 0x1d0c08183150172 0x2400380050df2) (w 0x1e5a65cc3370562 0x21741758cad1966 0x14c0048007000a 0x106451182e29977)) (q (w 0x1dec41481bb1302 0x4443348357160e 0x2400380050226 0xac432480250046) (w 0x32e43c94a238ca6 0x1e5c073817f14c6 0xcbc4d981651446 0xb1c1b4879b0d4e))))) (q (q (q (q (w 0x1440e86611976 0x20940298009000e 0x1a2c1c2864b15e2 0xb341d04a238d56) (w 0x1aac3458a23058a 0x2da2511c05500a6 0x2f1c4184cb98c1e 0x32fe0ba8508997b)) (q (w 0x134406d811109de 0x1ffc4088961157e 0x272c4f9834d0ff6 0x194c33b83ab0486) (w 0xb14166879b1042 0x8c0048007000a 0x192c5788825004a 0x27ce51188390cb2))) (q (q (w 0x19d456ac4ef15a9 0x20944f9881d1983 0x288c41c864b15e2 0x288e277850893e7) (w 0x2bc653189351411 0x16ac661c9130f29 0x258425284191052 0x2400380050f02)) (q (w 0x331e20c8828998b 0x332620d84131245 0x2072665c9610999 0x10c45744ccd966a) (w 0x15942d885950ef6 0x1e5441885ef0a36 0x1a2419786170c26 0xda43cd881d00fa)))) (q (q (q (w 0x9c16382cd078a 0x240038057000a 0xac432480550052 0x2b9c14f83a30be2) (w 0x244a667c6ab0d4e 0x334e3ca8cd1974a 0x13b40048007000a 0x17bc2d5856499ab)) (q (w 0x1f41e48cbb0d12 0x333c66a860d0c2e 0x9c57386a7053e 0x192402a802900ae) (w 0x10ec2c94ccf8d56 0x2403e829b19ab 0xc7c2c94cd78c92 0x335c03d848f0796))) (q (q (w 0x2f4218fc1710c92 0x1e6c1c3891312c2 0xf2c41882c50cfa 0x64002807b16d6) (w 0x202c4028009000e 0x208427682b10c92 0x14040b886a10746 0x1a840b8831f0f2a)) (q (w 0x140038009199e 0x124c280431f93e6 0x1aac18f86a519af 0x246a66cc9f3199e) (w 0x2c1c4c088290a26 0x141a686690ef6 0x10c43248009000e 0xca42ca89de99b7)))))))) (q (q (q (q (q (q (q (w 0x10c432e8cdb0cda 0x277e489878f128a 0xd4c18b81e30ef5 0x217465980e7065a) (w 0x1e4c3a189df103a 0x2bf426c87971226 0x197466c816f09fa 0x192c02980570f2a)) (q (w 0x17c44f98ccf0562 0x24355831f0d4a 0x17ba42ec005000e 0x32cc3448669160e) (w 0x192402a80571976 0x19a42c749df8d56 0xca2659c6490636 0x277c659866d0b06))) (q (q (w 0x2bf426c843b0f2e 0x186403e816f09fa 0x1a94249885d0c1a 0x192c0298057063e) (w 0x1c0048ccf0d56 0x1a9218fc9f3000a 0x1e741d1885d8c1a 0x26dc3a18c5d062a)) (q (w 0x39c531878b0f26 0x1c00284d90f2e 0x194433086ab0012 0x1e8c65f49df8662) (w 0x209426d8cc50222 0x20a43bd865113be 0x9401185ab0b5e 0xb1c3cd84ed0562)))) (q (q (q (w 0xc7c16689b3103a 0x19b42ca89f3199e 0x1c00486ab0cde 0x15c27e49df800a) (w 0x17c448d4c5d80a6 0xe8c41486a50a26 0x1d0c40a83151642 0x39c59a879303c6)) (q (w 0x1e5c21889130666 0x277c3ca8c5d09b2 0xac4336866f0b2a 0x24163879b0d56) (w 0x19844f98005000e 0x277e18f82cd103a 0x10c428985991235 0x124c21d858f0f2a))) (q (q (w 0x76c1d186a50be2 0x1e4c3a18317062a 0x2c1c0738a631052 0x2bf426c86690f2e) (w 0x1aac158864b0c92 0x140038009199e 0xb3440e866113e6 0x13f44ef832d063e)) (q (w 0xc7e4f9805300ae 0x2dfa4efca110949 0x1efc40e4cbb8c9e 0x331615882c5197f) (w 0x27060bf89c11411 0x1f5c416842b1965 0x145318913099a 0x2072504c009000e))))) (q (q (q (q (w 0x163c65981db1462 0x19a419682b10c92 0x76c18d8ccc9463 0x10ac21d860f0b1a) (w 0x1454416879d1462 0x1e4c3ba87430a26 0x1e6c3288a090f16 0x19d45838cc51052)) (q (w 0x2bf426c86690f2e 0xac4325864918ba 0x14003800913e6 0x282618f88390cb2) (w 0x1dea518c2b1197d 0x16ac2d7882918ae 0x2400380050b2a 0x31f4373877a95fb))) (q (q (w 0x20845b4883115fa 0x28c416282cd0f36 0x10f403d84890922 0xac401180270876) (w 0x20e433a87970cb2 0x140048007063e 0x162c2f889789043 0x2dda518c6590c92)) (q (w 0x295420b80e50512 0x134427089cb0d22 0x1d7c4bd8bed1472 0x1e843cf876512c2) (w 0x1414638803d0f46 0x16ac2d788290ef6 0x1c0028a310b2a 0x196440588050012)))) (q (q (q (w 0x1e5c4108cd30cea 0x244f984ed09b2 0xc7c41c8005000e 0x27cc029805709fa) (w 0x4540b08180863f 0x270440888218232 0x2134414879b0c9e 0x19fc34188250ace)) (q (w 0x282418f866f098e 0x1401389f309da 0x940118009000e 0x192c32480530052) (w 0x2136330893a863f 0xf8a4f9c6751509 0x16941558c790eae 0x146c3b34a098376))) (q (q (w 0xaac3f94a318862 0x145c28c89229473 0x2c1e1ab866e95fb 0x1064329898705cd) (w 0x8cc14782ac930f 0x8c0138b77845e 0x1da43ad4c5d80aa 0x5946578180997f)) (q (w 0x5c40b5837e995f 0x128e25182e6998b 0xc4a546c6771519 0x9442ec4ccd8762) (w 0xeac1668778999f 0x186403e4cd38fae 0x336e1b7825499b3 0x1ada66ec5f10d31)))))) (q (q (q (q (q (w 0x18344164cdf836a 0x1428a85130f3a 0x12a2670c009000e 0x12a209dc13d0276) (w 0x4ec1f28139026e 0x4e61d48bf4826f 0x1c002831f0f95 0x169462b413b8012)) (q (w 0x2fd607684d0863f 0x20b262bc5911059 0x25ca671c82912ea 0x46c1be4ce58b5a) (w 0x19d434a84e50746 0x33a6101859299cf 0x2bc24c3c1bb130d 0xf3c3434af18ca6))) (q (q (w 0xe0c03b82570b96 0x1de42498b6f0a02 0xe8c1d286a70d4a 0x1aac3a187a3062a) (w 0x134441c879312c2 0x1433080e70f7e 0x1540298009000e 0x2074159832f0276)) (q (w 0x1c00287cb02fe 0x16bc3384b6f8012 0x33b60b080fe99d7 0x8c00281150232) (w 0xe945094cef804a 0x10bc2664a13865e 0x194c1c88bf099e3 0x640db8c1497e3)))) (q (q (q (w 0xc5260ac80b100a 0xacc19783af01da 0x95c1c04cf38cc2 0x33de14f83d299eb) (w 0x176267cc37d0ef1 0x185c66c4cfb852a 0x33f61c5803e99b3 0x33e267fc2510705)) (q (w 0x141f28a13070a 0xcbc09d8009000e 0x1aac3e54cf9903a 0x34060048007000a) (w 0x2400380050f95 0x3384288858c9a07 0x20b44b9882914fa 0x19a41ab877b03c6))) (q (q (w 0x9c5b881db195a 0xa40048007000a 0x1984159832f00a6 0xe1c40e83a506be) (w 0x33865b78811106a 0x129420a840d1829 0xd5c345877b09da 0xb9405a8cad0d56)) (q (w 0x260c4dd8bf115de 0x1441a8ce10e76 0xacc1978009000e 0xe1c5b78811103a) (w 0x154029835f0742 0x338a577c65305b2 0x1aac15587eb1412 0xe1c40e83a5065e))))) (q (q (q (q (w 0x194c41a83570ef6 0x2dbc4088aef19de 0x1fae0048007000a 0x3fc4d9816d0d4d) (w 0x143558caf0226 0x204402980250046 0x1c3e58aef96de 0x1f2a5f8c0050012)) (q (w 0x5c5f88c1589b2 0x2400380050fd6 0x33e23f5cb6f1022 0x5d40c0816302be) (w 0xe3c0db82e282bf 0x36c0af811297e3 0x14c0128023062a 0x2dbc40882b3065e))) (q (q (w 0x32ba0afc81d0cc2 0x1a9a656c0530d56 0x3fc4d9816d0d56 0x95a657cd03000a) (w 0x13f41c186870b96 0x1c02b807702d6 0x338609d805500a6 0x1f43ca86151979)) (q (w 0x17c42498ce119b2 0x1c00286a50d4e 0x301453e4cbd8012 0x20b448789731052) (w 0x3ac0f181e108fe 0xf1418a831300fa 0xe1465e83a30786 0x20140148019004e)))) (q (q (q (w 0x1984159832f1016 0x19a4333881d19e6 0x1dec4c084d9104a 0x32bc088811306ae) (w 0x945b788110046 0x1fac3bc8d03195a 0x29f60028009000e 0x14c02b84fd0d15)) (q (w 0x44426c866714fa 0x940118caf0226 0x340c6568b6f1022 0x1a9466c8cc280af) (w 0x3fc08981110cce 0x2dbc40880250046 0x240038d03195a 0x15c3a08727000a))) (q (q (w 0x1a9467086a694fb 0x34043534caf8cce 0x44265ec0051366 0x8c65e8113195e) (w 0x32b45b78811004a 0x1c3f587791a06 0x29f653e80050012 0x2dbc40884d915dd)) (q (w 0x17c45074aef9a06 0x123c4898c56995f 0x80c4c08caf0d46 0xd5c33386690ef6) (w 0x1f407f81130222 0x2bbc53e83c3078a 0x1cfc3a0890b0e4e 0x1de46818cad00ae))))))) (q (q (q (q (q (w 0x2400380050fd6 0x2dbc40880250046 0x15c660883880af 0x204441a84d9104a) (w 0x1cba03ec81d16de 0x20e440e873d0ff6 0x1cbc41c47eb80ae 0x57a4c0c81d00ae)) (q (w 0x1fac4c088010d8e 0x15c41c83b100fa 0xcb45ab4057903a 0x1f602b88190276) (w 0x4ec012802714a1 0x207415d815f8ef2 0x1c00280571032 0x5fc1f047eb8012))) (q (q (w 0x1fac18a873d0eae 0x1f440e866101ce 0xd543cb8303070a 0xc041a9877b0556) (w 0x206409d8025004e 0x24003800500ae 0x1f41d2815e80fb 0x20740048007000a)) (q (w 0x143e580571032 0x309202bc009000e 0x9fc1f1407d8a4e 0x30643ce415f850e) (w 0x2400380050ce6 0x9c1a48300850f 0xf8602b813b004a 0x36c3f5c4311951)))) (q (q (q (w 0x28ec3dc862c903b 0x26062f986ab1072 0x15c09d881d0649 0x28ec3528838903b) (w 0xf410c871112d2 0x260440e834f0f2e 0x146c02b81db053a 0xf843cd833b0556)) (q (w 0x207600380050012 0xc8c195834f01f1 0x4ec03b881d1303 0x2076002859500ae) (w 0xf421889a70ecd 0x814191834f0f2e 0x16542d8877b103a 0x146c41a80570276))) (q (q (w 0x2400280070f2a 0x2f7240ecc191062 0x18a43e986f3007a 0x1e5c3bd82ab0b3e) (w 0xcb41a7834d01b6 0x15c09d83230656 0x269e00380050012 0x1ef451d891d1071)) (q (w 0x167c14e86290fa6 0x17cc3bd82050556 0x2400280070f2a 0xd3462e4a7d83b6) (w 0x17cc40e89a714fa 0x2400380050f2a 0x3064418883500ae 0xa40138be0903b))))) (q (q (q (q (w 0x269e14d82048053 0x20e414386570d25 0x1b1c5d587790782 0x15c3e787db12f6) (w 0x306441887950be6 0xcec014881d0746 0x2441a83e10f36 0x10a143c007000a)) (q (w 0x1d7426943e18cae 0xaac143862c8ebb 0x20763638786850f 0x16542d882870ef5) (w 0x1400387950be6 0xa460c88310012 0x167c1434a7d906a 0x15c1a682878ef6))) (q (q (w 0x20d401487950be6 0x20c40048005000e 0x31741434aef9832 0x20c42f98a7d15de) (w 0x20d401487951832 0xa60048005000e 0x31f2143c2910559 0x8c01388318b5e)) (q (w 0x16545034a7d80ae 0x1e5428989b70c9e 0x24002800714fa 0x2d5a577c0291052) (w 0x19642684b578276 0xcb45778c5c96df 0xcec3bd4aef906a 0xcb45ab879b15de)))) (q (q (q (w 0x2bbe00380050012 0xc8408881630301 0x36c0ed87ea9757 0x15c09d83250646) (w 0xa441485990a26 0x9c143822a97c3 0x442013c0550046 0xf2401383210302)) (q (w 0x15c02980250046 0x204453e879517c2 0x1e6c19d833d102a 0x24196883516ae) (w 0x2dba02ac007000a 0x15c09d832501b6 0x2eac0134835865a 0x94011833b102a))) (w 0x2d5c3cd805700a6 0x1c0028009065a 0x20e4577878b106a 0x2780aa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,954869784503271508),(19,84121565700153),(20,1876101),(25,106663500726409),(26,873787398286360708),(27,873790147803627652),(28,896322989347455108),(31,145138219417609),(32,10201727113),(33,9371756729744275439675),(37,14610163604140780027908),(43,1491077),(52,14942214005766452543494),(56,873787398823231620),(57,873794545850138756),(58,932351786366419076),(62,129207985799332),(70,1712334),(77,15532383704339938705427),(91,11806488197316097802265),(94,10182981046451145187346),(104,810733705035423890),(105,954848893111279762),(106,954862087250813074),(107,954862087519248530),(108,954862087519273109),(119,10256632915856673923090),(124,86871620378770),(125,100065759912082),(126,100066162573463),(127,100066162565266),(155,102770501105914944143425565),(156,1441184320110108703),(157,1466501),(159,126033911165968225795260436),(174,15975159608603635302422),(175,1441184869865873447),(178,14966595740),(188,7139601313035786873713573201231876),(192,10805821596),(193,10805821592),(194,10805805208),(197,11363716797751741530117),(203,2393589282926858094706506907017238),(223,10773132750418941878306),(232,810742502202319010),(233,1026915284316102818),(234,1026919682362613922),(235,1026919682631049378),(236,1026919682631073957),(239,108203214782563847118331939),(245,10847144907794660253730),(246,10847144912193109418018),(257,819750800968704162),(258,1035923583082487970),(259,1035927981531652258),(262,7261394825205866787596873859670025),(264,1053961619547922469),(266,188421),(267,633896635297792662644064387204),(289,628927947817533868759673430069),(302,7969822189045649948808),(304,3137857),(306,15975150610201413238820),(318,1342104578082299938),(321,69826907906107),(322,9445791437560099242116),(323,12819243180),(325,4686022467965652738073),(326,1450155),(336,4501537042520016216114),(339,202317119201321),(342,11879694508),(343,11879694504),(368,11363464596172608667668),(372,186924762046484),(376,1810577),(390,1053961619816718437),(399,36876591411788274305744937),(453,9777116656828877504516),(454,3014697),(476,21103076649220553042591711637287256068),(477,1062977070912282820),(486,139650796044470),(487,23624130592),(491,27716927558),(492,828762948696719399),(496,76773431130070052204503099),(530,116561924366530),(531,125358017388738),(532,125358554316997),(541,13826056386),(542,15436669122),(566,1878051627316363332),(577,12629004745080765877029493596563226628),(578,1945615517465788486),(587,1121523313090568337),(588,1712332),(593,6247269388124490262111353099927588),(595,414377899525931028),(599,14610172612439680614406),(639,2080991),(641,124258908283043),(643,7047507516554327998622),(671,9187302805307043135638),(674,1603338648727093284),(677,1071983720074371111),(702,421967250374600801396880600083942023938052),(704,591806673925196236353848246467),(733,8539926922006708707957230795456562),(753,8744815162755311075460),(754,107598678072269438676541485),(802,15938536383718563266610),(810,1837532976108961844),(855,14351864145614343290884),(856,35062686146509021792206868),(857,14499438098204019703812),(858,14499483139698522718212),(859,14647012050793696116740),(860,14794586003383372529668),(861,14794631044877875544068),(862,15089787958356128956422),(863,886403455877018585041170350150),(864,3481929),(865,28522119216),(866,23690281008),(867,3547457),(868,22884573209),(870,3252489),(871,14315015698961427202052),(872,1582216129875072045039775274549252),(873,15347970310097510547478),(874,126034132481866612198375459),(875,14942204997467551956996),(876,14351918195407746891782),(877,4827795385798881102874204188049540),(878,8707903660214080536745),(879,1582161660512826952449269436645382),(880,15384854799842707587108),(881,129207985914034),(882,128452316207534540113420324),(883,572022027821948969),(885,3186967),(886,140753327784139),(889,3449113),(891,3514649),(892,3547417),(895,1544804499364692078),(896,1891572321937342534),(897,15643388478539210440754),(898,15237560108917600305202),(899,15532708014096953131058),(900,3252517),(902,3285287),(906,3449129),(907,153935386189829),(909,3547433),(910,7969822186295729070103),(911,3219755),(914,15790962431128886853682),(915,3514711),(916,3514715),(917,3547451),(919,25636626487),(920,3449141),(922,5608332646754361425925),(923,3547445),(924,2924855),(926,3449143),(929,3547447),(931,3383611),(932,3416379),(936,3383643),(942,197370256605206),(943,3416411),(946,3449161),(947,13208350699117685260358),(948,3514697),(950,3187019),(951,3219787),(953,3285323),(954,15385134061507276718130),(955,106663500726417),(956,873800593164091450),(957,873790697559441448),(959,106664776065169),(960,3449173),(962,287229897544276099545763823636),(964,34088887443481),(966,25703661590),(968,1026927378541199460),(970,1035934577795940454),(971,873787398353469464),(973,873797294629208116),(974,1053948976305422442),(979,1017928977527251089),(980,1144020968852832382),(983,14228807843),(984,3449189),(985,1153058409375244441),(988,3023207),(990,3449191),(991,69822679760921),(993,3383659),(994,3416427),(995,3481963),(997,136352462291090),(1002,3023201),(1003,873798394140835894),(1006,125356406562981),(1007,13208440772759499882534),(1008,1612358492500041798),(1009,31133566367626358103097385),(1010,1153058408100192409),(1011,107598678058758090038550569),(1012,1400653572999675952),(1013,468430992672342038),(1014,98967523492005),(1015,1441184869328953369),(1016,1071985919098699949),(1017,11806186455591039664169),(1018,3137628),(1019,11363716822491155832873),(1025,126455112343653),(1027,68916889258320926755881154),(1030,68915560935102388437794964),(1038,2793793),(1040,7969822187946138304648),(1047,7919542342),(1048,9187518980837935972488),(1054,8412674665499403288723),(1056,1121527164602982598),(1058,1703885825068828578298268649308164),(1060,71939609680752668994322564),(1062,11437260579666835947545),(1064,124259109609619),(1066,972894631594852509),(1068,71939757254711858559467690),(1070,1153061708111863998),(1072,100066833662009),(1074,1376393),(1076,68915708522567426532245652),(1154,136354878750825),(1155,6789217068525546659988),(1156,1071985919501590726),(1157,3481969),(1158,8560329705973257527465),(1159,14462598659850004201478),(1160,1582191371073917402547305542893572),(1161,2801767),(1162,4686022494356884643895),(1163,8560329690579088072873),(1164,1067482314773233796),(1165,495453140528414790),(1166,140204444598462),(1167,3383607),(1168,16783045073338545240328046391137976324),(1169,1541626551262151142884897198227460),(1170,115708633757849303062952971453800430747652),(1171,13208400240362920927270),(1172,22952861814),(1173,8744815140767158894724),(1174,5050904368227150619115949481279620),(1175,3137877),(1176,129208120131762),(1177,492786358887062943502997747491979839717380),(1178,2810197),(1179,767558491468922935149192429609),(1180,1531287651759128661),(1181,93696104730989123407855641),(1182,3481957),(1183,1062975421309026341),(1184,1531305794707619925),(1185,2089281327771555914135819929124868),(1186,3481959),(1187,2941239),(1188,255039224581488759049312927748),(1189,125908175700131),(1190,17181548747),(1191,37178527700772353871355945),(1192,1076469725167599760),(1193,13355992209000575574090),(1194,1121523314097201315),(1195,13355992209000575574058),(1196,1071985917487964323),(1197,9408915964909761839248),(1198,8560320698774942400676),(1199,959382179283705925),(1200,3449175),(1201,13134604255219493412900),(1202,13134550210374361849892),(1203,9445795923565393084548),(1204,3383655),(1205,1121496924677259414),(1206,22952075343),(1207,3137879),(1208,140753260814524),(1209,1044962122512498852),(1210,1153058409308528856),(1211,2695465),(1212,572024230805094492),(1213,3383679),(1214,2924853),(1215,1121523865061073065),(1216,75262642858015275240112274),(1217,3416405),(1218,1040457421158785193),(1219,30528513143992636831768596),(1220,1607848844820389956),(1221,1607848844350488596),(1222,3514709),(1223,1044962122310926447),(1224,186924762046469),(1225,1067479016238350468),(1226,8117540287063797637315),(1227,11400637341586013569074),(1228,3481897),(1229,1121500773102297238),(1230,15302197353),(1231,4645206653716252189627536037249156),(1232,121510263562434),(1233,13208400242012188368994),(1234,104466155479194),(1235,1035932928931324066),(1236,210015244697659),(1237,10920940896786378424328),(1238,108203546810446375008264233),(1239,130307833233565),(1240,1071984270166769859),(1241,122607761547410),(1242,2941281),(1243,3416421),(1244,210015244730423),(1245,3416373),(1246,2629941),(1247,1153058408301519029),(1248,522468140014542873),(1249,927846537807249552),(1250,3137889),(1251,572024230805037148),(1252,1153061707843354831),(1253,210015244730430),(1254,70126220762173494508462216),(1255,1148521271623344282),(1256,8781695141208057634985),(1257,124258908299445),(1258,3375136),(1259,572024230805094470),(1260,3137568),(1261,572024230804701216),(1262,69827176153120),(1263,63777849122884),(1264,108203214782563847118823494),(1265,103669742715787666243502102),(1266,22952198247),(1267,76775423599116290181890149),(1268,1121523865061089461),(1269,210015244632123),(1270,22817710085),(1271,2892117),(1272,3440672),(1273,571987942693027878),(1274,71939794188723605458084010),(1275,11400610312290661318692),(1276,856686849345624487141763497988),(1277,2531360),(1278,572022031244943464),(1279,25703661638),(1280,35062686146509022262108228),(1281,15302484165),(1282,1153058408301502617),(1283,13134604255219359170645),(1284,35062575290383301400240169),(1285,1603345245797105749),(1286,3407964),(1287,202317522337833),(1288,2793564),(1289,1441184320042999840),(1290,572024230804766782),(1291,75264192375509168277454984),(1292,93696104730989123407880214),(1293,3383639),(1294,4353954069535468863508),(1295,572024230805037118),(1296,1603338098971156521),(1297,23623016480),(1298,60480119693410),(1299,636371306339849827826594889924),(1300,140204444582108),(1301,195720049893381),(1302,197369317081156),(1303,1153061708312985758),(1304,196819762872423),(1305,1540295948444819481),(1306,93696104717478324525744150),(1307,2883609),(1308,1441184870067265577),(1309,13208440772759567261734),(1310,2547993),(1311,572024230805094503),(1312,9187523484437563342993),(1313,24696913961),(1314,8781690634857772146851),(1315,1121499673590669476),(1316,202321414987880),(1317,93696104730990772742447126),(1318,1153058409375244457),(1319,69827176611943),(1320,842272648067317908),(1321,15839494205),(1322,210015244697707),(1323,2810165),(1324,75264192600692998406480008),(1325,4538430497678596292630),(1326,22012551236),(1327,954879131560091793),(1328,116008678514833),(1329,22951682073),(1330,8338775100863282495644),(1331,14161240209),(1332,1531274456545533977),(1333,10920940896786378440712),(1334,89464348029144242762096665),(1335,93091014622876103306715156),(1336,56631627579477),(1337,4501537042519411966002),(1338,2810167),(1339,1040457422098325685),(1340,1071986469458731210),(1341,1062960572465668207),(1342,136904701190277),(1343,3137895),(1344,3137847),(1345,115759000938956105846243366),(1346,4686022464666782285862),(1347,886400735498763035597200613417),(1348,762606126184761796834097397785),(1349,23623073817),(1350,1720444884563640379),(1351,28253675588),(1352,1441185968840581145),(1353,72241988714110318246510746),(1354,9150544428997608276117),(1355,7859159751647963676819),(1356,140754602672239),(1357,13577956699949549215792),(1358,190225914478684),(1359,93091568025198314727579684),(1360,13208400242012389703783),(1361,13208400240362920927302),(1362,1121524415823224872),(1363,65289853400927223680278664),(1364,855787295844245658),(1365,24092983400),(1366,3137905),(1367,25703596136),(1368,572024230805094504),(1369,93696289450634738238152742),(1370,2892119),(1371,23019094048),(1372,6174466073),(1373,210563859546160),(1374,1121513417351569553),(1375,3514721),(1376,25703448608),(1377,210563859546153),(1378,1148554809681158360),(1379,69826908086376),(1380,9187550532427633672358),(1381,828762948696850495),(1382,1121513415472455732),(1383,1616862093402620014),(1384,28522168424),(1385,4686022498754931515454),(1386,69827176341559),(1387,3023169),(1388,124804301578351),(1389,14093884494345342378046),(1390,2576168112700718207387145727426622),(1391,7859159753297432559763),(1392,1153061708111864030),(1393,13134604254669603356740),(1394,93696104730989123407880217),(1395,140204444598494),(1396,18278994567686642384343756923239546921),(1397,24093048902),(1398,9408681751339450286230),(1400,414377898653687833),(1401,122605748281490),(1402,128658296316003),(1403,125358553604149),(1404,102266795630643),(1405,24697970798),(1406,2048768505067811230380229411258372),(1407,8707908163813707686051),(1408,93696104717478324525744166),(1409,11437512782895303286822),(1410,11437512782895236063270),(1411,1153058408301404313),(1412,524942193923226595085950009476),(1413,24696938599),(1414,112712626946228),(1415,995412627181142148),(1416,1040435979809480854),(1417,139653412741222),(1418,17047142519),(1419,94905362862215256288452634),(1420,202317522313257),(1421,8523251547150365376681),(1422,1612358492500041766),(1423,1071985919300223146),(1424,1153058409173942441),(1425,2883745),(1426,8670825501939333480611),(1427,14093884496544902504551),(1428,13208364209916567019555),(1429,954846689523851287),(1430,579413369298807706251911594146),(1431,129206912049330),(1432,93696104703966975552266287),(1433,1026937270186041428),(1434,315282214042779673),(1435,27649753192),(1436,6979715104),(1437,1067481766225600674),(1438,8781713157805590569165),(1439,8670825501939333480621),(1440,8228103644170304241823),(1441,8154316667875466035357),(1442,1071985919501574349),(1443,1044962122310148135),(1444,13614269150628454187070),(1445,1441185969645985817),(1446,8523251548799699968169),(1447,210015244214327),(1448,1121522215793655977),(1449,188021186420761),(1450,129206710608035),(1451,12349513861),(1452,1477237857080123417),(1453,14094150241908870299766),(1454,1053967671694106769),(1455,13355992207351039672394),(1456,115461049669148541612638267),(1457,14094348402495188885626),(1458,1657417032050475032),(1459,122607761555607),(1460,71939757146614470708412578),(1461,71939757254721204609564834),(1462,8707894651364686012580),(1463,22952271894),(1464,93696104730990772742447142),(1465,14094150241908870266939),(1466,1720477324451766390),(1467,8560118007102010851464),(1468,2883669),(1469,1531287651759071309),(1470,2883601),(1471,63778453160021),(1472,7785455701),(1473,1603338648727232548),(1474,14130755464495027208242),(1475,314473646569938908846464884786),(1476,1153058408033091736),(1477,3407957),(1478,1153058409375260825),(1479,68623870008747078466885314909317414916),(1480,13134604254669602922537),(1481,139652204781652),(1482,3514460),(1483,572024230804947006),(1484,2810185),(1485,1720475121737449531),(1486,175925887311897),(1487,1144014369366466619),(1488,2883805),(1489,463903750927867945),(1490,2809948),(1491,7919599686),(1492,631421662024073353997434134586),(1494,104580791318338383175958620),(1495,24696889385),(1496,16040648898),(1497,8449626716386306343107),(1498,15680214403342544511017),(1499,28522094633),(1500,25703522345),(1501,24696963113),(1502,210565000421417),(1503,93696437024585678647123990),(1504,1441185969578876969),(1505,1441221703706779689),(1506,1441185969645985833),(1507,60480321028199),(1508,121510263619773),(1509,1153050712794243284),(1510,1044962122511458341),(1511,3858456334271547883543054842782546912243400708),(1512,571694649324557965884052447931441430446084),(1513,70126147164355531113824418),(1514,136355146358895),(1515,2883661),(1516,22952468598),(1517,107598235323379624912003113),(1518,1261038683667218440),(1519,4665206772184756009858194104090628),(1521,126035018231867611479334962),(1522,3137851),(1523,851279296895164578),(1524,9445791415016285667460),(1525,13134550210372348321833),(1526,1477237856945905689),(1527,62266099929281262238433412),(1528,93091568007182266615046185),(1529,756688303973269527),(1530,188024407646239),(1531,287227781075541546554068713497),(1532,1053967665653997668),(1533,126035018231867608928903218),(1534,302093037177424473629816930340),(1535,71335072983978957992378532),(1536,837765199746654375),(1537,1062978720246833316),(1538,14499595759925105573892),(1539,17180631101),(1540,1053941277374930996),(1541,1035926878865449012),(1542,1053941275630002228),(1543,13245311748956968730674),(1544,12544308438262509641747),(1545,8449599696438547857603),(1546,8006846301374076100754),(1547,22952198151),(1549,74961001748459372992938128),(1550,233653200797764),(1551,927840490963058740),(1552,15532680984801600880676),(1553,12102253119834394263576),(1555,3514400),(1556,129207985995964),(1557,22012559367),(1558,8117526774614708166811),(1559,98966449619093),(1560,67405362877754689415446675),(1561,12101532525202183102489),(1562,190223699370013),(1563,129206710583459),(1564,129206710624419),(1565,2883613),(1566,1441185969578876953),(1567,1441221703706779673),(1568,136355147186275),(1569,202317522337809),(1570,202318663188583),(1571,1657385142991560745),(1572,71335294344902343338033317),(1573,584378731384228559554990211240),(1574,3137621),(1575,188573224058948),(1576,572022027821948953),(1577,1117020816062308520),(1578,22952198211),(1580,119989835645858775448993796),(1581,28253282329),(1583,64878165934148),(1584,64878166204484),(1585,6980075568),(1586,1663175),(1587,2892097),(1588,13134604256868626243625),(1589,1067457028019355804),(1590,1441185969646010415),(1591,12581228962303424872498),(1592,69827176611919),(1593,120960776315013),(1594,62266099888742817472839812),(1595,13134604255219358785572),(1596,1042380575764436679594187595812),(1597,93091568025198314593132563),(1599,93696104703966975552249878),(1600,1053969321632612458),(1601,9187334333254019203238),(1602,126035018231867611076272163),(1603,487326722305566030802094494511378922750022),(1604,127243944051482240250978339),(1605,302093037177424473629817077810),(1606,9408686257138436554922),(1607,210563859521577),(1608,93091568200840899285393444),(1609,3023205),(1610,196270208360489),(1611,8707908163813707784361),(1612,586854307718535750471763902618),(1613,855786745484386458),(1614,77379111655624710441533572),(1615,11474424317880851775538),(1616,918838239980290180),(1617,2089263990565602016948735816286212),(1618,188573224058888),(1619,463901551636062233),(1620,3837386691973973590038),(1621,7859159753297432559769),(1624,292172589835415292292605673497),(1625,75264155644162703145492659),(1626,20871307289),(1627,279253966913945625),(1628,581901641568073349944506171554),(1629,6778749013),(1631,2695489),(1634,1004406083547381919),(1635,125353251741765),(1636,16783227622449898147299546207893897220),(1637,28253798470),(1638,93696437024584029312532518),(1639,8781713157805590405295),(1640,843868),(1641,58639506915351315498917942),(1642,8781690634858309107878),(1643,16040845470),(1645,6973675499864565571746),(1646,1720506457818841150),(1647,982954919004746136508650536964),(1650,1040457421158686884),(1651,945890769034245238156711346268),(1652,589329282504743889796995547298),(1653,1121523315305283753),(1654,100066363891858),(1656,22952198223),(1657,170427993727007),(1658,579412764798963876194101248154),(1659,1144045709810909342),(1661,8781713157805590306983),(1662,188180185631259202587132502020),(1663,8670825501388973662362),(1665,2031749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2114708,get4 s2114708 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2114708 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c013833d0f2d 0x24003800516ae 0x13644104027865a 0x8e02980250046) (w 0x1e3c41c8945190d 0x10c448d84cd0bf6 0x8c00280570276 0x20a42cb865d0a26)) (q (w 0x205453e87950052 0x1e6c0118797067e 0x24003800516ae 0x9c00b87cb065a) (w 0x960048007000a 0x1dea013c6750d29 0x244c4168a7d14da 0x1c002871512c2))) (q (q (w 0x165401488290012 0x5fc355866d13e2 0x1e5c5ab879b004a 0x140038d030046) (w 0xe8c19240538012 0x25ec268802701b6 0x4ec3d1879f12c2 0x5fc286865900ae)) (q (w 0x14c41c80230f2e 0x2400380051a06 0x14e2778cba8047 0xa44148023104a) (w 0x15606d83d88047 0x6415c82b70d5d 0x190c4b2413b900a 0x33ea1ecc1bb130e)))) (q (q (q (w 0x1b3a402c205053a 0x288209dc4130276 0x6e41094825936e 0xea40ae4835854a) (w 0x36c195415d8242 0x20a4412878a9073 0xd243cd877b0052 0x1c02b80231a06)) (q (w 0x1e6e48980050012 0x20961c781bd05c1 0x1e6c4b2c34d0f95 0x15c0048007000a) (w 0x2594011479b8046 0x24003800500ae 0x144b28814930f 0x8c02b8009000e))) (q (q (w 0x4ee20d813a902b 0xf624b2c029198d 0x19442d384191316 0x19444b284aa87b3) (w 0x259605c80291052 0x4ec01485491051 0xb9c17086430722 0x1e0c3c3893d0e6e)) (q (w 0x6440a81bb12ca 0x20a432880251016 0x1fba00cc0b90052 0x1d544c3877b054a) (w 0x641c788251376 0x940048007000a 0x6605c80291052 0x1453e8b9d0ef5))))) (q (q (q (q (w 0x20b43e58009000e 0x1400480070f36 0x199c345413b8eae 0x5fc28484ed18e6) (w 0x8c09d83851a06 0x240038019002e 0x3e200cc7a3000a 0x1694536413b82ce)) (q (w 0xa44148a7d0ef6 0x1f2c0028009000e 0x20b401280190e2a 0x1400480070f36) (w 0x20641a487ca8033 0x2400380050032 0x333a00cc0570046 0x1f2a012c52d0c22))) (q (q (w 0x8c00c8811069e 0x15c0048007000a 0x1e0738102800b 0x260da82b705cd) (w 0x660dd8c7705cd 0x258c3f381b11245 0x106c20989208047 0x15e36187588053)) (q (w 0xbfc181835303a5 0x17ec42487948207 0x14b42c942a58be2 0x1d6630685928a93) (w 0xa923cdc1450259 0x9a412a42a5800a 0x1e542f885928fcf 0x1d243af8bce9017)))) (q (q (q (w 0x20561d88cd29023 0x336a40cc2710559 0x11bc22f482584d6 0x199408b87969053) (w 0x163c0ba817f0cc6 0xcc21887950a1a 0x192401b80350072 0x258455f84cd000a)) (q (w 0x1a5c3fd87ff0cb2 0x1ea415288150cea 0x192434387cb0d56 0x20b62f88626902b) (w 0x1e542c785930b2a 0x1e944b0890b1226 0xdc01c85050f46 0x1440a84ed0c92))) (q (q (w 0x244c4058626902b 0x1e8c3d289611216 0x192401b80390a0a 0x1e4427685a3000a) (w 0x20543bb8b0f0bda 0xbcc068480b800a 0x248e33a86909243 0x198c156823117a5)) (q (w 0x33c0a6868b0cce 0x1d9a4b2c649097e 0x167428d8431145a 0x102c2ac858f0f2a) (w 0xcc4b284c90ecf 0x192401b803900e6 0x1e743bb89930bda 0x192c3e588150bc2)))))) (q (q (q (q (q (w 0x2f1a4b2c0051016 0x130a4c3c59d0be6 0x17843ce89650ece 0x192c32480370072) (w 0x1d9e002880b102a 0x130c4b2c479084d 0x1d9c40588150c96 0x13240a689209317)) (q (w 0x136433189650d16 0x202c40a864b0f96 0x342490c98b0ece 0x262c0a682f3182a) (w 0x20543b389650992 0x143240ac64b1016 0x10c40bf87e1136a 0x136435587970f52))) (q (q (w 0x202c40a868b0f96 0x1e544c587670f22 0xe432489210b1e 0x1d623b3c005006e) (w 0x5141bf47598c92 0x14495480b82a2 0x24660028918902b 0x24b202fc00500bd)) (q (w 0x145844921800a 0x24b60028b0e9257 0xe2424c0051091 0x1401b4039800a) (w 0x1d60028074806f 0x1c201ac0050069 0x140394071800a 0x1b6e00286da80e7)))) (q (q (q (w 0x2fba142c0050509 0x144cf498b800a 0x85e0028216933f 0x178a4dac00517d1) (w 0x144c945e3800a 0x27c60028c749327 0x3272516c0051941 0x144b34a6d800a)) (q (w 0x259e15486d0800b 0x21c11686690455 0x10c42ba4a7d8116 0x28c49545759556) (w 0x17c42ba4aef8602 0x12cc24f45758a26 0x177c32684050146 0x193c20c86b0893f))) (q (q (w 0x14cc3bb80c71102 0x95418080af093e 0xe5c28381f1058a 0x127e036806b009e) (w 0x13c02683c10741 0x14d40d088588d63 0x127c3588207002a 0x1654036806f0d4a)) (q (w 0x16bc44485130cd2 0x17bc3458221110a 0x198c02780510b62 0x22242ca857505e2) (w 0x76c2d888850b5e 0x22f45d188be893f 0x228a2bac8ab118a 0xc4c18a81e301ce))))) (q (q (q (q (w 0x17cc46348598cc2 0x1674218891b1613 0x2d5e31a8c90961f 0x3525d5c14d01a1) (w 0x13d428240d58146 0xacc1978312979f 0x3c005879697c3 0x2bca3cbc86d001a)) (q (w 0x1dcc37e4af38152 0x33c096477388ae 0x1cac3e44be9818e 0x2c00787d68e57) (w 0x2e3a5f7c879001a 0x7dc2c64b8f8cf2 0x1cc45ab854683ef 0x113c2de4b578f62))) (q (q (w 0x1a2a60ac6350c66 0x1a2260cc919073e 0xb1c6554c258732 0x11ec0a8805e98af) (w 0x31ce39487fe98bb 0x1f5a63ac5af12fd 0x1f323ebc2d305aa 0x9e402f47cd8d7a)) (q (w 0x15940a6847918ef 0x14ac18082fd0ac6 0xe5402f4c7d8592 0xb1c17e83958726) (w 0xbf40a68c76990f 0x94c2ee4c778602 0x327632b8ada9923 0x269e19389a70649)))) (q (q (q (w 0x32861cb82c706f5 0x169c0dd89f70fed 0x151c32182e693ef 0x32be06684c4995b) (w 0x46408b809d01fd 0x32f650d8cf09977 0x224043806b1975 0x2a4053864c9983)) (q (w 0x331e5c280269987 0x333e3ba873b1275 0x2592669c4c31101 0x2fdc6694cd987fa) (w 0x21c41ab886d19b2 0x194443c8a090566 0x1ac0378c1f0d62 0xe14196864700da))) (q (q (w 0x171c35283a3110a 0x144335854d0bde 0x1a2c3378687009e 0xd242834cd385e2) (w 0x17bc2e386a519a6 0x14434586870a9a 0xbc4036806b009e 0x16ca669c66f0cd6)) (q (w 0xff42134cdb86a6 0x338e53f869299c3 0x281e3138c93140d 0x307c32885950a22) (w 0x1442f7852d19b6 0x334c44a8ad9009e 0x19ac33782f10d0e 0x2214037806d00d6))))))) (q (q (q (q (q (q (w 0x334c403888099a7 0x14434385ef0a66 0x334e1788647009e 0x19ac669854d0d0d) (w 0x1ef45184cd385e2 0x21c4155862d0fa6 0x22342f985950b62 0x336e29288890a4e)) (q (w 0x18b43e7897b14a9 0x149c44685f30556 0x1494444859d0cae 0x2fdc2aa8a5299df) (w 0x21b41d882b3045a 0xd5c43c8207183e 0x1ac037834d06a6 0xbc4045808700da))) (q (q (w 0x2fde196852b0a4a 0x22545fb8cef10e1 0x334c66d86710d56 0x149c585888c97ef) (w 0x1ff448585251112 0x18c4355889514aa 0x334c293888d17ee 0x222432b89229617)) (q (w 0x2b644914bf78a5a 0x282e3278a0a99b7 0x281c56c86ab1129 0x193c66985110b46) (w 0x2892503cb0b110a 0x2224446859d0be6 0x2c2e28885250a4e 0x220426183fd084e)))) (q (q (q (w 0xbc43238051140e 0x220420c84aa940f 0x21c2669c0af0ca2 0x11240ed803d14fa) (w 0x21b432e84310aee 0x22240eb8cd309b2 0x13c5ae852d0a6a 0xb6429c8a070a22)) (q (w 0x1da44c687ad12d2 0x338426449698f6a 0x17bc5144cd38c8e 0x10c4444852d13ce) (w 0x194402784190886 0x334c44087b50ed2 0xbc4503853912d2 0x9c44a496980a2))) (q (q (w 0x251424f83a30ffa 0x15dc520834d064a 0x13240ed8207013a 0x1064438888114fa) (w 0x144403685411442 0x281c17886490c8e 0x14e40eb865d0ca2 0x14cc3bb804f05b2)) (q (w 0x290644484310a6a 0x2b643f08a7f17ed 0xbc434386ab112a 0x14467084311482) (w 0x290644489690a72 0x29025fbc2110a85 0x19444b48bf70a5a 0x279a4b4ca070a22))))) (q (q (q (q (w 0x334c440864f1452 0x14429685ef16ba 0x14e450382f1009e 0x1fec4b089e493cf) (w 0x1aac44a8cdb13cb 0x281e4f388890cba 0x1fec3de84310fc1 0x222432e8ad9151a)) (q (w 0x1a2c1cb887d13ce 0x25a443a82f1140e 0x22542808ae692d3 0x1a1c2f785c712d2) (w 0x13c0378051140e 0x168c29c82f100d6 0x25a632b89fc8b8f 0x22324f3c59d178d))) (q (q (w 0x2c2c44249fd930e 0x76c11645c78b8e 0xc0404e892a940f 0xf7e1ef862e9483) (w 0x24ea2e3c5c71121 0x25ec48f86950c82 0x162c11185b695b3 0x2cd460f42238b26)) (q (w 0x21e428381db0856 0x16bc24b8a7d0b16 0x171c036806b00de 0x2c2e1fd864c8a0f) (w 0xbdc175856512ba 0xbde15583e885d7 0xaac54dca9b07c5 0x24362d6890c966b)))) (q (q (q (w 0x1dda49dc3b11275 0x102c2b04b5d85a6 0xf41a089aa97ef 0xc0a669c5a91357) (w 0x16ac3364cdb838e 0x259e151896699df 0x33e641d807f1012 0x126c22f89590eed)) (q (w 0x33ee0378051093a 0x8aa680c2b305c9 0x2752681c5af040e 0xec40bf833715b2) (w 0xd5c6604ad98cb6 0x21e456c886d09b2 0x1b64301862c9983 0xfc21786cb19f2))) (q (q (w 0x2f3c225844302f6 0x1d4c3b081370a1a 0x1fc3be879f0f9e 0x16bc2c546cb9076) (w 0x13342f888890856 0x25ec50d86991226 0xf7c2864cf98b8e 0x1e7c3e786cb07bf)) (q (w 0x4042d1841919f2 0x82443c865b0762 0x1b2e66088810c9e 0x21e43658ad910d9) (w 0x279434c46cb9122 0x6640eb49e59112 0x2c62660c2330462 0x21e25a4c5f51692)))))) (q (q (q (q (q (w 0x242c5214cf98e5e 0x21c467c87fd1a0b 0x2b344404cf98d96 0x33e2566c64f0ca2) (w 0x1b2e36588710b4a 0x10a67cc6750d25 0xb1443e8c1f0ca2 0x1b4035806f059a)) (q (w 0x323e6478cf89a0f 0x299267cc19903a5 0x13417e81d304a6 0x2242684c5c7009e) (w 0x1b2c6478871092e 0x320e1628c82991f 0x26024f2cc8f13c9 0x299c3bb83830342))) (q (q (w 0xb34035849d0936 0xb342e3864d1303 0x7640d54a678d96 0x21c405c8018991f) (w 0xcb41a7834d10da 0x36c4cd8325183e 0x1ec4398896116de 0x220432789230ff6)) (q (w 0x1b4035806f14ce 0x21f436582cd0746 0x15ca00cc9e50756 0x6444849e58a26) (w 0x165c44440198cb2 0x169c4384a678032 0x1b2c00c8a67092e 0x33ec32640199122)))) (q (q (q (w 0x33ee2fd801894cf 0x2af40218a6710f9 0x1c2c0f64a678b8e 0x151c1098519180a) (w 0x1e2c3c789b71332 0xf6406d80b509a2 0x297c19d81bb0222 0x1ac404806f183e)) (q (w 0x20ec044808700da 0x1e3a0f6c8810832 0x21c415585a50d86 0x1b2c67d8889092e) (w 0xe5c68443d99122 0x134406d899b07a2 0x1ac32681ed07b2 0xc1c29c85c700da))) (q (q (w 0x21c415586030b4a 0xd3c2fa888d14ce 0x33ec44484971a0e 0x17c44488659159a) (w 0x7b634786cb0032 0x5fc1ecc2ab1671 0x2ce64388a678b4e 0x1b2c24b85fb1111)) (q (w 0x21b459c88910032 0x193c49c401983da 0x1b2e53f869883db 0x201a49cc01301a1) (w 0x109a403c013093a 0x2ce626584c50936 0x1d9467dc7d31485 0x171c2c9842b0892))))) (q (q (q (q (w 0x21c401e85a703b6 0x2ce2683c891092e 0x86c44080af0422 0x1bcc38a8a0b0212) (w 0x145431687d30f62 0x17c4306888d0556 0x169c1a0803d1a0e 0x224424b887102fe)) (q (w 0xbc400c889500a2 0x316c3e942118a72 0x21e42f88c5b8c4e 0x2a9444842118422) (w 0x16343b28449007a 0x171c10885930856 0x16bc5244aa583b6 0x76c2e382110b1a))) (q (q (w 0x182a108caa50fa6 0x6242a1460b8f9a 0x84444841898a32 0x13bc44042118b46) (w 0x1c543e9862e8f9b 0xd0401e82ab0432 0x163410e85068433 0x1a1c2f7860d10ba)) (q (w 0x1aac345866b0cda 0x22542e3804f00a2 0x16bc29c82f10032 0x8442d1821910e2) (w 0xffc21d42119122 0xc5e15983168433 0x1932283c1991255 0x127c4b582c514c2)))) (q (q (q (w 0xcdc43a887110f2 0x19b4337833d0682 0x1aac08085c7065a 0x141e00885069493) (w 0x29844b5849f0b65 0xd244df864d0cda 0x40429c85c7058a 0x298600c88950422)) (q (w 0xaec32f83a51961 0xe5c43e8a6110f2 0x29241c282111112 0xbc435586870d16) (w 0x21f60bf8019112a 0x19b4337849f0455 0x1faa530c08b010e 0x222428981db01ce))) (q (q (w 0x342552c8790422 0x10644408b39100e 0x14e4026805114fa 0x201c1a68aa4900f) (w 0x150443881ad14c2 0x307c3288a2112c6 0x2254036806b00de 0x222428981010032)) (q (w 0x1aac343887d0422 0x6444a82f11122 0x201e10888890b2e 0x15da53ec5b30cd9) (w 0x10c432e8aa595d6 0x144c2188aa49963 0x1aac4484aa58cba 0x28ca683c019112a)))))))) (q (q (q (q (q (q (q (w 0x21e432f83af1946 0x6b40da8a61069a 0x225441d807f1012 0x286c10888890032) (w 0x1cdc63d8d070f5a 0x2202108c8070f6e 0x2e432688791302 0xb8c17082b10566)) (q (w 0x844438483b8b8e 0x307c1d0883b0376 0x1ac027804d00de 0xfa4140873700da) (w 0x29241c283e50746 0x5fc17886870d16 0x201c44887b70d8e 0x21f46838019112a))) (q (q (w 0x21f443a42119122 0x84610886511122 0x8444368acd1121 0x1ede1d28a4a8503) (w 0x1292403c1f10645 0x334181483b9306 0x21f612985d890eb 0x74a4c0c3970d19)) (q (w 0x12cc52f4a338336 0xe84683868a9493 0x13c02682c5059a 0x340c1194a4b85e2) (w 0x22c043806d06ae 0x297e448821110da 0x1f8c444885d0bdd 0xda40eb8a5f10e2)))) (q (q (q (w 0x14419783a105a6 0xac429c804f009a 0x1ac60f8a4b10f2 0xe14343806f00da) (w 0x6444a86ab0d16 0x4423f1c89105e2 0x21c0358acd81fe 0xd541658a4b0112)) (q (w 0x84443688910fc6 0x340e1ff8b6898f7 0x144c444860d0eb2 0x12ac3c1893d0a82) (w 0x225418685a70832 0x1dfc16382810032 0x21b44488abd1102 0x80c43880af0422))) (q (q (w 0x292c63d82f514be 0xc363f182c900da 0x21b418686ab1409 0x6444a88910422) (w 0x3414438430d8fc6 0xbec2558a610f06 0x1a1c3458281015e 0xbc43d9859506aa)) (q (w 0x225455e88810832 0x2244108886d0032 0xfc154838a8eb3 0x290c31784f509ee) (w 0x1da43e884a50896 0x2e0c3da89b7131a 0x10643ac8301035a 0x2af43d988810b2a))))) (q (q (q (q (w 0x21b403f880906aa 0xc3444882810422 0x3fc3588322807f 0x19b4088849f0152) (w 0x21c03583570cde 0x1a2c108886d0112 0x1a1c18685c70c9a 0x6444a889105e2)) (q (w 0x3fc358885c80ff 0x19b408880a90b66 0x21b4044808700d6 0x171c326868b0422) (w 0x14429c85ef061a 0x225444882f10d0e 0xfc03f804f0032 0x1d5c3e98b348717))) (q (q (w 0x16941c5832d18f2 0xa0403f88710376 0x2254178868b070a 0x1ac01f8c1f0032) (w 0x282203fc06f00da 0xd5c35388710746 0x29243378501065a 0x1bc01f8c1f00fe)) (q (w 0x844436806d00d6 0xc342e3864d0502 0x2254178868b070a 0x224435588910032) (w 0x19c200cc019112a 0x10c4224403f8b56 0x8460ed898e80ff 0x2f82140c1a30405)))) (q (q (q (w 0xd5c338430d8762 0xd5c068438b89b2 0x16b4026803f12fe 0x34224fc019110a) (w 0x127c26c84bf130a 0x34600c8885009a 0x1ddc24fc43b12a9 0xbc406884c90842)) (q (w 0x34600c888500de 0x2d7227ac1cd142d 0x10ec2c746b185aa 0x1dfe1a883008eb3) (w 0x21c27a4783819a 0x6444285b10116 0x13d62d8838a8117 0x2b323dac4210991))) (q (q (w 0x224043806b06ae 0x21e026808b01ae 0x22616683c10645 0x22e00c85e11109) (w 0x19742fd83d7166d 0x83431640d78862 0x28c444685d90be2 0x11243e7865d0b8e)) (q (w 0x197457584310ec2 0x16c4438855b0fda 0x16ac44484310b2a 0x19741eb8019110a) (w 0x22142d588890862 0x146c48d420d8032 0x159c045888d0be6 0x222421885c7041a)))))) (q (q (q (q (q (w 0x165400c88850b56 0x2af43e6420d9122 0x1124282803d10da 0x1e3c4b086c10f46) (w 0x10c410684cd0862 0x16ac43888890cba 0x22142ca88910b62 0x22c4fe420d8032)) (q (w 0x6444285c70ac2 0x6642c747cd841a 0x127424d843b0eee 0x2b1a3f1c5c700de) (w 0x2eaa404c8950cb2 0x136432680a105ea 0x15943f184c30992 0x221417886ab0d16))) (q (q (w 0x1d624aac5c70032 0x171c03780150332 0x18843558b208eb3 0x1bc2c78841043a) (w 0x6444285c700da 0x2d4c52b82e6931b 0x194c43680b90666 0x10040688881010e)) (q (w 0x2634215843b0026 0x2f4c24b88790566 0x1b4035806f183e 0x1d642b0808b035a) (w 0x6444285651122 0x8343e688890b8e 0x3463d984da810f 0x202435589550cd6)))) (q (q (q (w 0x21c4c288710b52 0x1584045888d1122 0x22142e387cd1112 0x2252043c20d0032) (w 0x22242ce85f312d2 0x19d451f420d9082 0x222424bc6570bf6 0x10ec1064759912a)) (q (w 0x6444280870842 0x1b40378621111a 0xfdc10647cd8116 0x83631087cd084a) (w 0x307c32984ef13bd 0x1b4035888105d6 0x22142ac840b0b8e 0x1ae043806f0032))) (q (q (w 0x19343d386b10741 0x1a2c03584210962 0x171c026866b0cda 0x6444280870ab2) (w 0x832035c2f1009e 0x1b4037806b0d56 0x1440438019110a 0x1ae448808b111a)) (q (w 0x1ac44882f11451 0x1294318869080db 0x1e8c3cf878112f6 0x29ec33a84ef0a0a) (w 0x1b444a806b0816 0x14421283f91102 0xb4c3264051810e 0x22e32b8c6080df))))) (q (q (q (q (w 0x1dda106c06d0eb1 0x1e9c0ce83a105aa 0x16ac2b187e30c9a 0x1a3434386ad041a) (w 0x171c027804d05e2 0x144210806d00d6 0x6600c8885010e 0x24aa026c32f153d)) (q (w 0x2dc2027c011038e 0x18fc3484051876e 0x1b637c878680d7 0x262a043c1d10acd) (w 0x644e1420d801a 0xd3c1a588b885d7 0x22e40fc88fa85e3 0x3c00688488b8f))) (q (q (w 0x4ea358c0190016 0x3c3ca413b814a 0x1d6600c800d0016 0x1f9a3bbc52d1901) (w 0x69c41247878336 0x1e9e2a98cd8834f 0x2eca3e6c2951801 0xb3464647e38a52)) (q (w 0x202630685488fcf 0x2c5a412c5351921 0x19443fb48498cee 0x21b63298c108fef) (w 0x9a004c6510011 0x181464e40278cb2 0x21e628a8a0a90e3 0x1afa440c59d1461)))) (q (q (q (w 0x124c5b546bf8a36 0x222633e8c34910b 0x1792446c6511909 0x16945ed45e58ca2) (w 0x22563288c889123 0x33c2495c33b17e1 0x198457249558cb2 0x263632d8ccc9317)) (q (w 0x29524c7c6531511 0x20ac5ef49c38cb2 0x27f63308a5a93bf 0x24ea504c65118f1) (w 0x193c41d493b8cb2 0xf5e32e83d69077 0x90a505c67716c1 0x19645b942438d1e))) (q (q (w 0x28c60188ca2942f 0x329a4e0c6531381 0x7c0144a3f866a 0x29263288cac8053) (w 0x186e30d807b0c39 0x187600c814100bd 0x31a235fc6570d7d 0xccc4c54a4b8ca2)) (q (w 0x24ee19b893a9317 0x832121c2d90485 0x295e14e820d8032 0x187a52dc16d12a1) (w 0x18543524a5f853e 0x1d0c2be4a61878e 0x29cc3228437086a 0x7d60fa832294f7))))))) (q (q (q (q (q (q (w 0x2a2633c8c0f1545 0x231254fc5990ae1 0x144c5714aa39612 0x2a7e2898a9e957b) (w 0x27c600c800b13e1 0x2b362d184190885 0x2b8e197833b1159 0x2b9646e81bb115d)) (q (w 0x22f251ac32f1469 0x1c2584c8bf0576 0x105c22140f181e2 0x2c5e4e289ca882f) (w 0x3e259ac6190d51 0x117412b4b378026 0xffc22f445d802a 0x5bc6184b5d8912))) (q (q (w 0x15da5b0c6490c8e 0x244a5b5c1e30b42 0x2eae3e08b738e4e 0x26d4345814f05fd) (w 0x1a1a5d9c019072e 0x9525edc0191832 0x176c29a8bdf852e 0x3c3bc4bf18bae)) (q (w 0x300600c800d0016 0x5fc254881d07c9 0x2bc05f889d066e 0x19242998779015a) (w 0x18cc5ef85dd0c8e 0x281444e481d8746 0x30463d78b54981f 0x5b40b488cd103a)))) (q (q (q (w 0xa7c3098c010792 0x11c41c284ed17e2 0xe7449688db145a 0xe5c5ed867511ca) (w 0x207600c867d0d12 0x2f6c1ce892d1821 0x95260cc0190d12 0x30c62ee85d70532)) (q (w 0x12a444e86c91199 0x2bc17c80bf064a 0x18540058b6102de 0x1a9c35287790926) (w 0x306461886490a66 0x19d446d88e5103a 0x28b41cb892d08e2 0x13b43198689073a))) (q (q (w 0xbe600c867d17b6 0x178446e84ed1751 0x13ec46d867511ca 0x19f45ed82f91232) (w 0x40c47146c98032 0x5c4600848b16d2 0x1a1436486a50d46 0x23942f0814f0bd2)) (q (w 0x2f6c17c89190cea 0x28ba364c0190cfa 0x1b2403d80770c2a 0x304433e867511ca) (w 0x2f6c17c891909f6 0x213445346c98032 0x1eb448f864111ae 0x20742a188f4903b))))) (q (q (q (q (w 0x241240ec63f0c66 0xe8c2f0881d0b1a 0xd141a8821d044e 0x94c0d681d30206) (w 0xc0c19685cd0b96 0xb1c5d98aa90702 0x17a40a2814f0d92 0xbe42f086851232)) (q (w 0x1a6210ec01917b6 0x1b2c58e42f98762 0x134a364c6570bf6 0xa7410146cb989e) (w 0x19242c789b1103b 0x2d060b88b40945f 0xc9c2c78a5b0b19 0x24642ec4a5b8032))) (q (q (w 0x9dc1824b698032 0x641ca4ba984f2 0x17ec2ce8adc872b 0x2b7631a86310c66) (w 0x18dc31883b10629 0x159423c8c769767 0x300600c81cd192e 0x191c23c847b0991)) (q (w 0x1a9452b832a9833 0x640078c1a986b 0x313e13b83029837 0x318600c8a2d0d12) (w 0x1f2e294852b0f95 0x1312634c33b05c5 0x5240a58cab0c96 0x5a43cd4c79819a)))) (q (q (q (w 0x31ee1c0837b0f37 0x246240ac0191029 0x6402f49198032 0x254600c895080bf) (w 0x256a020c0190081 0x64496495b8032 0x3e00c800e925b 0x32005c0190015)) (q (w 0x6436d400d8032 0xa1600c82848db7 0x85a4cfc019133d 0x644da42178032) (w 0x178e00c85e2936b 0x28b24c9c0191325 0x645364a2d8032 0x1600c800494db))) (q (q (w 0x321a63ec01918f9 0x6463b4c818032 0x6600c8c5c98ef 0x5a41cc824906f5) (w 0x263262ec12d00be 0x321619a82bd03ba 0x185c354848f0b25 0x2a541814c878c8e)) (q (w 0x264c5b64a9585fa 0x3226323805f16db 0x2c7a646c44f0da1 0xe6c4c94b1f8c8e) (w 0x17a648c68b0d0e 0x329e1cd8c9d8732 0x159c21184b50d1a 0x33c1814cad8c8e)))))) (q (q (q (q (q (w 0x5a40964ccd8c96 0x264c3464cd98702 0x192c1818ccd096e 0xe741cf8c8899e3) (w 0x18643524c8999e2 0x16345d8858e99e3 0x2dc130872e9763 0x34261558a909a0f)) (q (w 0xbf2685c8010d8e 0x2b3c51d4d0d8382 0x13e45164d0f8c0a 0x132a688c6890d0e) (w 0x344e4c98559029a 0x238c46b83a50f11 0xb1463b4d15914e 0xe6459f4d17868a))) (q (q (w 0xf8c4de82e2967f 0x1c1c28e857c9a33 0x7e4193457d8e7a 0x175c0d482549a37) (w 0xb243d44d1d8bb6 0x219408b4d1f8596 0x185c30c89f09a43 0x34960e383009a47)) (q (w 0x1322693c3c71669 0x184c3544d2992ca 0x8bc13782ac9a57 0xd1468d4d2d8462) (w 0xd1458d4d2f858a 0x1c240254d31858a 0x184430789f08e13 0x2c00787a89a67)))) (q (q (q (w 0x2436292890c9a6b 0x34de1e480f50651 0x34da0d4c1a91675 0x13bc534434b8696) (w 0x2d0413582569a6f 0x34e60b582cd0706 0x1d9a64acc951495 0x54a3b3c2d1059e)) (q (w 0x80a69dc0cb0d02 0x4742414d3d8536 0x14942d6858c8907 0x5f40bf8cfc9a7f) (w 0x35060e4830499fb 0x80a6a1c40b1309 0x14942c585930b5a 0xb2416580389a8b))) (q (q (w 0x18343544d478c9a 0x29461638a509a93 0x219269ac00d1a69 0xe0a6a5c11916a2) (w 0xc4a6a6c16d02ce 0x1ddc3ca4d4f9286 0xa9615285fb0bea 0x234a3bbc66111ad)) (q (w 0x2c4a3cac6610cba 0x146c4784d518cba 0x2c4a6a9caf511e6 0x261c47e4b138cae) (w 0x342c4e14d559202 0x23f445a88f91146 0x355e298864c9a17 0x34326acc35305f9))))) (q (q (q (q (w 0x10c435f4d0d86a6 0x356e32e88fa8d7f 0x3576475851b11d1 0x237c4628c3d1145) (w 0x358628d85729abf 0x2eac4628881118d 0xf1c0064d63918a 0x342444d4d658792)) (q (w 0x196c4694d67915a 0xa5c2ec4d698cae 0x29fc4d64d6b853e 0x23c447988d110e2) (w 0xf1400648719166 0x93c0d549ad8786 0x236432f88fc9adb 0x19644814d6f9ad2))) (q (q (w 0x35ce32788f49ae3 0x249a6bac32f11ad 0x16bc674492783c6 0x35de1a882fe99d3) (w 0x22fa6bcc3f70875 0xb141804ae595ca 0xf2e03d83ca9af7 0x35f615a838706c9)) (q (w 0xc9a38bc717101d 0xd92520c2c51482 0x35fe47188c9056a 0x10926c0c5fb11bd) (w 0x232a6c1c46f07f2 0x126424a4c099812 0x2a5e1658a969b0b 0x17726c3c3950605)))) (q (q (q (w 0xe6c1b5805f08de 0x354a6c4cc290732 0x1c26c5c5110b26 0xd1c6bd4d8d815a) (w 0x364614f86a29b1f 0x35ea6c9c0e71139 0x5441814d95868a 0x10c456e4d97829e)) (q (w 0x366647788e915bb 0x23bc46589c11151 0x2d5416580709b37 0x2b744624d9d8c9a) (w 0x5b44f84add9196 0x361e1638d869b3f 0x363632485351b19 0x19326d0c24d0bb9))) (q (q (w 0xb3467a4da3859a 0xa4413d4cf5877a 0x17d447c4291852e 0xeac4704da58bf6) (w 0x36a61d588dc9b4f 0x46441e8ced0229 0x10d621a84cc99db 0x2bca6d5c3b7119d)) (q (w 0x192c1958323068e 0x2be657c8b089b5b 0x2c2629a824b0bb9 0x23325f2cbe506c5) (w 0x19444644daf8762 0x72417e4db191ea 0x36d603b86229b67 0x36de2eb82990bb9))))))))) (q (q (q (q (q (q (q (q (w 0x28c26dcc09d0069 0x235a6ddc1e901d6 0xaac4594dbd8576 0x233a6e0c6291b7f) (w 0x1c240df4dc3874a 0x1c2648988e8837f 0x205a6e2c35b0221 0x298c452418b8316)) (q (w 0x372653188a29b8f 0x372e162834505f9 0x237a6e6c0cb0989 0x2e7c4724dcf8756) (w 0x37460528034973f 0x374e4708243118d 0x282e5058a5511c1 0x1a546d386051b9d))) (q (q (w 0x1d9e3b3864c8c0b 0x27c26d3c2611519 0x78c5824dd581ea 0x2c5e58b8504960b) (w 0xc0c17e835501a5 0x37661d288d29baf 0x35ec326819f1019 0x23126edc2c50692)) (q (w 0x377647888b50fee 0x269a6efcbc11159 0x8041914de19b72 0x37966db86229bc7) (w 0x1b2a6b6cd6d0019 0x6b42a24de78862 0x340f78d6c8a8b 0x23441d8887083df)))) (q (q (q (w 0x35b6129838290e3 0x7ba17bc2f7116d 0x234a0f7c64b0c8e 0x31642574de98762) (w 0x236451f88a898b3 0x342a6f5c8fd1176 0x164a685c8fd1bd2 0x2aea6f6c48f0926)) (q (w 0x23526f7ca550bea 0x36943484df18762 0x35b61698d6c9be7 0x1a42592c2d31649) (w 0x26e446a4abb9576 0x37de1d888d69beb 0xdea6fcca551be9 0x107464e4dfb872a))) (q (q (w 0x6ec4584c9d8d1a 0x18143484dfd9182 0x37fe6a88df28c0b 0x243a6b9cd7311d9) (w 0x193c4614e0182f6 0x231257bcaf71182 0x32544604e03961e 0x381645888eb11ce)) (q (w 0x239449389471609 0x23f445d890111b2 0x9ac2ee4e079ade 0x382e28989a29c13) (w 0x361c16382691bf5 0x22c40f188ce9bf7 0x23ec32f88d69c1b 0x37164328dc49c1f))))) (q (q (q (q (w 0xd2708c3ab173d 0x95a709c5290a56 0x38565548381052e 0x130c26480cd09b9) (w 0x1f5e16687d69c2f 0x3260dc00b1835 0x240a70cc3bf077a 0x17ec6f44df79bee)) (q (w 0x308a70dc6950d22 0x32418246cd8d9a 0x14a42958de09847 0x378616285670602) (w 0x1ff270ec0f30069 0x25c4a14e1f8f8e 0xaec6be8a3502b2 0x28d65618a8c9287))) (q (q (w 0x28ca710c0db064d 0xbc2bb4a3384d2 0x28b434645778062 0x20c04283e69c47) (w 0x14d416986da9c4b 0x389e516868a8db7 0xe4c0e482c705f9 0x38ae1a888a69c53)) (q (w 0x22fa03fc08100fd 0xb3c4034e2d9352 0x36843248380900f 0x2c9a717c399049a) (w 0x91c1bd4b278ce6 0x38c614b837c848f 0x38ce2a3897d0099 0xbfa71ac2d30701)))) (q (q (q (w 0x6aa0a4c1470292 0x32448c4e3784a6 0x254a71cc68d1aee 0x6841034e3b8f8a) (w 0xa42a04e3d852a 0xa271fc51312c6 0x9fc3144e41816a 0x251448585ff13ca)) (q (w 0x390e0bf800684ff 0x23c2722c3c70d49 0x390c4504e479226 0x1fc4434e4391a2) (w 0x392658288d680ff 0x392e582894716d5 0x383e47d8e0f1c91 0x39260b1816d022d))) (q (q (w 0x187a5afc51b16bd 0x2312726c07900ee 0x1502727c8c30a26 0x29a444d4e5188d6) (w 0x2132729c8cf117a 0x1e41e54e55874a 0x395e4d7868c8797 0x229272cc1cd1b29)) (q (w 0x21344524e5b82fe 0x17b40e285669cbb 0x39863a583649cbf 0x3902731c7c30f9d) (w 0x1d2c6be4e418176 0x356c5558aa09ccb 0x236a550c8fb0be6 0x14cc6dc4aab9b56)))))) (q (q (q (q (q (w 0xb146ed864d134e 0x287a5aac34916aa 0x1c9c3924a1f8cae 0xd5426c8cec9b57) (w 0x2bc6bd4ced819a 0x35ac1e84e67835a 0x295c4f8896a9cd3 0xb240274e6b8792)) (q (w 0x39b64c388ea809f 0x15362a8854d1bc1 0x15466d285f31201 0x36d2281c52b0a05) (w 0x17ec47b4db580f2 0x250e1d289429bc3 0xf8645f83e11195 0x2bf23f4c7e917c1))) (q (q (w 0x31bc2524afd816a 0xf5c3e7862c98df 0x230c58c88aa87af 0x26f64de8ddc9cdf) (w 0x23144608a711185 0x39c62d088b29bbb 0x34a4a0c94105fd 0x17a739c09f0282)) (q (w 0xcdc72a4e7584ea 0xd243364e558576 0x39e61d2889a9cef 0x272a73dc5290ac1) (w 0x177273ecc3f04c2 0x360c73fcdb70f0e 0x33f61548cfc9d03 0x33f2741cb8d09b5)))) (q (q (q (w 0xcdc44c4cfd9486 0x71c63e4e85865e 0x3a1e0e68dca98fb 0x23bc47b8a7111f9) (w 0x3a2e23985ee9d13 0x3a3644f8e55119d 0x22ea747cdc911a5 0x381e47e8e070b3e)) (q (w 0x17842b08e810ac5 0x7a46b04e818a4e 0x17f44874d618c12 0x7960f285729d23) (w 0x1e12749c17b0a11 0x3a5632980bb09ee 0x62601c5e11805 0xfe4414401984f2))) (q (q (w 0x2c4e3478b129053 0x349222ec07b08b9 0x14ac72f4d258592 0x38461af8e109cbf) (w 0x29125dfc65b177d 0xb246864a458a62 0x2c1632f8b049a1b 0x2c9a2a8c56b0aa1)) (q (w 0xa145e54b278cae 0x285e1af8a169797 0x2daa517c015145d 0x168c20b4b6b8cbe) (w 0x268e32e89a2882f 0x3632342c6851a25 0x197c4934d138c8e 0x363602e8dfa924f))))) (q (q (q (q (w 0x2a1a5bdc64f16f5 0x19747054a878cbe 0x382e14f8e6a9bf7 0x27da64cc2c71931) (w 0x19445ab49f78ca2 0x318602e8c6096af 0x34e2687c6571a1d 0xb1c70a4d3980ee)) (q (w 0x9fe2cb827e9c2b 0x392a2a6c5250a99 0x19dc48a4e4b8cbe 0x31c632c8c70922b) (w 0x4c2663c659198d 0x1a3c6ff4c5d98ba 0x1e1632987849bff 0x1fa2719c6511c65))) (q (q (w 0x19cc5a447e9865e 0x293e32c8a4e9693 0x1a52544c51b1511 0x194471f4e6b9aa2) (w 0x2f4633c8bd09c7f 0x250a74bca2b0045 0x6c67e49438cbe 0x15f6330857c8037)) (q (w 0x8a53dc66114f5 0x3ac6a740238b36 0x33f632e831501da 0x249a689c5331a25) (w 0x16646fd49278b3e 0x37ee2f48e2e9a9f 0x34e2687c6731a1d 0x153c2a64d3982e2)))) (q (q (q (w 0x153e33a8cc68a9b 0x317265ec6591979 0x17846c44c5d8022 0x36263478e6a998f) (w 0x258a2cdc59b1d2d 0x13dc2544e2f837a 0x39ae32984f78176 0xb5a74bc3a91af9)) (q (w 0x38fa74cc013002a 0x17cc4754e9b90da 0xb940da88449d3b 0x2c82422c32f009a) (w 0x298c46c4e9f86ae 0x29a44544ea19152 0x3a8e53a898a94d3 0x2402752c59d1345))) (q (q (w 0x3072753c8f70bc2 0x23da60ec78f0816 0x29d472a4bf797ee 0x22844688ea994c6) (w 0x1fec4b08b6e9d57 0x3abe68488989d5b 0x2f6a758c9611225 0x28f40034eb38d56)) (q (w 0x28f60bf83371caa 0x2e1e33b82bb170d 0xb8a75ac5b1192d 0x17c436d4eb79c82) (w 0x3ae634a86910746 0x2f8418a8dbb0999 0xcbc39e896119e6 0xcac1a682049b77))))))) (q (q (q (q (q (q (w 0xb3429f4ebb864a 0x1ad4700850c9d7b 0x1a641ed862c9c03 0x3b060bd850c9d7f) (w 0x1f4c3d18ebf0a19 0x10c45ac4ebf8ff6 0x3b0e166832296b3 0x3b161d682a307cd)) (q (w 0x1c1a64dcc9b04ad 0x1b342574ec78a22 0x1f5c57646cd8d82 0x83400789f117de) (w 0x2bb62ce862c8faf 0xbfc0e780c900bd 0x3b2616383951902 0x3b2e2d883531801))) (q (q (w 0x249c766c7b9141d 0x39b44744ecf8b3e 0x3b3e2f98ece9cdb 0x1a62768c0f71335) (w 0x167c4384ed39b4a 0x21c647888f71166 0xbda403c3c1100d 0x7346ac42f79cb6)) (q (w 0x24be49784a89ab3 0xc9a541ca830d25 0x10a276ac035006e 0xa4c118442988f2) (w 0x3b6613a81d89daf 0x37a47698b271be1 0x72c2b44df19da6 0x28661978a189da7)))) (q (q (q (w 0x3b6e19783351155 0x7d276ecb191169 0x22da0fac2cd077a 0x23ca76fc8a514ce) (w 0x1432687c8f11a1e 0xd345904ee19cb6 0x16742d488b49dc7 0x3b9e1068d2c9dcb)) (q (w 0x22ba774c2eb1335 0x3ba44b54eeb941e 0x234458288b29dd3 0x239c70686c89ddb) (w 0x2c9c6fa4aab9556 0x38346f486949c1b 0x30de1698c369bd3 0x1ba706ce310701))) (q (q (w 0x220c368406f8a56 0x2a1a718c82710ae 0xd5c5a84eef8f7a 0x159413b85609de3) (w 0x3bd6396804c9de7 0xd3475e82eb0649 0x178c2ee4ef7859a 0x2f4a77cc527049a)) (q (w 0x9dc0eb4efb802a 0x200c73888f09dfb 0x2e161598b849ce3 0x7d277fc51b0b7d) (w 0x27c477b4f01869a 0x12442c74ef79e02 0x12242c54f038b1a 0x295c2c54f05891a))))) (q (q (q (q (w 0x27fc17c4f078b1e 0x3c261a68b4c85f3 0x23aa785c3b11505 0xa743104f0d8bea) (w 0x2342787c58f0b16 0x163a788c8c30566 0x2b6a01bc0370072 0x2b6e33985bd1c3e)) (q (w 0x1632310c29f0c41 0x254678382eb12a2 0x291270fc2490701 0x23da244c48d0912) (w 0x29a44774f1397f2 0x23444c588a094d3 0xa3c2c64f159186 0x326c1c1428f8526))) (q (q (w 0x3c5e2d188f69937 0x3c6624784930b15 0x326a508ca110951 0x3c6e03b807105aa) (w 0x286278ec3d31935 0xf0c59a4f1f8e7a 0x5260a48180966b 0x239c790ca67113d)) (q (w 0xffc7834f239162 0x16a44574f259e0a 0xd3452d8b1a9e4f 0x1742124b1b83f2) (w 0x7464ae8bd303a2 0x7da212c43b1e0d 0xb2c32641f78c22 0x2d662cf8b589e53)))) (q (q (q (w 0x38a2795c43116a5 0x13645834e2986a6 0x280c3d385de9e5b 0xf5a797ca030bb6) (w 0x2ad42864f318862 0x3cd606084c69e67 0x3b5e7738a571dad 0x4c00a82d7165d)) (q (w 0x51c0a584c485af 0x290c45a4f378302 0x197c54f4f399dca 0x3cee167894a953f) (w 0x1aa279ec33b112d 0x4ec1954f3f878e 0x3d0e0fc8d2c9e83 0x33c27a2c2cf1aad))) (q (q (w 0xb4c6ab4f47878e 0x3d2e297843a9e93 0x189a7a6c17f1141 0x9a41c04f4f8b46) (w 0xe4e1638d870726 0x292a7a8c17d07c9 0xda4bec7f712fa 0x1084037864d05aa)) (q (w 0x2b5c51c40378a4a 0x3d2e7a585909ea7 0x3d56297853100e1 0x17027abc5a311e9) (w 0x29b434545c18c7e 0x31ae4d78c6a9eb3 0x3412789ad06f5 0x5ec4b3424f85a6)))))) (q (q (q (q (q (w 0x1a3413a85629eb7 0x158a7aec99300be 0x4420e2c52b038a 0x38ac45c4f5f90ca) (w 0x38ae46b8e0f1caa 0x23727b0c3470649 0x14443264d4f9a9e 0x388c5168c4e9ec7)) (q (w 0x17062e085c2989f 0x1a2e1c5250c99 0x91a003c17f066e 0x35d44644f658786) (w 0x22cc6df87ee9ecf 0xb3c1954f699142 0x1a1a0fdc3c703f6 0x1432635c68b18d6))) (q (q (w 0x3dae217862f1eb6 0x152a7b6c3870fd1 0x1c1c18984cd0a22 0x152e330873d12c2) (w 0x22b27b7cc930c5d 0x7da7b8c8971d52 0x34820fbc52d0b5e 0xb436f4d218cc6)) (q (w 0x16ac2928f068dbf 0x33562928cd49ee7 0x259c35a838907c5 0x21e446e4f759c4a) (w 0x3de620c88f49eef 0x1abc7bdc0eb09a1 0x3d8607a8f609efb 0x256a7bfc1f91a7d)))) (q (q (q (w 0x24340fc8f7f0696 0x3d861628f608697 0x8f45078e6312ad 0xbf233dc67b0bf2) (w 0x95a731c1cd06a2 0x14c44064f8184d2 0x3df67be86ce9f07 0x1ac27c2c945150d)) (q (w 0x3524306852d0792 0x3e1e0d082028d63 0x260c4dd8eb70949 0x3e266ec8d5e9d6f) (w 0x2a1a7c5ca0f1169 0x1d246be4ecd9d9a 0x3e3e6cb8dd69f1b 0x29326efcddf1179))) (q (q (w 0x1cc40264f918b5e 0x351e2928d469f27 0x1e7230cc6190d45 0x1e76007800b001a) (w 0x325a7cac3c10d4d 0xf1c3584c978b5a 0x185479f46b19a92 0x3e5e0e785629e7f)) (q (w 0x23da7ccc337114d 0x112a7cdc8ef0832 0x11c402f403b8076 0x159c0e781c71862) (w 0x1332225c5270bc6 0x1c3c35980690866 0x17a034c1eb0e16 0xbfc64080cf04ee))))) (q (q (q (q (w 0x13bc47745e3858e 0x3e7e5ca87d89f3b 0x3e8615585a918c5 0xd5426c8c790231) (w 0x13d44328c79819e 0x3e9655a84d09f47 0x24b42644fa78a0a 0x1643258d1f0842)) (q (w 0x199c17f4d1f819e 0x2ae42768a2d0d16 0x3e8c45480cf00b6 0x28b417f4fa99a3e) (w 0x16c7d488d90692 0x132a7d4cd1f019e 0x35ec17f855d02a2 0x1576067834913d2))) (q (q (w 0xe547d5cea911c9 0x3ea42ae88d900b6 0x15767d188a91a3e 0x10843d4c49d0f51) (w 0x1ea27d1c4cb098a 0x24b47d147a98936 0x3ea42ae8303038e 0x157606780591a3e)) (q (w 0x23bc68fc4ef1f41 0x3ea60668fa39176 0x10227d6c47b09f9 0x13f27d7c6490c96) (w 0x5bc2804fb188ee 0x399e73384aa9f67 0x346a7dace490291 0x42c6964fb781b6)))) (q (q (q (w 0x33ac0fc8d1b0b5e 0x3eee2d78b1a9f73 0x3ed408c4fbd8a5a 0x19c411082290646) (w 0xd3c06684d90f06 0x16bc3364fb5858a 0x3f0600c8d109f7f 0x23b27e1c4ef11cd)) (q (w 0x82c0df4fc589de 0x258c314818904be 0x6fe0cc8bb08313 0x244a105c1cf00bd) (w 0x3caa12fc7611436 0x2dec57e4f2b92c2 0x6f42a08e6b0956 0x1ec44498867106e))) (q (q (w 0x23bc5c186510f02 0x3e6c47b8f170f62 0x136424e8f3495fb 0x3c5e32882e49707) (w 0x248a70fc2d31c3d 0x30fc4664f35955e 0x27aa7e3c8bd1136 0x37d432d88cd0bea)) (q (w 0x26347e349eb9bf2 0x1fec400873d0d8e 0x1fea6facaf913d6 0x3c7e4dc83b11e3e) (w 0x3f1e1aa81491ebd 0xc665b88d930631 0x2e7e5cf8e111b5d 0x33da6c9c3a306f6)))))))) (q (q (q (q (q (q (q (w 0x36be1c0837b02d2 0x2ae2560c4ef1581 0x341c46d4fc989de 0x341e467889f11de) (w 0x3f2e3fd873d177d 0x22827e6cb5d0bad 0x15bc5764fcf94c6 0x1d944858a6b0892)) (q (w 0x143c3d187a50e2a 0xaac2ce803d02fe 0x2bb612f8b588adf 0x35bc7e8c5fb1245) (w 0x1fd47e9c8d311b2 0x132400c85669fab 0x17a7ebc49b0842 0x3f6623b83f91c12))) (q (q (w 0x640a885330ace 0x5442998fd89fb7 0x181c2de4fd98032 0xd345a8460788a6) (w 0x23647d588a89fbb 0x365c26084fc9f57 0x6a27efc4770606 0x18741c08e0d0b9a)) (q (w 0x6a632483951b0e 0x210440ec81d0b1d 0x26bc7d64fe18a4a 0xb9c28b89249fc7) (w 0x1c1c1c783911122 0x34640ee87b10e62 0x26e41598a850ff6 0xaac0dd865b0762)))) (q (q (q (w 0x2eac3f048918676 0x9345b449258862 0xe8c5f04fe580b2 0x3fa633c831e9fcf) (w 0x1e427f5ca75062d 0x3c01c8f7300a6 0x2aba7f6c00d0016 0x2c00787910b46)) (q (w 0x19641528923001a 0x3c00580391ee6 0x3ba467642a5801a 0x34005803313e2) (w 0x3fa43ce49f1801e 0x3dcc3c8820d1012 0x3c006800b0072 0x1de2774c2b30cc2))) (q (q (w 0x3ba43ce87d712fa 0x307c3c8820d1012 0xe47b9820913e2 0x1de6006800f0016) (w 0x1e5c3bc82a51a69 0x3c0058fed002e 0x299c3c84017801a 0x2c00780391ee6)) (q (w 0x1e5a00bc017001a 0xd5c4b08bef14c6 0x189c77387d3069a 0x1dec2d785910be2) (w 0x3dcc3c885a3002e 0x3c01c8033041a 0x2b9a005c00d0016 0x244c3c7890b105a))))) (q (q (q (q (w 0x2c3ac859d0a02 0x3406b8d34801b 0x2e00587590b3a 0x3632c86ff16dd) (w 0x3e32e8aeb0af1 0xea40728f8d0da5 0x5e33e812102ee 0x2a0c3fd86431ddd)) (q (w 0x306a019c1e30d26 0x246434640398016 0x5de133822c81af 0x17b42f0839b1659) (w 0x9cc156420d9326 0x16b4292858e84cf 0x17842938c4a854b 0x1b4e33c8be28af3))) (q (q (w 0x1bfe4c9855b1845 0x1d665d884010b1d 0x5146cb81c71c29 0x1a2c4b889930bda) (w 0x1de616383970d12 0x1dc0b482571941 0x33c2f38c99025a 0x36cc17f85e3018e)) (q (w 0xb1c1cb83531a1a 0x1e4666c8ca08ef7 0xbfc41e8a33019e 0x1e5e163839705fa) (w 0x1964673875f1419 0x1e7616383970fea 0x246478686591e69 0x1e7427684ef1302)))) (q (q (q (w 0xe5c1aa82ff0192 0x315c7e185a3058e 0x1e763fa8355072e 0x16ac5898bd9134d) (w 0x3b54294841f0ac2 0x3b246ac81c71326 0x3243fd89610f3a 0xb1c17e82ff017e)) (q (w 0x175a3cec355072e 0x2aa467a83a319ba 0x2c4c4d380f5025a 0x107c23885610b56) (w 0x264c76a89810a52 0x3b246ac81c7039e 0xbfc05f80c905fa 0x1f5e163839706aa))) (q (q (w 0x32841c083bf0259 0x4b241ec2c7072e 0x1a5a3cdc79b1ec2 0xe8c34bc6990c72) (w 0x175c2f8879b1552 0x14cc48c8e3908b6 0x1f5c5198f0104ae 0x17c0cd8ed50f3a)) (q (w 0xbf405f883d04d2 0xe5c1aa82ff0192 0x14c47b4699858e 0x22ea3cecd590f37) (w 0x23bc277879d1f42 0xe5c1aa8c570d32 0xbfa34cc6ab058e 0xb1c1cb83551f52)))))) (q (q (q (q (q (w 0x23bc163879d0d56 0x1aac1aa839718ae 0xb1c1cb87908f3b 0x1cc038800a8f23) (w 0xf4c55447d780ea 0x20f6163812d1c1a 0x27c6675803f1465 0x24644c084ed0fe9)) (q (w 0x1a6441e807704ae 0xbf40cd82690d56 0xbfc06480bf0f22 0x248c163839706aa) (w 0x116c29985d70be2 0x20f403b82571232 0x1aac34c879d162a 0x66c3eb826900be))) (q (q (w 0x2fc17e80c90f22 0xb1c1cb835505fe 0x1a2423d868a8d33 0x1e44134805f0d32) (w 0xbf417f80c9017e 0x1a66163839706aa 0x3e3c0a7819b0205 0x31ec136892d00be)) (q (w 0x1a2c23d8779058e 0x40a3cec3970d12 0x318241ec059029e 0x26d402f8c99013e) (w 0x1de41638011107a 0xe5c344868b08f6 0x199473d479d8f3a 0x17c17f810308ee)))) (q (q (q (w 0x1582575c7d701a6 0x14a43328b0b9616 0x2bac0a7883d05fe 0x3e3c0cd82690fae) (w 0x342c4c38ede95d7 0x15a4326852f10e2 0x1f5c1a48665096e 0x92417e83031fbe)) (q (w 0x24b4714824d04d2 0xe5c33f8c7b15d6 0x1e743558699058e 0x16413687908493) (w 0x1872438c2491302 0x187626184c508f2 0x126c5f489650995 0xe040b486670c3a))) (q (q (w 0x28dc4514aeb858e 0x2bac5f482fe965b 0xe5c650838102d2 0x21c41248981058e) (w 0xa541184aeb8f3a 0x66c51985e704ae 0x198c17e85e30082 0x1a6416383970cce)) (q (w 0x2462146c79d051a 0x68459d8103019e 0x2f661638397052a 0x24642f380cf1671) (w 0x342c6d28a2497c7 0x27a45d88d551aa6 0x126c3cb8665133a 0x11e4261877b0c8e))))) (q (q (q (q (w 0x1aac34c8be30bde 0xa345ec879d1302 0x21c4124898115d6 0x199c2af84ca851b) (w 0x17ac06785e314a2 0x1e741cb828d1326 0x1fea146c2491302 0x35546f8877b9d62)) (q (w 0x100458a8fe11a16 0x71c2aa87d70c9a 0xbfc52883490cca 0x26042f0879d0d56) (w 0xe5c1638d590492 0x19944ae45558d32 0x54295804f038e 0x1e7434c8e731c2a))) (q (q (w 0x17b42f08397051a 0x15562aa82491302 0xf4c2ef807b08bd 0x67c0b4805b135e) (w 0xe046d78791002a 0x9dc51981d31942 0x6220cfc2c7072e 0x193c3648b7b0bf6)) (q (w 0x390c38b807f0e12 0x1bcc3b289611216 0x1fec3fe87b10f02 0x1fc33a8e1a80ff) (w 0x2b64469407f9ade 0x267403f88a30313 0x80c1d1858d1bd6 0x2aa40d485cb04a6)))) (q (q (q (w 0x1644d783811c1a 0x2bc739805b0266 0x19940cf83031bae 0xb6419683530692) (w 0x1aac34c82c7072e 0x155414682491302 0x62447e407f8f3a 0xc3c00641899146)) (q (w 0x144c33a854f0bf6 0x2b64450864f0d92 0x9c327892e833f 0x67e0cf88d109de) (w 0x6a633a85fb0019 0x67e0cf88cf1656 0x23644778fc91151 0x27c40cfc189033e))) (q (q (w 0x10044d8819e861f 0xe8c18786630c9a 0x100427f8d84861f 0xc3c1df8ef71b46) (w 0x94c2e78a330fae 0xe0455485cd0b96 0x34c739805b135e 0x1fc17e82ff015e)) (q (w 0x9244c0828d0aaa 0x1aac34c82c7072e 0x34bc458407f8f3a 0x2cac4748d09119e) (w 0x134406d8b79113e 0x20044b08abf0d8e 0x196401387fb0ffe 0x229455c88d481a7))))))) (q (q (q (q (q (q (w 0xa363af84e48493 0x19cc4e1830f8ff2 0x1ec22f85db0492 0x46c09584ed07a6) (w 0x9a41c984c51b5e 0xd24333805d04ee 0x31c54b82ff0206 0x4c00882c7093a)) (q (w 0x3634081439381a6 0xb1c1cb89a5013e 0x2ae22a7c07f0022 0x2364262855589da) (w 0x31c17f83490cce 0x1e044a04797893a 0x142446c87a30692 0x23bc277864f1572))) (q (q (w 0x22a447b817f0f2e 0xe5c2a783a30726 0x1aac03f8699058e 0xd2446c43938f3a) (w 0x28c27782ff1572 0x14943cb8f2911de 0x26923cbc8a911fa 0x3f841d18d470156)) (q (w 0xd24332818901a6 0x1e5c6ac80130022 0x1e74355807f0726 0x1f5e1cb82c70d32) (w 0x39cc55483a301a5 0xe4c3cb87d705fe 0x1a643ce86ab00fe 0x1312069c397058e)))) (q (q (q (w 0xbfc0e78667125a 0xe5c24e80c7152e 0x1e5e03f879d058e 0xbfa069c39301a6) (w 0x13f462743938692 0xe5c081805d00b2 0x1f5e03f8011058e 0x17413684fd1301)) (q (w 0xe5c1c08e1500b2 0x1fd46f84871858e 0xd2427686e31bd6 0x2ac4c982ff1302) (w 0x356403f8129013e 0x15ac6a88397058e 0x1e7434c86ab01a6 0x19944d08560925f))) (q (q (w 0x193400980a305fe 0x21c461485e10a4e 0xb1c1cb8797125e 0x1e5e03f80110f3a) (w 0x884497c4db12fd 0xd244b58b5505fa 0x21c4163856b033e 0x2bc73980a3013a)) (q (w 0x1aac34c83970fae 0x1e74069807f0022 0x2763cb854f0746 0x131a069c07b07a5) (w 0x40c333805d084e 0x27424e80c705fe 0x1fc00880130f2e 0x1fe1cb82c70f3a))))) (q (q (q (q (w 0xf2c35284930d4d 0x40e75588dc813b 0x23520cfc3c90071 0x85a1e4c8b7069a) (w 0x2d1c223421788ee 0x16a44cc86c114d6 0x236458a89228a9f 0x1e5e2778fd48d33)) (q (w 0x1a523cec5af0485 0x212a144c6910512 0x1f5e016802f062e 0x9a4a0c7cd0bbd) (w 0x169444b495d9d5a 0x196426649a19142 0x234c72a88a293e3 0x24d47504a9791be))) (q (q (w 0x13bc538493594d2 0x29c626e84ca94d3 0x1c403a80730071 0x1ce2928c0080e3) (w 0x14b401c8f251971 0x2aa6006890280eb 0x18aa575ca2b104d 0x25044044b478faa)) (q (w 0x2bba4a0c52d0c1a 0x16b40394aef8c96 0x2f6613b81d280e7 0x2fa601c82031bd9) (w 0x2fbe45485f51149 0x15840e7842300bd 0x1dc76b4c018ac6 0x76c7f34c1b9a5a)))) (q (q (q (w 0x38d260fc1ab06f6 0x10842b24c4b84a6 0x5b41028c8298f7 0xb141a489a700ee) (w 0x22ec58288e49933 0x1c2582c8fd11b2 0x13146098cb9818a 0x3376545889899b3)) (q (w 0x33d62498e4d0a01 0x13b4685ccd111d1 0x19ac1ab84da9a6b 0x34d46a3c5af1f7e) (w 0xf141e180389a6b 0x35be3d78d569ab3 0x2bc44514deb85a6 0x260c74d4af1918a))) (q (q (w 0x10d467e4df1936e 0x2bc221ac73b0f16 0x34d403f84ed19a2 0x33444784af19a8e) (w 0x194c5908b7f19fb 0x33444624e1586ae 0x13b46a38af11c2a 0x3342578cd3500fe)) (q (w 0x3b8c67e4e2989da 0x231446986531702 0x34d403f84ed1c52 0x226a578cd4715e2) (w 0x1cba69ac8bd1382 0x10bc3b94d478fea 0x258467984cd024a 0x11a428287a30e7a)))))) (q (q (q (q (w 0x1dd427284e107de 0x194c252875f0566 0xfbe4c18e6b10da 0x23dc0d685b11805) (w 0x26ec1598eb7009a 0xcbc4c186530952 0x20ba3b9c89310ce 0x1b3c3b684570902)) (q (w 0x3a4a3b6c46907da 0x248271acbf5156a 0x13f447b80590a4e 0x1bf435d846716f6) (w 0x46c6258e35024a 0x1dcc1c7876d09c6 0xfbc33a88931202 0x2c54341867f00fe))) (q (q (w 0x39ac43689910ebe 0x260c32984a50816 0xd7c2768af10d56 0x2d721f7c4ed141a) (w 0x17c42eb858b08e2 0x3f4c34c85af0a5a 0x13b41f788d50fea 0xfbe57886ab0cfe)) (q (w 0xfbc4678d4711dd 0xfbe57886ab09da 0x1fd43d0875f19cd 0x354447e850509c7) (w 0xd5c7dc46bb99a2 0xb3478086bb0edb 0x1aac34184ed07de 0x271452a43ef95e2)))) (q (q (q (w 0x334447e86bb8a0a 0xb34780876d1aa2 0xfbc57886ab09da 0xdec0b483d28edb) (w 0x351c47e43d38702 0x1aac2768cd111a6 0x23623b9c76d15e2 0x2fda35dcb150d76)) (q (w 0x25ec43c84a514aa 0x1e8c3cf87b10f02 0x3e6a43cc6530a0a 0x31bc3cc87fb19ce) (w 0x192429286790e0e 0x1aec15988790a22 0x1a0c33f84ed0ca6 0x16bc57886ab162a))) (q (w 0x23bc3fa89c28d77 0xfbc3b687730d76 0xfbe57886ab09da 0x22f460583a31699) (w 0x1fd43978923004e 0xd5c1f788cb0cb2 0x2bc4355807f09da 0x7df))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(2,140753327661237),(3,153935319080980),(4,11363649243757330849812),(5,136903023509662),(6,69827176546326),(7,495453140528185382),(11,32439150043161),(12,15906611389),(13,111225012669613727589466121),(17,3969690553472561391928000300859159158481534980),(18,1062978720179380399),(19,25636626494),(20,2048733840631423137338152290746374),(25,21103969179244283554915478006930006057),(26,106663500767378),(27,70126220964851972696481979),(28,13825851550),(29,180329101721668),(31,1121523316177961144),(32,1245321),(33,9371756729744275439675),(37,14610163604140780027908),(38,11363716799950899028004),(39,8449563650047194980504),(40,93696437024585678647124006),(41,827477),(42,828762948695810071),(43,21542797360),(47,13691617436),(52,3813588059174513276303799317885998728384397316),(53,1720444884563640419),(54,2793753),(55,125908175773859),(56,13020446866),(57,8523427187535698608297),(58,4766940730859032116776687470133406),(62,129207985799332),(63,16711639221),(67,584376917884683553083911110818),(68,1148520721666203814),(69,69825968529476),(70,1712334),(77,15532383704339938705427),(78,1153061706232447158),(91,11806488197316097802265),(94,10182981046451145187346),(104,9445854489604418863285),(105,1144028117624864926),(106,954879131560116373),(107,129207381754012),(108,954862087519273109),(119,10256632915856673923090),(120,873787398823288983),(124,86871620378770),(125,100065759912082),(126,100066162573463),(127,100066162565266),(129,1026922981836914788),(155,102770501105914944143425565),(156,1441184320110108703),(157,10403119255),(159,126033911165968225795260436),(164,828761849185181854),(174,1950091076392181782),(175,1441184869865873447),(178,14966595740),(187,70124080881306451792134280),(188,7139601313035786873713573201231876),(192,10805821596),(193,10805821592),(194,10805805208),(196,1144040761404358758),(197,11364005061113443401733),(203,2393589282926858094706506907017238),(207,1148531167496429742),(211,103915862737067),(212,8523669526),(223,8560329705972988944547),(226,1062977070777606307),(232,574473397570472576175874310306),(233,1026915284316102818),(234,1026919682362613922),(235,1026919682631049378),(236,1026919682631073957),(239,108203214782563847118331939),(242,886400735498763035597200547875),(245,10847144907794660253730),(246,186923755470933),(247,63778437885496107359035550),(250,842274297670394025),(251,1121525515335098537),(253,1148518522038804630),(257,819750800968704162),(258,1035923583082487970),(259,1035927981531652258),(261,1031436477001932956),(262,71637304276739283060375714),(264,1044962122310475815),(266,188421),(267,77379960363500080889307333),(268,13826089159),(270,140753260421243),(273,74962182506742967994728633),(289,6198678030798056546357),(291,7010609527555859275949),(292,1053942378564239452),(295,9408767322481753350302),(302,7969822189045649948808),(303,2695271),(304,3137857),(306,15975150610201413238820),(307,15906250926),(318,1342104578082299938),(319,1914094719731540015),(320,819753550150434983),(321,69826907906107),(322,140753260814549),(323,12819243180),(324,1720444884832141359),(325,4686022467965652738073),(326,229256362426394),(327,1044962122311016623),(328,8707723493685574607012),(336,4501537042520016216114),(338,1040457421292904614),(339,202317119201321),(342,11879694508),(343,11879694504),(363,8670929088578986623156),(368,11363464596172608667668),(372,186924762046484),(373,113262516822174),(376,101717107744808),(379,96722699402085137442635832),(380,572022031244640311),(390,11437553347727475515430),(391,210564664754202),(395,93696104703966975753502742),(396,767579045015889507946433273894),(399,36876591411788274305744937),(421,9408879935012157595801),(453,1121523864859648153),(454,3014697),(457,9187325326054764462228),(458,112162871140533),(476,21103076649220553042591711637287256068),(477,1062977070912282820),(484,9187532492732100952104),(485,113812272791734),(486,139650796044470),(487,23624130592),(489,76773726363573865208463530),(491,495453140528185392),(492,6979657760),(495,202333762682937),(496,76773652545064672235937844),(503,9187473960785788870809),(523,180326685581382),(530,8560329705973794488478),(531,125358017388738),(532,130307430449349),(538,69122249360188080722027311767398514692),(541,13826056386),(542,15436669122),(549,71032841506548505260761244),(558,932356736383549611),(566,1878051627316363332),(577,1541626555795991928347776360955908),(578,1945615517465788486),(580,1040445327000658083),(587,1040487),(588,1712332),(591,9187518993483997454499),(593,6247269388124490262111353099927588),(595,414377899525931028),(599,14610172612439680614406),(625,106694640399033734836174940),(634,1121522215592206489),(635,1531287650685067293),(639,2080991),(641,125908175724707),(643,64079857656643871671869592),(671,9187302805307043135638),(674,1603372184033337412),(676,1071985919434211494),(677,8539483772416020700243110138404914),(678,70428378623756191166537896),(679,1052319159613524495113140903944),(680,139653681111143),(682,14831509529),(686,76775977055519084754739326),(695,463921342912471065),(698,69520097636390697001517108),(699,13208400238713586335751),(700,8671001150021986320552),(702,4694472941361648809471281647366187101154492420),(704,591806673925196236353848246467),(717,484581366390693529288085974225971576963078),(733,8539926922006708707957230795456562),(736,1630363545428901930),(737,127008962658482),(739,1116993324109840424),(753,71636714043979869497786549),(754,13134563722822712467501),(770,115461049885353759655018614),(771,13355992207351039672399),(773,2555858464789129534723152861593606),(780,1153061707843354799),(781,139654017663206),(782,71636972352453842398707867),(784,1144045712696787135),(802,15938536383718563266610),(810,1837532976108961844),(829,3948071661664387588137),(834,8744806155560083431613),(843,210015244632126),(844,1720514707846971446),(855,14351864145614343290884),(856,9408897950512796254391),(857,14499438098204019703812),(858,14499483139698522718212),(859,14647012050793696116740),(860,14794586003383372529668),(862,15089787958356128956422),(863,1612358492768501863),(864,3481929),(865,28522119216),(866,23690281008),(867,3547457),(868,572013784303386662),(869,531481935332540438),(870,70617346839812239549382034747006517254),(871,14315015698961427202052),(872,1582216129875072045039775274549252),(873,15385116046008651669554),(874,126034132481866612198375459),(875,14942204997467551956996),(876,14351918195407746891782),(877,1071985916682657955),(878,8707903660214080536745),(879,193134968324319696343904960528),(880,15384854799842707587108),(881,129207985914034),(882,128452316207534540113420324),(883,572022027821948969),(885,3186967),(886,140753327784139),(889,3449113),(891,3514649),(892,3547417),(895,71637452026332808362762393),(896,1891572321937342534),(897,15643388478539210440754),(898,15237560108917600305202),(899,15532708014096953131058),(900,188031925125204),(902,3285287),(906,3449129),(907,153941828894725),(909,3547433),(910,7969822186295729070103),(911,3219755),(914,15790962431128886853682),(915,3514711),(916,3514715),(917,2974011),(919,25636626487),(920,3449141),(922,5608332646754361425925),(923,3547445),(924,2924855),(926,3449143),(929,3547447),(931,3383611),(932,3416379),(936,3383643),(940,1044962122311295142),(942,197370256605206),(943,3416411),(946,3449161),(947,1017930627868541111),(948,3514697),(951,3219787),(954,15385134061507276718130),(955,16644489335),(956,140752857817269),(957,3137639),(959,6678523088336269287572),(960,3449173),(961,7859128224800700661913),(962,27808430067875769167003668),(963,102266259726501),(964,34088887443481),(966,25703661590),(968,842272647530381458),(970,15436529783),(971,1144040761403809846),(973,139653278580821),(974,616564568016079713134650548277),(979,15906660549),(980,1144031417501761662),(983,14228807843),(984,3449189),(985,1153058409375244441),(986,8449599694789078966420),(987,11437512782895303286806),(988,3023207),(990,3449191),(991,69822679760921),(993,3383659),(994,3416427),(995,3481963),(997,136354811633810),(998,102266125508775),(1002,3023201),(1003,11437801045707048001543),(1006,125356406562981),(1007,13208440772759499882534),(1008,1612358492500041798),(1009,1031441426213814467),(1010,1153058408100192409),(1011,1148521271623344298),(1012,35665599345142918407389222),(1013,468430992672342038),(1014,98967523492005),(1015,1441184869328953369),(1016,1071985919098699949),(1017,11806186455591039664169),(1018,3137628),(1019,1387164214527172649),(1025,126455112343653),(1026,71335294362929935181734050),(1027,9408681751889541669027),(1028,1148547113099509926),(1029,995399983804268701),(1030,68915560935102388437794964),(1032,567611260921506704322491952642260211908612),(1034,130307900022971),(1036,12685025454),(1038,591805464999363104327379255458),(1040,7969822187946138304648),(1042,1062978718233223331),(1044,13826089157),(1046,24698019944),(1047,7919542342),(1048,9187518980837935972488),(1050,89464348029144242225225766),(1052,855784546461073431),(1053,1878056576125411396),(1054,616563056490145067590038601885),(1056,1121527164602982598),(1058,230483559213706694003635210057541111740484287706742788),(1060,11585127268431583174682),(1062,11437260579666835947545),(1064,124259109609619),(1066,972894631594852509),(1068,767592343199653063989620260905),(1070,1153061708111863998),(1072,100066833662009),(1074,1376393),(1076,68915708522567426532245652),(1078,1531274456545533971),(1080,8634031092433557930138),(1082,7859159751647963676825),(1086,8781713157805590405283),(1088,24025849959),(1090,8670987650768714547362),(1092,23220150301),(1094,15385134061506269716515),(1096,172883715475782063009688546998717624926212),(1098,15532708014095946129443),(1154,136354878750825),(1155,6789217068525546659988),(1156,1071985919501590726),(1157,3481969),(1158,1040457421293019305),(1159,14462598659850004201478),(1160,1582191371073917402547305542893572),(1161,2801767),(1162,572017632795385911),(1163,8560329690579088072873),(1164,15906726044),(1165,495453140528414790),(1166,140204444598462),(1167,3383607),(1169,210015244697710),(1170,8523669605),(1171,1612347497383387177),(1172,22952861814),(1173,11363716796102272720937),(1174,14832804012),(1175,9187523500381287293080),(1176,129208120131762),(1177,492786358887062943502997747491979839717380),(1178,76774611784754908965339189),(1179,767558491468922935149192429609),(1180,878300893853974677),(1181,1396185707164614681),(1182,3481957),(1183,1062975421309026341),(1184,77077692010589831262847148),(1185,3501638966577106013963541118662224467732856836),(1186,3481959),(1187,2941239),(1188,255039224581488759049312927748),(1189,125908175700131),(1190,17181548747),(1191,37178527700772353871355945),(1192,8560329705973794463902),(1193,13355992209000575574090),(1194,22952271951),(1195,13355992209000575574058),(1196,1071985917487964323),(1197,1148549312122773662),(1198,8523333654),(1199,959382179283705925),(1200,3449175),(1201,13134604255219493412900),(1202,130307430326466),(1203,193141617527008043445176549380),(1204,572017632997081191),(1205,1121496924677259414),(1206,22952075343),(1207,3137879),(1208,140753260814524),(1209,1044962122512498852),(1210,1153058409308528856),(1211,2695465),(1212,572024230805094492),(1213,3383679),(1214,481940689425702953),(1215,1121523865061073065),(1216,129757137559733),(1217,3416405),(1218,1040457421158785193),(1219,876647),(1220,1607848844820389956),(1221,1396149973036736537),(1222,11437553313642615029798),(1223,93090424309049696622772249),(1225,15906676892),(1226,8117540287063797637315),(1227,11400637341586013569074),(1228,3481897),(1229,1121500773102297238),(1230,15302197353),(1231,69218973125759544814043284),(1232,1026913084218613784),(1233,1612349146718330978),(1234,104466155479194),(1235,69520023853916902279889046),(1236,210015244697659),(1237,1333122667058069529),(1238,1148531167496462499),(1239,130307833233565),(1240,1071984270166769859),(1241,122607761547410),(1242,140753260478620),(1243,3416421),(1244,210015244730423),(1245,3416373),(1246,97024783553267580026011707),(1247,1153058408301519029),(1248,50583239565337),(1249,25636626539),(1251,572024230805037148),(1252,1153061707843354831),(1253,210015244730430),(1254,70126220762173494508462216),(1255,1148521271623344282),(1256,8781695141208057634985),(1257,124258908299445),(1258,3375136),(1259,572024230805094470),(1260,3137568),(1261,572024230804701216),(1262,69827176153120),(1263,569483248557709473859642834972),(1264,108203214782563847118823494),(1265,103669742715787666243502102),(1266,108203214782563847118823462),(1267,7382851687),(1268,1121523865061089461),(1269,14094366416893698367610),(1270,22817710085),(1271,2892117),(1272,22952271942),(1273,571987942693027878),(1274,71939794188723605458084010),(1275,454917442394038313),(1276,856686849345624487141763497988),(1277,2531360),(1278,553973544183447574),(1279,25703661638),(1280,35062686146509022262108228),(1281,15302484165),(1282,1153058408301502617),(1283,8560081976655388672039),(1284,127243279892103603696345124),(1285,14094366416893698367606),(1286,3407964),(1287,202317522337833),(1288,63777849122836),(1289,1441184320042999840),(1290,572024230804766782),(1291,210018935758907),(1292,11437512784544503603222),(1293,3383639),(1294,4353954069535468863508),(1295,69827176489022),(1296,1603338098971156521),(1297,23623016480),(1298,60480119693410),(1299,636371306339849827826594889924),(1300,140204444582108),(1301,195720049893381),(1302,13691756725),(1303,70126220825230486764150952),(1304,255037108223340089959562477572),(1305,125355802558629),(1306,4686004479958375161897),(1307,2883609),(1308,1441184870067265577),(1309,13208440772759567261734),(1310,32439284211732),(1311,56628540153881),(1312,64079857665652720126951576),(1313,24696913961),(1314,1071983718196240547),(1315,1121499673590669476),(1316,7221300421399992323733371733966868),(1317,1603340297994412073),(1318,1153058409375244457),(1319,8523825255),(1320,102816485245076),(1321,15839494205),(1322,210015244697707),(1323,131405465313438),(1324,75264192600692998406480008),(1325,574474002033287802400930152614),(1326,22012551236),(1327,1076488969238724799),(1328,1153061708111470767),(1329,22951682073),(1330,8338775100863282495644),(1331,6778331161),(1332,6913040469),(1333,10920940896786378440712),(1334,1153038615817199803),(1335,93091014622876103306715156),(1336,9150575969589102051476),(1337,4501537042519411966002),(1338,2810167),(1339,1040457422098325685),(1340,1071986469458731210),(1341,166077070952687695614522388918000110583812),(1342,9445854488505645203624),(1343,3137895),(1344,3137847),(1345,2576168112700718018210119968768038),(1346,4686022464666782285862),(1347,108202919607636519910039593),(1348,35667591805199002915881010),(1349,23623073817),(1350,1720444884563640379),(1351,28253675588),(1352,1441185968840581145),(1353,72241988714110318246510746),(1354,614082641722238621718240624804),(1355,11438017255881013657702),(1356,140754602672239),(1357,911220592425490493482633461808),(1358,190225914478684),(1359,13208364209366677110839),(1360,136354877759592),(1361,1053968768722395188),(1362,57181517684774),(1363,65289853400927223680278664),(1364,1144050652982132758),(1365,564564737845581523619895107668),(1366,3137905),(1367,25703596136),(1368,572024230805094504),(1369,93696289450634738238152742),(1370,2892119),(1371,23019094048),(1372,6174466073),(1373,4686022498755334176816),(1374,1603345245931348036),(1375,3514721),(1376,25703391264),(1377,210563859546153),(1378,1148554809681158360),(1379,69826908086376),(1380,9187550532427633672358),(1381,828762948696850495),(1382,180326685646918),(1383,1616862093402620014),(1384,28522168424),(1385,4686022498754931515454),(1386,69827176341559),(1387,3023169),(1388,8523276313),(1389,38387748699820661211217982),(1390,9371981916322646179892),(1391,7859159753297432559763),(1392,1153061708111864030),(1393,100066832883765),(1394,8412553066109567713317),(1395,140204444598494),(1396,18278994567686642384343756923239546921),(1397,195728371417093),(1398,6912548889),(1399,7822369847941442863256),(1400,9445854483556769161385),(1401,122609707712663),(1402,128658296316003),(1403,125358554120309),(1404,102266796671027),(1405,24697970798),(1406,15533302549727348244533),(1407,8707908163813707686051),(1408,93696104717478324525744166),(1409,11437512782895303286822),(1410,93701123002053386583736446),(1411,1153058408301404313),(1412,1062978718233108643),(1413,8707908163813707899058),(1414,112712626946228),(1415,1053941275764211764),(1416,1040435979809480854),(1417,15436079223),(1418,17047142519),(1419,69827176398910),(1420,202317522313257),(1421,75264192600716638376313001),(1422,1612358492500041766),(1423,1071985919300100266),(1424,1153058409173942441),(1425,2883745),(1426,1058450378654703779),(1427,210015244607591),(1428,13208364209916567019555),(1429,954846689523851287),(1430,193529482772582),(1431,129206912049330),(1432,93696104703966975552266287),(1433,1026937270186041428),(1434,1148544913472184495),(1435,107212988154007),(1436,8412706208291128705172),(1437,1067481766225600674),(1438,8781713157805590569165),(1439,1058450378587521197),(1440,1004406083547447455),(1441,8154316667875466035357),(1442,1071985919501574349),(1443,23690330160),(1444,4686004478308906418217),(1445,1441185969645985817),(1446,8523251548799699968169),(1447,210015244214327),(1448,1121522215793655977),(1449,188021186420761),(1450,616565172442550946446215389352),(1451,1042376948876148752476702941220),(1452,180326819504153),(1453,14094150241908870299766),(1455,1630370142498906186),(1456,1022439721631121555),(1457,14094348402495188885626),(1458,1657417032050475032),(1459,122607761555607),(1460,1071985919098437788),(1461,13208332681418425950249),(1462,8449626716386507391132),(1463,22952271894),(1464,93696104730990772742447142),(1465,3514471),(1466,1720477324451766390),(1467,8560118007102010851464),(1468,2883669),(1469,186923755413581),(1470,2883601),(1471,63778453160021),(1472,7785455701),(1473,1121513418358202515),(1474,115759148765143262889959477),(1475,4686004483256507392055),(1476,1153058408033091736),(1477,3407957),(1478,1153058409375260825),(1479,8376907545459164319644072468856836),(1480,13134604254669602922537),(1481,139652204781652),(1482,3514460),(1483,572024230804947006),(1484,2810185),(1485,1720475121737449531),(1486,175925887311897),(1487,139650460467263),(1488,2883805),(1489,463903750927867945),(1490,2809948),(1491,7919599686),(1492,1067454278904684692),(1493,2941031),(1494,104580791318338383175958620),(1495,24696889385),(1496,1044962122311155878),(1497,11437553347177786826774),(1498,15680214403342544511017),(1499,28522094633),(1500,25703522345),(1501,24696963113),(1502,210565000421417),(1503,11437553315291949621270),(1504,1441185969578876969),(1505,1441221703706779689),(1506,1441185969645985833),(1507,60480321028199),(1508,121510263619773),(1509,140753260839141),(1510,1044962122511458341),(1511,23623016525),(1512,69786640224335381848774259066278035460),(1513,70126147164355531113824418),(1514,136355146358895),(1515,2883661),(1516,1067478467288015010),(1517,140753260740789),(1518,1261038683667218440),(1519,860289794953273506),(1520,11437512784544503603238),(1521,71637525808823097907388597),(1522,115759148512910894814347306),(1523,851279296895164578),(1524,571996610686721521227194974366),(1525,13134550210372348321833),(1526,1477237856945905689),(1527,1144042958414012440),(1528,71939794188730202729169068),(1529,756688303973269527),(1530,188024407646239),(1532,1053967665653997668),(1533,126035018231867608928903218),(1534,302093037177424473629816930340),(1535,71335072983978957992378532),(1536,71335183677961896317067420),(1537,129208187396260),(1538,14499595759925105573892),(1539,17180631101),(1540,1144042960293060660),(1541,1035926878865449012),(1542,1053941275630002228),(1543,77380439906764760778489880),(1544,129206844825763),(1545,8449599696438547857603),(1546,1630367393921196109),(1547,22952198151),(1548,1067477920552427668),(1549,72241877939066984071479432),(1550,188579465461830),(1551,421987689486400667432672422205757543866421),(1552,15532680984801600880676),(1553,6936804533563037032601),(1554,140753327579309),(1555,3514400),(1556,129207985995964),(1557,22012559367),(1558,8117526774614708166811),(1559,98966449619093),(1560,71335294344902343740719266),(1561,12101532525202183102489),(1562,633902376736029476273035395222),(1563,129206710657187),(1564,129206710624419),(1565,2883613),(1566,1441185969578876953),(1567,1441221703706779673),(1568,136355147186275),(1569,202317522337809),(1570,202318663188583),(1571,1657385142991560745),(1572,71335294344902343338033317),(1573,1058449279075770522),(1574,3137621),(1575,8117486226273935401108),(1576,572022027821948953),(1577,1117020816062308520),(1578,22952198211),(1579,7859159754946901352601),(1580,17780432595306561345418996226648489988),(1581,60480119300121),(1582,918832191458476187),(1583,64878165934148),(1584,1153021022355955860),(1585,6980075568),(1586,1663175),(1587,2892097),(1588,93091568025196665124495396),(1589,9445786933411186163892),(1590,1441185969646010415),(1591,302093037177397447083378114610),(1592,8523825231),(1593,3137883),(1594,1121523315305259177),(1595,8744675526429528965284),(1596,9187437914944326279304),(1597,8560320698775009517732),(1598,1044961019980849315),(1599,93696104703966975552249878),(1600,918837140670292132),(1601,1121500773102297254),(1602,1396185707164540963),(1603,9408879925118163730598),(1604,1031441426817654948),(1605,302093037177424473629817077810),(1606,17780006657277244793562698656725909508),(1607,4624948992938567546805386831249571),(1608,140752858087611),(1609,3023205),(1610,495454789661270057),(1611,8707903660214080413865),(1612,75264118597542821405933727),(1613,70729171052474814881349786),(1614,71334740884030589123387548),(1615,11474424317880851775538),(1616,104466155479210),(1617,2089263990565602016948735816286212),(1618,188573224058888),(1619,13691756731),(1620,3837386691973973590038),(1621,7859159753297432559769),(1622,8707894644217726066852),(1623,8117540287063797440665),(1624,57181517660198),(1625,75264155644162703145492659),(1626,20871307289),(1627,279253966913945625),(1628,959373384130732181),(1629,65288783480752204265234568),(1630,27717001295),(1631,2695489),(1632,574473093789347045242760929416),(1633,15167840403),(1634,1004406083547381919),(1635,71032841529079698275426491),(1636,16783227622449898147299546207893897220),(1637,28253798470),(1638,7859263338287885222045),(1639,2474746160557239751383100902752281),(1640,843868),(1641,162730472669209),(1642,8781690636507576549542),(1643,16040845470),(1644,69219120713224584049213597),(1645,8449455562006669320340),(1646,1585366035082215476),(1647,982954919004746136508650536964),(1648,125359560949957),(1649,13245334269154263154750),(1650,1040457421158686884),(1652,5050909321196418182810300444950690),(1653,1121523315305283753),(1654,616563056194970140812250390664),(1655,1153058409308528824),(1656,1153061707843092655),(1657,170427993727007),(1658,131407344877791),(1659,1144045709810909342),(1660,1026915284316119205),(1661,28186574889),(1662,126459138834524),(1663,8670825501388973662362),(1664,93091568025198314727579668),(1665,589330490434425815846331203746),(1666,28522119209),(1667,628937619888421289115670511672),(1668,175926021529625),(1669,126458065027156),(1670,1121499673456353443),(1671,70730646976620254123032614),(1672,140753327792309),(1673,8670992119180412764308),(1674,1116994974384324668),(1675,8744675525879773077668),(1676,287220829678273770093497679908),(1677,8523224525002509721750),(1678,71939794188730202393526444),(1679,696361),(1680,636376444421967965014077939862),(1681,1148549312122437783),(1682,1031425481885638804),(1683,1148544913472151727),(1684,71637267518373420261195924),(1685,1148547112495603902),(1686,8560118008201522495624),(1687,1040432131384615062),(1688,1040435979809628329),(1689,1076489519061254295),(1690,6715425574332261900342),(1691,186922681409561),(1692,8634080632029593223327),(1693,636372817165024375201051394201),(1694,860287595661549730),(1695,1071983720276500646),(1696,6936804533563641110676),(1697,1040457420152053829),(1698,71939609694265668242096290),(1699,8523579447),(1700,1148547113099706558),(1701,75264081852675110420553876),(1702,842270998262964375),(1703,13208895679753043632186),(1704,17047535735),(1705,128658297356387),(1706,139653682086014),(1707,127007687327907),(1708,140201558532283),(1709,16644882551),(1710,1053968770869780564),(1711,96722551909212737309032510),(1712,108203214769053048236335151),(1713,128658296963124),(1714,1148531167496429731),(1715,11806735954675472252982),(1716,126456052047991),(1717,1062978719843868847),(1718,1058450378587398298),(1719,127007821545635),(1720,17047683191),(1721,136354744402037),(1722,136351656124469),(1723,6936791021115222990996),(1724,13826056389),(1725,828762948898160788),(1726,11585104751532957933594),(1727,777501304935034430072732221466),(1728,1035930177400332346),(1729,14228742341),(1730,8781650092016168157382),(1731,918837140468826260),(1732,1720501510016548926),(1733,8781704146756165746787),(1734,855786745685713044),(1735,824258248618221716),(1736,1153061707239121071),(1737,9371792766241902772287),(1738,824258248953856148),(1739,995395035397914781),(1740,9371981933914832404542),(1741,9371900851531702845532),(1742,8670987643621016510623),(1743,113262516879511),(1744,8707921672961711890605),(1745,124258908332215),(1746,128658296529007),(1747,1445725307294040123),(1748,1026922978145501247),(1749,12655015938598263078962),(1750,8228198220861722239142),(1751,76775607935975732257636522),(1752,136354744139893),(1753,6936804533563976687785),(1754,139654017630367),(1755,1062978719843958959),(1756,106663500767381),(1757,69953016857548817181045802082706259972),(1758,136351656140851),(1759,125355600674865),(1760,13577830551331630022756),(1761,954863182198333499),(1762,614073272251925641221450678420),(1763,1540359725622575159),(1764,1540357526599286839),(1765,846777347407683748),(1766,8117540287063797244057),(1767,1035930177400258623),(1768,106663500800151),(1769,579412160077754590009158959210),(1770,927842140230459543),(1771,616558219569349973360910762130),(1772,1035927976698961979),(1773,75264044932164816890822804),(1774,8486529211181747109940),(1775,96720780994753460317937718),(1776,1144039657127600228),(1777,8523251547150365376687),(1778,628945781982616828904289714378),(1779,531481937547132950),(1780,115461049885351560631763062),(1781,127007821619363),(1782,1040455773703495846),(1783,572022031043592240),(1784,69288118905933696513152384216948932614),(1785,14094366441079263150198),(1786,4746544415961871345615052699271206),(1787,139654621216831),(1788,14094366414690984083574),(1789,1058456975657246874),(1790,7822230227551531991077),(1791,1720503715952058490),(1792,7139601322102804379858830155104260),(1793,1053968768722288692),(1794,70730573117615506600083540),(1795,76775423657685629755785342),(1796,8707921672961711906989),(1797,77078208555454890702725301),(1798,846779546229661850),(1799,11438098344863561375785),(1800,139650191056955),(1801,125909316329618),(1802,633900564232649177776710656053),(1803,9150575969590041936053),(1804,927846539149631651),(1805,14094348400292474601590),(1806,873798943896707223),(1807,846779545894019226),(1808,828762948696850455),(1809,129757137698997),(1810,175926021652497),(1811,140752253976757),(1812,1810535),(1813,93700901641123952313409595),(1814,14094150240809358639156),(1815,107598678058758090038616109),(1816,564530883937658145445458984988),(1817,257522057164172482776452735012),(1819,71032730672951778725888163),(1821,15385134057108626251850),(1822,126456052408487),(1823,59152755438073712723862309417735290886),(1824,250089580155203019694128889862),(1826,1153061708312797359),(1827,188031925256292),(1828,7969853728537095381128),(1829,3800470670434516787241),(1830,131407344877727),(1831,1035953270701187124),(1832,107598678058756990325989453),(1833,102766516906484831129141302),(1835,1053967671895752861),(1836,1031424932129874068),(1837,128653061865505),(1838,767593552125670840301001302066),(1839,125907236135075),(1840,126941712344346214680379418),(1841,8449455562006669369497),(1842,15495814495159382876186),(1843,841854844054084406161070129189),(1844,76775497467201913567527070),(1846,128658297225300),(1847,13577830557932592152628),(1848,126459139391593),(1849,116558635663509),(1850,112162870960284),(1851,1153058409375260853),(1852,819738699293483032),(1854,4686022467965585629209),(1855,8707921672961711882405),(1856,1058473471150555322),(1857,9445854489604418863287),(1858,98966247514167),(1859,1031427681043259561),(1860,9371981942717301112924),(1861,1067481769849741484),(1862,11437936188886683910203),(1863,1540357528612962406),(1864,118478825963314075041660934),(1865,23623073823),(1866,3136216739298148761629),(1867,11585104749883287658522),(1868,878304194133917875),(1870,1053958868487168084),(1871,1153058409173819545),(1873,1544768760739962905),(1874,196819964190818),(1875,1144044605936582756),(1876,3959873561),(1878,25703735318),(1879,11806726938674084610089),(1880,3448935),(1881,1148554809949520053),(1882,9187541524128665608361),(1883,4649863281695255879393285746837519692996935686),(1884,115461086585174478713471094),(1885,616563659809334222686961025174),(1886,9187320822454331687062),(1887,1891581670403719272),(1888,2883615),(1889,855786745887121574),(1890,1441182670775509024),(1891,15533180894256984653874),(1893,9187509997278986649769),(1894,4058752127208773836841),(1895,58830784749609),(1896,9187334333254019047571),(1897,8707908163811694452905),(1899,72241877939066984071413896),(1900,1026924630970269861),(1901,98967321255991),(1902,13577839558530884747365),(1903,1053934681982845029),(1904,193529751208042),(1905,1153058409173934249),(1906,15436415081),(1909,13577641400147280461882),(1910,93700163555178870666461243),(1912,1121522215793533081),(1913,1044961022799544493),(1914,15200639567282485764132),(1916,8671001150021382283420),(1917,70126147164355532120555688),(1918,1067478468093321378),(1919,13355992209000575590442),(1920,1121499123834806441),(1921,1044962122311262374),(1922,1044962122311262411),(1923,8560329705973794521246),(1924,9187518984687434784937),(1925,314473646569911864158688002086),(1926,1053958869560975444),(1927,76775423666717570975252678),(1928,1026920782679015475),(1929,1144042963514286180),(1930,93700163555185471024562238),(1931,93091014622876103306788884),(1932,1044962122311393487),(1933,70729318639943150436868250),(1934,5152311451789907329214400867582106),(1935,4686022498751642771478),(1936,954846690664939561),(1937,1026937274548551764),(1939,102265856532538),(1941,231454110310425),(1942,1153058408100077721),(1943,1071985919232876714),(1944,60480119693360),(1945,2809888),(1946,69826908110952),(1947,972894631594565790),(1948,202325575925862),(1949,125908175741091),(1950,756688304107593752),(1951,1148547112495407279),(1952,7010587004609114628248),(1953,70126220762173494374244488),(1954,127007687368867),(1955,1153061707843035311),(1956,127007687401635),(1957,8781695141208124932262),(1958,125354526933025),(1959,24696963173),(1960,1441185969646010397),(1961,1661861251808419881),(1962,127008828022930),(1963,16644866153),(1964,1153042465181704379),(1965,193141617527021554244058660868),(1966,8560320698775479353500),(1967,6789158511833712345236),(1969,14094319715),(1970,9408686257138100986029),(1971,136351657132089),(1972,11806943120258331607100),(1973,7464798275366347158576647630798852),(1974,35665599340639318780018726),(1975,23958716464),(1976,819747501359194152),(1978,534977051501762795910669878080344730681348),(1979,13135108703458003951674),(1980,136354743361605),(1981,188024407646227),(1982,465525885602408200114087902854494990417924),(1983,1071983720276615337),(1984,1053937981793280162),(1985,571997215297214292179675316372),(1986,128452427086181558586368041),(1987,819750801170038951),(1988,792351145240279766631367622715),(1989,13577839558530884763750),(1992,1153058409308135593),(1993,15532680960609257693220),(1994,1153061707239088311),(1995,8707908163813707784365),(1996,136349642858551),(1997,1144039663905783877),(1998,139652204839005),(1999,3022940),(2000,753705),(2001,139652205183102),(2002,23690395670),(2003,7919599638),(2005,1144016572148547710),(2006,130306960687260),(2007,909835989534924979),(2008,121510263562396),(2009,14966964375),(2010,9187437916045448650905),(2011,8523224525002509721623),(2013,9187519004478375608489),(2014,9187537021625664159913),(2015,1153058409308160169),(2016,1153043014937452725),(2017,125358553464925),(2018,16644735069),(2019,616548850025254520719605416084),(2020,5704704025),(2021,14130777950053544157206),(2022,8781713157805590544583),(2023,1540356427087642679),(2024,210015244697703),(2025,1720514711068786742),(2027,69219342060632772667801748),(2028,1058467421688979645),(2029,8671001160467279749284),(2030,1121522215793647785),(2031,8154348193072454975652),(2032,616564265785084220624243851426),(2033,1067481769849888980),(2034,1071985919098577069),(2037,103669742715787666444828694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2114708 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138e28482cd09c5 0x2b640bf8659117a 0x17ec45146bb9132 0x270469a834d169a) (w 0x248c01383a30762 0x233a3b6cc4d0cb2 0x227c55c817f09c6 0x366c35d876d1726)) (q (w 0x1aac03f84ed07de 0x23c21f7caf10d06 0x1aac64844e396fe 0x2204073875c8edb) (w 0x228447988d10862 0x23a23aec79511e2 0x16bc668877380a6 0x16c451684f919fa))) (q (q (w 0x362243cc4ed0b5e 0x2e7c74484d112de 0x3fc4d9816d0d4e 0x136c114811101b6) (w 0x52c27d83050596 0x34344da814f107a 0x2f6c10e84ed10f2 0x16c403f83530cc6)) (q (w 0x138a114c5af0f2a 0x9f2271c8f10c9e 0x115c6f7895713f2 0x120435b87210ee2) (w 0x13942708c430132 0x1ff43af87c51216 0x15dc34881910ff2 0x2c742fd87e10e0e)))) (q (q (q (w 0x843de86750cae 0x26628984130836 0x33420c8c9171a35 0x1fc7d5427d89de) (w 0x1e403d83d08837 0xd5406681148aef 0x1694109472189b2 0x54426247718556)) (q (w 0xef467f47e18196 0x245e5c289b8907b 0x17642ef847308bd 0x176424685dc88e7) (w 0x327c5b849218c8e 0xb1c1c0496f8576 0x288439c89369323 0x104435a47398566))) (q (q (w 0xcc439c44118d66 0x34e03c80d28e73 0x26ce2cb85fd0c4d 0x163c5d88d791df5) (w 0xdc5e949c59e06 0xb5421080709443 0x149c61b86e317a6 0x2d360e18c0295e3)) (q (w 0x3a9c2b04b5d8f52 0x1b8c16a80710842 0x149c2dc8b5d186e 0x20a44124b5d91ee) (w 0x94c29385611242 0x2d7457887a91d4e 0x2bc616c85b911ee 0x1fb4414848d163d))))) (q (q (q (q (w 0x178460185611cfe 0x12342ec4b5d8a4e 0x39fc3f68b7f9052 0x2fde29385610ac6) (w 0x1ea45a682d916b9 0x14e42dc8ea68f53 0x2d7627d84c4969b 0x31602f8071018a)) (q (w 0x108c21081cb0386 0x149c5a685610ac6 0xb645fb47a98f52 0x14e42dc8ea70f52) (w 0x2d362ab84c88f53 0x2fde00a85311761 0x339e247816f0071 0x2b6a16ac2d500e1))) (q (q (w 0x1d3a56dc6310c6a 0xd942758cfd8e52 0x1a4a67fc6370c66 0xe1447783ab17ca) (w 0x375c11a85f10c1a 0x17742eb80110592 0x18c43198c311cfe 0x14b402e805b0c6e)) (q (w 0x2f962f3807f11b6 0x34bc1e68b2302e5 0xd546834b2383a6 0x2c8c180832d0692) (w 0x1c427f80a90146 0xe46ce864b0f5e 0xd8c11a8b690c22 0x33fc3a48abf0236)))) (q (q (q (w 0x26a41d587f90ffe 0x1a34355838511de 0x11c422d8459129a 0x1fc46d8be5089a) (w 0x18dc318863315ee 0x179c296805d00b6 0x76c1978f0a8147 0x23047de8bb1119e)) (q (w 0x2f9434681a70fda 0x107c23b88ef0bba 0x17c4308860d08de 0x16ac5a285610ac6) (w 0x18c431985e70146 0x2892051c52d0c6e 0x29fc49146118c6a 0x2c8e31a86311346))) (q (q (w 0x30c25a2cbab16d5 0x36625b5c015080a 0xe25f2c8ef0756 0x34743098e0b1da2) (w 0x28a4355847114c2 0x14cc29a807117ca 0x1fc46d80a300ba 0x1ebc6184a298bce)) (q (w 0x179c02e86ab129a 0x193446d80a317ca 0x28a6514807f058a 0x23a431a84311c95) (w 0x233c03f88db0146 0x21e43444a619452 0x21e63558687149a 0x1ff4485859d1889)))))) (q (q (q (q (q (w 0x22c443c88ef16c6 0x18cc03f8a2914c2 0x21e62f380a311d2 0x1aac477859d0115) (w 0x16c42b08bcb0816 0x2aea045c5270bce 0x18c431982ab0bf6 0x11dc2bc45a18b42)) (q (w 0x28a62f38687129a 0x28a435585a111dd 0x21e457b808b1162 0x3d6a045c0a311d2) (w 0x14142868bd709e6 0x28e411887f10a6 0x16862fd859d1645 0x21e635588ef11d2))) (q (q (w 0x18bc31386010145 0x1ff43ff890b157e 0x168c03f88db1352 0x23bc31888e715ee) (w 0xfbc62440a38d56 0x329c2b0868d1b06 0x3a0460185e100fe 0x21e4051852d0b56)) (q (w 0x1fb42ec40a38116 0x9d47ed8bfe90f3 0x25c4343815100be 0x3a32530c5270bc2) (w 0x227c68487570e7a 0xd4c1aa8dc31162 0x53c6cb8305058a 0x19bc16282289647)))) (q (q (q (w 0x53c1a982ff149a 0x2bdc5168bdb136a 0x8a6051808b14c2 0x1f4c44f87151355) (w 0x22c44348a4306aa 0x17a42d1814f0452 0x1a244738bdb136a 0x22c5308af7145a)) (q (w 0x26d459181ad0146 0x1fc5168bdb11b6 0x22c0518a6115ee 0x30c41fc80708117) (w 0xfa051c2c70596 0x82c17e422989b6 0x26ae0458e6c8417 0x23bc276876d11b5))) (q (q (w 0x18dc3df8ab91d52 0x1a9c67a86a48edb 0x23b2591c6ab0f7f 0x2ef44e149ab9356) (w 0x23ac3188a54977b 0x16fa5f2c8ed0116 0x168c32a86bd047a 0x31c4286817b0c4e)) (q (w 0x18cc16c807f11b6 0x17d443f88530c6a 0x1f14476808b11d6 0x2afc3fe890b0ff2) (w 0x233a32acbe50ffe 0x16a4458890d061a 0x10ac2c7862703b6 0x23ac2fa8631099a))))) (q (q (q (q (w 0x258439e88ed0116 0x2f943fe890b0ff6 0x195457b85251182 0x2c6445846559356) (w 0x19542d585af11ce 0x17d45f287fd1216 0x26ac476808b11d6 0x14142798e008cab)) (q (w 0x1af6411887f10a6 0x254c4ab84530472 0x1f643e28abf182a 0x19ec3198b190fa2) (w 0x22c457b807f11b6 0x26ac2d588e70b5e 0x23b404588eb0b2a 0x2f9675488ce90ff))) (q (q (w 0xe2411c81b904c9 0x1f6c55f8bd70d7a 0x21fc2fb862f0fb2 0x1fc15588db0cf6) (w 0x16bc4738af71162 0x22c47585950b56 0x1eca43fc9ab11da 0x195447788ed0d56)) (q (w 0x27a45f24bff90fe 0x23b45ff889f09b6 0x1fc46d4bff90fe 0x27125ffc8ed17fe) (w 0x370c3f48c4583b6 0x2bdc2928631119e 0x3a0c46083871356 0x21fc33582090556)))) (q (q (q (w 0x195447788ed0d56 0x2f9444f4cf597fe 0x33d44588e9f1dc6 0x2ffc3558af711b6) (w 0x2f96476865511de 0x3b8c44f876d119d 0x23bc47686ab1d3e 0x1db65ff8af70caa)) (q (w 0x35e267ac7af00dd 0x2f4c7f081d10872 0x34e42804d078a4a 0x33d46838f951e32) (w 0x21fc0458be50eda 0x1aac4d58af70a4a 0x19544778bff11da 0x195621582a48117))) (q (q (w 0x112a3b6c5ed1f2d 0x2f6c4b8800502a2 0x1b42002c7790bc2 0x8f411c845302aa) (w 0x16fc2de8c151e0e 0x18cc2f886170b12 0x30c181444b8c6a 0x107c03840c38596)) (q (w 0x21fe7ef868c8da3 0x2fc4d5c34705fd 0x26ae06489aa97cb 0x1a2c4c9855b1b2d) (w 0x18cc499455b8d12 0x8e42df49338c6a 0x1c25ffc6350c66 0x1a2260ac2c90596))))))) (q (q (q (q (q (q (w 0x298a5e4c6871792 0x343607389e393c6 0x3e9a68ec5b11499 0x264c06d868709da) (w 0x156c3d7839f134e 0x18c473b854d13a6 0x23f22adc2c50692 0x365e3558d3584fa)) (q (w 0x35522adc08b0ab6 0x7347718c030d56 0x106a2adc55b0b62 0x355603f8e071d3e) (w 0x297c57381710a01 0x366e591809d1b33 0x156c6cb80051aaa 0x140a2adc07f0116))) (q (q (w 0x3444ba45038f5e 0x308a068c55b0b56 0x73464b89930d02 0x347c45d4d558a4a) (w 0x106c1aa8d551b2f 0x156c04580d10d56 0x39dc3558d9681a3 0xb142d585251636)) (q (w 0x346045855b01a2 0x106e73f8f051051 0x2a5a2adc5f11081 0x2584266873d0862) (w 0x1a3c5cf89cb0ff6 0x34403f86310c66 0x365e19682289053 0x365c5428a371135)))) (q (q (q (w 0x14942d5858f03b6 0x2afc266842b1052 0x272c3fd87ff12c2 0x18dc3188633173e) (w 0x20a6068868f00fe 0x18c431989ff16b5 0x31f46aa8fe10856 0x34403f85ab0f66)) (q (w 0x3622414c82906aa 0x22c3198829189a 0x344347807f173e 0x1e363c686049053) (w 0x269c06d864d16d6 0x1bfc0e781c700e2 0x18c431982fd17ca 0x1c237fc54d058a))) (q (q (w 0x2f962b3841f0a06 0x28b42a682fb017e 0x16c437f839f1326 0x34441483490b56) (w 0x143c646ff80fe 0x36c0a48d4b0cc6 0x1bfc69289a71932 0x18c431985ab0b62)) (q (w 0x344162834900fe 0x2c2c03840d19052 0x3f1a079c0f31c26 0x3cc4cd811102c6) (w 0x396417f88650d02 0xd2463e8e77058a 0x158420f805e8293 0x264c03885290eda))))) (q (q (q (q (w 0x31f40a480c9017e 0x346414834901a2 0x20a406884db13d1 0x3e4054864c8293) (w 0x16c42a68c99134e 0x34402781490b56 0x3464148349058a 0x358407180df1945)) (q (w 0x38e2d48a3481bf 0x1e843af87c51265 0x7345bb41498a12 0x325c1198273083f) (w 0x1bfe2928353039a 0x2d122adc42b0ab5 0x35ba3b6c6350862 0x1e364e28d070346))) (q (q (w 0x1db446285250b56 0x22c32980d1060e 0x28a4530476d8412 0x16ac4628b0f1053) (w 0x82431a86ab171a 0x194c068876d117a 0x17c455d49338116 0x2f4c15583f71362)) (q (w 0x16ac4e281ff03a2 0x232c52788c50a4a 0x1db445e85a91266 0x34431886330412) (w 0x38b23b6c08b0ca6 0x2434166842b13fe 0x14942d886311636 0x24cc56a88bc9267)))) (q (q (q (w 0x232c3b688ab0c66 0x28a6045865301a2 0x22c32985a11189 0x3efc5e58d62946b) (w 0x28d2530c5b106ae 0x298435588cb1452 0x22c329876d1156 0x2b04348476d81a2)) (q (w 0x2b6445e89331816 0x18cc35588cb02fe 0x3443b688990c62 0x270a499c08b0ca6) (w 0x3f2445e4a299d5a 0x1db444c89331dc6 0x24ce045865301a2 0x34431a85ab1c05))) (q (q (w 0x270a51ac08b0ca6 0x34446388cb189a 0x22fa530c08b0ca6 0x13f410681330896) (w 0x163c6598bd308ee 0x1a2c34487c50a4a 0x2c8c67886a51622 0x14241d183850f42)) (q (w 0xaac0bf8d090fde 0x133445e80db0856 0x211c3188a6309a2 0x1db444c881710e6) (w 0x19b446389331156 0x13bc51a86ab0cd6 0x22c32980d114c2 0x25843d18a8a8897)))))) (q (q (q (q (q (w 0x13bc3b688990896 0x1b1c045865301a2 0x112c3d58a8a8897 0x3443b6889909de) (w 0x288a225c08b0ca6 0x1aec45f44778f56 0x1fbc1d5838509de 0x5fc23b86c71a12)) (q (w 0x20a435588cb0556 0x226449988ab0896 0x34404586530eda 0x112e3fa89a881a3) (w 0x1ffc55f8fc30a09 0x2bdc03f8da9004e 0x11de045864f01a2 0x242c459899d1485))) (q (q (w 0x141427187a51f22 0x23dc3558fc319a2 0x34457b864f08ee 0x3eb434440d18116) (w 0xe8c5cb44778d16 0x7347d088b88d77 0x35cc7e286531192 0x2eea3b6c0d10116)) (q (w 0x288e28289338faa 0x28d606888b91f8a 0x2c040ed89290b25 0x18c448f8a1b1c1e) (w 0x34446b83350c6e 0x1f3c1c688b894c3 0x32452888e314c2 0x1db41cf80c30f96)))) (q (q (q (w 0x22e46b986531192 0x34451a85f10116 0xe943a98a909577 0xd7464088e314c2) (w 0x1f2c02d88d7114e 0x23243b6839f0186 0x22e41558d730ca6 0x28d42f880d10116)) (q (w 0x37c2b840c39576 0x1cf43de87b71652 0x18c419b8a8b0f46 0x218c419888f0c6a) (w 0x308a06fc0d11f8a 0x165406f433786a2 0x28e16480a281bf 0x30c19b8ab9114d))) (q (q (w 0x23247e2876d073e 0x34404588d70ca6 0x23fc40887a08187 0x159c2378c310a0a) (w 0x20cc44786370c66 0x3f1428188e310c6 0x22c32988c90eda 0x22e2281c0d11ae6)) (q (w 0x23ec05f8ba30efe 0x345428185250f96 0x35cc06189930eda 0xe94516839d070a) (w 0x194c464839711c6 0x140e068808b11ae 0x1dfe3ad8abf1515 0xb2416586d10acd))))) (q (q (q (q (w 0x232451685030c92 0x264c3b6808b0ca6 0x140e0688d730186 0x19242b38fb10d19) (w 0x37c47146d19326 0x2fc2f98871114e 0x14ac3e588fb013e 0x159c2b488ff0a4a)) (q (w 0x1b44181887f00fa 0x235c06189930a06 0x22c32988c90eda 0x522061c0d11ae6) (w 0x3f144318833111e 0x17cc06888a702fe 0x159c629856881bf 0xbf41a380de8293))) (q (q (w 0x1f447f80c3058a 0x1db404586531192 0x2a2a06fc0d11ae6 0x273c35645038d8a) (w 0x98454846d18ef2 0x25ca3bcc3ab1352 0x242c47d862f0b2a 0x143c20587a501be)) (q (w 0x5fc36888e3094e 0xd1c15588a71ce6 0xc0c17e88b9015e 0x35cc7e2876d1b96) (w 0x34446480c3058a 0x1fba06fc08b0ca6 0x2f9217ec2ab0efe 0x129e6c780bf0f96)))) (q (q (q (w 0x29040fc85951541 0xd1457786e311fe 0xe1445382fd1172 0xe7c4c98a2d094e) (w 0xb143b68fc501be 0x35cc32988c90186 0x107a287c0d10116 0x22e41a2850f0082)) (q (w 0x264c25388a705fa 0xe141ce839f145a 0x35cc7e280c301be 0x34404586531192) (w 0x20742c5408b8eda 0x178443f807c8187 0x22c25b868c81a3 0x1f4c3188c2081bf))) (q (q (w 0xaac28a8a0f1bde 0x107e32c8b4885fb 0xbf40dc81b10481 0x254c229890f0e3e) (w 0x19cc3e887c512ae 0x211c43985a5141e 0x325420f83b3076a 0x27c0a087908363)) (q (w 0xb1c1cb8a510702 0x1f3c4bd86968483 0x22f217ec5a5141e 0x107e44c88bf1d52) (w 0xb8a10bc2170d0d 0x234445681bb0ca2 0x3d7c26d44a7917a 0x194e39788d48a1f)))))))) (q (q (q (q (q (q (q (w 0x1b4633c867d11c1 0x1a8a01ac0f70069 0x230a07bc6a502e2 0x3aa444c46a3981a) (w 0x1db65b08f548e3f 0x22da056c0ad00e1 0xedc42646bf8d7e 0x1e4648988b48eff)) (q (w 0x2f223e5c3a512dd 0x1c923f7c689161a 0x2312408c651056a 0x20b4352481d8cba) (w 0x1b1c61e882d8746 0x2cb43d287ab1216 0x2912426c8a30b46 0x140404e8885091e))) (q (q (w 0x21743068ae102e2 0x114c64648718a5a 0x228c69b88c4910b 0x27be4f78a8a946b) (w 0x228c4748a3509de 0x360c03f8c48946b 0x17842b08c031d02 0x3f8c3f74a418a4e)) (q (w 0x185401c4a6198d6 0x3f8c63546158c26 0x30f45e088969523 0xcf41a088aa9543) (w 0x2aec79e88989577 0x192c3238fba9577 0xbf617e88c29583 0xca56acc930a85)))) (q (q (q (w 0x22ac4658c0b0762 0x22da019c65f0ad6 0x19e44804aef9776 0x2940964af78cea) (w 0xa643f383830736 0x124c726861f186a 0xb341e08f950d4a 0x187e1f78c90814b)) (q (w 0x324449685ed1849 0xe0470682568fcf 0x247c1d1893684af 0x84c2f887110d4a) (w 0x9224a7c1bb129e 0x2bdc35584ef1c2a 0x19e4368807f118e 0x190431c894e9603))) (q (q (w 0xaac0f1859f065e 0x3cac3d18ee0929f 0x253c45b8f2d114a 0x2bdc35587e711e6) (w 0x2c2e368807f118e 0x23545858b0111d5 0x23e436886ab014a 0x253c45b867915ee)) (q (w 0x235403f88c711e6 0x23e436886ab014a 0x3242580c67915ee 0x19e447c8b011c52) (w 0x2c0657b86d10d56 0x16a41558f6f1495 0xf0410682169497 0x341c5e982cd1e8e))))) (q (q (q (q (w 0x16ac3f3852519ea 0x298a106c6ab00fe 0xe2585c50d156a 0x1a9c4e48619078a) (w 0x229465a8e5c8c33 0x6ec56a8a429393 0x2e044758f2d116e 0x23cc19789c90b46)) (q (w 0x210433c88c711aa 0xf0c3508039091e 0x18cc1d183c1078a 0x186403f86410c7e) (w 0x1b4457b86ab1602 0x2b561ab8fbe8d43 0x1cc4345838518d1 0x23cc3e984ed0376))) (q (q (w 0x22dc1068aef1446 0x17c4320863315aa 0x19e403f88c70d4a 0x2bdc3558b010d42) (w 0x3b7c47946a18da2 0x2bdc3508b01041a 0xf22106c6d10cf2 0x8247df83c99616)) (q (w 0x1a844528e5b041a 0x2bdc3558b010cf2 0x1a8632d8f1e841b 0x53413a82fb0741) (w 0x1b461a9890685f7 0x241e02d89af1c45 0x2bbe297853100e1 0x75a57bc34d19d5)))) (q (q (q (w 0x75e41889cd04de 0x2c0626c835719d5 0x22f25a2c3b11195 0x2d86742889b067a) (w 0x75e2d7834d03ad 0x1ec1498f4b051d 0x2b7c5774b77855a 0x3344104adf8c92)) (q (w 0x10642d38a009043 0x5c44a84a0189de 0x2e0626c866e95df 0x149426c87b30f19) (w 0x1e364ba8e9f0b56 0x25625cbc5ab171a 0xf0c5f485010916 0x2174570887101ee))) (q (q (w 0x2ff25f2c52d0c1a 0x3bd25fec2b30376 0x303615981bb0e0a 0x602610c0cb01ad) (w 0x45c08a8e490196 0xe7c4344c23864a 0x309606584ca90d3 0x26d261ac675122d)) (q (w 0x1a1a4dac68b09f6 0x26d41cc8815125a 0x314e0668d8e9893 0x2a9c0b08b8301fd) (w 0x2e0e390835509b2 0x108c6558e750601 0x2e0c07f8ced0596 0x31e4553872102c2)))))) (q (q (q (q (q (w 0x3341aa84d910ca 0x92c490845e81ff 0x13e449685e91612 0x19443ba41618936) (w 0x108c27c847c8597 0x13ec4c947218bd6 0x14b43f889409613 0xb5616982d49707)) (q (w 0x3a923d4c7a91195 0x3c0c60d4c699756 0x17c40ed8d3e98fb 0x32360a781109903) (w 0x22d445182ab0ef1 0x2cbc0384ca391be 0x244c747485190a2 0x3ee66180fa9967))) (q (q (w 0x33d40e883fb17a5 0x330e5a288bc83a3 0x3602558cc0b1561 0x1ea2676c6911352) (w 0xb5437147a995e2 0x33c64b3862e95e3 0x1ec03b85011e7d 0x34562778e929a0f)) (q (w 0x352e44b8bc11139 0x15ba6b0c5e11241 0x4407c456f8682 0x46008812c81f3) (w 0x4c2096c0130259 0x23c03840138026 0x2a60548070811f 0x1c2098c2d100e1)))) (q (q (q (w 0x1274038409f813e 0x29e053807085a3 0x1c2055c0ab00e1 0x2fc03840a18142) (w 0x3060608070817f 0x1c2095c12b00e1 0x31c03841298252 0x31e167813080e3)) (q (w 0x304a098c49b05a1 0x183453c42d18936 0x20f6166883c893b 0x26aa53cc6591245) (w 0xb2436849ab858a 0x304e2cb8e2e8da3 0x2fd26b9c12b1e35 0x197c49b4bf58cc2))) (q (q (w 0x181e28d8606926f 0x1dfa39cc65f0e71 0x18345c1477f8576 0x360632b8fd09707) (w 0x19ea5c3c65b170d 0x193c500467b8b4a 0x2a0e32d8a829403 0x1d26b4cd691bd1)) (q (w 0x3e2446f4075802a 0x245e32d89169b1f 0x30325fec65117f9 0x193c75b4c0d8ca2) (w 0x365e5b08df48c9f 0x211221ac65f0869 0x197c6dd48458ca2 0x36ee3308f7c9b3b))))) (q (q (q (q (w 0x7fc6e1c1310c99 0x25844f8457f8afe 0x23ea6ebc7fb1b97 0x16a445c4de98b3a) (w 0x17e42fb8c589bdf 0x104262cc5c10b8a 0x30142a18541036a 0x1c3c0f544118ca2)) (q (w 0x32240e381308a83 0x322660a83028e1f 0x14e47bb84191311 0x19d432b8cec9313) (w 0x1cfc31f8f849beb 0xec40f189371506 0x3baa31fc33b0566 0x17ec6fa87fd1216))) (q (q (w 0x380646f88af0b3e 0x239446f877b1be9 0x380e02988dc9beb 0x2392703c4d90ce1) (w 0x29a446f4e0b892e 0x1292534c8db11ba 0x36043fd87810132 0x353a04cc4ef0b2e)) (q (w 0x17ec34887fb0f7a 0x239433a88df0cae 0x383e56c889c9a9f 0x2f6a709caed1139) (w 0x384a70ac9b51f82 0x16cc355866b09b2 0x22bc6a78a6911be 0x2ade55b89129c27)))) (q (q (q (w 0x38541c28b4b117d 0x1b1c35283a3136a 0x261c3c985f111c2 0x3cb444e8913144a) (w 0x384c35585990a26 0x237c46e8a691a9e 0x353e55a891294d3 0x384e53486ab1dc5)) (q (w 0x1f7a714c52900e1 0x25843de84d500aa 0x15632e8b270ff6 0x149c2b084b10dc5) (w 0x29a402a88e10bc2 0x15647288df0862 0x15842f0898711c1 0x15432480c70842))) (q (q (w 0x237c7ee834d1c26 0x29a202aca690b62 0x1aac6fa47df9642 0x5fc58547df8fbe) (w 0xd5c44e88cd164f 0x2c8a02ac0550fbe 0x146c2f98ae90746 0x29a4218828511c2)) (q (w 0xcc457c88df0b3e 0x15445788cd117e 0x167c31f47df8d56 0x1f7c705463f8bf6) (w 0x28fc44e47df91be 0x1f7c45788cd01fe 0x1f923efc05511be 0x28fe576889d0d56))))))) (q (q (q (q (q (q (w 0x237c51f8e0111c9 0x1563ef8055115e 0x15446d827d11bd 0x12ac036810480ab) (w 0x334a036c4a10116 0x14944cc854f179a 0x3a02255c341007a 0x168c678454f8b56)) (q (w 0x5fc65e89d48fbf 0x275602a8b01113a 0x3c9c7758cbd0f9d 0x23324eac60113aa) (w 0x110426a4a3f8e5e 0x36c19d821b1492 0x45c45f8ae5015e 0x19640ba8aa70232))) (q (q (w 0xd3c01f850d11ba 0x22bc4328f27147e 0x236c02a8b0109b2 0x28dc44e411989de) (w 0x2afc76089670232 0x1c54398896112f6 0x1f4c3e787d90f62 0x275440f887b109e)) (q (w 0x290a08cc4ef11b6 0x238210dc8af1e4e 0x25ec7a189c303ee 0x1434466879f069a) (w 0x5fc10d85af15b2 0x46402a889d0082 0x1104580821a8883 0x13bc46d80550232)))) (q (q (q (w 0x299c6078c6a8233 0x23742d788af10e2 0x1aac27689750cd6 0xd347df421b80aa) (w 0x2334485838d115e 0x5fc2868b0b0f4a 0x86c26c889d00aa 0x86e27788db0d56)) (q (w 0x239402a8b011c1d 0x13cc27881188883 0x24e208cc21b11ca 0x5b407c421b89b2) (w 0x207e191896b09ab 0xb1426181310afe 0xbfa427c9e90692 0x12de16284b70d06))) (q (q (w 0x3d14326852f00e1 0x5b459b48bf858a 0xd24162832312d6 0x12dc45f84c693ab) (w 0x1541a489bf109e 0x207e0ff881e909f 0xbfc6bd82751259 0x12f61a482c5097a)) (q (w 0x207e1a482c5103d 0x207c09888bf0991 0x12f602a884f097a 0x33426584b7098d) (w 0xd2425e84d90fca 0x2a9c07a8180896f 0x334432811518f2 0x12f61a48b0109b2))))) (q (q (q (q (w 0x2fb436087a51515 0x102c4578f27109f 0x34c414389cc947f 0x35ec13a8a3f0b5e) (w 0x12dc162811905fe 0xd2425e8041113a 0x213c44e4a3f80aa 0x22bc25e840b0232)) (q (w 0x28fc25f8c751e4e 0x2ae225bc055096e 0x12dc466884f8232 0x213c44e4a3f913a) (w 0x292658080fe909f 0x12de02a84b7147e 0x22bc08c82ab18c5 0x28fe02a8b011e4e))) (q (q (w 0x1c6c51f8cd31139 0x227408c8a8a94d3 0x29a43d58aa7947e 0x29a625b8ae5115e) (w 0x75c5608c3911c1 0x1964466897b14aa 0x2a9c47284410f3e 0x15425b8fbf0d56)) (q (w 0x23341a6804114d2 0x28fc44e81191572 0x10463e444194d2 0x23340fc8f7f069a) (w 0x28fc44e81191572 0x15422085250b56 0x295625587a4896f 0x16ac44e81191516)))) (q (q (q (w 0x12dc45780550882 0x351c4724441947e 0x46402a878d0d56 0x110446d8e03060e) (w 0x3a0c4ba44b7909e 0x23844c488dd0b56 0x46402a86ab10e2 0x233422088db0116)) (q (w 0x153c46e44b7896e 0x12944e1841911c2 0x1e8c3cf878112f6 0x22c08c80550a0a) (w 0x12dc472844111b6 0x46629d84a280ab 0xc8a1dac3b50d29 0x59c096444194b6))) (q (q (w 0x59c00844a39ba2 0xd1c65541678946 0x12de26f83648947 0x283c3c6caad14f1) (w 0xe46a68b10909f 0x209412984891c32 0xb346d180250262 0x16bc4e840258a5a)) (q (w 0x22be0f187ca913b 0x236e463851b161d 0x20a246ec1db1591 0x19846674829800a) (w 0x23961648d6e91c3 0x27e214fc29f1b3d 0x262602a8c6b09da 0x121251fc5ff1d21)))))) (q (q (q (q (q (w 0x12162fb842f08a6 0x231445e8edb0065 0x296e0a6837e8067 0x22ac347859f0065) (w 0x251c49b4033918a 0x29a633a8032928f 0x22f4553cb271131 0x1742f58086955b)) (q (w 0xaac1d28f6c810f 0x18c445c88d711c6 0x2b965dd88ac9593 0x33c6c38b4d0c99) (w 0x1c3c4c089930bd6 0x397c7144ae9858e 0x21fc1818b0f8ace 0x2ba4496867f039e))) (q (q (w 0x2c3a43fc7e7058e 0x73c27d89930982 0x10842b34ae9925a 0xc0c3248c15161f) (w 0x24b44c981cf15d2 0x14ac7144ae989f6 0x24b41ce8ae8969b 0x19247eb8c1495d3)) (q (w 0xcac30b819e979b 0xb141c94c0f8b26 0x170e16a85c28727 0x29fe6c08a7f1639) (w 0x2f361808bcd0609 0x131c17f84211829 0x267e5e681cf133e 0xe4a274c11b09d1)))) (q (q (q (w 0x16ac1dd4393870a 0x31f624585de8777 0x229245fc8bf1bb5 0x154447e4ccf95da) (w 0x136463c88208aa3 0x30ec0bc482186aa 0x31e653388ba82f3 0x33c64108a4b1195)) (q (w 0x23bc6788c791151 0x16bc45d88651402 0x15442d58f130a2a 0x26fc5304cf19202) (w 0x140a530c6ab09b6 0x25f444c85038556 0x2a2c6338aa092fb 0x3b7c4be88971156))) (q (q (w 0x4c445f8c6b09da 0x16542d98a4514c2 0x24741e080550746 0x3dc7228039091e) (w 0x25f629c8ae70d56 0x25f268cc3871a31 0x17cc479497d8be2 0x1c3c4e94d4791e2)) (q (w 0x29140984d4d8a9a 0x136c6a685b3117e 0xe42478349137e 0x2b9c35580f71c8a) (w 0x13b45ca875a9a9b 0x16ac4618c6b1542 0x309c3ad4b9580aa 0x228c550817f184f))))) (q (q (q (q (w 0x17cc66788b69adf 0x35345ca8aa31ade 0x15435583a312fa 0x25f62f8891d0782) (w 0x21342f98e5b156d 0x24741e080550d56 0x31ac55184ed0be2 0x17c448e83c10d56)) (q (w 0x14dc4e9484d9a8e 0x14fc4ea8af301f2 0x3940ae49d5858a 0x242c444862f12ce) (w 0x1e843d287ab0ebe 0x216c451817f165a 0x119c658882b110e 0x27540ed82211a2e))) (q (q (w 0x29846a9884d1a22 0x16544be8ee30b5e 0x24741e0805515ce 0x3dc722803908fe) (w 0x3a720aec5f10d56 0x242c79c484d84fa 0x2de447887a50b62 0x1dce42688e90ee6)) (q (w 0x25f67e18fa11165 0x150c5eb81b90d79 0x1f4c3ec87b1157e 0x22c452185150bf2) (w 0x22c4be805311d6 0x1dcc2d585af0b2a 0xe423f815d0fca 0x33c435580f71c8a)))) (q (q (q (w 0x1fc04e415d8be2 0x22f235ec6ab0373 0x2ab24bec899196e 0xacc47049d59496) (w 0x225c45686510666 0x83428a89d51156 0xcce2f8891d0746 0x235419882b31391)) (q (w 0x3c52470c8c7116e 0xccc45088d1196a 0x17c448e83a311c2 0x16bc2d585010d7a) (w 0x1aac07b8ae702ba 0xf8a199ccf10be2 0x2afc3638505180e 0xaac1c687d90fb6))) (q (q (w 0x2ff44608b81065a 0x145433086ab1402 0x12bc0758cde8d7b 0x103c5fa84d10a86) (w 0x1c1464587270f5a 0x22ac32882b30e4a 0x1af4409886f1086 0x24741d185f90a2a)) (q (w 0x2ff2207c6610be2 0x1af63308595041a 0xc4c39f89990ee1 0xacc35e8d8b03b6) (w 0x22dc46383310376 0xccc24783a3081e 0x140423f8661041a 0x3dc57385af0b56))))))))) (q (q (q (q (q (q (q (q (w 0x33c42f8891d0d56 0x242c1c6440f8b2a 0x362c0ed83130e7e 0x16ac2d788b30be2) (w 0x30ec5eb8e308d7b 0x1c9c55f82a717ea 0xa9e39f87411216 0x136479b80c10225)) (q (w 0x10b4539808b11c3 0x1acc323852f0a62 0x76c0ee890f0b26 0xc4c67980db01d6) (w 0x220c33082a7062a 0x1af4198882710ae 0x3c4446185f90662 0x198420788f31166))) (q (q (w 0xccc24788650746 0x16ac280847f041a 0x3dc573815d0b5e 0x33c42f8891d0d56) (w 0x292c45e42a78b2a 0xa9c46a88ad11a2 0x6e40ae85af0b56 0x3dc573850102ba)) (q (w 0x6e667885f10d56 0x3b82153cea314c5 0x23a2199cb2d0be6 0x2dcc3a0440f9d3a) (w 0x22dc79687728d7b 0xcbc4e486bd126e 0x2a8c2f988d50566 0x24741d183cb00fe)))) (q (q (q (w 0x2b9c28081b902ba 0x33c42f886ab01ee 0x24de0dc87728d7b 0x1f9c6a982cb1a8d) (w 0xacc3ca820d126e 0x14041e5807f1546 0x247435580f715ce 0x1af446985f119e2)) (q (w 0x22d2165c1b902ba 0x1f9c7968d47063e 0x1fc55188f9041a 0x1cec4c588a30ee6) (w 0x1fc55182b30596 0x1e5435e88d30796 0xe8c0ae81b90a02 0x1aac573891d01ee))) (q (q (w 0x11da0aec5f119e2 0x14c78941b9935e 0x5746d2868f0b56 0x151a165c15d1e1a) (w 0xc7e4db89831cce 0x25722a3cbb90ca5 0x308c19180db0746 0x151c1a782cd0afe)) (q (w 0x136460486511ba6 0x3c4c4328edf1042 0x22dc165868f0b56 0x19640ae8da50b5e) (w 0x5760ae85f502ba 0x2104165c42b13e1 0x14c3d18bf912c2 0x17c478684ef0a0a))))) (q (q (q (q (w 0x149446e46539b4a 0x151c1598bf9150a 0xd5445b88d51812 0x381c580832d069e) (w 0x194c2fa85f1041a 0x151e3478da502ba 0x3b82329cad911a9 0x369476f8bf914aa)) (q (w 0x17d445b868f17de 0xa1a35ec15d0a8e 0x8c419181d70392 0x1043248531045e) (w 0xd3444e81f91efe 0x151c5f786530d7a 0x3694347815d0be2 0x14c4038422f8bea))) (q (q (w 0x27428042318a5e 0x36c08d80ac8a8f 0x1af639487408ca7 0x357c3ad8abf0665) (w 0x15442f8891d0746 0xa9c4694333845e 0x1aac5518333014a 0x15442f8891d0746)) (q (w 0x151a153c8a3045e 0x3dc153807f0692 0x1aac2f88ae70cda 0xa9e117855102ba) (w 0x14143d185bb0f41 0x22c20782b309de 0x136455188d30f2a 0x23e415387b3171a)))) (q (q (q (w 0x574355866b041a 0x2132153c22f0aa2 0x574355866b09b2 0xcce153822f0aa2) (w 0x1aac3368aed0791 0xccc72d88a502ba 0x8bc2a882a70be6 0xcce355866a854f)) (q (w 0x3e0a1e4c97714d5 0x1924298852f00e2 0x151e2478ae6881f 0x15462b2819917a5) (w 0x13322ddc22f1f45 0x21047bf842b162a 0x14c3d188f712c2 0x23bc2dd8f9d0a0a))) (q (q (w 0x16ee11782a70be2 0x1924191826f050d 0x22740fc834d139a 0x2c2c46c426f9062) (w 0x22a40bf826f050f 0x5742f88b010082 0x1dce2dd822f054e 0x10ac2a88c1d0999)) (q (w 0x23dc2928841138a 0x22a44108c091496 0x17c446c8b15164e 0x16ec48082a702ba) (w 0x1dcc45d85a910ca 0xd3c7034831845e 0x143452a88f6909b 0x2134454817f18f2)))))) (q (q (q (q (q (w 0x16ec3b988bb1062 0x16ee153822f02ba 0x2fb454580af12bd 0x1bdc3b48abf0212) (w 0xd0401e85a902fe 0xc7424785908ee7 0xf1c0b8866d0072 0x20c6573891d0d56)) (q (w 0x136c324810b0a7d 0x2bdc44e81f904de 0x5742f88830913b 0xe02418c5bb054e) (w 0x2cec276875f153a 0x1434344868b0f42 0x1b1c0bf8b4b070a 0x24de59388bc91bb))) (q (q (w 0x24dc46e87ab146d 0xacc64f8be091bb 0x237444d88990cc2 0x194446e88a0926f) (w 0x2b5449b863712fa 0x14c403f81db0406 0x164442085110c92 0x1ec2478f19013a)) (q (w 0x5c43368501065a 0x2b9c48e86ab0746 0xa9c2dd8831041a 0x24720aec5f102ba) (w 0x2cd20b8cae715de 0xa9e03d80770a02 0x133a247c40b0775 0x18ac21f896702b2)))) (q (q (q (w 0x105422981350c4e 0x129425484e109ca 0x1e044b0875f1216 0x14143d187a10f4a) (w 0x22c449883710ce 0x57410684a11f3a 0x3fc7d5443f9202 0x6dc6dd45bb80fe)) (q (w 0x25841098c55035e 0x1f4c27984f10e2a 0x16a45078a2303b6 0x224c41b8867138a) (w 0x232c45d83350556 0x232c64a88f70a4a 0x236445d8b150b76 0x283c3b987d8835f))) (q (q (w 0x16ee42688a90b52 0x126c09881ff1761 0x6bc2dd88318c8e 0xa4c7a141af9176) (w 0x23641a6826f139a 0x104454817f1616 0x24040ae81af1602 0x8f42298178835f)) (q (w 0x254c02a88a90472 0x2afc03f882112ae 0x1f443ec88cb0f8a 0x5741068a0f1496) (w 0x224c41b88671202 0x16bc43288bb0b2a 0x5e60d785ab11ee 0x38607280e11221))))) (q (q (q (q (w 0x23f2072c17911dd 0x24040ae80e513ce 0x5e61a98b5081cb 0xe2072c43f01c9) (w 0x6be1bd83bf077a 0x36bc1e9829b0b19 0x1e34316429386f6 0x8bc7e6858a8537)) (q (w 0x123422f422f8be2 0x4221fc5d90bba 0x9ac2ed401182d2 0x18b606084c48b77) (w 0x232c47b85ab0f51 0x5fc1a081068f1b 0x1ea60658918820f 0x27da41bc0cd133d))) (q (q (w 0x368c02a80430c76 0x232c3c686510a5a 0x25642bb48419176 0x34cc522843b0912) (w 0x15fc611832301ea 0x210432581310936 0x208442684d9069e 0x1f2420c0e510ca)) (q (w 0x176422187ed0816 0xf5c3c785f10d82 0x178421885271226 0xaac42088fd0b66) (w 0x21342ca88bb01ca 0x23ba1ebc8651042 0x2902420c3d70f36 0x39442088dd8b56)))) (q (q (q (w 0xf5c4778d3507ae 0x210648988fc87af 0x1e6a480cd3511dd 0x23bc072890111ba) (w 0x32c48c8c9c8f37 0x24de24d84c50986 0x24b451185f11fc9 0x3e4c3e9495f89da)) (q (w 0x17c46d78a0f070a 0x2da24bbc5a911b2 0x94c4bb8f2f184a 0x24dc16a864d0262) (w 0x6ec021805512be 0x14b43c685390ca2 0x232c45d84d9162a 0x3941eb879b01fe))) (q (q (w 0x257e0f18aa48f1b 0x1c542f887d3141d 0x6b43f682130bb2 0x25de45d82ab0b52) (w 0x110a4cfc42115e1 0x25dc2b3840b04be 0x257c47b85270bc2 0x1e3447e81e30862)) (q (w 0x22ec19880e50b52 0x23643cd80ff1196 0x299c47b433187ae 0x22ec19888a907af) (w 0x2fb424788fc8887 0x22a445d85a916b2 0xb745ce478d8662 0x1c6c363810919a6))))))) (q (q (q (q (q (q (w 0x1e340bf876b0df2 0xcfc01e84430bc2 0xf645d83311152 0x392084c5251889) (w 0x153c480403d807a 0x274c582433f81ca 0x30043b985ab0e82 0x178419f855d0e1e)) (q (w 0xcc445488bb0a4e 0x39401e88cb00fe 0xcc445488bb07ae 0xcc616a864c807b) (w 0x248429a809f098d 0x2cbc0d78a650702 0x24b41cc82cd049a 0x2dfc2ee433f89f6))) (q (q (w 0x300c2f087ed0ac2 0x1cc417043d78a4e 0x311c1c781b70fa6 0x110e6f285d6836f) (w 0x17a2a7c0c70c99 0x10fa2aec275029a 0x131a38dc0150a6a 0x3754192476b8182)) (q (w 0x2054345478d9bc6 0x3f64213479b8d0e 0x132245dc4c5098e 0x25de3878ae9019a) (w 0xd8a4e4cfcb169d 0x273611a81a11596 0x274e21084b10a9d 0x13224eacf1915dd)))) (q (q (q (w 0x8fc2e249e79972 0x218c419891093ef 0x280620584ca9223 0x1292520cf9d0a09) (w 0x3942f08f9d091e 0x1e044b08afd1082 0x2902247c8ef0116 0x3e6a247c48f0f46)) (q (w 0x3e742528ad51aaa 0xd4c477808b1082 0x25843c0803d1196 0x136c2478a410f46) (w 0x21067998912891f 0x1364454817f11fa 0x3d0c1434a41891e 0x22a40bf85af0082))) (q (q (w 0x3940fb848f09b2 0xa1a520ca41007a 0x5fc01e8a41069a 0xa1e24784d91152) (w 0x3e6c7ce89ef0949 0xa1c01e88cb02f2 0x2bdc49a88ef0116 0xa1c7ce88a91202)) (q (w 0xa1c6754179807a 0x240401e817906ae 0x17fc2fe86cc82f3 0x246c0bd817f0f1e) (w 0x219c44988411226 0x82428985970862 0x312247c8fd007a 0x72c21084230262))))) (q (q (q (q (w 0x149c2b185610386 0x123c47b85b10bc2 0x5e40728287007a 0x22a459388d8818b) (w 0x5e40628b0115ee 0xc9a01ec03d050e 0x31629685931a66 0x1584601807f0835)) (q (w 0x3961eb852d0bc2 0x16a404286c516f9 0x85e355821682f3 0x4c2143c8651041) (w 0x31a20dc7830382 0x10ac224448f9a06 0x221c0fc852d0b26 0x2042fa85fb1116))) (q (q (w 0x310c2f8817910de 0x17a040c90b0d82 0x2d3426445f58252 0x10845168c888d8b) (w 0x1b3657484c90846 0x10ac21882a5110d 0x1d62443c17910de 0x14c43b547598c8e)) (q (w 0xd3458588768ed7 0x1aac56a866d10d6 0x223c2d780831126 0x24ea445c17910de) (w 0xacc1f387570e7a 0x21cc43588770762 0xcb41a98357069a 0x21bc44780850106)))) (q (q (q (w 0x21da042c88b02f2 0x36c21583b10322 0x1b1c5b784cd1c4a 0x14343d187ab12c2) (w 0x16bc44580830cb2 0x5e4437888f010a 0x168c4438882810b 0x1e944b08081099a)) (q (w 0x7e432c850d0f46 0x20c042832f10ee 0x2060bc886f1116 0xeac33b808313b9) (w 0x204439807f10f6 0x2df2040c88b111e 0x12404089df1a9e 0x18c0238065008a))) (q (q (w 0xb347de404580c2 0x12602e87cc808f 0x1862c5854702e1 0x182031c42b174d) (w 0x16bc032c52d0c1a 0x1f7477e85d88103 0x1e40d783d28107 0x116c02f408580ee)) (q (w 0x934095812702e3 0x1584482417984a6 0x9f447645478b2a 0x352434688fb125a) (w 0x2d0434486ab049a 0xdf41bd81271232 0x286c60b486b878a 0x21be32e8c2b0ec2)))))) (q (q (q (q (q (w 0x1ac2bd48738b2a 0x1fec01780310bf6 0x135c3c7894512c2 0x1ae018865d005a) (w 0x211a2bdc1cb1259 0xcb47718a4d0fae 0x167c42147d78cda 0x1d0c43788730fae)) (q (w 0xc443184d70f26 0x215a26bc65d005a 0x1aac43784d70b2e 0x1ae035886710c6) (w 0x16a44218d430889 0x1ac42d802b0062 0x169c1e4844689af 0x1064017802b0062))) (q (q (w 0x16bc497402f90a6 0x2e4423802f1086 0xac016841900da 0x404429806b10b6) (w 0x6b431e898e805f 0x26ec50d8973182e 0x1b437886ef0816 0xac01680b9020a)) (q (w 0x41a036c06b10b6 0x1bfc42184ab0dea 0x215c2d5806d108e 0x216c015802d005e) (w 0x404020885300d6 0x18ec18f884a805f 0x1d8450d8c1716a6 0xc42d184470ec6)))) (q (q (q (w 0xbc196808b0056 0x211a036c8530832 0xbc42b806d067a 0x404017832d0452) (w 0x2de2017c06b10b6 0x2e5a036c6c10f4a 0x216c017883f0d56 0x178442f402f80d6)) (q (w 0xeec01788671452 0xc403684450816 0x216c429802b005a 0x1b4566402f80d6) (w 0x214c01788570062 0x20fc19e8bdc805f 0x210c26b84f5108e 0x30ac2d185a910ae))) (q (q (w 0x1e3c3c986c10df2 0xac0168031099e 0xba2015c863005e 0x22d2016c8b10116) (w 0xc8a017c1e103d2 0x36f447140319aca 0xc9c26a832280d7 0x2094238871a80db)) (q (w 0x4162188a1c8173 0x41e313859d11f1 0x2522114cad91131 0x1144fc42e9808a) (w 0x114367431f8056 0x111602286b48793 0x1b5a025c0450095 0xac36c4447808a))))) (q (q (q (q (w 0x11425744d5808a 0x11448744af8056 0xac35744d78056 0x18f601586b68b4f) (w 0x1abe022802b17a1 0x1ae2359c02b0d65 0xac00146b58056 0x11401583b88007)) (q (w 0x1ade0158c048773 0x166a35cc0451461 0x8a2cdc0450056 0xa2011c0450056) (w 0x2e3a014c02b008a 0x29ea367c02b008a 0x15f236bc0450056 0x120a2bec02b008a))) (q (q (w 0x250a241c02b008a 0xac71f46d9808a 0xac72046ef808a 0x1144b346f1808a) (w 0xac42246f58056 0x1d860228d9c8dff 0x6a36fc0450dbd 0xac7b5401b808a)) (q (w 0xac3274763808a 0xac7ba464f808a 0xac0228dba8faf 0x1140158890907f) (w 0xac02280689087 0xac0228cc880d3 0x114015860a908b 0x10d602284348c17)))) (q (q (q (w 0x211e01580451be1 0x1046022802b0821 0x1f7e01580450fbd 0x212e022802b1109) (w 0x214e022802b18b1 0x215e0158045147d 0x386015804501c1 0xae022802b1311)) (q (w 0x2792022c0451221 0x39c006485b99c6 0x18fc461485f9146 0xf2231fc8f11166) (w 0x169c1e4486389aa 0x216e1d1885a90cf 0x20a2437cb3311d1 0x3d42439cbcb0b62))) (q (q (w 0x1ad437e48778722 0x2afc5bc87088d6b 0x1bf63fd89610ffe 0x208a43dc03d1c36) (w 0x1364451488393da 0x2ca435c89e0910b 0xc940ed885a910f 0x326a42dc657064e)) (q (w 0x222e1668039077e 0x223e66680cf0d99 0x1322448c15d17a9 0x232447c88f0abe) (w 0x1c423e87e3090e 0x159c0e781c700be 0x2ba426480cf169a 0x388c211808b0e1e)))))))) (q (q (q (q (q (q (w 0x114424141c78116 0x22241f1825b0dea 0x1d7c3ab836506c6 0x18cc39d873d0e92) (w 0x14d42ee41cf8c6e 0x135407485a684b7 0xee41b3823d047e 0x3a631b86330792)) (q (w 0x368a1b3c17b0de9 0x2564478852d0262 0x22c2f88de117f2 0x32c0a943b98d1e) (w 0x11f60a683a088a3 0x22c38780cf111d 0x38b446544879326 0xc7c26f80e88b4f))) (q (q (w 0x282a074c44f17fe 0xbec2b3488f8c62 0x264c1cf848685f7 0x219a243c08b15d2) (w 0x108402f808f0266 0xf1c0cf48938846 0x261425f8bcc833f 0xf1e0e68c7506a6)) (q (w 0x22aa454c1f317ed 0x22a409848cb8b52 0x3ac076804491df 0xc4c18a81dd03c2) (w 0x2f320f0c6370c62 0xc4e0668351039a 0x134447ec65309c9 0x1e8c3d089610ebe)))) (q (q (q (w 0x135a480c6310c66 0x27644d4476f8ede 0x29340bf86ab11ee 0x18c426c899d1142) (w 0x1654045807f00aa 0x268456c88d0921f 0x25fc4f488f706aa 0x165448783330ce2)) (q (w 0xd9247bcf570b46 0x1d240e084d10ca6 0x1fec3fc878312c2 0x132420e89cb182a) (w 0x13e431b86310c66 0x194e04580cd0756 0x194c3c1c64b0835 0x2c9c46846538116))) (q (q (w 0x22a4450804103ae 0x168c2ce88f11602 0x36c44ce808b0b2a 0x397c09848f791ee) (w 0x243e26584c7125a 0x1ff44858a8515c9 0x27140ae8df903b6 0xf4772852501ca)) (q (w 0x21347038333065a 0x18dc318863309b2 0x2446045859511ee 0x20c44e2831b0c99) (w 0xc6e292808b06b2 0x1541d58c3f1a95 0x20043638037125f 0xf42a886910962))))) (q (q (q (q (w 0x33bc33886ab138a 0x1494072815d0636 0x18cc4888ee51196 0x22c2ca88f70c62) (w 0x1c5c4258dc68637 0x1bdc39382a90546 0x1c7c1d287410fd2 0x143237bc6311606)) (q (w 0x113c37a8911968e 0x235444d817f08a6 0x1bde37b89359036 0x1b3a38fc71f1179) (w 0x1c5c72e836509be 0x1d4c379873d0e92 0x18d431987570eaa 0xaa442547538c6e))) (q (q (w 0xf8c0af8e5b101e 0xe943a98a131696 0xe1c37b8935070e 0x12ec769471f8e3e) (w 0x1d4e0458687125a 0x140401c8d910d4d 0x4cc0aa871e8a03 0x2743a989930a02)) (q (w 0x1f9c0ae832d00aa 0xccc142866d1dc6 0x22c27a85950d56 0x141238fc8f70636) (w 0x2e7c20f8d7d09be 0x1f9c20fc63300aa 0x1fe43ff8749157e 0x18cc1428ee31bf2)))) (q (q (q (w 0x1c7c01e84f50c62 0x137e04588f70636 0x30ec5fa86f50c55 0x28dc229844f1136) (w 0x574379871712c2 0x242c04584f51dc2 0x18c447b8df90ffa 0x22f2379c03d0c66)) (q (w 0x12c401b42298452 0x149c2f085611966 0x13d44b085950de6 0x1582379c08b11ee) (w 0x149447785e1006e 0x18c43198e1b1bf2 0x2d8437947178116 0x1ffc55f87fb09ea))) (q (q (w 0x1c7c01e808b0e2e 0x1bce2ca88f70636 0x209421081310661 0x22c29385e10ac2) (w 0x193421082d48ea7 0x91a49ac08b0ac2 0x5dc1e942478522 0x1a344968247040e)) (q (w 0x19242118557194e 0x15ec2b441778a4a 0x22c49a81770986 0x19fc66c417780de) (w 0x22c03781771326 0x7bc11a808482ef 0x126408384950b7e 0x15942b184230d02)))))) (q (q (q (q (w 0x23bc0e1843d0c36 0x191c32581310936 0x1ff43e2890b02ee 0x18cc37987170ff2) (w 0xf427a80410c6a 0x22c18d84ff09be 0x23dc3a9815d0e3e 0x2cb2042c44d0b2a)) (q (w 0x5de4b08abf1226 0xd343fd87ff1e86 0x57404286911e02 0x113431886330ea6) (w 0x1c7c01e84f50082 0x22c2ca88f70636 0x14944e983ba810b 0x13d47ee859d165a))) (q (q (w 0x1d2455f841f0116 0x18c44d487f90ffe 0xc6c38f803d09ea 0x21402a808b11ee) (w 0x29641478f4283df 0xd3459682078a4a 0x1d24020841f0b3a 0x2a343ff8abf0ff2)) (q (w 0x18c40f785e102ba 0x15447b831b09ea 0x165438f803d010a 0x121c0e340858116) (w 0x22c04281c795d2 0x22a042c8f7089a 0x7be22681c7838e 0x8fc449428f91ee)))) (q (q (q (w 0x4e437a42918472 0xd8c3a4875507c6 0x235c6ba83a50522 0x22e40e181310ece) (w 0x20cc31b86330b52 0x1084471828f1192 0x115404288f70116 0x9d4099844f08a6)) (q (w 0x158c2b084231eba 0x1a341c288f70b2a 0xc6e045808511fe 0xc6c20fc5251bd1) (w 0x300a18dc08511ee 0x113418d85271cfe 0xb8218dc8f70b2a 0x229c19e817f13f6))) (q (q (w 0x6b426480af0182 0x15a432385290a56 0xe1465384230ac2 0x1654045831b0d1a) (w 0x21414788c911ee 0xcf64808a8a8637 0x107c2b181cb1bdd 0x23dc18d892d010a)) (q (w 0x279a18dc08b0b2a 0x191c294852b0aa6 0x70c6f7441f8116 0x159404284c90262) (w 0x22c27d841f0b2a 0x121e47b831b1326 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1823994135250616324),(2,140753260814517),(3,153935319080980),(4,11363649243757330849812),(5,136903023509662),(6,69827176546326),(7,495453140528185382),(8,105014300475547),(9,107214867234971),(11,32439150043161),(12,15906611389),(13,13577272054396206981129),(17,59152998826988956211924557400631296004),(18,8707921675711229157559),(19,25636626494),(20,30528513202539431115063314),(21,57494303731121016467838084665412247556),(22,1531340432813129748),(23,1035920276963319847),(24,77076621887753926919635107),(25,69519950053424308249641012),(26,873798943896756375),(27,70126220964851972696481979),(28,13825851550),(29,180329101721668),(30,17047691390),(31,1121523316177961144),(32,1245321),(33,9371756729744275439675),(34,74956278805445373977673746),(35,9187537021625932636329),(36,112712425496743),(37,1783467236833591300),(38,11363716799950899028004),(39,8449563650047194980504),(40,93696437024585678647124006),(41,827477),(42,16711630906),(43,21542797360),(47,13691617436),(48,9408961004756541432034),(49,13355630684),(50,1148554809949618407),(52,56826890396692056600806106893509607428),(53,136351925583923),(54,6789226075724600074392),(55,125908175773859),(56,959373385405841557),(57,8523427187535698608297),(58,581901944684940443942466732190),(62,129207985799332),(63,16711639221),(64,1148554809949610153),(65,71939757263730051319636130),(66,136897050255435),(67,69219342024604524800704674),(68,1148520721666203814),(69,1736821),(70,1712334),(71,13020446739),(76,572020931263504469),(77,15532383704339938705427),(78,1153061706232447158),(79,106663500800149),(80,106664641708181),(81,71335294344899594626162860),(82,9445881512302566924471),(83,106664641708183),(84,116011497177239),(85,116011497177243),(86,63475763668198435427893396),(91,11806488197316097802265),(92,8707921670211926048931),(94,10182981046451145187346),(95,873797844385079445),(96,959373384130699413),(97,70126220951332925597876386),(98,581901641235950890175106957470),(99,13020618931),(104,8671001142324398276772),(105,139651869827254),(106,954879131560116373),(107,129207381754012),(108,954862087519273109),(111,1062965523153854581),(112,23576488659887274802208772),(113,572022031244550185),(114,9187537022178641617064),(116,2219312479795249400226155353158147813780151806819624476676),(119,10256632915856673923090),(120,873787398823288983),(121,584377824689670180602710794391),(123,140754603065503),(124,89620802109591),(125,124257028997271),(126,100066162573463),(127,9187437915495692828825),(129,1026922981836914788),(130,4353954075583252701204),(131,1657453321168732266),(132,8560329707621316886567),(140,51177630847327096981725268918852296754),(148,873801142919995547),(149,873801142920011931),(150,107212988186779),(152,14295916706),(155,102770501105914944143425565),(156,1441184320110108703),(157,10403119255),(159,126033911165968225795260436),(164,9150648035979233132708),(174,16712024175),(175,1441184869865873447),(176,1058467422762852515),(178,14966595740),(179,10470252695),(184,1058457525949923484),(187,235873498874008),(188,8670884048183659585691),(192,10805821596),(193,10805821592),(194,10805805208),(196,1144040761404358758),(197,11364005061113443401733),(200,70126220825224439517225110),(203,2393589282926858094706506907017238),(207,140201558532279),(211,103915862737067),(212,8523669526),(215,7600905337914900496554),(216,54406347851107824749199401),(219,33249297214400353102274580),(220,9445800447509140242620),(223,8560329705972988944547),(226,1062977070777606307),(227,125907638853749),(231,423330705950734642567063068143366197985284),(232,574473397570472585522193006760),(233,1026915284316102818),(234,1026919682362613922),(235,616563963442741677045356707976),(236,1026919682631073957),(239,108203214782563847118331939),(240,6288161030755461593115063939948585),(242,886400735498763035597200547875),(245,10847144907794660253730),(246,186923755470933),(247,125906229043275),(250,842274297670394025),(251,1121525515335098537),(253,1148518522038804630),(257,819750800968704162),(258,1035923583082487970),(259,616564265785084212927729574024),(261,69218530291297490912559260),(262,16712024187),(264,1044962122310475815),(266,188421),(267,77078208541958388022264005),(268,13826089159),(269,75263639117312591165358229),(270,140753260421243),(273,74962182506742967994728633),(276,819754098429517876),(279,616565474747806345994731249775),(280,1040456322788008085),(288,102816485294244),(289,6198678030798056546357),(291,71333560175305834697695396),(292,1053942378564239452),(295,9408767322481753350302),(299,70729097265498519908925594),(301,1062978718233084067),(302,7969822189045649948808),(303,2695271),(304,3137857),(306,15975150610201413238820),(307,15906250926),(311,75264413966151871297298568),(318,843861),(319,1914094719731540015),(320,819753550150434983),(321,69826907906107),(322,140753260814549),(323,1121513417351692441),(324,1720444884832141359),(325,4686022467965652738073),(326,229256362426394),(327,99513654911051),(328,311734042791027998175904088536768391241732),(329,5152306513329557561975853075021994),(333,69826371190832),(335,131405465510039),(336,4501537042520016216114),(338,1040457421292904614),(339,140203236221103),(342,11879694508),(343,11879694504),(357,22952861823),(360,1031445275444158659),(362,13020651699),(363,8670929088578986623156),(368,11363464596172608667668),(372,31132717844420014532386820),(373,113262516822174),(376,101717107744808),(379,96722699402085137442635832),(380,572022031244640311),(381,71335072983970160892657813),(382,68915413117918028373590057),(390,11437553347727475515430),(391,210564664754202),(393,1031441424804290713),(395,93696104703966975753502742),(396,767579045015889507946433273894),(397,129750224674891),(399,12765628834748633014276),(408,124258908389563),(409,140204444549336),(411,6936791016167085154457),(414,519993455969881579724552765465),(415,584378731089035624426677690551),(421,9408879935012157595801),(435,2878034376010619912196),(453,1121523864859648153),(454,3014697),(457,1121496924677111869),(458,112162871140533),(474,1720444884832141343),(476,564561715567930456253345423460),(477,1121526065091354820),(483,9187519006129656340649),(484,1747438439814627332),(485,113812272791734),(486,139650796044470),(487,23624130592),(489,76773726363573865208463530),(491,1058473471150293160),(492,6979657760),(495,202333762682937),(496,76773652545064672235937844),(503,1121517817478733993),(519,69823878820476672145793192),(520,7971868418978875458365217189281796),(523,180326685581382),(525,7859263334439393239193),(527,8744788140062330298485),(530,8560329705973794488478),(531,125358017388738),(532,130307430449349),(538,1029997245403262794882924036100),(541,13826056386),(542,15436669122),(543,8707921672961846165674),(544,70126220951325229083672742),(545,76775497467204114939756746),(546,1769956437951479812),(547,1823999633479925764),(549,69826907963451),(552,66498779238544706291056793),(558,932356736383549611),(566,1878051627316363332),(569,8781708649256818589866),(571,140751716974748),(574,851282596235411605),(577,22972025808632253532823556),(578,28991905871),(579,882786898677669963),(580,1040445327000658083),(583,589330490434385281800417427618),(587,1040487),(588,1712332),(590,1148547663124029642),(591,9187518993483997454499),(593,7859159752747676745881),(595,6247546713595395000950996790067250),(597,15680777424775630102553),(599,217708537167902),(603,777463220340149260597395415090),(606,9187518997331550052505),(618,213860246470686),(619,215509513912350),(625,1035953265466638421),(628,1558330691409379402),(634,1121522215592206489),(635,1531287650685067293),(639,2080991),(640,140754602803358),(641,57180778995737),(643,64079857656643871671869592),(647,65592047962335586729246868),(671,9187302805307043135638),(672,14905428604010761609250),(674,1603372184033337412),(675,9150648036531002441833),(676,1071985919434211494),(677,8539483772416020700243110138404914),(678,70428378623756191166537896),(679,124258908389559),(680,70126147164355531113824423),(682,14831509529),(685,1121523316177100871),(686,112162870960277),(695,56631023181849),(698,69520097636390697001517108),(699,139651869827258),(700,8671001150021986320552),(702,69953098019386065147389198055359528964),(703,8597223186972844376231),(704,591806673925196236353848246467),(717,7220825052122675318838446948319250),(720,8523784295),(723,14094456488886111486004),(733,8781713157803979808941),(736,1630363545428901930),(737,1040457422098415803),(739,1116993324109840424),(753,71636714043979869497786549),(754,13134563722822712467501),(762,7527145383217088184475),(770,115461049885353759655018614),(771,1630370142498906191),(773,38085258972482823352860702),(776,64328813052007),(778,140203773485214),(780,1153061707843354811),(781,139654017663206),(782,71636972352453842398707867),(783,9445854487954815672489),(784,1144045712696787135),(790,66498890031626629506416793),(798,1787965338231652356),(799,69521647153879089528209463),(802,15938536383718563266610),(807,8458014896419112281477302576365589),(809,507610126236032092162453110843),(810,1040457419346722887),(829,481940689425653801),(834,8744806155560083431613),(843,210015244632126),(844,1720514707846971446),(848,572024226576769046),(849,1053967669210669108),(855,1039901975159874287974450872324),(856,9408897950512796254391),(857,1769950939722170372),(858,1274554980711415812),(859,1769970185537732612),(860,31132459499919444575141892),(861,860257356004376668),(862,2842935),(863,108207494688410370573131816),(864,3481929),(865,28522119216),(866,69219378985656014492696757),(867,3547457),(868,572013784303386662),(869,531481935332540438),(870,8449568167940473520276),(871,124825649640845720762671108),(872,1121495824360300692),(873,15385116046008651669554),(874,126034132481866612198375459),(875,2474741204868073696114456488460292),(876,427446162912244386470158827961697322721284),(877,1071985916682657955),(878,8707903660214080536745),(879,23576045938027306682605586),(880,15384854799842707587108),(881,129207985914034),(882,128452316207534540113420324),(883,572022027821948969),(885,3186967),(886,140753327784139),(887,881444743842984925566052040722),(888,3726625146794364149781),(890,2878034376010418585604),(891,21376491058806083353744670629514555916998767001628),(892,3547417),(894,25704579284),(895,3434452248608184766280626892912606086208569348),(896,1891572321937342534),(897,15643388478539210440754),(898,15237560108917600305202),(899,15532708014096953131058),(900,188031925125204),(902,3285287),(903,125908377297077),(906,3449129),(909,1062978718367301795),(910,7969822186295729070103),(912,1031441426616525002),(914,15790962431128886853682),(915,3514711),(916,3514715),(917,2974011),(919,25636626487),(920,3449141),(922,5608332646754361425925),(923,3547445),(924,3800484176835083935785),(926,3449143),(929,3547447),(931,3383611),(932,3416379),(936,3383643),(937,8671014675664678117493),(940,127558852698278),(942,8634112179766905995364),(943,3416411),(944,1042376645205789260426214916100),(945,111234162380789923050651652),(946,3449161),(947,1017930627868541111),(948,3514697),(949,571996912660061639234092023961),(950,1040456323458916500),(951,181974409265182),(952,10920927385987496329252),(953,1932161352223498265),(954,15385134061507276718130),(955,16644489335),(956,4686004451917070409753),(957,3137639),(959,11437553315291949621273),(960,3449173),(961,959382731254735001),(962,27808430067875769167003668),(963,102266259726501),(964,34088887443481),(966,69823066997088299727077529),(968,188031924764712),(970,15436529783),(971,1144040761403809846),(973,140753260740795),(974,616564568016079713134650548277),(979,15906660549),(980,1067482318598512789),(983,14228807843),(984,3449189),(985,1153058409375244441),(986,8449599694789078966420),(987,11437512782895303286806),(988,3023207),(990,3449191),(991,1153061708044746942),(993,3383659),(994,3416427),(995,3481963),(997,302093037177397428939489992742),(998,102266125508775),(1002,3023201),(1003,65304815857148778797689194101604581380),(1006,125356406562981),(1007,111224901998171327792644100),(1008,7969952822024561991833),(1009,1031441426213814467),(1010,1153058408100192409),(1011,140752858030267),(1012,35665599345142918407389222),(1013,468430992672342038),(1014,98967523492005),(1015,1153051261207527604),(1016,1071985919098699949),(1017,11806186455591039664169),(1018,3137628),(1019,1387164214527172649),(1025,126455112343653),(1026,71335294362929935181734050),(1027,9408681751889541669027),(1028,1148547113099509926),(1029,995399983804268701),(1030,68915560935102388437794964),(1032,129359564235799594768228405),(1034,130307900022971),(1036,12685025454),(1038,126455917764660),(1039,9187518980838741270680),(1040,1121513417351569544),(1042,1062978718233223331),(1044,1153050712592777384),(1046,1657465417474310207),(1047,7919542342),(1048,1044962121438879927),(1050,89464348029144242225225766),(1051,69218973125759544478572697),(1052,855784546461073431),(1053,1878056576125411396),(1054,1058448729051619482),(1055,846773958896990725886024318980),(1056,843808),(1057,2576168112095923170591720148901892),(1058,250089580155162485648684892164),(1059,1032473428635801322954183581724),(1060,11585127268431583174682),(1061,32341532893492160984481796),(1062,1121523864859762841),(1063,69826371190825),(1064,8670987645269411512482),(1065,7342534366232986308240097849524228),(1066,972894631594852509),(1067,215511728971806),(1068,767592343199653063989620260905),(1069,30575956024762526722328565548457975909),(1070,1153061708111863998),(1071,69518843010063815517454391),(1072,100066833662009),(1073,23576857594774246886965252),(1074,1376393),(1075,22972025741072761161400324),(1076,68915560935099089902870676),(1077,9408897926870947217567),(1078,1531274456545533971),(1079,1035953272848670804),(1080,1153061708111863994),(1081,1153058409576964308),(1082,7859159751647963676825),(1083,1441185969377550365),(1084,71939794188743396130357413),(1085,76775977060022134693118070),(1086,8781713157805590405283),(1087,1031441425274200245),(1088,24025849959),(1089,22818750469),(1090,9187514495932958556184),(1091,487303957775044286252099219830668737527812),(1092,23220150301),(1093,70729761348287922366070938),(1094,15385134061506269716515),(1095,14094366416893698367605),(1096,15704514671),(1098,15532708014095946129443),(1102,75264413966151873243570345),(1108,127558852354211),(1111,2474746160557424380955073918197801),(1117,581900735205799585091115524244),(1119,616563963442876801527791919272),(1125,98967321649204),(1133,128654940889140),(1134,9187537021628751446184),(1136,5050847417241765103698614896738440),(1138,127007821570211),(1143,1044962121438879913),(1147,15301779561),(1150,7018233716319447848265473833271319),(1154,136354878750825),(1155,1053967671895695517),(1156,1071985919501590726),(1157,3481969),(1158,1040457421293019305),(1159,1031443076219437204),(1160,7382368288),(1161,2801767),(1162,572017632795385911),(1163,4686022497655016841269),(1164,15906726044),(1165,495453140528414790),(1166,140204444598462),(1167,3383607),(1168,1062978718837366954),(1169,210015244697710),(1170,8523669605),(1171,1612347497383387177),(1172,22952861814),(1173,11363716796102272720937),(1174,14832804012),(1175,96723252885480941202432053),(1176,129208120131762),(1177,23690330153),(1179,71032509442646526804844697),(1180,878300893853974677),(1182,3481957),(1183,1062975421309026341),(1184,77077692010589831262847148),(1187,108504892618946119511457833),(1189,125908175700131),(1190,17181548747),(1191,633902373673478101781436604457),(1192,8560329705973794463902),(1193,13355992209000575574090),(1194,22952271951),(1195,13355992209000575574058),(1196,1071985917487964323),(1197,1148549312122773662),(1198,8523333654),(1199,468430992873807913),(1200,3449175),(1201,13134604255219493412900),(1202,130307430326466),(1204,572017632997081191),(1205,1121496924677259414),(1206,22952075343),(1207,2474746160557239751384750237343782),(1208,140753260814524),(1209,1044962122512498852),(1210,1153058409308528856),(1211,1031441425811021977),(1212,572024230805094492),(1213,3383679),(1214,55012766304913394867011634),(1215,1121523865061073065),(1216,129757137559733),(1217,3416405),(1219,876647),(1221,1396149973036736537),(1222,11437553313642615029798),(1224,846779546430947482),(1225,15906676892),(1226,8117540287063797637315),(1227,11400637341586013569074),(1228,3481897),(1229,1121500773102297238),(1230,15302197353),(1231,8671001156070239936699),(1233,1612349146718330978),(1234,104466155479194),(1235,69520023853916902279889046),(1236,210015244697659),(1237,846777347407585433),(1238,1148531167496462499),(1239,130307833233565),(1240,1071984270166769859),(1241,202317052551247),(1242,140753260683452),(1243,3416421),(1244,210015244730423),(1245,3416373),(1246,97024783553267580026011707),(1247,1153058408301519029),(1248,50583239565337),(1249,25636626539),(1250,70126220964859117508559014),(1251,572024230805037148),(1252,571989592027619350),(1253,210015244730430),(1254,52175931251064877805775092043758395442),(1255,1148521271623344282),(1256,8781695141208057634985),(1257,8449626718586067787959),(1258,1044962122311393471),(1259,572024230805094470),(1260,3137568),(1261,572024230804701216),(1265,35665377961693285970026518),(1267,66498779337643691785601181),(1269,14094366416893698367610),(1272,22952271942),(1273,571987942693027878),(1274,71939794188723605458084010),(1275,109412288162616966606446627),(1278,553973544183447574),(1279,25703661638),(1280,990910679572709445),(1281,15302484165),(1282,1153058408301502617),(1283,8560081976655388672039),(1284,127243279892103603696345124),(1286,3407964),(1287,202317522337833),(1288,63777849122836),(1289,1441184320042999840),(1290,572024230804766782),(1291,210018935758907),(1292,11437512784544503603222),(1293,3383639),(1295,69827176489022),(1296,38552297681425854010849563153781817506),(1297,7382728745),(1298,60480119693410),(1299,636371306339849827826594889924),(1301,195720049893381),(1302,13691756725),(1303,70126220825230486764150952),(1305,125355802558629),(1306,1035944474608599142),(1307,2883609),(1308,1441184870067265577),(1309,13208440772759567261734),(1310,32439284211732),(1313,24696913961),(1315,1121499673590669476),(1316,9187518997331482943641),(1317,58830650515497),(1318,1153058409375244457),(1319,8523825255),(1320,102816485245076),(1321,15839494205),(1323,131405465313438),(1325,7010605014608973611157),(1326,22012551236),(1327,1076488969238724799),(1329,22951682073),(1331,6778331161),(1332,8486322028005897003060),(1334,1153038615817199803),(1335,93091014622876103306715156),(1336,9150575969589102051476),(1337,4501537042519411966002),(1338,2810167),(1339,1040457422098325685),(1340,25636626542),(1342,9445854488505645203624),(1343,69825901404198),(1344,3137847),(1345,314473646274547786197221392422),(1346,4686022464666782285862),(1347,108202919607636519910039593),(1348,35667591805199002915881010),(1349,23623073817),(1350,1720444884563640379),(1351,28253675588),(1352,77379997265994876867526836),(1353,72241988714110318246510746),(1354,614082641722238621718240624804),(1355,11438017255881013657702),(1356,140754602672239),(1357,911220592425490493482633461808),(1358,190225914478684),(1359,13208364209366677110839),(1360,11806672895478556221493),(1362,57181517684774),(1363,98966247497780),(1364,1144050652982132758),(1365,564564737845581523619895107668),(1366,100067638968372),(1367,25703596136),(1368,69519876027731943789232180),(1369,93696289450634738238152742),(1370,2892119),(1372,6174466073),(1373,98967322034233),(1374,1603345245931348036),(1375,3514721),(1376,1121523314969731241),(1377,210563859546153),(1378,1148554809681158360),(1379,69826908086376),(1380,74960263824649927795318822),(1383,1616862093402620014),(1384,28522168424),(1385,4686022498754931515454),(1386,1153058409308037273),(1387,3023169),(1388,8523276313),(1389,4685999976358949240894),(1390,9371981916322646179892),(1391,8523418196279832281269),(1392,1153061708111864030),(1393,100066832883765),(1394,1657424729705660470),(1395,140204444598494),(1396,125908914184373),(1397,195728371417093),(1400,1058471820607897787),(1402,128658296316003),(1403,1121523315305275561),(1404,102266796671027),(1405,24697970798),(1407,8707908163813707686051),(1408,1121523315103834265),(1409,11437512782895303286822),(1411,1153058408301404313),(1412,130307497631957),(1413,3691249689),(1414,112712626946228),(1415,8707894651364685930660),(1416,1040435979809480854),(1417,15436079223),(1418,17047142519),(1419,69827176398910),(1420,202317522313257),(1421,75264192600716638376313001),(1422,1612358492500041766),(1423,1071985919300100266),(1424,1153058409173942441),(1425,1148554809882493118),(1426,1058450378654703779),(1427,450585),(1428,13208364209916567019555),(1429,954846689523851287),(1430,193529482772582),(1431,129206912049330),(1432,93696104703966975552266287),(1435,107212988154007),(1436,8412706208291128705172),(1438,8781713157805590569165),(1439,1058450378587521197),(1441,8154316667875466035357),(1442,1144013265626914868),(1444,4686004478308906418217),(1445,1441185969645985817),(1446,1031449123533267093),(1447,210015244214327),(1448,1121522215793655977),(1450,616565172442550946446215389352),(1451,1042376948876148752476702941220),(1453,14094150241908870299766),(1454,972894631594533012),(1455,1630370142498906186),(1456,100067638968377),(1457,14094348402495188885626),(1458,1657417032050475032),(1459,122607761555607),(1460,1071985919098437788),(1461,71335294344907292147138732),(1462,8449626716386507391132),(1463,22952271894),(1464,93696104730990772742447142),(1466,1720477324451766390),(1467,1044962119022641318),(1468,2883669),(1469,186923755413581),(1472,1153058408100200601),(1473,9408897950511454011578),(1474,115759148765143262889959477),(1475,572020930927616055),(1476,1153058408033091736),(1477,3407957),(1480,13134604254669602922537),(1481,139652204781652),(1483,1153058409308528793),(1484,2810185),(1485,1720475121737449531),(1487,139650460467263),(1488,2883805),(1489,463903750927867945),(1490,2809948),(1492,1067454278904684692),(1493,2941031),(1494,104580791318338383175958620),(1495,24696889385),(1496,1044962122311155878),(1497,11437553347177786826774),(1498,15680214403342544511017),(1499,28522094633),(1501,24696963113),(1502,8523702313),(1503,11437553315291949621270),(1504,1441185969578876969),(1505,1441221703706779689),(1506,1441185969645985833),(1507,60480321028199),(1508,140753327784140),(1509,140753260839141),(1511,23623016525),(1513,70126147164355531113824418),(1515,2883661),(1516,1067478467288015010),(1517,140753260740789),(1519,860289794953273506),(1520,11437512784544503603238),(1521,71637525808823097907388597),(1522,9445881512852389806248),(1523,851279296895164578),(1524,571996610686721521227194974366),(1525,13134550210372348321833),(1526,1477237856945905689),(1528,71939794188730202729169068),(1529,756688303973269527),(1530,22951682079),(1531,127558852329635),(1533,126035018231867608928903218),(1535,13355969691002438377517),(1537,129208187396260),(1541,1035926878865449012),(1542,302093036623995107277892132905),(1543,5172586445540940346929889848639638),(1544,129206844825763),(1545,13134604254669602988077),(1546,13020602547),(1548,1067477920552427668),(1549,72241877939066984071479432),(1551,421987689486400667432672422205757543866421),(1552,8670960623672116846741),(1553,534854479060404833483702321288),(1555,2629664),(1556,129207985995964),(1558,8117526774614708166811),(1559,98966449619093),(1560,71335294344902343740719266),(1561,12101532525202183102489),(1562,4686004483256507359285),(1563,129206710657187),(1564,129206710624419),(1565,2883613),(1566,1441185969578876953),(1568,136355147186275),(1572,140753260683451),(1573,1058449279075770522),(1574,3137621),(1575,8117486226273935401108),(1576,572022027821948953),(1577,959367338091905177),(1578,22952198211),(1579,7859159754946901352601),(1581,60480119300121),(1582,918832191458476187),(1583,64878165934148),(1584,1153021022355955860),(1585,6980075568),(1586,1663175),(1587,2892097),(1588,7382818914),(1589,9445786933411186163892),(1590,1441185969646010415),(1591,302093037177397447083378114610),(1592,8523825231),(1593,3137883),(1594,1121523315305259177),(1595,8744675526429528965284),(1597,8560320698775009517732),(1598,8781708649257959547050),(1599,93696104703966975552249878),(1600,1040457419346272295),(1601,1121500773102297254),(1602,1396185707164540963),(1603,9408879925118163730598),(1605,302093037177424473629817077810),(1606,66799940656189649328455816),(1607,4624948992938567546805386831249571),(1608,140752858087611),(1609,3023205),(1610,495454789661270057),(1611,8707903660214080413865),(1612,75264118597542821405933727),(1613,70729171052474814881349786),(1615,11474424317880851775538),(1616,104466155479210),(1617,69520097573324906304553062),(1618,188573224058888),(1619,13691756731),(1620,3837386691973973590038),(1621,7859159753297432559769),(1622,8707894644217726066852),(1623,8117540287063797440665),(1624,57181517660198),(1625,188031924879512),(1628,959373384130732181),(1629,65288783480752204265234568),(1630,27717001295),(1631,2695489),(1632,574473093789347045242760929416),(1633,1144014372990345268),(1634,1004406083547381919),(1635,71032841529079698275426491),(1637,28253798470),(1638,7859263338287885222045),(1640,843868),(1641,162730472669209),(1642,8781690636507576549542),(1643,16040845470),(1645,8449455562006669320340),(1646,1585366035082215476),(1648,125359560949957),(1650,1040457421158686884),(1651,122608902586519),(1652,5050909321196418182810300444950690),(1653,1121523315305283753),(1654,14094348402491497857142),(1655,1153058409308528824),(1657,170427993727007),(1658,125908309991587),(1659,1144045709810909342),(1660,1026915284316119205),(1661,28186574889),(1662,2842939),(1663,4316871413709347971098),(1664,93091568025198314727579668),(1666,28522119209),(1667,140203504623791),(1668,175926021529625),(1669,126458065027156),(1670,4353683833214512447513),(1671,70730646976620254123032614),(1673,8670992119180412764308),(1674,23623016479),(1676,287220829641380281946078576676),(1677,8523224525002509721750),(1678,1153058409173917865),(1679,696361),(1680,636376444421967965014077939862),(1681,1148549312122437783),(1682,1031425481885638804),(1683,1148544913472151727),(1684,71637267518373420261195924),(1685,1148547112495603902),(1686,8560118008201522495624),(1687,1040432131384615062),(1688,1040435979809628329),(1689,1076489519061254295),(1691,186922681409561),(1692,8634080632029593223327),(1693,636372817165024375201051394201),(1694,860287595661549730),(1695,1071983720276500646),(1696,6936804533563641110676),(1698,71939609694265668242096290),(1700,1148547113099706558),(1704,17047535735),(1705,128658297356387),(1707,127007687327907),(1708,140201558532283),(1709,16644882551),(1710,1053968770869780564),(1711,96722551909212737309032510),(1712,1058471820675113130),(1713,128658296963124),(1715,11806735954675472252982),(1716,14094366441082954178682),(1717,1062978719843868847),(1718,1058450378587398298),(1719,69519433418453166569513013),(1720,17047683191),(1721,8633950029289935356063),(1722,136351656124469),(1723,6936791021115222990996),(1724,13826056389),(1726,11585104751532957933594),(1727,777501304935034430072732221466),(1729,14228742341),(1730,8781650092016168157382),(1731,918837140468826260),(1732,1720501510016548926),(1733,8781704146756165746787),(1734,855786745685713044),(1735,96722551909213838700118118),(1737,9371792766241902772287),(1738,824258248953856148),(1739,579412160151595623244024987686),(1740,9408961002557383753919),(1741,77380661416338824564785334),(1744,8707921672961711890605),(1745,124258908332215),(1747,1445725307294040123),(1748,1026922978145501247),(1749,12655015938598263078962),(1750,8228198220861722239142),(1751,76775607935975732257636522),(1752,136354744139893),(1753,6936804533563976687785),(1754,139654017630367),(1755,1062978719843958959),(1756,106663500767381),(1759,125355600674865),(1760,13577830551331630022756),(1761,124259109585058),(1762,614073272251925641221450678420),(1764,1540357526599286839),(1765,28253872198),(1766,8117540287063797244057),(1767,1035930177400258623),(1768,106663500800151),(1771,25703735366),(1772,1035927976698961979),(1774,8486529211181747109940),(1775,96720780994753460317937718),(1776,1144039657127600228),(1779,531481937547132950),(1781,127007821619363),(1782,1040455773703495846),(1785,14094366441079263150198),(1787,139654621216831),(1788,14094366414690984083574),(1789,1058456975657246874),(1790,7822230227551531991077),(1791,1720503715952058490),(1794,70730573117615506600083540),(1795,1121523864859771033),(1796,8707921672961711906989),(1798,846779546229661850),(1800,139650191056955),(1802,140753260683445),(1803,9150575969590041936053),(1804,927846539149631651),(1805,14094348400292474601590),(1806,873798943896707223),(1807,846779545894019226),(1808,828762948696850455),(1809,129757137698997),(1811,140752253976757),(1813,93700901641123952313409595),(1814,14094150240809358639156),(1817,257522057164172482776452735012),(1819,71032730672951778725888163),(1821,15385134057108626251850),(1822,126456052408487),(1827,188031925256292),(1828,7969853728537095381128),(1831,1035953270701187124),(1832,107598678058756990325989453),(1833,102766516906484831129141302),(1835,1053967671895752861),(1836,1031424932129874068),(1837,128653061865505),(1839,125907236135075),(1840,126941712344346214680379418),(1841,8449455562006669369497),(1842,15495814495159382876186),(1844,76775497467201913567527070),(1846,128658297225300),(1847,13577830557932592152628),(1848,126459139391593),(1849,116558635663509),(1851,1153058409375260853),(1852,819738699293483032),(1854,4686022467965585629209),(1855,8707921672961711882405),(1856,1058473471150555322),(1858,98966247514167),(1859,1031427681043259561),(1861,1067481769849741484),(1866,3136216739298148761629),(1867,11585104749883287658522),(1868,878304194133917875),(1871,1153058409173819545),(1876,3959873561),(1879,11806726938674084610089),(1880,3448935),(1881,1148554809949520053),(1882,9187541524128665608361),(1884,115461086585174478713471094),(1885,616563659809334222686961025174),(1886,9187320822454331687062),(1887,1891581670403719272),(1888,2883615),(1889,855786745887121574),(1890,1441182670775509024),(1891,15533180894256984653874),(1893,9187509997278986649769),(1894,4058752127208773836841),(1895,58830784749609),(1899,72241877939066984071413896),(1900,1026924630970269861),(1901,98967321255991),(1902,13577839558530884747365),(1904,193529751208042),(1905,1153058409173934249),(1906,15436415081),(1910,93700163555178870666461243),(1912,1121522215793533081),(1913,1044961022799544493),(1916,8671001150021382283420),(1918,1067478468093321378),(1919,13355992209000575590442),(1920,1121499123834806441),(1921,1044962122311262374),(1922,1044962122311262411),(1924,9187518984687434784937),(1927,76775423666717570975252678),(1928,1026920782679015475),(1930,93700163555185471024562238),(1931,93091014622876103306788884),(1934,5152311451789907329214400867582106),(1936,954846690664939561),(1937,1026937274548551764),(1942,1153058408100077721),(1943,1071985919232876714),(1944,60480119693360),(1946,69826908110952),(1947,972894631594565790),(1949,125908175741091),(1952,7010587004609114628248),(1953,70126220762173494374244488),(1954,127007687368867),(1956,127007687401635),(1958,125354526933025),(1959,24696963173),(1961,1661861251808419881),(1963,16644866153),(1964,1153042465181704379),(1966,8560320698775479353500),(1969,14094319715),(1970,9408686257138100986029),(1971,136351657132089),(1972,11806943120258331607100),(1976,819747501359194152),(1980,136354743361605),(1981,188024407646227),(1983,1071983720276615337),(1984,1053937981793280162),(1985,571997215297214292179675316372),(1987,819750801170038951),(1989,13577839558530884763750),(1992,1153058409308135593),(1994,1153061707239088311),(1996,136349642858551),(1999,3022940),(2000,753705),(2002,23690395670),(2007,909835989534924979),(2009,14966964375),(2010,9187437916045448650905),(2011,8523224525002509721623),(2015,1153058409308160169),(2017,125358553464925),(2023,1540356427087642679),(2025,1720514711068786742),(2030,1121522215793647785),(2034,1071985919098577069),(2037,103669742715787666444828694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2114708 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ec243814d0d15 0x23dc045831b1326 0x2c0c64085be890f 0x1d2c3a6873d0f8e) (w 0x235c6ba83a506c6 0x18cc3458767070a 0x22c31b86350c62 0x4c41488c9111c6)) (q (w 0x16a447d88b91152 0x113c24384210b3a 0x165464888e308aa 0x17b414788c91066) (w 0x107c04285e111fe 0xc6c4c9808b09f6 0x374453448791ee 0x32c42584830136))) (q (q (w 0xa4431e84c9015e 0x4c427d85ed0c6e 0x23fc11f823d0116 0x214419804b0bc2) (w 0x23dc18d89930266 0x37622a88fe8137 0x4c40a087b50251 0x120c73244df8116)) (q (w 0x18cc11c823f0136 0x37414788c91066 0xc6c2f088ff089e 0xd8a04dc08511ee) (w 0x18cc04d85bf0e56 0x178447f86370c6a 0x23241c388f70636 0x31ea04dc085051e)))) (q (q (q (w 0x1f2413280c7035a 0x212c5ff82390c9a 0xea41d388d70dea 0x20cc2ca809b074a) (w 0x264c27d841f0266 0x113c229808b0262 0x23dc18d85e111fe 0x21414788c9070e)) (q (w 0x1d9c2108bd28137 0x99604581311efe 0x99446b83a50fd1 0x17cc47d858d03b6) (w 0xe1c04d85f10c4a 0xa3c46485950c62 0x13ec20f85e111fe 0xc6c47b89930116))) (q (q (w 0x32c26e409b810a 0x108416884c904cb 0x238c26f825705aa 0x17842f681310136) (w 0x264c04584fb010a 0xc6c243868111ee 0x23ec2ca88a88137 0x16a445c809b0b3a)) (q (w 0x13742624085810a 0x115424183648137 0x1cfc47f8749176a 0xe94581825b0e76) (w 0x235c0ed81a11172 0x11e44188bf711de 0x28b4471832d08ce 0xc0c5288301070a))))) (q (q (q (q (w 0x20cc31b86310c66 0x61c22681c711ea 0x6fc04584b90262 0x22c326849b0262) (w 0x126c0df813084af 0xa3e045864d04b7 0x22c326849b1761 0x20d462a84828637)) (q (w 0x1d244cc872706ca 0xe9439d873f0e82 0xc041c2832d1606 0x18c431984b30606) (w 0x61c41980850c6e 0x235c45c808b0262 0x39c19c89e2883f 0x107c26580cd114e))) (q (q (w 0x22e412088d711c6 0x76c0f981a103fe 0x18c423384f90636 0x11340e388f50c6e) (w 0x95c045864d0262 0x7fc54a4241851e 0x17c13681ab03e6 0x28b41818ccd01be)) (q (w 0x1934098828f0482 0x28f445340df8116 0x238c04580af019a 0x37c16288d7058e) (w 0xd444948a2e8483 0x1d043938a63114e 0x238c60a86311606 0xcb416288d7058e)))) (q (q (q (w 0x90418280df03b6 0x13b45d24241945a 0x22c3188e17099a 0x163c21583f70c96) (w 0x90606f8c150482 0x22c27c841d1c2d 0x1ab212bcc150c96 0x2ea402f89071282)) (q (w 0x13247118e2707ee 0x782147c1c70116 0x10ac22984cd14ea 0x22e451788ff066a) (w 0x9a413b81c90bba 0x18c41d2828f125a 0xb1c471844d0116 0xbb446b8c1507d6))) (q (q (w 0xb1412b824105ea 0x235a06fc0df0c96 0x9a645382419d52 0x24b402f8c190d19) (w 0x294456f835d0392 0x9a447183970252 0x14c4045852f00e2 0x35cc13488e284ef)) (q (w 0x9dc05680fd02da 0x14bc03886490c8e 0x3f629685310116 0x1154227848309c9) (w 0x96439d84ed0ebe 0x74c3db84c5032e 0x35dc196810d1172 0x18c43198adf0606)))))) (q (q (q (q (q (w 0x192432388f51066 0x14c4045852f00e2 0x65e06d852d11fe 0x25843a484b70d5d) (w 0x65c1c284d10f16 0x18c431980ad01b6 0x11340e388330c6e 0x14c429780710c92)) (q (w 0x22c323852d11fe 0x22243b14197874a 0x242c3948abf099a 0x1d2c3a6874f12c2) (w 0xe14516836508ce 0x21431b86310c66 0x9a646b83a51066 0x114c27286bd03c1))) (q (q (w 0x1a3413bc4ed08aa 0x35dc19688b917b2 0x46c1348adf0606 0x71c31983a5032e) (w 0x14bc0388649089a 0x235c29688ff0a62 0x46c13b41978116 0x36341c0868d0746)) (q (w 0x22e40e98a3317b2 0x315c5288d77065a 0x3f40cb88e3072e 0x11340e3863311ae) (w 0x22c29780710c92 0x3f629688ff0a62 0xd1c70e8d1b081d 0x65e29785310c92)))) (q (q (q (w 0x36540e4892d0135 0x14c429780710c8e 0x11340e380df032e 0x13e404d41c98116) (w 0xcf204dc6470116 0xc0c0e98c4f09da 0x229c0458071145a 0x3f40cb81c90136)) (q (w 0x1924323844d038e 0x14c4045852f00e2 0x76c5d8409b81be 0x7261db8b1681bf) (w 0x279a134c1a31761 0x15944c9892d033a 0x67604585611de6 0x229c61e8cbf1865))) (q (q (w 0x30c43281150856 0x29c1d288b906b6 0x71447188d70396 0x193401b87670ac6) (w 0x24b425a84bb1326 0x1494464808509f6 0x36c404584210816 0x37c58142778136)) (q (w 0xa441b1874b0e7a 0x30c447f80dd089e 0x18dc31886330abe 0x1642108833089a) (w 0x22c21185251eba 0x23241c38d751b62 0x235c47183a50136 0x2c0c10885be851f))))) (q (q (q (q (w 0x1d2c3a6873d0f8e 0x374227829106c6 0x18cc1478c0311fe 0x20cc31b86350c62) (w 0x35d42118f5d00b2 0xe9446483870a4a 0x36c4045803711c6 0x193413488d70136)) (q (w 0x36c404584210a4a 0x1cfa06ec2770136 0x2b246538c1f0d86 0x6840cc88b90556) (w 0x4c43ac88ef03b6 0x18c446b80dd0c96 0x108c29288c9010a 0x37604d8db10116))) (q (q (w 0x283a108c8310ecd 0x17c415587f315ae 0xe1c454858d1172 0xdc65c88e30346) (w 0x130425c8f5d0c9a 0x108410888d701ba 0x2324042808b0846 0x37604d8db10a4a)) (q (w 0x996264826510a9 0x3bcc49685611326 0x26c6d8852501ba 0x22c2b2825b0116) (w 0x26c6d8852501ba 0x376292825a8137 0x10ac35589d70079 0x6742ae87e30d16)))) (q (q (q (w 0x57406e864d0992 0x15942f585e1125a 0x18c431985611de6 0x113404d85250116) (w 0x6766cb803c81bb 0x71c3198c31042e 0x22c2118f5d00b2 0x5545b086f6842f)) (q (w 0x1a2c04e8501070a 0x154319819d0d56 0x68c10b85e102ba 0xdc3268bb103b6) (w 0x108c7ae81330136 0x149406e84210422 0x67622681c70116 0x19c42b181cb06b1))) (q (q (w 0x13ec49684bb1326 0x11340e3809b033a 0x149406e84210422 0x1e46bc419d8116) (w 0x71405380c311c2 0x1084292892d0cfe 0x13d443284d90cd6 0x37347ae41a38116)) (q (w 0x19340ce84d90346 0x108410884230136 0x676045852501ba 0x1b1c5418ddf00a9) (w 0x1a044008d9307a6 0xcb42b1815d0d22 0x76c0cc83d7007a 0x684199866b0ce2))))))) (q (q (q (q (q (q (w 0x12c43ac88ef03fa 0x8440ce864b0262 0x14940e380dd0842 0x22c31b86310c66) (w 0x17ba06ec09b089a 0x676149825304da 0x68e045849b12c9 0x71631b898d094d)) (q (w 0xd545cf831915c9 0x1cf448581c500fe 0x37e43fd87fd0e62 0x76c0d085dd02ba) (w 0x68c34683850eb2 0x37422686310c66 0xccc01e81310c8e 0x12d404d8671065a))) (q (q (w 0x23bc04541a38116 0x132c1c28c20838b 0x231c363816107c6 0x1a545a482ab1002) (w 0x18cc3288cc31156 0xf404581310c62 0x234406f89f28397 0x191c31b83590396)) (q (w 0x22c199803d0936 0x37e0e28671065a 0xa6a0e5cfcf11a1 0x76c155858d0be2) (w 0x359c3bf8319112e 0x1fec400873d0d8e 0xd5402a8b9f16ea 0x7140d180df00fe)))) (q (q (q (w 0xccc338803d065a 0x37404d80850c62 0x242c57240df8c8e 0xeac34a8a830ffa) (w 0x218431b86310c66 0x226c53388ac8347 0x21462d41c591a2 0x39e40e78b0283fb)) (q (w 0x61c31881fd101e 0x714430808b0262 0x57402a808b09b2 0xf404e842502aa) (w 0x119c70a815d0346 0x1541c28a2d0cce 0x37403f83030602 0x12cc24d864b0c8e))) (q (q (w 0x4c43ac819903b6 0x26c06f88ef09b2 0x2a1401e41a38116 0x19b432886ab11a2) (w 0x21840d18359155a 0x136406e86370c66 0x37c3ac81db11de 0x3faa06fc08b0136)) (q (w 0x230c45081cb01ce 0x194468688988347 0x68e31b86310346 0x73e46886511179) (w 0x37e045883101bd 0x1de402a83b90535 0x11343188333007a 0x22c42688a1010a))))) (q (q (q (q (w 0x3da210bcdbf1166 0x1c643ad8cd305be 0x213445088b30ee6 0x75a12dc08b0ca2) (w 0x299c45542698082 0x96c13bc8c31132 0x213406f8f4504d2 0x96e045809b01ba)) (q (w 0x1aac2bb829f04dd 0x29346988d2f0082 0x213412d807f117e 0x37c06e809b0116) (w 0x3b84074895684b7 0xfc42c5852d02ba 0x133410a842b0902 0x1f1455f888912ba))) (q (q (w 0x1ffc4b087490ebe 0x2dd408187fb0ff2 0xf402a86310c66 0x1514182428f973e) (w 0x102c20e84bf145a 0x1ec43268c151f5e 0x306c3fd85870b12 0x18c41478b750206)) (q (w 0x37c06e8085089a 0x25fc1a9807f04b6 0x1aac01e808b0082 0x3a2148c09b149a) (w 0x22244ab895d15d6 0x2afc60a8ee107d6 0x1ec43a4875f0f8a 0x1fec3fc87ff0c9a)))) (q (q (q (w 0x40c2f8860f0b0e 0x18c4319828f16ea 0x15406f80dd010a 0x29343558b9f007a) (w 0x34b423f807f04b6 0xd4c020829100f6 0xa0478140e98136 0x1a1a140c07b0c9a)) (q (w 0x1314264866712ca 0x199c263428f8116 0x13e4496842718c2 0x14bc2078071051e) (w 0xa3e04586490a62 0x214148cf9f0c4d 0x22c70a815d09da 0xf41178290853f))) (q (q (w 0x21414f86ab0cfe 0x37c06e80e9051e 0x22c27c84ed0136 0xf45578a8c845f) (w 0x19b406b86ab02ba 0x132406782ef05e6 0x22c0428631045e 0x30c1fb807f00aa)) (q (w 0x193460a825b0592 0x26c06e80e9051e 0xd5470340e981be 0x3a604d808b01d2) (w 0x8be31988fd177d 0x46c78e80f10159 0x8bc02a824709ca 0x1a0c33f873d0ebe)))))) (q (q (q (q (q (w 0x1fec3fc84ed125a 0x3040ea8df9098a 0x1924298852f0a5a 0x13640e786310c66) (w 0x3c601e808b1602 0x39bc31486511b7d 0x37e421589fe845f 0xf431886331e1e)) (q (w 0xa3e04584d90666 0x1a443fe890b045d 0x18c431985d70be2 0x2c04140844d051e) (w 0x381c196803d01e2 0x22c26c83330cd6 0x37412d80e901be 0x2462117c0850136))) (q (q (w 0x8bc14fc67f1b9a 0x37c0788281051e 0x2c0406e80e904b6 0xccc703832d0cd6) (w 0x37e045809b09b2 0x8a43288ad91141 0x3c60e786ab007a 0x9d41388a0706b1)) (q (w 0x1a1c344892d0346 0x8be19681cf0116 0x24b40d18273140d 0x8b2138c1cf0116) (w 0x76c0d1422d96ee 0x9c43458279045a 0x73c1ac88a91dfa 0x19b4020822f065a)))) (q (q (q (w 0x194445541a381e2 0x37c0d1422d9166 0x26c06e825b01d2 0x5ec3eb84d68137) (w 0x1f6c48884f30d8e 0xaac22784530cf6 0x225c45286271446 0x7f4450880f1cf2)) (q (w 0x3760e2815d010a 0x1fc06fce1500aa 0xcb4332834906aa 0x26c2d785ab0116) (w 0x7f6042862681d3 0x1fc42eb892d17c5 0x1ff448581fd0be2 0x18cc43080dd16b6))) (q (q (w 0x1fc02a844d0c62 0x376432808b1042 0x8be45f881f0261 0x208411780dd0079) (w 0x16ac20788650d56 0x19bc04d85af0116 0x349409840dd81d2 0x16da074c0cd106e)) (q (w 0x113404d825b838e 0x34bc12d427181ba 0x26c06d80e711ae 0x96e06e88a7089a) (w 0x1c609880710989 0x5b404580f9166e 0x9ce1388d311a5e 0xa0616283451b65))))) (q (q (q (q (w 0x13e44968a2d04e2 0x238c120808b04e6 0x229a120c0dd114e 0x9c606e88d7164e) (w 0x9ce1e08f41139d 0xe8c2968b2510a1 0x240c554895d1122 0xe5c138857f04e6)) (q (w 0x22c3198241058e 0x90612d80dd0136 0x22c325841b0b6d 0x37422681c70482) (w 0xd446a0425b8136 0x24b451685b704e3 0x96c657827389f2 0x3740e38241019a))) (q (q (w 0x37604d844d0116 0x9ca120c2c50945 0x11340e3808b019a 0xe5c32988e284b7) (w 0x1ab4713868b070a 0x65c07e42739206 0x71c04580dd09b2 0x106c32640fd889a)) (q (w 0x9c42f741978116 0xfdc5168e231706 0xb1c60a82570992 0x9cc07e81970c96) (w 0x71c12d85b7019a 0x37404584d9089a 0x137406e40fd8136 0xb246ab419781fa)))) (q (q (q (w 0x218406f808a84af 0x374117866300fe 0x26c2d585af01fa 0xf206ec08b032e) (w 0x131206fc0db12ba 0x1dac0608ce109f2 0x22c3268d570a5e 0x65e0ae8a2281fb)) (q (w 0x4c411684ed02c2 0x1944479425b8116 0x258441f4273918e 0x2eec0db84f30fa6) (w 0x6de32888271446 0xf8c41f83111069 0x1c544b086c709a2 0xaac3e987db09e6))) (q (q (w 0x205c4618e6f0522 0x119c1398455036e 0x53448c805f02ba 0xe1413c84cb015e) (w 0x96c343868b12ca 0x3f4098849b030e 0x21431881cf06b2 0x199419685af045a)) (q (w 0x26c2d580dd0116 0x230c533889881fb 0x36fc0bf8910836f 0x8b40db86511142) (w 0x11f459c41b782ba 0x2c340d5824b02c2 0x31244988dc31db2 0x15fc0db852d136a)))))))) (q (q (q (q (q (q (q (w 0x19942d780fd069e 0x26c2d580dd0116 0x22ec0a6893881fb 0xb340db89b5161a) (w 0x192c045834f018e 0x246470483a084b7 0x22c4da8c490fc2 0x28e456b8bba84f3)) (q (w 0x13e4261428f845a 0xa3c02a8a6d194e 0x2fa2147c08b070a 0xb4c30c82a7198a) (w 0x1cbc01e802b0c92 0x1f144bd8aeb0b7e 0x1f443e787b10ebe 0x24b41368a0f0fa6))) (q (q (w 0x18cc147868b0d12 0x22c11680850c6a 0x9e4139815d039e 0x192c2d7825b06b2) (w 0x113433280fd0c92 0xae06e809b0b56 0x1b1c5d9871d07cd 0xec43fd88010e7a)) (q (w 0x19bc355803d0e5e 0x21940e78edb01e2 0x3f6337822d0556 0x15428683b91265) (w 0x19444508c5102fe 0x96e116863104ee 0x36a45e082611351 0x18c414d83b900aa)))) (q (q (q (w 0x19441558085089a 0x24640658b3884db 0x14b42eb867f0bce 0x96c14d85f102ba) (w 0x19bc355803d01fa 0x214226808b0056 0x16ac2d7822d0556 0x9da015c0dd0136)) (q (w 0x3124438803d04da 0x198c2d7822d036e 0x16ac045802b09b2 0x40a07ec0dd0136) (w 0x3f46248aad0ca2 0xac33184d9036e 0x26c04585ab0b5e 0x369c5e0402b81ba))) (q (q (w 0x3f665388e30756 0x1d9c47181c911ad 0x13ec49684b51df2 0x17c407e8c2909da) (w 0x175c21184211206 0x18cc2f08579093a 0x2324226808b0c62 0x36c42d688b90a4a)) (q (w 0x3f6015809b01ba 0x22c31880630fc5 0xa343aa4063889a 0xe1c0ee8a390906) (w 0x170c46b88e31592 0x232441986330ece 0x113c22a88b90a4a 0x24b412c80fd11fe))))) (q (q (q (q (w 0x13b404585ad00c6 0xac06e8db10136 0x4c425a8e5e80c7 0x36c4045892d00c6) (w 0x112031c0dd0056 0x33cc0f083ad1ef6 0xcec318873d12c2 0x23240428cfb11ae)) (q (w 0x3746d885ad1172 0x23fc22984550136 0x6de015818701fa 0x2144818891109d) (w 0x36c42d688b901fa 0x3f6015809b01ba 0x36c21581fb181d 0x1f4c4b084d1099a))) (q (q (w 0x6dc2bf80fd1486 0x22e429280850c62 0x36c4045864b0b5a 0x3f604d802b01ba) (w 0x22c07e8767036d 0x3740158db10a4a 0x156413240fd802a 0x6de04581311326)) (q (w 0x2841708421127d 0x3712050c08b015e 0x13242108767014e 0x229c1f481750142) (w 0x1f6c39887730d8e 0xaac52187d30fb2 0x6dc34683850676 0x18c07e81310c9a)))) (q (q (q (w 0x149446480850116 0x3746d885ad1172 0x28da015c02b0136 0x242c0fe4063957e) (w 0x6c286409b8ffa 0x1e8c22484170c5e 0x1e3c4b0825f1216 0x214050c4311226)) (q (w 0x7bc47a802b11f6 0x24b43418270814f 0xea442540dd819a 0x212c30481e481fb) (w 0x18c40908483023a 0x113c22a80850c6a 0x1a24584868a836f 0x17c44d141c98116))) (q (q (w 0x113431a85270bae 0x36c401588fb010a 0x29c6d885e1014e 0x29c44088fe814f) (w 0x212a053c02b11f6 0x244c47d41dd874e 0x29c3e087270056 0x57430888f8814f)) (q (w 0x79631a8c6883c3 0x6dc2728cfd1af9 0x18dc31986af0f7a 0x6de5d183a51026) (w 0x23120f7cd991645 0x57401581e51ade 0x27477187e5014e 0xac59183a303de)))))) (q (q (q (q (q (w 0x1f9c02a844d038e 0x29c355808b050a 0x1a14340866a83cb 0x268c7c541fd8116) (w 0x18d477883d702ba 0x125c42f88d284b7 0xac053863302ba 0x300c3a9878684bf)) (q (w 0x9962938db70bba 0x71c042825b04bd 0x1ff448587fb0f7a 0x113401586311c36) (w 0x29c31981e5007a 0x130c323856084b7 0x1b1c4978ca70846 0x96c4008fdd109a))) (q (q (w 0x1a0c1328dff1ac6 0x71c01586330cd6 0x794226808b007a 0x3b0a12dc0a703fa) (w 0x2b9402a83e30746 0x78c19d8bc30556 0x3e2c2b986bf03b6 0x20043de890b0d8e)) (q (w 0x19946ff87fb0ffa 0x18d431886330d0e 0x16c40fe8385007a 0x3e2a12fcd6302ba) (w 0x7843f28ae5036e 0x200448586c7125e 0x96402a8ced0ffa 0x13e44968683194e)))) (q (q (q (w 0x5746b1825f09da 0xac04286310c66 0x1134045803d038e 0x96c2d8838503ca) (w 0x2e7c1b141b7814e 0x1fe402a8749139a 0x69c3488ca71b86 0x199421185f1046a)) (q (w 0x36dc2bc85d70bba 0x16c40db8527050a 0x18c431981fd04b6 0x22c01e81c70c6e) (w 0xe140f2844d014e 0x1b1c5e18790836f 0x33b43fd880112c2 0x1546b186310c66))) (q (q (w 0x16c433187e7050a 0x1ffa0f0c08b007a 0x37fc0bbc7fb02ee 0x136401e802b0c66) (w 0x9920fec08b014e 0x6dc0f081fd0bc2 0x113405381c70056 0x32ec55041b783ca)) (q (w 0x153c1d586c70066 0x4c402a88651002 0x19940c086910fc6 0x92c12685b10cc6) (w 0x24b403c85f10922 0x175c2ee826509f6 0x149c2f08c290886 0xf40e386310c66))))) (q (q (q (q (w 0x37fa03cc1c90116 0x1e40ae8181955e 0x18cc0f2803d036e 0x29c0158085089a) (w 0x214319818080f3 0x29c01e815d0056 0x23c432888c48303 0x71e36787ce836f)) (q (w 0x18d40e4ca251189 0x79651288f083c3 0x78631a81e10ca2 0x189a0fec0850c21) (w 0x7f4125cb2d0faa 0x29c0ae802b010a 0x9664a3892683fb 0x8b419681cf036e))) (q (q (w 0x3cb45c087e504e6 0x22c31b84d9140a 0x1aac59183a303fa 0x1e4053802b0302) (w 0x7f62f881e08303 0x3aba12dc5bb17e1 0x14fc3aa822d1542 0x9541b180f90e92)) (q (w 0x18cc11a81a70f9a 0x3e61c280550c6e 0x177c32385331a51 0x53403d83cb01f2) (w 0x24642f480190a02 0x11340fe80f704b6 0x26d4624802b010a 0x1e404580a70302)))) (q (q (q (w 0xf42fd81e081f3 0x1e4015808501f2 0x2b4c01e40f9814e 0x18c431980f90d56) (w 0xf207cc0a7010a 0x69e2f885fb123a 0x7f631886330d25 0x1e4015808503c1)) (q (w 0x6dc05380f9034e 0x2cb207cc0790056 0x18cc6c487ff157e 0x17ec04d8692834f) (w 0xf40d386310c66 0x3e470a86ab0056 0x26e04580a70302 0x320c0ed8acf1639))) (q (q (w 0x38446e78da90bf6 0x385402a86ab007a 0x22c318863300fe 0xeac02a40f98746) (w 0x6de3b78456834f 0x18c431986511561 0xd3410b41e1810a 0x76c19186650cce)) (q (w 0x1a443fd87bd0ae6 0xb340f088f11bc2 0x69c62483b1039e 0x18d431886330d1e) (w 0x6041d1802b010a 0x78603c80a70116 0x17c4042863503c9 0x78401e83a3123a))))))) (q (q (q (q (q (q (w 0x1e40c0809b01f2 0x7220f2c02b014e 0x24742f881e50ca2 0xe8c07c81e1007a) (w 0xac04286350136 0x26e053818100f2 0x1b4406e8131195d 0x2814066828701f3)) (q (w 0x79604581c989b2 0x287c10bc65111e1 0x1aac01e81e115ba 0x22c26c8633160e) (w 0x29c03c809b03ca 0x2b0c0fe42558056 0x2143288c0b03fb 0x23c46f081fc84b7))) (q (q (w 0x21401e81e104b6 0xac0f28255045a 0x216053809b00f2 0x73c2ba8ba3042d) (w 0x26d43f28055070a 0x22c04286ab1892 0x26c0f28255045a 0x1e401580a70302)) (q (w 0x13641aa80e88057 0x21659388a080f3 0x212a036c2cf00d9 0x29e11e809b8472) (w 0x158a074c0af05c1 0x212a0c0c525037e 0x3ebc16a41bf8bf2 0x796142887283c3)))) (q (q (q (w 0x2f2413582d7087d 0x1a240a88b0d0742 0x32e469441fd8d0e 0x17a449682d70262) (w 0x275442e42179232 0x3a04310425595c2 0x7e416684910652 0x149458d89d1121a)) (q (w 0x3d14134425b8b56 0x3d140eb425f9582 0x290c6498bea83af 0x7fc1298c8e84cb) (w 0x14b40128dc30bd2 0x1a22012c2cd00fe 0x317470f41b98372 0x9a627c892d194e))) (q (q (w 0x1502136c0af1401 0xac56d40038006 0x227434f832884e7 0x3d0c02084d90216) (w 0xd3469381f915ee 0x2ec43342778b5e 0xe8c1b14279816a 0xb3e0a18166851f)) (q (w 0x3d2429285ab1441 0xb7e1b085c085af 0x326a164c2c919b5 0x3512176c077078a) (w 0x2f1a177c0150872 0x18c3ec431182ba 0xc660ae80638c4e 0x176a14ac2951f0d))))) (q (q (q (q (w 0x156c53c431b88be 0x1e7c4b0897b13e2 0x34c23943398f46 0x139404b86de867b) (w 0x1d441da828916de 0x12943be897b1436 0x24240ae42898cb2 0x8e443343518be2)) (q (w 0xb041adc455089e 0x1f0c38285bd0b7e 0x16cc4388c6a8583 0x75e56081d686c3) (w 0x152a1d0c9d90e5d 0x288c3d188a30be2 0x3dc455c850504fa 0xaec33e84ef0116))) (q (q (w 0xea64308055074a 0x1aac01e89c70311 0x31d41a987950cde 0x19f427784db0752) (w 0x23420c4c07f00aa 0x4d409243a983da 0x196401e40938126 0x189a09ac0550086)) (q (w 0x267414843b582ba 0xee633084cc876f 0x12b2008c0110701 0x8ca1e5c021003a) (w 0x20e04185d704ce 0x3e0a048c0910629 0x8ce298852f017e 0x23e210ccf050431)))) (q (q (q (w 0x105413c85230a3e 0x357425284a917f6 0x243a133c9830116 0x31fa1e9c9930196) (w 0x3d4c7c543e78566 0x237c0ae88d3070e 0x1f9c1428ee50fca 0x22d403c88c50d56)) (q (w 0x11fc37a43f189ea 0x7bc4628911002e 0x1a1c3458993073e 0x20ac27684f109e6) (w 0x1f9c46f828502fe 0x3b8c54b40178d56 0x1cf44858bbb116a 0x5c54587a30f4a))) (q (q (w 0x1aac3f3828502ba 0x22d200bc3f11146 0x23143638d1d1a12 0x14244e083a30f56) (w 0x1aac0f284ef0f7e 0x288c45a43f182fe 0x5741f888a31d3e 0x23a427786ab03ca)) (q (w 0x13bc2714017802e 0x1cca1f8c01711d2 0x2214265440f9a0a 0x18f447480af0162) (w 0x46447d804b05ce 0xe3c32185190a2e 0x1ec45048543027a 0x9943e9840b08d6)))))) (q (q (q (q (q (w 0x1944276882b0c5e 0x82440181bb0676 0x200c20782ab11e2 0x237a08cc8f10412) (w 0x23a4277807f0896 0xfa209ec0791626 0xcda0abc3e302ae 0x9960e68993145a)) (q (w 0x138219bc08b0da5 0x1c1c35741dd83ba 0x108c4bb440f8cf2 0x106e1628930882f) (w 0x17ec155859f1e61 0xccc1ab88d9115a 0xea220fc8d30ce2 0x5742fd88d311ba))) (q (q (w 0x1e943c0890b15ca 0x13bc25085050f46 0xb5c4f543a991b2 0x2b943e7897b1ad2) (w 0xd5c1aa83d71122 0x136419988d90cea 0x126c0c0841e884b 0x109626c84250262)) (q (w 0x10942f08bbd11a9 0xccc46c8357115a 0x10c466442589b2 0x4c420f8b15033a) (w 0xa7c2f386470c96 0x73c26c833306ae 0x32520cec68106aa 0x22b214fc8d51122)))) (q (q (q (w 0x13b41ab841f9446 0x9b417044278d1a 0x1a643fd873116ae 0xcb421383850d06) (w 0xa7c0ce85a50376 0x22b419988d911a2 0x19ac1aa88bd06ae 0xa542ec426d89b2)) (q (w 0x17ec469852d0b1a 0xa7c0ce826d0be2 0x19ac19988d911a2 0x22f41ab88ad09b2) (w 0x34620cec42506aa 0x22f44668b9f15f2 0x233c1ab83a884db 0xb8602988ce853f))) (q (q (w 0x2344414815d083d 0x13bc14f86ab05c2 0x235214fc8cf06ae 0x20a42ca88d30622) (w 0xa7c3368cef1d3e 0xc463cb88ce853f 0xc4427783390a09 0x233c14f86ab11b2)) (q (w 0xc4676087de853f 0xa7e14f82e111a1 0x5745728eb10fa5 0xb8646985b3050a) (w 0x2354624887104d9 0x23440e781bb1496 0x19ac15582e10b56 0x3cb4456866f065a))))) (q (q (q (q (w 0xa7c26c8a05117a 0x23540ae8c9485c3 0x94c19e86da8753 0x24b449b82d51b86) (w 0x14b414d85f11fca 0x236414f84d90b66 0x1aac0dd826d0b4a 0xb640e78ae30556)) (q (w 0x22b417088d10752 0x13640ce8670839f 0x73e0e7819d853e 0x2b943e7897b1fa5) (w 0x234c35588d90bf6 0xa7c26c81cf007e 0xfe170819d0cca 0x234c355892511b1))) (q (q (w 0xfc2d88ceb11a2 0x674332829f09b2 0x136407c403f85c2 0xa7c06682e101f3) (w 0x22f207fc29f01fe 0x234a01fc0ff007e 0xfc44d817f1082 0x22341d980e081ff)) (q (w 0x22f4013867509a2 0x285c62a805500fe 0x1aac46c8b15197a 0x1e8c4b087a11036) (w 0x5fc286879f12f6 0x226a0cec03f1136 0x23442d1803f0632 0x312410b81fc839f)))) (q (q (q (w 0x6747c881cf0a5a 0x3fc2d788a911a2 0x212c16f84ea833b 0xe9c44483e90552) (w 0x23340aa8387187a 0x18430b87e70a02 0x2354106815d0d32 0x1f143af881b1796)) (q (w 0x1b1c3cf897b0f42 0x226c0bf850d0f56 0x2d8445e85250b5e 0xfc07f819d078e) (w 0x1aac19c88d880c3 0x5fc286819d00c2 0x18601f889b01fe 0x136c63a84ef1ca5))) (q (q (w 0x1e8c3c08061119e 0x226c07f817f0a1a 0x1e942864061807e 0x5fc03088ad0956) (w 0x6762d5803f1136 0x674030803f0389 0x14b412a403f81fe 0x1dd416182c080c3)) (q (w 0x123452b40ff8cf2 0x6762ee85d91b6a 0xcaa0e2c2d31c6d 0xa7441e837b059e) (w 0x59a0e7c2cd0532 0xdec0fec3830736 0x9561d784d6842f 0x9b6098899500e1))))))))) (q (q (q (q (q (q (q (q (w 0xe422c845d0be9 0x5e6128824d02f2 0x7f616681fd035d 0x10ea14cc1bb0ee1) (w 0x126c0f985931bda 0xbb214dc6470262 0x13ec134429d82d6 0xa7e15c863c84d3)) (q (w 0x27d415cc24d1259 0xb02161c68d0583 0x2c3a160cc490cfe 0x3346bb42cf8a52) (w 0x2ba421186c485bf 0x26ac10542e18c8e 0x82e1a382c5145a 0x21f2048c0950121))) (q (q (w 0x157c71140958a6a 0xbb626486cd0846 0xb141938507134d 0x30ec72883c88633) (w 0xe4417243398a0a 0xea60d6807c867b 0xece22a844f10cd 0xbb21f4c03d1205)) (q (w 0x154471441f969a 0x109e2778e6c884b 0x10fe26c85b30665 0x1aac21f835914f9) (w 0x110e29b8dc2887f 0x19443ba87350869 0x115e10688db0566 0x1d7222ec7891145)))) (q (q (q (w 0x3cb45b0845d08ae 0x11fc2138795087e 0xfc1c28d530746 0x1a2c30c86a714be) (w 0x2b9c648879b1f2a 0x109e276807f0d56 0x1654336834d1339 0x1ff448583b4887f)) (q (w 0x115e53c83e8876b 0x11760ae8aaf02ba 0xc42012c0470049 0x1e3c4b0890b0f46) (w 0x23c427984f113e2 0x275c2fd86011056 0x89461140478cea 0x3af4451884d09b2))) (q (q (w 0x225426880db01c2 0xd3441582cd12c2 0xc463e9876281c3 0x10b445a80e10f46) (w 0x23c408c84f309e2 0x18043018c0b1056 0x19d40238f350bf6 0x1fc22e80251aa2)) (q (w 0x292023c42707d2 0x10fc1da40a58d56 0x354410683e91be6 0x361444540e1814a) (w 0x100c2038a9d1c1a 0x13e41348dc30a6e 0x186c16684ed0d06 0x37cc3fc875f09fe))))) (q (q (q (q (w 0x354410683e901c2 0x86c26440e1814a 0x370c1fe83b58986 0xdea201c0150936) (w 0x16fc08340118022 0x8341668011046a 0x255c17b401182ba 0xcb41a6834f1ed2)) (q (w 0x8d40d0836b0646 0xe1440086c702ba 0x1fc20184430022 0x1ff448580e1059a) (w 0xfa46f987f90f8a 0x354c0528d51041a 0x101e3838e6085ef 0x19d42778b1312f1))) (q (q (w 0x2c6c0e8442782ba 0x1fc29285ab0c9a 0x313453c41d1859a 0x37fa216c03d02ba) (w 0x110e01e86750dfa 0x346c04483a301bd 0xd3416681f91e12 0x1fec4b0870881bf)) (q (w 0x19d432b846b8d22 0x37c01e88e90bf6 0x1aac3cd80a488fb 0x13bc36484e28903) (w 0x36243fd89611c8e 0x14fc19281db0746 0x138a243c675069a 0x121c06d84ef0352)))) (q (q (q (w 0xf41a682cd16a2 0xfbc06f848108fa 0x33042f080f28353 0x7c41908b3f055a) (w 0x3ce166810b1a5a 0x17842938cc70ac1 0x136c0798325090e 0x1fc780834d059a)) (q (w 0x6a4331847d007a 0x37c24084430f36 0x206466040df87de 0x4a41c040f38732) (w 0x15e20d4c5330b9a 0xc9c054840507f6 0x178433285ab100a 0x7941eb86e30a4e))) (q (q (w 0x1fc06f82cd19ea 0x248440a8380855b 0xab406f85b287af 0xdf440a85d68887) (w 0x2cdc006816d0be2 0x11f606d86750276 0x175c3c685e71b09 0x3d40628d330642)) (q (w 0x2a4200840508fa 0x54a062c52d059a 0x101427080ab09da 0xe6c24c8495089a) (w 0x2cf402f405b80b6 0x1fe43af805b1232 0x97406a8183004e 0xe8c1df82eb1fca)))))) (q (q (q (q (q (w 0xc9c19285830b0a 0xf427f8675018a 0xb3435586650cc6 0x21943d7852d00fe) (w 0x10ac6e5405b81be 0x183c01385490ff6 0xf0418e8039007a 0x3561d183bf077a)) (q (w 0x329c40a894d0bad 0x11f65a1847684bb 0x17c42c188390019 0xf433a847d04ba) (w 0x136c33780d510ba 0x24c402d879b0a5a 0x97206ac443059a 0xb34191847d0b06))) (q (q (w 0x3232243c79b0a5a 0x31412e84770296 0xe401e84ff0c1e 0x121c1df83bd0782) (w 0x16c3cd80d5069e 0x24c429687af10ca 0x16e06f82cd0886 0x10ac06acdd7004d)) (q (w 0xf4307858b0887 0xe8c1df83c112a2 0xd421dfc52d00b6 0x25ec4f886910856) (w 0x19d43d1879f12c2 0x31419244778cb2 0x3c8445840c5859a 0x3f0c062834f09de)))) (q (q (q (w 0x1a3c27f84770a0a 0x19401e87af01be 0xab41668931077e 0x1ebc61c406580b6) (w 0x73e1de81ce818b 0x391c38480991f15 0x1fec3fe89611216 0xe8c1e0803d0d2e)) (q (w 0xef606f899d0116 0xccc0548db5166d 0xd3c2e884db0c9a 0xef41958ec3042e) (w 0xb342f881cf040a 0x19402d82ad01be 0x29fc51a405b818a 0x25841a781db1c8e))) (q (q (w 0x36c3fd83250656 0x85e33a800d0d22 0xefe1a785fb1469 0x1ec12881fd064a) (w 0x7f606f82cd040a 0x85c0fe83bf1d85 0xb3448e803d1aa2 0xefc4d341fd80fe)) (q (w 0xef401e895d01b6 0xb340fe83a30782 0x31402d807f01be 0x3e5202dc2ad00ca) (w 0xa7466b40658d56 0x1aac1e086a500ca 0xb346f5842d018b 0x109c01e41fd80b6))))) (q (q (q (q (w 0x29602d81fd014a 0xf40e88d5108d5 0x2947028cf5018a 0x83403f80df059a) (w 0x188a02dc05b02ba 0x19d400640a5839e 0x37e1668930818b 0x6720e7c3950bc5)) (q (w 0x17842938dc304a6 0x12520e8c05b059a 0x17ac0d7849908c6 0x32b430d843d0d02) (w 0x9a400a8c9103a2 0x13fc0d0819903fe 0x16c16681a50c9a 0x29fc4858edc835f))) (q (q (w 0x5746ff8d0f0ffa 0x746738803d0cea 0x46646281191169 0x17c408c885b1b81) (w 0x1394275844d0bbe 0x312c190831d0236 0x20543af890b164a 0x3ae40ce87f90ffa)) (q (w 0x35440d78e7103a2 0x7fc0d281a103e2 0xf433a82cd03b6 0x26bc008411980fe) (w 0x16c16682690d1a 0xbdc02d40119aa6 0xe8c5e282fc833b 0xe141cd819d0706)))) (q (q (q (w 0x1f1448586c70022 0x37cc3fc87fd1002 0xf433a82cd02ba 0x3b640e2419d80fe) (w 0x1fc0ce85351896 0x3ae46f9419d8232 0xdb40b3832a8343 0x7120b3c2cd0736)) (q (w 0x442f4853503b2 0xb34134807f0d1a 0x242c3fc87c500b6 0x14d40e240118ffa) (w 0x17ec4b488b6834b 0x6940b38e71033a 0x195c0d080111db2 0x46403f803d0cea))) (q (q (w 0x5740d888f88023 0x76402c80d682cf 0x22d20cec1a51db2 0x67400888f102ce) (w 0x9a403f803d06be 0x4608c805b059a 0x94c0238a9d07ad 0x16543af845d1872)) (q (w 0x68470c884d0ff2 0x354427f832300da 0xf433a8011069a 0x4608c805b059a) (w 0x2b040b3c99d08b9 0x16c00880251e92 0x6862d582108023 0x1ff44858ee50c4d))))))) (q (q (q (q (q (q (w 0x1b20d2c03d1bfe 0x6920d7c34d09ea 0x29458f41a582ba 0x6bc0d282531ac2) (w 0x44295894b0342 0x16c16680150232 0x692008c03d0cea 0x4c4371803d0cea)) (q (w 0xb340088dc30a4a 0x167451d40a580b6 0x34b477081db165a 0x1ffc02087bd157e) (w 0x3c0427a85b10ff6 0x19d40528dff069a 0x1b8c6e18525007a 0xb3402d80110262))) (q (q (w 0x9ec12382ae814b 0x4661cc85e9049a 0x14dc1fe80e10985 0xb346e181310343) (w 0xa2c44b41a580b6 0x1b1c66e8f6914de 0x1ffc4008731157e 0xe141d18d890ff6)) (q (w 0x36e441e80d71d76 0x11c0578c2f1972 0x46449684ff098a 0x213455d81a5165e) (w 0xb340ea8ee50b66 0x4c403f803d0cea 0x46600880a500b6 0x15cc66e828b1145)))) (q (q (q (w 0x1ffc2f887bd157e 0x76c6c48f2f0ff6 0x3af41c283a306d6 0x32e46dc80d71d76) (w 0x4c403f84c50986 0x16547808dc30a22 0xb34597834d0ce2 0x338419f41a580b6)) (q (w 0x6920d7c4f90cfe 0x11c0d784c50182 0x4c401e8675165e 0x4405282cd1b86) (w 0x16543378d5109fe 0x16c08c834d0ce2 0x446e181310342 0x11e052805b059a))) (q (q (w 0x384201839b1cad 0xb346e1807f0a6e 0x3c0407940c180b6 0x11d424a40e180fe) (w 0xe426485f108b2 0xd46dc80c5107a 0x3844d380db0276 0x13fc098803d194e)) (q (w 0x198c33384d90082 0x304597843d1892 0x11c00880a5059a 0x1e9c264404780b6) (w 0x11c06b868d1972 0x3045978dc30262 0x16c1668011014a 0x46c1878d88808f))))) (q (q (q (q (w 0x93459f83810746 0x11c2768683125a 0x16c16680c11892 0x294008803d0cea) (w 0x11e580825e8023 0x30609884d90c59 0x1fc023802502cd 0x4602d8011014a)) (q (w 0x335c7d98b111a71 0x1942408c490c2e 0xf0402d86ab123a 0xb3413440258022) (w 0x2a052c02500b6 0x124c14e83991eca 0x2474032892d1892 0xb3401280a50d56))) (q (q (w 0x4600883c100b6 0x36d2012c61519ed 0x14b40088025078a 0x176a02dc1310662) (w 0x19614b8e0d102a 0x246406b836b0bb5 0xe40b68d131972 0x34c6fd892d00ca)) (q (w 0x4c419882d50022 0x1aac624403980b6 0x340201cc03900b7 0x1fec05782290e62) (w 0x36242648b6101e2 0xf423780c10cea 0x312402d8ca70d06 0x14b45788011007e)))) (q (q (q (w 0xe041c281310662 0xb5419880390baa 0xe6098807f0746 0x1961e283c30015) (w 0x98c02580eb0c79 0x13c478b800905ce 0x3c540c583150452 0x54c22880af16c2)) (q (w 0x13640c140098266 0x1382052c1631e6e 0x17c47a740c5889a 0x3c5400480c50bbe) (w 0x35c614845101e2 0xac429983eb007e 0x1cf43988c49165e 0x242c3fc875f0ff6))) (q (q (w 0x2c5433a86950ffa 0x2602d803d0022 0x24276867f1759 0x1a543fc875f014a) (w 0x16c01e8b150cea 0x1fc1d180111892 0xdcc1b485330262 0x2e2004c039165e)) (q (w 0x312a00cc2530032 0x127a01cc009102a 0x2eec45540a5802a 0x6740ed830d0173) (w 0x1ff439e890b014a 0x188c34d83bb0ff6 0x26b401e8b150cea 0x35ac490846f0be2)))))) (q (q (q (q (q (w 0xe438d8825012a 0x14d41298c4b0032 0xfc03f8009186e 0x34a004c3a30022) (w 0x44012847300b6 0xdd4597853502d2 0x132200cc00906ee 0x34c18d40399e5e)) (q (w 0xe402d891909f2 0x27c09486e3004a 0x5a459780190262 0x44004837506ee) (w 0x17c3248b3e8013 0x3cba00ccb690012 0x1b6c09884c9133e 0x202c00c40258012))) (q (q (w 0x176a00cc009004a 0x6401cc47b08e2 0x329c4fa4019804a 0x2440580391232) (w 0x24e46178a5a804b 0x177c1fc84c309b2 0x4c432482c705aa 0x9400c80090db6)) (q (w 0x2cbc04f8382804b 0x2436d8019004a 0xdc42e6868c8033 0x2436d8dc30032) (w 0x9600c824d125a 0x6201ccdab09a1 0x2e1453440a58572 0x199c33a822b1c36)))) (q (q (q (w 0x3c440c87dd007a 0x10403f891d1892 0x1b8c128803f0f2a 0x14b471e85110262) (w 0xdf400c80111b86 0x2cbc05280c1004a 0x2a062c0090db6 0x13fc0c2849502e6)) (q (w 0x942ea8251123a 0x1b8c2618ce108ea 0x4c42628db91972 0x30400c80c5087a) (w 0x370c29680a5165e 0x386a012c0090db6 0x19d421584391bae 0x13fc01e8b151b0a))) (q (q (w 0x24008891d0bce 0x642e7802505aa 0x31626c8936814b 0x4462482c101e2) (w 0xdbc16a82c70012 0x3722069c019004a 0x1fec3d88961157a 0x20c517863f1c36)) (q (w 0x51c26286670cc6 0x31407d804102e6 0xf458a84ff0cea 0xfc48e8c490582) (w 0x2436d81310022 0xde41b782c70c92 0x102c12880a50016 0x9347d7841d00be))))) (q (q (q (q (w 0x642e787e301a6 0x5ca041c02505aa 0x1324062814701f6 0x2474160891909fe) (w 0x294005808307ee 0x1b6c12881310022 0xdbc16a86490012 0xb0c00c802506f2)) (q (w 0x64012836f0012 0x164405861c8033 0xb541fc8da0804b 0x2a4c19840838c92) (w 0x124400540a585aa 0x12ec0a581e102e6 0xdbc6db84ff0d1a 0x136407d85dd165e))) (q (q (w 0x64052853316ba 0x2e02d80110012 0xfe42e9880b0991 0x2400c80a50016) (w 0x5340a7868c8017 0x9341bf400b8016 0x24dc062c683125a 0xb1c49c84d91892)) (q (w 0x64052800b165e 0x20c02f40d38012 0x3146244083883a 0x2c06980830992) (w 0x2400c80a5165e 0x172c40a837e8017 0x2e00c80090016 0x25844858f4f0395)))) (q (q (q (w 0x19d434887fb0ffa 0x136430a803d162a 0x240088025024e 0x6400583790be2) (w 0x9659784211232 0x132426181410435 0x2cbc163800b004a 0x944058918804b)) (q (w 0x240058b2f06f2 0x20e6398690804b 0xf458a867509ce 0x17c400884ed00b6) (w 0xb1c08d83b50032 0x942ee83f9089a 0x2c59783790a66 0x2944058c2c814b))) (q (q (w 0xde401285dd07f2 0x2c0048b2f0a66 0x217c54787fa804b 0x1e542f8803f0d22) (w 0xf433a80110a5a 0x4ac30a84c90816 0x2c04f83310032 0x2e61b80250182)) (q (w 0xdec00584f9194d 0x9416a83310ba2 0x13aa005c0190012 0x209433a844d0106) (w 0x16c48c803d162a 0x2c946b681430236 0x642f8800b0262 0x30da004c0110012)))))))) (q (q (q (w 0x21ea005c0090f5e 0xfc32d82eb0b26 0x162a00cc03d0cea 0x1dc43d802599d2) (w 0x4401f865b0032 0x26e200cc03d0cea 0x46c275875f0ff2 0x11341ff801906fe)) (q (w 0x205400584730bbe 0xf433a8011007e 0x21ea00cc0090d56 0xf433a803f0cb6) (w 0x10ac1d880d480b7 0xf402d803f004a 0x9443558011004b 0x6600580090032))) (q (w 0x9203bc6490351 0x4400cc01900f6 0x246403b86ab0012 0x36ba041c00b102a) (w 0x205400880830b96 0x838d56 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,252559716987521837669936152580),(2,140753260814517),(3,153935319080980),(4,136904969986235),(5,136904969773219),(6,69827176546326),(7,495453140528185382),(8,16711639223),(9,107214867234971),(11,1148554809614049382),(12,349852481234500233924805368699237835391138),(13,13577272054396206981129),(17,59152998826988956211924557400631296004),(18,628948804370912299476860649634),(19,25636626494),(20,30528513202539431115063314),(21,958539),(22,1531340432813129748),(23,1035920276963319847),(24,77076621887753926919635107),(25,69519950053424308249641012),(26,873798943896756375),(27,70126220964851972696481979),(28,4501537042519411802134),(29,180329101721668),(30,17047691390),(31,16711598134),(32,1245321),(33,9371756729744275439675),(34,74956278805445373977673746),(35,75264155693710545249534121),(36,112712425496743),(37,1783467236833591300),(38,11363716799950899028004),(39,8449563650047194980504),(40,93696437024585678647124006),(41,827477),(42,16711630906),(43,21542797360),(45,1144051209986539702),(47,13691617436),(48,1153061708111872231),(49,7382827033),(50,1148554808003125435),(52,56826890396692056600806106893509607428),(53,136351925583923),(54,828762947891519640),(55,125908175773859),(56,8117540287062723698850),(57,8523427187535698608297),(58,581901944684940443942466732190),(59,71637525804301904147398813),(60,1121522215592304793),(62,129207985799332),(63,16711639221),(64,1148554809949610153),(65,9482747980501824790706),(66,125354526933047),(67,69219342024604524800704674),(68,1148520721666203814),(69,1736821),(70,1712334),(71,13020446739),(72,93696104730989123407618067),(73,1270046982769172501),(74,1071986469458370723),(76,572020931263504469),(77,264941837943112143047537950724),(78,1153061706232447158),(80,6980165733),(81,71335294344899594626162860),(83,32341532952038406384484356),(84,116011497177239),(85,116011497177243),(86,63475763668198435427893396),(91,11806488197316097802265),(92,1657423630194032692),(94,10182981046451145187346),(95,873797844385079445),(96,9187469457736387018905),(97,70126220951332925597876386),(99,13020618931),(104,8671001142324398276772),(106,8523399230),(107,129207381754012),(108,954862087519273109),(110,9482621866514494857369),(111,1058472920119468215),(113,572022031244550185),(114,9187537022178641617064),(116,11363865418738669363236),(119,10256632915856673923090),(120,77682671415709414511018101),(123,140754603065503),(124,77682671348154869606457492),(126,264941838090744644082577145860),(127,69294386207643960193880237610413293572),(129,1026922981836914788),(130,4353954075583252701204),(131,1657453321168732266),(132,8560329707621316886567),(150,107212988186779),(152,14295916706),(154,9372067488018329829492),(155,102770501105914944143425565),(156,1441184320110108703),(158,75264118804708403258056806),(159,126033911165968225795260436),(164,9150648035979233132708),(171,1441184869865881631),(174,16712024175),(175,1441184869865873447),(176,1058467422762852515),(178,14966595740),(184,1058457525949923484),(187,25704579224),(188,8670884048183659610267),(192,8707908164913420845219),(193,10805821592),(196,75263454510252567160332343),(200,70126220825224439517225110),(203,136904901885993),(207,140201558532279),(209,616564265785079708228389109877),(211,136901680947263),(219,32039412254177979615526942),(220,1153050162769854652),(223,33551639435331896764235780),(227,111527465625084799840903172),(228,136903493329049),(229,1540356429101334628),(231,8744716069821694279861),(233,1026915284316102818),(235,75264155693694052373700744),(238,57491585536616233032359382077900292100),(239,108203214782563847118331939),(240,909835989534859443),(242,140754200387813),(245,10847144907794660253730),(246,186923755470933),(247,1148554809882493134),(250,842274297670394025),(251,1121525515335098537),(253,1148518522038804630),(257,819750800968704162),(259,616564265785084212927729574024),(261,1031436477136281753),(262,16712024187),(266,188421),(268,1044962122311229639),(270,140753260421243),(273,74962182506742967994728633),(276,819754098429517876),(278,1026919682362220584),(279,616563963442876786684250620056),(280,1040456322788008085),(281,571997215297214292179675316377),(288,959370087005331609),(289,6198678030798056546357),(292,1053942378564239452),(293,1035911484561752166),(295,9408767322481753350302),(298,1765453939111026734),(299,127007687352483),(300,32342565983224481504968745),(301,5152348603291004053454383759040662),(302,9445804951658389020859),(304,3137857),(306,8744788127415329431705),(307,4650023916408677975157341028775174846038769668),(308,995412628188053667),(310,8117540287063461896354),(311,75264413966151871297298568),(312,6936791018366443921556),(313,572021481489129534),(315,77682892871240832054124713),(316,210472778704296257388619669508),(318,843861),(319,1914094719731540015),(320,846777347407716521),(321,69826907906107),(322,140753260814549),(323,1121513417351692441),(324,2576168112095591129211038767431704),(325,4686022467965652738073),(326,229256362426394),(327,94907724045456691111018538),(328,7382827100),(329,5152306513329557561975853075021994),(330,100067035119783),(332,10920927385988301660198),(333,8781690633209511567529),(335,14647012061241271402500),(336,4501537042520016216114),(338,1040457421292904614),(339,140203236221103),(356,1031427680908894356),(357,22952861823),(359,1062975420436603044),(360,1031445275444158659),(362,13020651699),(363,616563963479770289675479449768),(367,7859159751647963717785),(368,1031449123533463733),(372,31132717844420014532386820),(374,8449599694789078851732),(375,71939609694270616916902062),(376,101717107744808),(380,572022031244640311),(381,71335072983970160892657813),(390,11437553347727475515430),(392,126950198035780102321831940),(393,1031441424804290713),(395,93696104703966975753502742),(396,569516497928940579173858214038),(399,12765628834748633014276),(409,140204444549336),(411,15385539385473136123954),(412,7870456445914571554389622826303492),(414,93091568007182266614915092),(421,9408879935012157595801),(424,1121523866067845231),(429,264941837943098627300719214596),(432,633902377732324813380693426344),(435,2878034376010619912196),(453,1121523864859648153),(454,3014697),(457,1121496924677111869),(464,8523276320),(468,129207985799205),(473,32341532884479464037302276),(475,125355600756828),(476,22951804983),(483,9187519006129656340649),(484,1747438439814627332),(485,1531287651155091461),(486,139650796044470),(487,23624130592),(489,8744788134014546903193),(492,6979657760),(495,202333762682937),(496,76773652545064672235937844),(499,93696104703966975753576470),(500,2080894),(503,1121517817478733993),(504,1148554809613910118),(513,75263749797777033422848156),(515,2474746160557239751385300194443290),(519,19608465962290323203232434992240279556),(520,7971868418978875458365217189281796),(523,1031441426415001753),(525,1058472920119435445),(527,8449631223834962706613),(530,1523770),(532,130307430449349),(538,1029997245403262794882924036100),(541,13826056386),(543,1153058409106825321),(544,70126220951325229083672742),(545,13355704382),(546,1769956437951479812),(547,1823999633479925764),(549,69826907963451),(552,66498779238544706291056793),(555,25637666926),(566,1878051627316363332),(574,77379406871084434028191922),(577,22972025808632253532823556),(578,28991905871),(580,1040445327000658083),(583,589330490434385281800417427618),(590,1148547663124029642),(593,7859159752747676745881),(599,217708537167902),(606,9187518997331550052505),(618,213860246470686),(619,215509513912350),(625,1035953265466638421),(628,1558330691409379402),(634,1121522215592206489),(635,1531287650685067293),(639,2080991),(640,140754602803358),(641,57180778995737),(647,65592047962335586729246868),(675,9150648036531002441833),(676,1071985919434211494),(678,70428378623756191166537896),(679,124258908389559),(680,70126147164355531113824423),(682,14831509529),(695,56631023181849),(698,69520097636390697001517108),(699,139651869827258),(702,69953098019386065147389198055359528964),(703,8597223186972844376231),(704,591806673925196236353848246467),(717,7220825052122675318838446948319250),(720,8523784295),(723,14094456488886111486004),(737,1040457422098415803),(739,1116993324109840424),(754,13134563722822712467501),(770,115461049885353759655018614),(771,1630370142498906191),(773,38085258972482823352860702),(778,140203773485214),(780,1153061707843354811),(782,71636972352453842398707867),(783,9445854487954815672489),(784,1144045712696787135),(798,1787965338231652356),(802,15938536383718563266610),(807,8458014896419112281477302576365589),(810,1040457419346722887),(829,481940689425653801),(848,572024226576769046),(849,1053967669210669108),(856,9408897950512796254391),(857,1769950939722170372),(858,1274554980711415812),(859,1769970185537732612),(860,31132459499919444575141892),(861,860257356004376668),(864,3481929),(865,28522119216),(867,3547457),(869,531481935332540438),(873,15385116046008651669554),(874,126034132481866612198375459),(875,2474741204868073696114456488460292),(876,427446162912244386470158827961697322721284),(878,8707903660214080536745),(880,15384854799842707587108),(881,129207985914034),(882,128452316207534540113420324),(883,572022027821948969),(885,3186967),(886,140753327784139),(887,881444743842984925566052040722),(888,3726625146794364149781),(890,2878034376010418585604),(892,3547417),(895,3434452248608184766280626892912606086208569348),(896,1891572321937342534),(897,15643388478539210440754),(898,15237560108917600305202),(899,15532708014096953131058),(900,188031925125204),(902,3285287),(903,125908377297077),(906,3449129),(912,1031441426616525002),(914,15790962431128886853682),(915,3514711),(916,3514715),(919,25636626487),(920,3449141),(922,5608332646754361425925),(923,3547445),(924,3800484176835083935785),(926,3449143),(929,3547447),(931,3383611),(932,3416379),(936,3383643),(940,127558852698278),(943,3416411),(944,1042376645205789260426214916100),(945,111234162380789923050651652),(946,3449161),(947,1017930627868541111),(948,3514697),(950,1040456323458916500),(952,10920927385987496329252),(954,15385134061507276718130),(955,16644489335),(957,3137639),(960,3449173),(961,959382731254735001),(962,27808430067875769167003668),(970,15436529783),(973,140753260740795),(974,616564568016079713134650548277),(979,15906660549),(980,1067482318598512789),(983,14228807843),(984,3449189),(985,1153058409375244441),(987,11437512782895303286806),(988,3023207),(990,3449191),(994,3416427),(995,3481963),(997,302093037177397428939489992742),(1003,65304815857148778797689194101604581380),(1006,125356406562981),(1007,111224901998171327792644100),(1010,1153058408100192409),(1011,140752858030267),(1012,35665599345142918407389222),(1013,468430992672342038),(1014,98967523492005),(1015,1153051261207527604),(1018,3137628),(1019,1387164214527172649),(1026,71335294362929935181734050),(1027,9408681751889541669027),(1028,1148547113099509926),(1030,68915560935102388437794964),(1032,129359564235799594768228405),(1034,130307900022971),(1038,126455917764660),(1039,9187518980838741270680),(1046,1657465417474310207),(1047,7919542342),(1048,1044962121438879927),(1053,1878056576125411396),(1055,846773958896990725886024318980),(1056,843808),(1057,2576168112095923170591720148901892),(1058,250089580155162485648684892164),(1059,1032473428635801322954183581724),(1060,11585127268431583174682),(1061,32341532893492160984481796),(1062,1121523864859762841),(1064,8670987645269411512482),(1065,7342534366232986308240097849524228),(1067,215511728971806),(1068,767592343199653063989620260905),(1072,100066833662009),(1073,23576857594774246886965252),(1074,1376393),(1076,68915560935099089902870676),(1077,9408897926870947217567),(1078,1531274456545533971),(1079,1035953272848670804),(1080,1153061708111863994),(1082,7859159751647963676825),(1083,1441185969377550365),(1084,71939794188743396130357413),(1085,76775977060022134693118070),(1087,1031441425274200245),(1089,22818750469),(1091,487303957775044286252099219830668737527812),(1092,23220150301),(1095,14094366416893698367605),(1096,15704514671),(1098,15532708014095946129443),(1102,75264413966151873243570345),(1108,127558852354211),(1111,2474746160557424380955073918197801),(1119,616563963442876801527791919272),(1125,98967321649204),(1134,9187537021628751446184),(1138,127007821570211),(1143,1044962121438879913),(1154,136354878750825),(1155,1053967671895695517),(1157,3481969),(1158,1040457421293019305),(1160,7382368288),(1161,2801767),(1162,572017632795385911),(1163,4686022497655016841269),(1164,15906726044),(1165,495453140528414790),(1166,140204444598462),(1167,3383607),(1169,210015244697710),(1170,8523669605),(1171,1612347497383387177),(1172,22952861814),(1173,11363716796102272720937),(1174,14832804012),(1175,96723252885480941202432053),(1176,129208120131762),(1179,71032509442646526804844697),(1182,3481957),(1190,17181548747),(1191,633902373673478101781436604457),(1193,13355992209000575574090),(1194,22952271951),(1195,13355992209000575574058),(1196,1071985917487964323),(1197,1148549312122773662),(1198,8523333654),(1199,468430992873807913),(1200,3449175),(1201,13134604255219493412900),(1202,130307430326466),(1205,1121496924677259414),(1206,22952075343),(1207,2474746160557239751384750237343782),(1208,140753260814524),(1209,1044962122512498852),(1210,1153058409308528856),(1213,3383679),(1214,55012766304913394867011634),(1216,129757137559733),(1217,3416405),(1219,876647),(1221,1396149973036736537),(1222,11437553313642615029798),(1224,846779546430947482),(1225,15906676892),(1227,11400637341586013569074),(1229,1121500773102297238),(1230,15302197353),(1234,104466155479194),(1236,210015244697659),(1239,130307833233565),(1240,1071984270166769859),(1241,202317052551247),(1242,140753260683452),(1243,3416421),(1244,210015244730423),(1245,3416373),(1246,97024783553267580026011707),(1247,1153058408301519029),(1248,50583239565337),(1249,25636626539),(1250,70126220964859117508559014),(1252,571989592027619350),(1253,210015244730430),(1255,1148521271623344282),(1256,8781695141208057634985),(1257,8449626718586067787959),(1261,572024230804701216),(1272,22952271942),(1273,571987942693027878),(1275,109412288162616966606446627),(1278,553973544183447574),(1281,15302484165),(1286,3407964),(1288,63777849122836),(1289,1441184320042999840),(1290,572024230804766782),(1292,11437512784544503603222),(1295,69827176489022),(1297,7382728745),(1298,60480119693410),(1299,636371306339849827826594889924),(1301,195720049893381),(1302,13691756725),(1305,125355802558629),(1308,1441184870067265577),(1313,24696913961),(1315,1121499673590669476),(1316,9187518997331482943641),(1317,58830650515497),(1318,1153058409375244457),(1319,8523825255),(1320,102816485245076),(1321,15839494205),(1323,131405465313438),(1326,22012551236),(1329,22951682073),(1331,6778331161),(1336,9150575969589102051476),(1337,4501537042519411966002),(1339,1040457422098325685),(1340,25636626542),(1344,3137847),(1346,4686022464666782285862),(1347,108202919607636519910039593),(1348,35667591805199002915881010),(1349,23623073817),(1352,77379997265994876867526836),(1356,140754602672239),(1357,911220592425490493482633461808),(1359,13208364209366677110839),(1362,57181517684774),(1363,98966247497780),(1365,564564737845581523619895107668),(1366,100067638968372),(1367,25703596136),(1369,93696289450634738238152742),(1370,2892119),(1372,6174466073),(1374,1603345245931348036),(1375,3514721),(1376,1121523314969731241),(1378,1148554809681158360),(1379,69826908086376),(1384,28522168424),(1386,1153058409308037273),(1388,8523276313),(1390,9371981916322646179892),(1391,8523418196279832281269),(1395,140204444598494),(1396,125908914184373),(1397,195728371417093),(1402,128658296316003),(1403,1121523315305275561),(1404,102266796671027),(1405,24697970798),(1407,8707908163813707686051),(1408,1121523315103834265),(1409,11437512782895303286822),(1413,3691249689),(1416,1040435979809480854),(1417,15436079223),(1418,17047142519),(1420,202317522313257),(1424,1153058409173942441),(1425,1148554809882493118),(1427,450585),(1428,13208364209916567019555),(1429,954846689523851287),(1430,193529482772582),(1431,129206912049330),(1432,93696104703966975552266287),(1435,107212988154007),(1439,1058450378587521197),(1442,1144013265626914868),(1444,4686004478308906418217),(1445,1441185969645985817),(1446,1031449123533267093),(1447,210015244214327),(1450,616565172442550946446215389352),(1455,1630370142498906186),(1456,100067638968377),(1457,14094348402495188885626),(1458,1657417032050475032),(1459,122607761555607),(1460,1071985919098437788),(1461,71335294344907292147138732),(1462,8449626716386507391132),(1463,22952271894),(1464,93696104730990772742447142),(1468,2883669),(1469,186923755413581),(1472,1153058408100200601),(1473,9408897950511454011578),(1475,572020930927616055),(1476,1153058408033091736),(1477,3407957),(1480,13134604254669602922537),(1481,139652204781652),(1483,1153058409308528793),(1484,2810185),(1485,1720475121737449531),(1487,139650460467263),(1488,2883805),(1489,463903750927867945),(1492,1067454278904684692),(1493,2941031),(1495,24696889385),(1496,1044962122311155878),(1499,28522094633),(1501,24696963113),(1503,11437553315291949621270),(1504,1441185969578876969),(1505,1441221703706779689),(1508,140753327784140),(1509,140753260839141),(1511,23623016525),(1513,70126147164355531113824418),(1515,2883661),(1517,140753260740789),(1519,860289794953273506),(1520,11437512784544503603238),(1522,9445881512852389806248),(1523,851279296895164578),(1526,1477237856945905689),(1529,756688303973269527),(1530,22951682079),(1531,127558852329635),(1541,1035926878865449012),(1542,302093036623995107277892132905),(1543,5172586445540940346929889848639638),(1544,129206844825763),(1545,13134604254669602988077),(1546,13020602547),(1549,72241877939066984071479432),(1555,2629664),(1556,129207985995964),(1562,4686004483256507359285),(1563,129206710657187),(1564,129206710624419),(1565,2883613),(1566,1441185969578876953),(1568,136355147186275),(1572,140753260683451),(1574,3137621),(1575,8117486226273935401108),(1577,959367338091905177),(1578,22952198211),(1579,7859159754946901352601),(1583,64878165934148),(1585,6980075568),(1586,1663175),(1587,2892097),(1588,7382818914),(1589,9445786933411186163892),(1590,1441185969646010415),(1591,302093037177397447083378114610),(1592,8523825231),(1594,1121523315305259177),(1595,8744675526429528965284),(1598,8781708649257959547050),(1601,1121500773102297254),(1602,1396185707164540963),(1603,9408879925118163730598),(1605,302093037177424473629817077810),(1608,140752858087611),(1610,495454789661270057),(1611,8707903660214080413865),(1612,75264118597542821405933727),(1613,70729171052474814881349786),(1615,11474424317880851775538),(1616,104466155479210),(1617,69520097573324906304553062),(1618,188573224058888),(1619,13691756731),(1620,3837386691973973590038),(1621,7859159753297432559769),(1624,57181517660198),(1625,188031924879512),(1637,28253798470),(1640,843868),(1642,8781690636507576549542),(1643,16040845470),(1650,1040457421158686884),(1651,122608902586519),(1654,14094348402491497857142),(1655,1153058409308528824),(1657,170427993727007),(1660,1026915284316119205),(1663,4316871413709347971098),(1667,140203504623791),(1669,126458065027156),(1674,23623016479),(1677,8523224525002509721750),(1679,696361),(1680,636376444421967965014077939862),(1681,1148549312122437783),(1685,1148547112495603902),(1687,1040432131384615062),(1688,1040435979809628329),(1691,186922681409561),(1693,636372817165024375201051394201),(1694,860287595661549730),(1695,1071983720276500646),(1700,1148547113099706558),(1704,17047535735),(1705,128658297356387),(1708,140201558532283),(1709,16644882551),(1710,1053968770869780564),(1711,96722551909212737309032510),(1713,128658296963124),(1720,17047683191),(1724,13826056389),(1726,11585104751532957933594),(1727,777501304935034430072732221466),(1729,14228742341),(1731,918837140468826260),(1732,1720501510016548926),(1733,8781704146756165746787),(1735,96722551909213838700118118),(1741,77380661416338824564785334),(1745,124258908332215),(1750,8228198220861722239142),(1752,136354744139893),(1759,125355600674865),(1761,124259109585058),(1762,614073272251925641221450678420),(1767,1035930177400258623),(1768,106663500800151),(1772,1035927976698961979),(1774,8486529211181747109940),(1779,531481937547132950),(1781,127007821619363),(1782,1040455773703495846),(1787,139654621216831),(1790,7822230227551531991077),(1791,1720503715952058490),(1794,70730573117615506600083540),(1798,846779546229661850),(1802,140753260683445),(1803,9150575969590041936053),(1805,14094348400292474601590),(1806,873798943896707223),(1808,828762948696850455),(1809,129757137698997),(1813,93700901641123952313409595),(1814,14094150240809358639156),(1817,257522057164172482776452735012),(1821,15385134057108626251850),(1827,188031925256292),(1828,7969853728537095381128),(1831,1035953270701187124),(1836,1031424932129874068),(1837,128653061865505),(1841,8449455562006669369497),(1844,76775497467201913567527070),(1848,126459139391593),(1849,116558635663509),(1851,1153058409375260853),(1854,4686022467965585629209),(1855,8707921672961711882405),(1858,98966247514167),(1859,1031427681043259561),(1861,1067481769849741484),(1866,3136216739298148761629),(1867,11585104749883287658522),(1868,878304194133917875),(1871,1153058409173819545),(1880,3448935),(1881,1148554809949520053),(1882,9187541524128665608361),(1887,1891581670403719272),(1888,2883615),(1890,1441182670775509024),(1891,15533180894256984653874),(1893,9187509997278986649769),(1894,4058752127208773836841),(1895,58830784749609),(1899,72241877939066984071413896),(1901,98967321255991),(1905,1153058409173934249),(1906,15436415081),(1910,93700163555178870666461243),(1919,13355992209000575590442),(1921,1044962122311262374),(1927,76775423666717570975252678),(1928,1026920782679015475),(1937,1026937274548551764),(1942,1153058408100077721),(1949,125908175741091),(1954,127007687368867),(1958,125354526933025),(1959,24696963173),(1963,16644866153),(1964,1153042465181704379),(1969,14094319715),(1971,136351657132089),(1972,11806943120258331607100),(1980,136354743361605),(1983,1071983720276615337),(1984,1053937981793280162),(1989,13577839558530884763750),(1992,1153058409308135593),(1996,136349642858551),(2000,753705),(2002,23690395670),(2007,909835989534924979),(2009,14966964375),(2010,9187437916045448650905),(2011,8523224525002509721623),(2015,1153058409308160169),(2017,125358553464925),(2034,1071985919098577069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2114708 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c04fc4291f5d 0x178434887fb12c2 0xf433a803f0cb6 0x20c16a85c90be2) (w 0x6400880090d56 0x1dc00480110d56 0x6600588151232 0x20e14a8d3d06fd)) (q (w 0x9441b9891d0049 0x1dc2c983ff0bbe 0xfbc48c81450106 0x205400480190f36) (w 0x9616a80110016 0x2b9c1b98c7d00c9 0x44012805b0d4a 0x24005881500ee))) (q (q (w 0x192012c9190032 0x110c04f40778c26 0xe8c2e482d50bc2 0x172c1bf8077007a) (w 0x643cd8145102a 0x9600480251232 0xf433a8b150d75 0x1e8c5bc40778022)) (q (w 0x23c4197857d0107 0x239c78888271186 0xa4455409f8116 0x11a44b1859b1bfa) (w 0x1c1464587ad07da 0x22aa014c5130116 0x138401482b3175e 0x2112014c7990fa6)))) (q (q (q (w 0xaf46fe88ab1722 0x2bac55e89630566 0x144c01487b10e0e 0xa63ca809f0116) (w 0x1bbc19789b70869 0x29639c88131162 0x20ec5bd84130045 0x3b6c21a89b71306)) (q (w 0x29446088171156 0x239a011c6410116 0xa401180a584fa 0x11fc1d18133011e) (w 0x2f941f88e7100ca 0x17841f7847d00ee 0x2c40a8919004a 0x1fc00c879b09da))) (q (q (w 0x2e008803f0012 0x22c419788470869 0x78c4fe40c58e72 0x3144558edb01d6) (w 0x190405280230002 0x47c23481b68003 0x1e6413f84e509c2 0xafc38387031916)) (q (w 0x404f80290a26 0xfc1f8800b07d6 0xe8c099808b0b72 0x39c43ca806508fe) (w 0x9423e807717ca 0x205448c84ed0022 0x1e6c1f785e100fe 0x38ca000c0090032))))) (q (q (q (q (w 0x3032005c021003e 0x66289865f129e 0x33cc4b686f51535 0x1cec3aa878b0fa2) (w 0xcbc74a87850c9e 0xfc289800b0566 0x1ae45d581de8017 0xebc1d68a99001e)) (q (w 0x1e143f480b50746 0x22cc6df832f03c6 0xacc32f800b104e 0x794738805b007e) (w 0x15ac02d400b8ad6 0x239c00c88b0801f 0x3c35581e50016 0x2f241c28467007e))) (q (q (w 0x2e00786ab0d12 0x44005827d1181 0x2e004800100fe 0x1a2412e85f11445) (w 0x1fd401340198a5a 0x64355803d168a 0x4401f88c51156 0x66005800100fe)) (q (w 0x1bec049833d0249 0x25c0ac83f50c7a 0x1cc43af84e509c2 0x1fec3fc82150326) (w 0x26e43508c35150a 0x2c5433a82b3065e 0x4401f835f007a 0x6600c80090116)))) (q (q (q (w 0x1aac1f886ed0939 0x4004800b0032 0x1a4421d83508017 0x1164270875f0ff2) (w 0x16bc33a844d08b6 0x386c2f8852d0bae 0x2c5433a87f50d22 0x1e6c65386ab007a)) (q (w 0x4400583ef0d1a 0x1a2005c0090002 0xc34007818d02be 0x2304026832f186a) (w 0x1b1c398808b09de 0x3ac07682151002 0x1fec4b0873d09a2 0x198401e86751372))) (q (q (w 0x22c2007c209007e 0x3b6c1f182ab09de 0x26e440086c7001e 0x1aac01e86750762) (w 0x13b4346879b070a 0x24008803f0016 0xe2000c00100fe 0x2b544738b2b0a2a)) (q (w 0x23ac045820d0c3e 0x1fc46082b30002 0x4401f86610d56 0x2e5c1ac8cee8013) (w 0x1aac0048e050017 0x40ae807f0022 0x5745dd88b08013 0xa9421582f8801f)))))) (q (q (q (q (q (w 0x145461a40198cb6 0x242c007801911ce 0x1cbc4f987fd03b6 0xcbc004803d0cb6) (w 0x1fc0ae88c10566 0x4008803f11d6 0x313434840098116 0x4004815d041a)) (q (w 0x4401f803d0cb6 0x364287866e801f 0x660b2835916ce 0x2e200fc4ef1421) (w 0xe43c782b31216 0x348c6c5866109a2 0x8606d8ce702de 0x30c2c8876d19ad))) (q (q (w 0x19a4330882f0856 0x2bc01081130222 0x59400c8865003e 0x80c00581b90736) (w 0x22c1068011007e 0xa9c000815d00fe 0x2435586191bd6 0x1bc42a14019801e)) (q (w 0x1e143818c6f127a 0x226445082b30a2a 0x13bc3308ab90492 0x1cdc29e82e2803f) (w 0xacc28a864518de 0x92400f88991142 0xfc27786611572 0x22c000820d0022)))) (q (q (q (w 0x1a2c196838500fe 0xfbc30f8fbf15aa 0x2400786ab0032 0x3e56887028013) (w 0x228445285150b46 0x1a00cc15d041a 0x7ac38586b30162 0xf9c18b83eb0326)) (q (w 0x3d8c37c874305aa 0x39c53180390f26 0x15ac10686610032 0x16bc47780010412) (w 0x4401f82b30e6a 0x68c55380091602 0x2d842d7803f0fce 0x1e0048b010022))) (q (q (w 0x298c38385151149 0x258407881cb003f 0x1a443fd82290566 0x40ae8b15041a) (w 0x4401f86ab007a 0x306c3338a268043 0x3c0c02088ef1af2 0x842928d3f054a)) (q (w 0x8a4159898d03b6 0x2c5434887fb0e7a 0x57400386ab007a 0x16bc000820d007e) (w 0x24580801116c2 0x7e4b0801e800f 0x189a003c07f000d 0x1ff44858021933a))))) (q (q (q (q (w 0x4401e8b150d22 0x40ae8007041a 0xa8c1d683e28047 0xcb40c3863d095e) (w 0x1bfa012cb810182 0x2ab40e580278566 0x3a2c0f08403004a 0x10bc1c2839b0732)) (q (w 0x1a1c7ac80eb0856 0x13442668bf50d16 0x13cc5758a6318aa 0x1cc44b086c709da) (w 0x1f4c3ed82910f62 0x1aac4ce80210cc2 0x4401f815d0046 0x1c00484a10002))) (q (q (w 0x329c149402180fe 0x4414a864b0d56 0x1544258866b0846 0x1c16b85250eb2) (w 0x842d5800900fe 0x357476688b0800f 0x24ac133400991d2 0x2a1c4938643118e)) (q (w 0x1e0439887bd0796 0x197c04587d30fa2 0x242778bbb0b3e 0x57400740098b3e) (w 0x40458d53041a 0x1c47485990cbe 0x4401f82b311ce 0x3c03f88c0801f)))) (q (q (q (w 0x40038d62801f 0x9cc369402180fe 0x1ff4485815d020e 0x36243fc80210566) (w 0x83400387950762 0x8e008803f0002 0x228c27a8ee51f15 0x40ae800711e2)) (q (w 0x1fec39e898b0046 0xec46c487fd1216 0x840038001041a 0x1a3c43d8011007e) (w 0x443ca8001041a 0x5c4784021800e 0x146c3ba84348047 0x22ac45b88130566))) (q (q (w 0x1e54000820d007e 0x2403f80070022 0x83401f861f1db6 0x11fc355815d0116) (w 0x1c59183a303de 0x2603f80110002 0x230c788832f0dad 0xe8c0048d53104e)) (q (w 0x22c011807f1646 0x41068011007e 0x2601083e9000e 0x9644598f2d0109) (w 0x23cc4618f11065e 0x2c8c35583a30fce 0x4008803f00fe 0x841f48009000e))))))) (q (q (q (q (q (q (w 0x1c01083e90046 0x242c57d838a8013 0x2d243fe88a3116a 0xfc1d88dff15b2) (w 0x5740088795041a 0x1c004800111f2 0x25847968cb28043 0x4431387d30d56)) (q (w 0x168c003800102ba 0x4601083e90012 0x22d464a807f1189 0x447c815d0022) (w 0x31a2008c009000e 0x4003800915ea 0x6000815d0022 0x2429c8053001d))) (q (q (w 0x66c7c040018002 0x43558d9a800f 0x21645f98bbe8013 0x402a803f0576) (w 0x4600087ee801f 0x2104485817f16c9 0x8677289130f1e 0x22d44518a670045)) (q (w 0x1aac0f240218042 0x9dc34e826e8047 0x16bc1a68fbf0082 0xa60158e3a804b) (w 0x15401f88610f6d 0x13443c987430002 0x207c2928dc280b7 0x16e02d82c5045e)))) (q (q (q (w 0x29e4032c6ab07d1 0x1fec02d8f9102ba 0x19202dc4d112c2 0x168c00c8aaf111e) (w 0xfc15d8f9102ba 0x7a00cc00100aa 0x2c643e987d10052 0x15415d867d02ba)) (q (w 0x10844b9401f8002 0x19341768c1505ea 0x16ac292870f15d2 0x6400f88968053) (w 0x39c45280290206 0x6602d8001007e 0x34bc0988a77045d 0x16c06d8019103e))) (q (q (w 0x7e25e8a488033 0x207c0988025117d 0x207c0988a77003e 0x196433083e9007e) (w 0x214200cc01f0032 0x14b400f82c5103e 0x2fd43ef40258032 0x22244078bd712aa)) (q (w 0x242c55f81cb14c6 0x1ff43ff89610ebe 0xf45a787fb0ff2 0x7c02a8e150d56) (w 0x9401f80190002 0xf1c2d580e4803f 0x20fa00cc019003e 0x321451c83f30712))))) (q (q (q (q (w 0x225c09b8b87179e 0x258455f86c7099a 0x2cac07387810e7a 0x1fec3ff8801042a) (w 0xfc5cf8b9b1392 0xcb41a983550692 0x1964045800100aa 0xe74523401f807a)) (q (w 0x24642028b6b1cfe 0x237440680c9017e 0x191c16283550002 0x198c78740259582) (w 0x15dc1e8842b1c92 0x25ac4cd89f10402 0x343fd80db12c2 0x2194012815d14f2))) (q (q (w 0x19f432387af1582 0x641aa800100aa 0x2fa012c6ab007a 0x58c33181111362) (w 0x219421586211c92 0x7fc100857707a2 0x25ac4cd8d2f13e2 0x343fd80db12c2)) (q (w 0x15433e815d14f2 0x24c401e83550002 0x3635582c5004a 0xbcc0ba83cf01ad) (w 0x198c08a81170192 0x961aa88650186 0x324087801302e5 0x4c1cf83048053)))) (q (q (q (w 0xa40888173043e 0x16bc0fb858f00ea 0x460a802518ea 0xf74424401386aa) (w 0x295c02881730236 0x1d642c581db0c1e 0x960ba800100aa 0x1932014c5af1a41)) (q (w 0x13fc01288e50026 0xfc5c38511079a 0x1cf406a842b0116 0xa43fc87490ff6) (w 0x1ffc55f850d02ea 0x257406d80551736 0x64000800d173e 0x4e1aa86ab007a))) (q (q (w 0x18f42418237095d 0x19f44248363032a 0x11fc1ee8bd70576 0x76c02880131e1e) (w 0x14340ba80290b1e 0x3b439e8749157e 0x10ac06d821501d6 0x1fe43ff851107e6)) (q (w 0x2e1c06a895d0ff6 0x3401f8b9f1736 0x402a86ab007a 0x3600c83550116) (w 0x255c4a9867b0135 0x288c2778fc311d6 0x5ec0be867d005a 0x260c44187c51306)))))) (q (q (q (q (q (w 0x96225803c8027 0x1545ed887109da 0x8ca014c00d0002 0x14c459402d8c92) (w 0x1f3a028c4ef1446 0x2eec28a87d101fe 0x208c45888e711d6 0x402a815d00a2)) (q (w 0x5f4014805b8116 0x345cb8ad50032 0x16c43883e88053 0x1d7c4bd88891352) (w 0xa428687a10f3e 0x2b5400c800100aa 0x1f42006c00d172e 0xaac5dd89110026))) (q (q (w 0x57405780511162 0x2e5c43888e5101a 0xfc35582c515aa 0x3432c866107d2) (w 0x64000805506aa 0x72c1c98f68801b 0x12a425280af0832 0x1eac3c089610d8e)) (q (w 0x3c8c27785050f46 0x3404584db18ea 0xccc00f40138032 0x4c2d584db0ce2) (w 0x16f2006c019001a 0x22c2009c5bf014e 0x2afc5bc801981c6 0x402a89230ffe)))) (q (q (q (w 0x1640648868803f 0x2de455588e88053 0xa1c6c487ff157e 0x3402a803d0cee) (w 0x320a02dc001173e 0x191c4028c991cd2 0xa45aa8c111232 0x34000805b050e)) (q (w 0x264271402986aa 0x25843848e4709de 0x15433b8ced0ff6 0x22c6a8803d0002) (w 0x1960068fb500b7 0x1d606680f91e59 0x16a03bcb7910dd 0xa6006802900ea))) (q (q (w 0x19dc5898c4d19d9 0x402a800d007a 0x23a42fd801880b7 0x1e4000805500b6) (w 0x178475a803d1626 0x660148527001a 0xfc2014c17d06cd 0x13b4006805b99a2)) (q (w 0x1d600c86ab17b6 0x6403a86ab1701 0x2a045b1401986aa 0x45cf8861001e) (w 0x1dec676400f807a 0x15401e86771aa2 0x385435580758002 0x1ffc55f8b2d001a))))) (q (q (q (q (w 0x640068d5119da 0x3854355803d0cee 0x112a03cc00100aa 0x33b203fc8e90cae) (w 0x1fc27186570fea 0xf400080550cfa 0x195c0bf89da80ff 0x13bc474889f0756)) (q (w 0x2cdc05440858cfa 0x3b2c18c8c990dc6 0x1e400c8527009e 0x13e1628349001a) (w 0x15401e808500fd 0x13b4759407f8002 0x1fc3558b88810b 0x3403c8019009e))) (q (q (w 0x21bc382404f8692 0x1aac54581e50f3e 0x5fc1d083e9010a 0x22c474889f0cbe) (w 0x15401f82bb0cfa 0x64006804f0002 0x144c776407f80f2 0x1fa042c73d0e0e)) (q (w 0x1e4027803f0312 0x2c4c00f40198032 0x26fa00fc6ab007a 0x574006801f09b6) (w 0x1c3c326401f8032 0x3473b85b30a9a 0x7e00f82c50692 0x195c027c77b1351)))) (q (q (q (w 0x1aac01e800100aa 0x35446514079803e 0x7c355803d00f2 0x3a00fc00d0002) (w 0x7c00c800d041a 0x64006801f0012 0x92c6a98a24801f 0x1aac5908a4d0b2a)) (q (w 0x3c0ae800d06a6 0x5dc302400f8032 0x3544000820d007a 0x3e00c800d001e) (w 0x9f4685401f8392 0x3400f805a80f3 0x19448a803e80b7 0x402a805b007a))) (q (q (w 0x16c4007801902ba 0x3403c405b8b2a 0x4f401e4065803e 0x194007800d07e2) (w 0x3402d85b3003e 0xf46a8844a80b7 0x15402d87b30d56 0x3e006800f0002)) (q (w 0x13bc4748d5d18d1 0x574006801f001e 0x274c5e9400d8032 0x5741db400f8a4a) (w 0x31ac27683b68033 0x19ac0ae8f45001e 0x34418800100c2 0x13b400c400f8d56)))))))) (q (q (q (q (q (q (q (w 0x3400086ab06c2 0x6435588708033 0x3e00785ab0002 0xaac34a86c30ff9) (w 0x1964021822d034e 0xf433b800d133a 0x660008055001e 0x22ac4658bed1131)) (q (w 0x20043b286c7125e 0x402a89a90ff6 0x102c01e8659001a 0x149442689c50aa2) (w 0x3400780190b56 0x26a4130892e801f 0x402a803d1aa2 0x8200cc00f0042))) (q (q (w 0xeac56e401f801e 0x231400f803d07c2 0x3400080550032 0x120c2754019801e) (w 0x2f042d088b4803f 0x362440086c715ba 0x354402186770756 0x340008055007a)) (q (w 0x643f286ab001e 0x3b0421787de801f 0x2afc06a84f109e6 0x112c3fe87ff1216) (w 0xf46a883ab1352 0x13d441588f10d56 0x402a8f2d1602 0x228c6e78e7c8033)))) (q (q (q (w 0x8600080550cee 0x342d78207008d 0x10fc4164047869a 0x1b1c00b86ab1abe) (w 0x1e943d583e91216 0x1040238b2d0042 0x4007800d0032 0x2c0402080468043)) (q (w 0x3401088c48083 0x1d2010c00f0082 0x11e010800f0082 0x1c9c7a685131021) (w 0x197433e89131082 0x3c02386ab1dc6 0x11e00080550042 0x11c02dc6ab1e59))) (q (q (w 0x35440274047801e 0x3c0208047007a 0x11e00080550042 0x13e33b83ab0515) (w 0x5fc3558f2d1131 0x3afa030c00d1082 0x18401e8c0b1d62 0x84023881d0b3a)) (q (w 0x3e006800f0082 0x861a685af0321 0x36c01089131189 0x1fec215896116de) (w 0xeac4d48043142a 0x15401e86770cb2 0x34007808b0002 0x3b8c7df8ddc8083))))) (q (q (q (q (w 0x9f44624043869a 0x11e006800f1182 0x22ac0238871032d 0x10435584ef0086) (w 0x3c00680011182 0x227c1c3804e8083 0x3400081348087 0x142027c08b008f)) (q (w 0x21c44ba805182ba 0x136c000804f0d56 0x13e00784db15ee 0x21c456a8b9700a1) (w 0x3b5a028c0010d56 0x96c781810b01ea 0x7e42d7834f0a4a 0xe8c06a406595ee))) (q (q (w 0x42c01083290856 0x2bdc44e806503ae 0xf402385af03f2 0x34027834f00a2) (w 0x239a010c00f0116 0x17c4032890b1e9e 0x1e744d4889d0ffa 0x15401e8b930486)) (q (w 0x84020808b0002 0x21c4475404f801e 0x2e5c45888e71496 0x402786ab15aa) (w 0x13e00780210082 0x2bdc1f48ac51e45 0x8402784db0086 0x104007800100aa)))) (q (q (q (w 0x9f41f880248043 0x84277800100aa 0x19741f84025801e 0x3c01080251aa2) (w 0x21bc01183e8804b 0x2a245398a4f11d6 0x19f404584310b3a 0x23a432e800100aa)) (q (w 0x10415a8021004a 0x3e0008055001e 0x230c46381c71631 0x1cec4d986d88043) (w 0x1f2c209874b0fa6 0x144c64580850eea 0x2e8c40988b11166 0x393c4574025870e))) (q (q (w 0x2be41f880251156 0x3b6c00080550cfa 0x96006800f007e 0xe9433e8c9f1431) (w 0x22020c5130cbe 0x92011c00f0046 0x11c2b580231ce2 0x2f9454840258116)) (q (w 0x3400086ab0022 0x2c0458047001e 0x11c355800f001a 0x941f840118116) (w 0x443ca808b008e 0x1ae454f4011801e 0x3ac3dd81e7005e 0x144c02087750f96)))))) (q (q (q (q (q (w 0x2e8c11688b31026 0x3dc2ba85f11db6 0x26d4280838502aa 0x1aac0118009013a) (w 0x19f4006801115f2 0x197c2b5800100aa 0x26f2004c00f007e 0x376445a8bc1002e)) (q (w 0x402a800f118a 0x31aa004c009001a 0x2afc3558be51742 0x4006800f0eb6) (w 0x145420740118012 0x2f9463588b709da 0x457c80550d56 0x22cc006822d0012))) (q (q (w 0x3c01f86611026 0xe941c380111472 0x402a800f007e 0x1a8c27680208023) (w 0x1aac5f2815d18d6 0x3c00888171156 0x24006800100aa 0x44355800a8023)) (q (w 0x26007800d0012 0x57c0c7876100d1 0x25843a486c706c6 0x85404b81210017) (w 0x33fc3fd87f91002 0x26a44f986a10dce 0x19dc58a8b9f15f2 0x24023802b007a)))) (q (q (q (w 0x34007803f1db6 0x460008055070e 0xcc54285ab0211 0x2be401f8edb0022) (w 0xf433b800d001e 0x4600080550012 0x1b9c3fe8bb71185 0x11c008822d169e)) (q (w 0x154004803d162a 0x34000800f007e 0x2c0427788c08013 0x2afc4928505118a) (w 0x241148e2d0ffe 0xfc00686610002 0x1844624011801e 0x5e02988c11602))) (q (q (w 0x2be400883e912fa 0x402a83a50012 0x46006800f007e 0x5e00680170011) (w 0x1ffc4858abf07bd 0x168c00b85a70ffa 0x3433080011d0a 0x15200bc00f007e)) (q (w 0x3a7a010c0010cfa 0x3c57c897d0d56 0x9600680090002 0x244c26686551189) (w 0x2a143fd81db12c2 0x230c012803d0b4e 0x2457c80210022 0x19840008055074a))))) (q (q (q (q (w 0x46007803f001a 0x230435582830079 0x5c4618b2109ea 0x1984008832d1d0a) (w 0xfc006800100aa 0x2a12008c009001e 0x85407680eb0016 0x27243fd87f91002)) (q (w 0x3457c8021169e 0xe1c1d280090412 0x44197800100aa 0x2e007803f0cb6) (w 0xe421b82150869 0x1dc2ca891b0eea 0x3cb4336808b07e2 0x2457c802106ae))) (q (q (w 0xe9433087a3065e 0x140407b85f1007e 0x3c01186ab013a 0x40088055001a) (w 0x221a00bc00b07d2 0x144c2cb87750f76 0x22844078d8f0ca2 0x4e457c8023002e)) (q (w 0x843a58d7d0246 0x198419783e30546 0xfc1d28757187a 0x27428080f70be2) (w 0xe1c006800f0d56 0xfa4000801100aa 0x10cc38040178016 0x8fc278801f0dea)))) (q (q (q (w 0x396c407831f1096 0x17c400b808115aa 0x1aac04e850101ee 0x284c1f182a90546) (w 0xd8c61e813910ee 0x843a587570f32 0xe1c1d2800915f2 0xfa401f8011065e)) (q (w 0x402a800f0016 0x68c7634017801a 0xee421582a50b1e 0x25840068af90042) (w 0x1cf43308b7103b6 0xe94008832f002e 0x402a800f007e 0x163a00fc0090b5e))) (q (q (w 0x22c38385111252 0x842d7801f1602 0x2584004800d15f2 0x1cf43308b7103b6) (w 0xe94008832f002e 0x402a800f007e 0xfc3308cca803f 0x16c0454023801e)) (q (w 0x15b400c83f0804b 0x8401180250e0e 0xfa4006800915f2 0x1cf43308b710016) (w 0xe94008832f002e 0x402a800f007e 0x258400f8cb3003e 0x2a92000c00f002e))))))) (q (q (q (q (q (q (w 0x5e42eb40098b32 0x89c044400b8bb2 0x3d4691400d8442 0x47cc88d6801f) (w 0x5e10c858a8023 0x16da00cc0011209 0x447a401f8002 0x8e00088fa8043)) (q (w 0x229a012c0010b69 0x4464402f8002 0xe600088ec8067 0x235a01ec00109b9) (w 0x447f403f8002 0x10e00086ac8083 0x22e2023c0011065 0x41ae404f8002))) (q (q (w 0x156000822280a3 0x356a02dc0010b8d 0x43bb40618002 0x1d60008d7e80cb) (w 0x385a03bc0011ae1 0x46fb40798002 0x2060008dc480ff 0x3d5a042c0011c55)) (q (w 0x47bc40978002 0x26e0008c408133 0x11204ec0010a8d 0x403540458002) (w 0x27e0008a7080d7 0x36c2052c0010291 0x47b340a78002 0x2a617880648003)))) (q (q (q (w 0x4c2058c525192d 0xb4c13440b582c2 0x2fe3288c128173 0x181a060c4ef03d9) (w 0x192405140c38cf2 0x3160158cfe8147 0x9e2064c39710fd 0x1ec177401d803a)) (q (w 0x34e57482ec80f7 0x41206cc6591429 0x28ac20840e18cba 0x39600a818081c7) (w 0x1ea009c6790025 0x1c3c069407b8c2e 0x2e04a800a81a7 0xa2202ec05d189d))) (q (q (w 0x7fc22040958cea 0x149401640e78a62 0x109404d896e805b 0x13a078c065007e) (w 0xa2079c03f066a 0x1bd207ac50d17ae 0x13f207bc4f109e6 0x2f7c711885100b2)) (q (w 0x122c69584590912 0x18342ec849d058a 0x1246d640f98a5a 0x3e40cf86b108be) (w 0x1274162864d080a 0x126296860d0bb2 0xd1c70e8d1b0059 0xb6298852f058a))))) (q (q (q (q (w 0x3e60458a110071 0x21d207dc12109ad 0x218a07fc397058e 0x128a081c17d02f6) (w 0x28ca082c2cd072e 0x39cc17f8303068a 0x41e1cb8ca1134a 0x4264c88e0d000d)) (q (w 0x120a085c4170415 0x43e0238c5517ae 0x1aa2089c52b15fd 0xdfc2c0812d02d6) (w 0x10846ac84610fda 0x4c42e1807b059e 0x13ec05c84f90d06 0x119439041158fce))) (q (q (w 0xd4195408d811a 0xfdc4ad819f018e 0x7e448685610c2e 0x14942d681131efe) (w 0x3cec5f382ce806b 0x44e292876714ee 0xf2208bcb790071 0x11c26a80450166)) (q (w 0x4667d2850c8167 0x15cc2b881e90d71 0x147431e411f9652 0x1b7208fcb29023e) (w 0x167414841258a4a 0x16fa094c4ed0bf6 0x19e402385bd06b6 0xbc2f980628257)))) (q (q (q (w 0x952096c0410046 0x24405e4135875a 0x4418980f2817b 0x4ee1cb8c56826f) (w 0x305418081c10159 0x13e408d84c9083a 0x4f61c28a2d1092 0x9c449680430d15)) (q (w 0x1fe43a48425027a 0x1e0c066803f1372 0xcb4008813b01e6 0x4ec21286770d1e) (w 0xea09ec32d0022 0x5d426481110816 0x2afc282850d09da 0xe74138403b8ed2))) (q (q (w 0x245c180228283 0x8401f830b135e 0xfdc09e805f07d2 0x32ac3468c1508f2) (w 0x1324501832d0276 0x1e0c0668141125a 0x36c09b801101e6 0xd9401d874e8013)) (q (w 0x1094184867d012e 0x4ec09b803f00d6 0x704056811b070a 0x305406d832d0602) (w 0x13240048a2d083a 0x1e0c0668141125a 0xf7a004c01101e6 0x1e3c4b0890b0f46)))))) (q (q (q (q (q (w 0x19409b84d1012e 0xe7414040098012 0x134c1078ca48023 0x8c21885131952) (w 0x9d40e980e700c2 0x7c0178c530482 0xb1419682090682 0xee04b80210012)) (q (w 0x1e0c036c1f100d9 0xf403840e78262 0xc9c191816d166e 0x1b41628011125a) (w 0x16a036c32d0012 0x25c03681db0fd6 0x13c073864d0a22 0x24162832d0076))) (q (q (w 0x8c2058de680db 0x33401684c900c2 0x24b4073864d00da 0x25c01d804f0022) (w 0xee00482c5065a 0x2d340678b6d1459 0x13c72c81cd1d0e 0x1b6085802f0682)) (q (w 0x1c616280e70c99 0x24b419680e700f1 0xbc1a0804f0022 0x7c419340798012) (w 0xcb403c84bf04da 0x1b401d80db058a 0xd040278011125a 0x131203cc009005e)))) (q (q (q (w 0x24b403c8137807a 0xd0402780e70022 0x1e61968009005e 0x28b402f80cf05fd) (w 0xd04027801100f2 0x24162832d005e 0x3bc0aa812e8023 0x1074375808f015a)) (q (w 0x7041a184c90e8a 0xcb416c820901ce 0xec06d82c5060e 0x28b4082810100da) (w 0x314c13a892d073e 0x4406680090482 0x1e467c832680f3 0x44629824104ea))) (q (q (w 0xb14196803b01b6 0xbea004c00900da 0x264c711868d0846 0x34c20f80c9019e) (w 0x1322008cae90e1e 0xba01dc7a70462 0x3fa036c03f164e 0xac2128543035a)) (q (w 0x1f145fa89530026 0x1f4427987b112c2 0x11c31382910fa6 0x2fdc0e9402b8cf2) (w 0xb7c02e8cf9003e 0x17606682c701fe 0xfdc02f80551751 0x132401d847912ca))))) (q (q (q (q (w 0x66400f8bb08077 0x4c43c18875002a 0x1a3401d86470c96 0x15c3eb403b819a) (w 0x48408e84d70dea 0x15c062840680af 0x1ac2128467074a 0xec1c28397145a)) (q (w 0xac2f885f90bee 0x11c04b89870046 0x19433c8021007e 0x104004890700da) (w 0xba015c0110136 0xac276803f1572 0xaac4ce8c628077 0xec0668141009e))) (q (q (w 0x4401584ed125a 0x4c401e861c8057 0x1440a98d870382 0x179c0e78183019e) (w 0x260443580d70bd2 0x4da01dc397058e 0x33c04f896507f6 0xf92028c0d70d1a)) (q (w 0x5fc0288385184e 0x109401f83a5005e 0x10c00880090076 0xbc2aa802b1c2a) (w 0x257c027403b807e 0xb1c02e82df0046 0x1d6404240518042 0x1f4c4b2873d0992)))) (q (q (q (w 0x74c67c838d002a 0x21d4655804f003e 0x1b2a02bc0cd05be 0x10c465885fd05d2) (w 0x2e0c011851318d2 0xfac2058a0307ee 0x15c3258c150992 0x11c04b8051084a)) (q (w 0x3340328021007e 0x14634680d700b2 0x8c4898b9914b9 0x15e26489310816) (w 0x16624e860d002d 0x13c00f8ba30046 0x15a02ec6470f06 0x109402e84c90146))) (q (q (w 0xe141cb839d0d02 0x33470a803f00a2 0x14b400b849c80a3 0x334451180230be2) (w 0x19fc06e804f003e 0x10c01d805109da 0x5e0158e150022 0x13c1a28adf00e1)) (q (w 0x8404b812d14ce 0xae01780170022 0x13c12b834501cd 0x4b401e8a6704da) (w 0x28b40088021012e 0xae01780170056 0x1934038801f1061 0x42c4c38023005a))))))))) (q (q (q (q (q (q (q (w 0x5c162802b068e 0xbec264402b8082 0x17ac21182e1005b 0xee51683970e1e) (w 0x13c017899d0a05 0x2ba41ce82810482 0x5c01584ed125a 0x2594067809e8057)) (q (w 0x8a028c68d01ae 0xa04498804f0ade 0x144276892d016a 0xbc1628011165e) (w 0x4600b802b0482 0x19dc20d8a1f0045 0x6647104051884a 0xd1c028813109a2))) (q (q (w 0x1b1c05b802f18a6 0x272c3fd880112c2 0xeac33b82c500ee 0x8a028c42507d2) (w 0x14404b80490142 0x1a0c01d86810042 0x38540088385072e 0x2600480170056)) (q (w 0xf4a008c5251b45 0x154c2a740178ab2 0x102015c4c90842 0x112c212403b958e) (w 0xee04b803a8093 0x10c1f480771892 0x2afc278876280a3 0x1ff43ff844b1216)))) (q (q (q (w 0x10941d589a901aa 0x1a1c48c8133008e 0x10c1f480770076 0x12201dc051012e) (w 0xfa4028803b09da 0x123c326403b80ee 0x114c02240499872 0xc44539405188aa)) (q (w 0x30ec023809b0e0e 0x1adc4cb802680af 0xc5c09a83d501d6 0x10bc40481db17c2) (w 0x18ba013c2b30856 0x242c36084490036 0x1d8a00dc4cd0f1e 0x6c013873f1216))) (q (q (w 0x15c49882d507d6 0x2f5c61d850d02fe 0xacc01080470942 0x114598862e8037) (w 0x133462a80eb085e 0x22544858cf309a2 0x1e8c3d2873d12c2 0x19401f82b30036)) (q (w 0x16c195401b8042 0x14bc5258c9b1ba2 0x368c1e080410a62 0xa9c00d82cd01be) (w 0x40a00dc0210ad6 0x26dc2ff85fd017e 0x21043c5891b09e2 0x244c218851319a2))))) (q (q (q (q (w 0xcec02d8088804f 0x116019832d0002 0x12fc06581710811 0x8944fe80db0222) (w 0x1542c581db0406 0x156296860d1012 0xfdc2eb87a90991 0xbc49b805518ca)) (q (w 0xb5461b817502fe 0x24b406f803f1262 0x104296860d1fca 0x182c31340558cf2) (w 0x1b1c2668ec5085e 0x1eac07689611216 0x143408c87a30f4a 0x10406f803f00aa))) (q (q (w 0x11400d86390cf2 0x840138023054e 0x1a3c0538097008e 0x6e01d80090066) (w 0x1aa202ac1030a19 0xfc2f883c10536 0x15e0bf8b0b00c6 0x17603280a9100d)) (q (w 0x36c2158c0f007d 0x1c1c26884cd0566 0x18e325864712c2 0x18bc31385f70051) (w 0x1e8c3e98bd70a1a 0x15c017805d00c6 0x19e4525804f03e6 0x11c01080410136)))) (q (q (q (w 0x2401980a7054e 0x6c01d80970262 0x84013802280af 0x240198057008e) (w 0x7c2c54057812e 0x7e404860d03e6 0x183400f8c6512b1 0x11c01080270046)) (q (w 0x24019809700ae 0x6c09886470076 0x7ec0ff8c0e8037 0x9e28b8002803f) (w 0xad405380650ee9 0xcc00d84250cfa 0x113423640578012 0x183424185df09e2))) (q (q (w 0x144404d85170a76 0x1d41b1823500ae 0x19f4023803f074a 0xb8c0da81bd0e92) (w 0x109415a83871376 0xcc01080a70036 0x13aa02bc0090076 0xecc07185f701f6)) (q (w 0x10433e80470256 0x35f407e84ea80bb 0x19f4023805d0246 0x4a02ec0411112) (w 0x172031c0670bf2 0x11c0208063012e 0xa3a036c8890042 0xa6c0d58d49046a)))))) (q (q (q (q (q (w 0x2024024864b0262 0x19f4306852d1a0e 0x1c404d806c80e3 0x6f40da805700b6) (w 0x1fdc171804f035a 0x26ec3a4875f0f8a 0xad401080a7136e 0xcc00d8425070e)) (q (w 0x15e2b580090076 0x194078809100d1 0xe9433e8047014e 0xb8c0da8425007e) (w 0xad401080a705ca 0x1a62b58425070e 0x189409180e309ad 0x1d1c00980750bee))) (q (q (w 0x1ccc396893d0f8e 0x84023804100d2 0xfc1d283870cfa 0x1a615182a9084a) (w 0x2f40f5870d0dd1 0xfc33e806512de 0x128417282e3036a 0x1e62b582b50042)) (q (w 0x17645b4867f1a75 0x1d41b1811b046a 0x14b403c872d0e8e 0xa8c03488710c1a) (w 0xf8c43b8175005e 0xe9451c8a131696 0xad433e80a7007e 0x4e43c5873b070e)))) (q (q (q (w 0x6c21280570eaa 0x1a6004803b0066 0xf8c31385f701e9 0x142a03cc041008e) (w 0x189c1ed85f701ee 0x10402380790c5e 0x1e61c38139012e 0x1352042c3a718d9)) (q (w 0x100421d833908fe 0x1d2c02485950f62 0x1c4683880913a2 0x6f403c860d0a5a) (w 0xb8c027805b035a 0xad401080470fee 0xe1c04281390ad6 0x212c4fb4079884a))) (q (q (w 0x222433e804700da 0xaa4372406d8082 0x84020806d037a 0x1b63e3893d070e) (w 0x6ec027805b00e1 0x15ac21282b5035a 0x1f7463285de8113 0xad40fc80711012)) (q (w 0x1c6296860d0066 0x3ecc024864b0655 0x76c6a488091bda 0x23e5e087710746) (w 0x341c0448071009e 0x1d44036860d0a5a 0x1e4399872d0e8e 0x840538069010a))))) (q (q (q (q (w 0x1f443d08713070e 0x109402b87550272 0x2401d80330036 0x2c0c075800280d3) (w 0x11c01f8a390f6e 0xcc1c380850ad6 0x24a44044003884a 0x23a036c56b00b6)) (q (w 0xc683806d0376 0x26c28c85170c1a 0x1e2c03485110c76 0x15c389873b0eaa) (w 0x109401080090066 0x172001c03b0036 0x17944448063036a 0x1d243af87c50a86))) (q (q (w 0x15e0208047136e 0x15c3d087d107bd 0x3eda02bc0210136 0x1244b084cf0c96) (w 0x1c4404874b0856 0x15c306852d1a0e 0xcec027805b012e 0x15ac001832d0002)) (q (w 0x6c2128387014e 0xe004803b0066 0x3dc37a846909c1 0x1f4464589b30c5e) (w 0x144c39287290eea 0x19f40908e968077 0x1042f980128093 0x12401d4013808e)))) (q (q (q (w 0x1c1c394874b1112 0x29c00c80610e4a 0x109415a867d008e 0x144c00480330036) (w 0xe01080030046 0xf200cc2b7053d 0x108416884c90196 0x16b4454401b8b86)) (q (w 0x15e09288788077 0x15fa01ec03d05a1 0x1fb414a82cf018e 0x16463285ad1012) (w 0x149c30685d9093a 0xc02187e680b3 0x8e411f810e80bb 0x1d2455f807506c6))) (q (q (w 0x1fec3fc87ff12c2 0x10433980771396 0x240198387056a 0xfa402e84250756) (w 0x174021828480bb 0x7c040405d8006 0x134426680db0856 0xf040ff8c86803f)) (q (w 0x49c127801f00ca 0x258401780cb08a2 0xf643e9817502fe 0xec02785a9071a) (w 0x1a0400d864b0262 0x1f9c00489930cfe 0x6e001852500ba 0x16b409288ef006d))))))) (q (q (q (q (q (q (w 0x664643808c803f 0xe8c052801500de 0x329c1f18423010e 0x114292868d14a6) (w 0x1f6c36382ab0ad6 0xde00f804f071a 0x2e408a81310021 0x2400d801f006e)) (q (w 0x8a008c00300ba 0x460208011130e 0x2afc2428bd700a9 0x1d043a182a90546) (w 0x2ec40ed8b030fd2 0x401f8e99074a 0xcc2128387008e 0x31c1a5803c8037))) (q (q (w 0x6e032801a803f 0x7e29285ad003e 0x28e4065802b007d 0x1f6c0bf86c7005e) (w 0x13c2d4838d07b2 0x10941c3864d003e 0x24b44c985250066 0x434018401f8bda)) (q (w 0x7fc5888017190e 0x28e41d1803f1062 0x5fc363802f1782 0x16a41c683d90fb6) (w 0x192c098803b009e 0xcc2128387003e 0x44020800300ba 0x16b400d40178012)))) (q (q (q (w 0x1a3200dc525006a 0x28e4276803f0226 0x1f6c55f86c70a0a 0x6c027838d0fb2) (w 0xcc21283870c9a 0x3c66a401b8a4a 0xfc0ff8b11190e 0xbc5e08a390746)) (q (w 0xf643ed817f0d8e 0xec2ca804f1486 0x6c098801501ca 0x5c0198425070e) (w 0x4402e80410006 0x2cc09f400f8012 0x8fc0be84f3023a 0x1154227823d0472))) (q (q (w 0x30c5af8eff0026 0x1f443a487c50092 0x167428d85f30c4e 0x10941c3800f0046) (w 0xcc02086790022 0x3a4264400f8012 0x70c00681310002 0x15842b38025035a)) (q (w 0x1b045298a5d0816 0x1e2c3c784ed1376 0x8c019891319a2 0x3629385e100b2) (w 0x4c2008c5e100b1 0x159c01680250386 0x30a452e840b0ac2 0x33443c784ed0d82))))) (q (q (q (q (w 0x8c29385e11226 0x174007800d0022 0x9a001c0090006 0x2f84421891701d6) (w 0x11c03f803f1432 0x361cb86888013 0x102007cba11921 0x1432008c3e91386)) (q (w 0x242c638862b0052 0x2f3c3ff8abf0ffa 0x22440018039008e 0x2afc1f480410ce6) (w 0x2672008c0110ffe 0x17a009c59513a2 0x17642eb826b129a 0x1a1c4b881510a4e))) (q (q (w 0x179c63b40158bc2 0x2cfc006834703a6 0xe8c2128d31020e 0x1dc3d786951352) (w 0x1cbc01f841b058a 0x3610e85fb0046 0x5e3fd87810181 0xc01c8043001a)) (q (w 0x3600883e90042 0x22c4e084190129 0x26e400dc03909de 0xcc1f486010006) (w 0x317a00fc3e90cea 0x16c2a4842b00ee 0x419d80130132 0x4e01980230a5a)))) (q (q (q (w 0x15240ed829900b5 0x36444a842b0012 0x1cf438a802300ee 0xcc00180390116) (w 0x261f480110cea 0x1fec00483b10035 0x340198013003e 0x17c42fd86010c06)) (q (w 0xc01c801107d2 0x5c22b40098042 0x2401080030072 0x17c400a8008801b) (w 0x1092004c0110086 0x2afc363800f1786 0x13c5dd87d90fb6 0x145e580330b5a))) (q (q (w 0x4402183e9001a 0x4a434340058012 0x14011800d0bc2 0x161f480430022) (w 0x1d7c254809309c9 0x6437d40099306 0x19e4270800908aa 0x1ec6ac400d8ebe)) (q (w 0x42400380ab1942 0xa9c3268a510592 0x1e2928397058e 0x3e05885eb04c9) (w 0x176414a8c651011 0x149c306849d0162 0xb141a280728023 0xc02980388027)))))) (q (q (q (q (q (w 0x2bc07c40158042 0xc01c84ef000e 0x3b3c0114007800a 0x398c0278041000e) (w 0x2ae40178397058e 0xc01c84ef007e 0x247c55984e0800f 0xe8c38987110ebe)) (q (w 0x167422689a50426 0x8c2eb800b03c6 0x3440088615035a 0x1c2f0852710d6) (w 0x398c079804f0556 0xbc0328397058e 0xe4277803f1572 0x13a003c0050006))) (q (q (w 0x2ae4017800f1a3e 0xc01c84ef007e 0xa84011400b802a 0xc04580410016) (w 0x1c212867d00d6 0x8a003c065002a 0x1c2f0801104fa 0x140018039002a)) (q (w 0x2bc0708022800f 0x13a005ce590026 0x13bc00a800b1f42 0x1c001808b0072) (w 0x2e20583a8800f 0x3e05d83910f09 0x1784306805700f9 0x542928007000a)))) (q (q (q (w 0x446c1849c8023 0x5400280030bc2 0xacc38380828027 0x21b435a40178cf2) (w 0x20fa004c9830012 0x243c587a1179e 0x2ad45fa401989de 0x3c02380191a2a)) (q (w 0x138200cc2b309de 0x260c3af886d0766 0x148c00c401b8cf2 0x19e41c780170a42) (w 0x5e00b80408033 0x13bc02380091715 0x6b4672804e8013 0x1294026892b0816))) (q (q (w 0x11c4c189bb0036 0x3454004401f8566 0x148c011801f0f42 0x6400b851b0a42) (w 0x19e415984ef001e 0x22c1af80650082 0xe401f8001002a 0x2600380330006)) (q (w 0x1d243af831f06c5 0x5e1c3867909de 0x2421283a5141a 0xacc27780470082) (w 0xcc0018039007e 0x1ee408f4009800e 0x91403388570c4e 0x1c8c28f81e70daa))))) (q (q (q (q (w 0x1114223804b003a 0x8c3ca8415081a 0x102c16e8011013a 0x260c43684a50952) (w 0x13bc00780470116 0xe401f82b30002 0xd7c29385b90006 0xcc00485e1071e)) (q (w 0x45a000c015000e 0x4007c7a10006 0x1294005804c8003 0xcc04589831376) (w 0xc01c8015000e 0x13bc0008b8b0017 0x240018039007e 0xe1c0058a0c8003))) (q (q (w 0x13bc0048001084a 0xe40038033007e 0x19e414640018006 0x16fc0df85c48013) (w 0x245c5400b8cf2 0x13bc1c289cf0236 0x212c27440098082 0x2c11a823b0706)) (q (w 0x7d2005c5230cf2 0x326c1f2804f065a 0x56c48586c7071a 0x13943d287ab0236) (w 0x61c005817b1a2a 0x10433c80470036 0x1d7c00483c1059a 0x13bc4c184f70f8a)))) (q (q (q (w 0x8c03083368017 0x22c495804f0696 0x11c00640119376 0x361af804109de) (w 0x340ab8c671a29 0x2c154801105b6 0x260c69b84a9005e 0xe4004804109de)) (q (w 0x400a800f0116 0xc00280070066 0x13dc0ee80168003 0x13bc02389830ebe) (w 0x22c50682b50cf2 0x104001803909de 0x1c0198001084a 0x1243a3879e800b))) (q (q (w 0x14442940099a2a 0x21b41b181b3074e 0x260c3a487c50dc2 0xe1c15a8679008e) (w 0x1450682390552 0x10400084250012 0xe427780070066 0x9f401c40018006)) (w 0x400980230006 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h43 h45 h48 h54 h56 h60 h64 h100 h107 h112 h120 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u44 := (R u48 (R u43 (R u36 Z2228 36) 43) 48)
  have u109 := (R u45 Z2276 45)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have good : Claims4 f s2114708 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,Z942,(R u65 Z1681 65),(R u56 Z2814 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3994,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1118 7),(R u7 Z1971 7),(R u126 Z3199 126)⟩,⟨⟨Z527,Z4161,Z527,Z527⟩,(R Z1319 u122 122),(R (R (R Z2430 u107 107) u109 109) u112 112),Z3462⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1479 u125 125),Z2626,Z3710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3912,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z981,Z1727,(R Z2856 u120 120)⟩,⟨⟨(R u65 Z402 65),Z4025,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1168 32),Z2117,Z3257⟩,⟨(R u45 Z596 45),Z1365,(R u57 Z2505 57),Z3521⟩,⟨(R u65 Z830 65),(R Z1528 u96 96),(R u36 Z2657 36),Z3759⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3944,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1025 u5 5),(R u36 Z1803 36),(R u57 Z2925 57)⟩,⟨⟨Z451,Z4052,Z451,Z451⟩,(R u57 Z1234 57),Z2161,Z3333⟩,⟨(R u70 Z664 70),(R u32 Z1392 32),(R Z2562 u54 54),Z3578⟩,⟨Z873,Z1573,(R Z2723 u54 54),Z3791⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3970,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1071 6),(R (R Z1902 u69 69) u109 109),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u43 Z478 43),Z4085,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1290,(R (R u45 (R Z2297 u41 41) 45) u47 47),Z3388⟩,⟨(R u71 Z717 71),Z1442,(R Z2588 u122 122),Z3652⟩,⟨Z903,(R u32 Z1608 32),(R u126 Z2784 126),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z951,Z1687,Z2819⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4004,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),(R u71 Z1997 71),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨(R Z553 u44 44),Z1328,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3491⟩,⟨(R u1 Z795 1),(R u32 Z1483 32),Z2639,Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3926,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z993,(R Z1745 u100 100),(R (R u56 (R Z2881 u54 54) 56) u64 64)⟩,⟨⟨(R u65 Z409 65),Z4031,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u56 (R u32 Z1178 32) 56),(R (R Z2140 u41 41) u44 44),(R (R Z3263 u123 123) u125 125)⟩,⟨Z612,(R Z1373 u123 123),(R u121 Z2522 121),Z3534⟩,⟨(R u65 Z837 65),(R u32 Z1537 32),(R u56 (R u36 Z2666 36) 56),Z3763⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3948,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1035,(R (R (R u36 Z1824 36) u40 40) u44 44),(R u121 Z2943 121)⟩,⟨⟨Z459,(R Z4060 u60 60),Z459,Z459⟩,(R u121 Z1251 121),(R Z2168 u122 122),Z3341⟩,⟨(R u70 Z673 70),Z1405,(R Z2566 u54 54),Z3591⟩,⟨Z882,Z1579,Z2729,Z3809⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3978,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1089 70),(R u6 Z1912 6),Z3098⟩,⟨⟨(R u43 Z487 43),Z4117,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1295,(R u45 (R Z2301 u41 41) 45),Z3417⟩,⟨(R u71 Z726 71),Z1455,(R Z2593 u122 122),Z3658⟩,⟨Z916,(R (R u32 Z1613 32) u64 64),(R u126 Z2788 126),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,Z1699,Z2845⟩,⟨⟨(R u1 Z370 1),(R Z4010 u60 60),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R u71 Z2003 71),(R (R Z3232 u47 47) u64 64)⟩,⟨Z574,Z1339,Z2488,Z3508⟩,⟨(R u1 Z806 1),(R u32 Z1493 32),(R Z2645 u123 123),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1002,(R u43 (R u36 Z1754 36) 43),(R u57 Z2914 57)⟩,⟨⟨Z424,Z4037,Z424,Z424⟩,Z1216,Z2145,Z3318⟩,⟨(R (R Z631 u69 69) u109 109),Z1377,(R u121 Z2529 121),Z3566⟩,⟨Z849,(R u32 Z1541 32),Z2688,Z3778⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3952,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,(R u45 Z1863 45),(R u57 Z2955 57)⟩,⟨⟨Z468,Z4070,Z468,Z468⟩,(R u121 Z1258 121),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47),Z3373⟩,⟨(R u70 Z679 70),Z1415,Z2571,Z3596⟩,⟨Z892,(R Z1584 u96 96),Z2739,Z3827⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3982,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1097 70),(R u70 Z1940 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z501,Z4147,Z501,Z501⟩,Z1300,(R u48 (R u45 Z2331 45) 48),Z3433⟩,⟨(R u71 Z732 71),Z1462,Z2615,Z3665⟩,⟨Z926,(R u1 Z1653 1),Z2806,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3908,Z35,Z35⟩,Z976,(R u36 Z1707 36),Z2850⟩,⟨⟨(R u1 Z385 1),Z4016,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1152 71),(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R Z3236 u47 47) u64 64)⟩,⟨Z579,Z1347,(R u57 Z2497 57),Z3514⟩,⟨(R u65 Z821 65),(R u126 Z1516 126),(R u36 Z2650 36),Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3938,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1013,Z1784,(R u57 Z2919 57)⟩,⟨⟨Z437,(R Z4045 u60 60),Z437,Z437⟩,(R u57 Z1226 57),Z2152,Z3323⟩,⟨(R u6 Z648 6),Z1383,Z2541,Z3572⟩,⟨Z858,Z1549,Z2700,Z3784⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3966,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,Z1881,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z473,Z4076,Z473,Z473⟩,Z1269,Z2265,Z3382⟩,⟨(R u7 Z697 7),(R Z1422 u96 96),Z2579,Z3617⟩,⟨Z897,(R u32 Z1593 32),(R Z2748 u125 125),Z3831⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3986,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),(R u70 Z1950 70),(R u57 (R u45 Z3122 45) 57)⟩,⟨⟨(R Z522 u107 107),Z4153,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1307,(R u126 Z2372 126),Z3439⟩,⟨(R u48 Z746 48),Z1471,Z2619,Z3683⟩,⟨Z933,(R u65 Z1673 65),(R u56 Z2810 56),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R u65 Z1682 65),(R u56 Z2815 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4001,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),(R u7 Z1977 7),(R u126 Z3200 126)⟩,⟨⟨(R Z550 u44 44),(R Z4166 u60 60),(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1320 u122 122),(R (R (R Z2431 u107 107) u109 109) u112 112),Z3467⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1480 u125 125),Z2627,Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3917,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z986,Z1736,(R Z2857 u120 120)⟩,⟨⟨(R u65 Z403 65),Z4026,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u56 (R u32 Z1172 32) 56),Z2135,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u45 Z599 45),(R Z1370 u123 123),(R u57 Z2506 57),Z3524⟩,⟨(R u65 Z832 65),Z1534,(R u56 (R u36 Z2659 36) 56),Z3760⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3945,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1027 u5 5),(R (R (R u36 Z1820 36) u40 40) u44 44),(R u57 Z2927 57)⟩,⟨⟨Z453,Z4056,Z453,Z453⟩,(R u57 Z1235 57),(R Z2164 u122 122),Z3335⟩,⟨(R u70 Z667 70),(R Z1399 u60 60),(R Z2563 u54 54),Z3579⟩,⟨Z875,Z1575,(R Z2724 u54 54),Z3801⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3973 u60 60),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1074 6),(R (R Z1903 u69 69) u109 109),Z3095⟩,⟨⟨Z480,(R Z4087 u60 60),Z480,Z480⟩,Z1291,(R (R u45 (R Z2298 u41 41) 45) u47 47),Z3390⟩,⟨(R u71 Z720 71),Z1450,(R Z2589 u122 122),Z3653⟩,⟨Z907,(R (R u32 Z1609 32) u64 64),Z2785,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z1693,Z2832⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4005,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1132,(R u71 Z1999 71),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨Z562,Z1330,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3500⟩,⟨(R u1 Z798 1),Z1486,(R Z2641 u123 123),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z998,Z1746,(R (R u56 (R (R Z2883 u40 40) u54 54) 56) u64 64)⟩,⟨⟨(R u65 Z412 65),Z4032,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u56 (R u32 Z1181 32) 56),(R (R Z2141 u41 41) u44 44),(R u126 Z3291 126)⟩,⟨Z618,(R Z1374 u123 123),(R u121 Z2523 121),Z3542⟩,⟨Z840,(R u32 Z1538 32),Z2675,Z3764⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3949,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1037,(R (R (R u36 Z1825 36) u40 40) u44 44),(R u121 Z2944 121)⟩,⟨⟨Z460,Z4062,Z460,Z460⟩,(R u121 Z1252 121),(R Z2169 u122 122),Z3351⟩,⟨(R u70 Z674 70),Z1409,(R Z2567 u54 54),Z3593⟩,⟨Z884,(R Z1581 u96 96),Z2730,Z3823⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3979,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1091 70),(R u6 Z1923 6),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u43 Z490 43),Z4118,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1296,(R (R u45 (R Z2302 u41 41) 45) u47 47),Z3422⟩,⟨(R u71 Z727 71),Z1456,Z2594,Z3660⟩,⟨Z921,Z1640,(R u126 Z2796 126),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,Z973,Z1701,Z2846⟩,⟨⟨(R u1 Z373 1),Z4013,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R u71 Z2004 71),(R Z3233 u64 64)⟩,⟨Z575,Z1344,(R u57 Z2490 57),Z3509⟩,⟨(R u1 Z808 1),Z1512,(R Z2646 u123 123),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1003,(R u43 Z1757 43),(R u57 Z2915 57)⟩,⟨⟨Z427,Z4041,Z427,Z427⟩,(R u57 Z1220 57),Z2147,Z3319⟩,⟨Z633,Z1378,(R u121 Z2531 121),Z3568⟩,⟨Z850,(R u32 Z1543 32),(R (R Z2696 u100 100) u120 120),Z3780⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3957,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1048,(R u45 Z1866 45),(R u57 Z2956 57)⟩,⟨⟨Z469,Z4071,Z469,Z469⟩,(R u121 Z1260 121),(R (R u43 (R Z2194 u41 41) 43) u44 44),Z3375⟩,⟨Z682,Z1416,Z2573,Z3614⟩,⟨Z894,(R Z1585 u96 96),Z2742,Z3828⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3983,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1099 70),(R u70 Z1941 70),(R u57 Z3116 57)⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,Z1301,(R u48 (R u45 Z2333 45) 48),Z3434⟩,⟨Z735,Z1465,Z2616,Z3666⟩,⟨Z928,(R u1 Z1656 1),(R u56 Z2807 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3909,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z977,Z1710,(R Z2853 u120 120)⟩,⟨⟨(R Z391 u41 41),Z4017,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1153 71),(R u121 Z2098 121),(R Z3237 u47 47)⟩,⟨Z580,Z1350,(R u57 Z2499 57),Z3515⟩,⟨(R u65 Z824 65),(R u126 Z1517 126),Z2651,Z3739⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,Z1017,(R (R Z1794 u100 100) u107 107),(R u57 Z2920 57)⟩,⟨⟨Z440,Z4047,Z440,Z440⟩,(R u57 Z1229 57),Z2154,Z3325⟩,⟨(R u6 Z650 6),(R u32 Z1386 32),Z2551,Z3574⟩,⟨Z860,Z1550,Z2712,Z3786⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3967,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1060 6),Z1884,(R u57 Z3012 57)⟩,⟨⟨Z474,Z4079,Z474,Z474⟩,Z1272,(R (R (R Z2271 u100 100) u107 107) u112 112),Z3384⟩,⟨(R u7 Z700 7),(R Z1423 u96 96),Z2580,Z3618⟩,⟨Z898,(R u32 Z1595 32),(R Z2750 u125 125),Z3832⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3987,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,(R u70 Z1951 70),(R u57 Z3123 57)⟩,⟨⟨(R Z524 u107 107),(R Z4155 u60 60),(R Z524 u107 107),(R Z524 u107 107)⟩,Z1312,(R u126 Z2374 126),Z3445⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1476 u125 125),Z2620,Z3688⟩,⟨Z935,(R u65 Z1675 65),(R u56 Z2811 56),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,(R u65 Z1684 65),Z2817⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4002,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1126 7),(R (R Z1979 u40 40) u47 47),(R u126 Z3204 126)⟩,⟨(R Z551 u44 44),(R Z1321 u122 122),(R (R u48 (R (R (R Z2456 u40 40) u44 44) u47 47) 48) u64 64),Z3479⟩,⟨(R (R Z791 u96 96) u112 112),Z1481,Z2630,Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3918,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z987,(R Z1741 u100 100),(R u56 Z2866 56)⟩,⟨⟨(R u65 Z405 65),Z4027,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1174 32),(R (R Z2138 u41 41) u44 44),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z601 u5 5),(R Z1371 u123 123),(R u121 Z2516 121),Z3528⟩,⟨(R u65 Z834 65),(R u32 Z1535 32),(R u56 Z2660 56),Z3761⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3946,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1028 u5 5),(R (R (R u36 Z1821 36) u40 40) u44 44),(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z454,Z4057,Z454,Z454⟩,(R u121 Z1246 121),(R Z2166 u122 122),Z3337⟩,⟨(R u70 Z668 70),Z1403,(R Z2564 u54 54),Z3581⟩,⟨Z878,Z1576,(R Z2725 u54 54),Z3803⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3974 u60 60),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1079 u54 54),(R (R Z1904 u69 69) u109 109),Z3096⟩,⟨⟨(R u43 Z481 43),Z4089,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1292,(R (R u45 (R Z2299 u41 41) 45) u47 47),Z3405⟩,⟨(R u71 Z721 71),Z1451,(R Z2591 u122 122),Z3654⟩,⟨Z911,(R (R u32 Z1610 32) u64 64),Z2786,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z957,(R u36 Z1695 36),Z2843⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4006,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),(R u71 Z2000 71),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨Z563,Z1332,(R (R u48 (R (R (R Z2460 u40 40) u44 44) u47 47) 48) u64 64),Z3503⟩,⟨(R u1 Z802 1),Z1487,(R Z2642 u123 123),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1000,(R u43 (R u36 Z1748 36) 43),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨Z417,Z4033,Z417,Z417⟩,(R (R Z1213 u96 96) u120 120),(R Z2142 u41 41),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R (R Z628 u69 69) u109 109),Z1375,(R u121 Z2525 121),Z3563⟩,⟨Z845,(R u32 Z1539 32),Z2677,Z3775⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3950,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1039,Z1852,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z463,Z4063,Z463,Z463⟩,(R u121 Z1255 121),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47),Z3353⟩,⟨(R u70 Z676 70),Z1410,Z2568,Z3594⟩,⟨Z886,(R Z1582 u96 96),Z2733,Z3825⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3980,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1093 70),(R (R Z1926 u40 40) u54 54),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u43 Z493 43),(R Z4120 u60 60),(R u43 Z493 43),(R u43 Z493 43)⟩,Z1297,Z2329,Z3427⟩,⟨(R u71 Z729 71),Z1457,Z2610,Z3661⟩,⟨Z924,(R u1 Z1647 1),(R u126 Z2797 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3906,(R u65 Z33 65),(R u65 Z33 65)⟩,Z974,(R u36 Z1704 36),Z2847⟩,⟨⟨(R u1 Z376 1),Z4014,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),Z2005,(R (R Z3234 u47 47) u64 64)⟩,⟨Z577,Z1345,(R u57 Z2493 57),Z3510⟩,⟨(R u1 Z811 1),Z1513,Z2647,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,(R u43 Z1760 43),(R u57 Z2916 57)⟩,⟨⟨Z431,Z4042,Z431,Z431⟩,(R u57 Z1223 57),Z2148,Z3320⟩,⟨(R u6 Z638 6),(R u32 Z1380 32),(R u121 Z2532 121),Z3569⟩,⟨Z854,(R u32 Z1544 32),(R (R Z2698 u100 100) u120 120),Z3782⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3958,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1051 u69 69),(R u45 Z1869 45),(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,(R u121 Z1261 121),(R (R (R u43 Z2195 43) u44 44) u47 47),Z3376⟩,⟨Z686,Z1417,Z2574,Z3615⟩,⟨Z895,(R u32 Z1590 32),Z2745,Z3829⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3984,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R u57 (R u45 Z3117 45) 57)⟩,⟨⟨Z506,(R Z4150 u60 60),Z506,Z506⟩,Z1303,(R u48 Z2340 48),Z3436⟩,⟨Z739,Z1466,Z2617,Z3672⟩,⟨Z929,(R u1 Z1659 1),(R u56 Z2808 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3910,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z979,Z1724,(R Z2854 u120 120)⟩,⟨⟨(R u65 Z396 65),Z4018,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),(R u121 Z2100 121),Z3245⟩,⟨(R u45 Z590 45),Z1353,(R u57 Z2502 57),Z3517⟩,⟨(R u65 Z826 65),(R u126 Z1525 126),(R u56 (R u36 Z2653 36) 56),Z3756⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3942,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1019,(R (R Z1796 u100 100) u107 107),(R u57 Z2922 57)⟩,⟨⟨Z443,Z4048,Z443,Z443⟩,(R u57 Z1231 57),Z2156,Z3328⟩,⟨(R u6 Z653 6),(R u32 Z1387 32),Z2557,Z3575⟩,⟨Z863,Z1571,(R Z2721 u54 54),Z3787⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3968,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1063 6),Z1890,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z475,Z4083,Z475,Z475⟩,Z1286,(R (R (R Z2274 u100 100) u107 107) u112 112),Z3385⟩,⟨(R Z709 u47 47),(R Z1426 u96 96),Z2583,Z3619⟩,⟨Z900,(R u32 Z1599 32),(R Z2751 u125 125),Z3833⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3988,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1113 7),Z1952,(R u57 (R u45 Z3124 45) 57)⟩,⟨⟨(R Z525 u107 107),Z4157,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1317 u122 122),(R (R Z2377 u109 109) u112 112),Z3446⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1477 u125 125),Z2621,Z3707⟩,⟨Z937,(R u65 Z1676 65),(R u56 Z2812 56),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,(R u65 Z1685 65),Z2818⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4003,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),(R u71 Z1991 71),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨(R Z552 u44 44),Z1322,(R u48 (R (R (R Z2457 u40 40) u44 44) u47 47) 48),Z3483⟩,⟨Z792,(R u32 Z1482 32),Z2633,Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3925,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z992,(R Z1742 u100 100),(R (R u56 (R (R Z2880 u40 40) u54 54) 56) u64 64)⟩,⟨⟨(R u65 Z408 65),(R Z4029 u60 60),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u56 Z1176 56),(R (R Z2139 u41 41) u44 44),(R (R Z3260 u123 123) u125 125)⟩,⟨Z609,(R Z1372 u123 123),(R u121 Z2519 121),Z3531⟩,⟨(R u65 Z835 65),(R u32 Z1536 32),(R u36 Z2663 36),Z3762⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3947,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1032,(R (R u36 Z1823 36) u44 44),(R u121 Z2942 121)⟩,⟨⟨Z457,Z4058,Z457,Z457⟩,(R u121 Z1249 121),(R Z2167 u122 122),Z3339⟩,⟨(R u70 Z670 70),Z1404,Z2565,Z3589⟩,⟨Z880,Z1578,Z2727,Z3806⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3977,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),Z1905,Z3097⟩,⟨⟨(R u43 Z484 43),Z4116,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1293,(R (R u45 Z2300 45) u47 47),Z3412⟩,⟨(R u71 Z723 71),Z1454,(R Z2592 u122 122),Z3656⟩,⟨Z913,(R (R u32 Z1612 32) u64 64),(R u126 Z2787 126),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,Z959,(R u36 Z1696 36),Z2844⟩,⟨⟨Z368,(R Z4009 u60 60),Z368,Z368⟩,(R u71 Z1142 71),(R u71 Z2002 71),Z3211⟩,⟨Z566,Z1336,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3505⟩,⟨(R u1 Z804 1),(R u32 Z1492 32),(R Z2644 u123 123),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1001,(R u43 (R u36 Z1751 36) 43),(R (R u56 (R (R Z2885 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z421,Z4034,Z421,Z421⟩,(R (R Z1214 u96 96) u120 120),Z2144,Z3317⟩,⟨(R (R Z630 u69 69) u109 109),(R u32 Z1376 32),(R u121 Z2528 121),Z3564⟩,⟨Z847,(R u32 Z1540 32),Z2682,Z3776⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3951,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1041,(R u45 Z1860 45),(R u57 Z2954 57)⟩,⟨⟨Z466,Z4066,Z466,Z466⟩,(R u121 Z1257 121),(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3372⟩,⟨(R u70 Z677 70),Z1411,Z2570,Z3595⟩,⟨Z889,(R Z1583 u96 96),Z2736,Z3826⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3981,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1095 70),(R u70 Z1938 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z495,Z4122,Z495,Z495⟩,Z1298,(R u48 (R u45 Z2330 45) 48),Z3432⟩,⟨(R u71 Z730 71),Z1459,Z2613,Z3663⟩,⟨Z925,(R u1 Z1650 1),(R Z2802 u120 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3907,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z975,(R u36 Z1705 36),Z2849⟩,⟨⟨(R u1 Z379 1),Z4015,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R Z3235 u47 47) u64 64)⟩,⟨Z578,Z1346,(R u57 Z2496 57),Z3512⟩,⟨Z814,(R u126 Z1514 126),(R u56 Z2648 56),Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1006,(R u43 Z1763 43),(R u57 Z2918 57)⟩,⟨⟨Z433,Z4043,Z433,Z433⟩,(R u57 Z1225 57),Z2150,Z3321⟩,⟨(R u6 Z644 6),(R u32 Z1381 32),Z2537,Z3570⟩,⟨Z856,Z1547,(R (R Z2699 u100 100) u120 120),Z3783⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3965,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1053 u69 69),(R Z1875 u5 5),(R u57 Z3010 57)⟩,⟨⟨Z472,(R Z4074 u60 60),Z472,Z472⟩,Z1263,(R (R u43 (R Z2196 u41 41) 43) u47 47),Z3378⟩,⟨(R u7 Z694 7),Z1421,Z2577,Z3616⟩,⟨Z896,(R u32 Z1592 32),(R Z2747 u125 125),Z3830⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3985,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),(R u70 Z1949 70),(R u57 Z3118 57)⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,Z1306,(R u48 Z2342 48),Z3437⟩,⟨(R u32 Z745 32),Z1468,Z2618,Z3677⟩,⟨Z931,(R u65 Z1670 65),(R u56 Z2809 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3911,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z980,Z1725,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z399 65),Z4021,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),(R (R Z2112 u107 107) u109 109),Z3246⟩,⟨(R u45 Z593 45),Z1359,(R u57 Z2503 57),Z3519⟩,⟨(R u65 Z828 65),(R u126 Z1526 126),(R u56 Z2654 56),Z3758⟩⟩,⟨⟨⟨Z162,Z3943,Z162,Z162⟩,Z1022,(R u36 Z1802 36),(R u57 Z2923 57)⟩,⟨⟨Z450,Z4049,Z450,Z450⟩,(R u57 Z1232 57),Z2158,Z3331⟩,⟨Z656,Z1389,Z2561,Z3577⟩,⟨Z866,Z1572,(R Z2722 u54 54),Z3789⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3969,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),(R (R Z1900 u69 69) u109 109),(R u57 Z3014 57)⟩,⟨⟨Z477,Z4084,Z477,Z477⟩,Z1287,(R u45 Z2285 45),Z3386⟩,⟨(R u71 Z714 71),Z1428,Z2586,Z3620⟩,⟨Z902,(R u32 Z1604 32),(R Z2752 u125 125),Z3835⟩⟩,⟨⟨⟨Z315,Z3993,Z315,Z315⟩,(R u7 Z1116 7),Z1958,(R u126 Z3198 126)⟩,⟨⟨(R Z526 u107 107),(R Z4159 u60 60),(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1318 u122 122),(R (R (R Z2429 u107 107) u109 109) u112 112),Z3452⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1478 u125 125),Z2624,Z3708⟩,⟨Z939,(R u65 Z1679 65),(R u56 Z2813 56),Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
