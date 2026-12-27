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
private def s2069297 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69823216705591) (lf 3391845) (lf 9518817198302440767492)) (node (lf 29139004497941) (lf 22951804950) (lf 12080701492) (lf 29139004497941)) (node (lf 29139809902627) (lf 8523735147) (lf 12214845494) (lf 29139809902627)) (node (lf 3691421747) (lf 3260687) (lf 3691421747) (lf 3691421747))) (node (node (lf 1122437) (lf 1613893) (lf 3539313) (lf 1122437)) (node (lf 1677910035) (lf 14832804045) (lf 12080021521) (lf 1677910035)) (node (lf 88859811084653856798556166) (lf 7852564565) (lf 15435907174) (lf 88859811084653856798556166)) (node (lf 846777897163456660) (lf 3244331) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 756683911430455428) (lf 113263053914246) (lf 3506559) (lf 756683911430455428)) (node (lf 7969822190145161576584) (lf 130307497435301) (lf 98966247473176) (lf 7969822190145161576584)) (node (lf 8560118005452542083208) (lf 136904768684216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 3825655849) (lf 3440961) (lf 3825655849) (lf 3825655849))) (node (node (lf 1695919) (lf 5302214727) (lf 14228168788) (lf 1695919)) (node (lf 2080595991) (lf 7047274537) (lf 16644374568) (lf 2080595991)) (node (lf 3154468903) (lf 3227907) (lf 3154468903) (lf 3154468903)) (node (lf 136901614182553) (lf 3408215) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 1204359) (lf 4228325425) (lf 3424615) (lf 1204359)) (node (lf 99516071190675) (lf 136903762026649) (lf 14228185172) (lf 99516071190675)) (node (lf 125905692565667) (lf 69826438324327) (lf 868410) (lf 125905692565667)) (node (lf 3959840803) (lf 3277077) (lf 3959840803) (lf 3959840803))) (node (node (lf 73735) (lf 125907840311491) (lf 3473779) (lf 73735)) (node (lf 3691241495) (lf 2883616) (lf 1187898) (lf 3691241495)) (node (lf 127005875298467) (lf 8523800679) (lf 1032298) (lf 127005875298467)) (node (lf 65424767508503) (lf 3424565) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 1417349) (lf 180324605132808) (lf 1187973) (lf 1417349)) (node (lf 3959676955) (lf 129757741613220) (lf 125354526933016) (lf 3959676955)) (node (lf 58827831877675) (lf 17248788669) (lf 58827831877675) (lf 58827831877675)) (node (lf 31339638497305) (lf 3375433) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 270353) (lf 1744981) (lf 15436128358) (lf 270353)) (node (lf 1318945) (lf 860201) (lf 116560312827956) (lf 1318945)) (node (lf 12819243183) (lf 3449251) (lf 12819243183) (lf 12819243183)) (node (lf 4094124085) (lf 3391835) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 1597587) (lf 11806195463340117327904) (lf 3391851) (lf 1597587)) (node (lf 99516339658901) (lf 23220420682) (lf 15436144742) (lf 99516339658901)) (node (lf 125906229502117) (lf 24696963120) (lf 126458065109076) (lf 125906229502117)) (node (lf 93091568025198314593337380) (lf 3490073) (lf 93091568025198314593337380) (lf 93091568025198314593337380))) (node (node (lf 1122439) (lf 1630279) (lf 3187075) (lf 1122439)) (node (lf 819742003734659206) (lf 6778806339) (lf 15302008932) (lf 819742003734659206)) (node (lf 1384489) (lf 7986798647) (lf 1384489) (lf 1384489)) (node (lf 104465954168998) (lf 3506487) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 1302673) (lf 1663051) (lf 11275378728) (lf 1302673)) (node (lf 1946378261) (lf 108203214755541699262988326) (lf 10201579544) (lf 1946378261)) (node (lf 11678351531) (lf 210015244697662) (lf 11678351531) (lf 11678351531)) (node (lf 101717107974297) (lf 3490121) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1712273) (lf 1531287650685190164) (lf 1032197) (lf 1712273)) (node (lf 270361) (lf 136904835899561) (lf 16644472884) (lf 270361)) (node (lf 16040452263) (lf 3383707) (lf 16040452263) (lf 16040452263)) (node (lf 12685058221) (lf 3375457) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 73733) (lf 1441184869865881632) (lf 3441009) (lf 73733)) (node (lf 6641530511650192507012) (lf 761941) (lf 1032199) (lf 6641530511650192507012)) (node (lf 1368103) (lf 958563) (lf 126459138850916) (lf 1368103)) (node (lf 103366442524836) (lf 3408169) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 1122313) (lf 5302181955) (lf 3383707) (lf 1122313)) (node (lf 119307280507029) (lf 7181459491) (lf 2031761) (lf 119307280507029)) (node (lf 89464347826474012186542088) (lf 141303956054201) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 104465886920854) (lf 3440955) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1433735) (lf 1495245658989871172) (lf 12214902838) (lf 1433735)) (node (lf 6241624093) (lf 130857387475110) (lf 116559507521576) (lf 6241624093)) (node (lf 12684992677) (lf 3162371) (lf 12684992677) (lf 12684992677)) (node (lf 136901614297241) (lf 3424597) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 10134659219) (lf 120960776315028) (lf 10201653272) (lf 10134659219)) (node (lf 6644129827) (lf 15906676941) (lf 125356540198966) (lf 6644129827)) (node (lf 3288703017) (lf 3244301) (lf 3288703017) (lf 3288703017)) (node (lf 4228341807) (lf 3490145) (lf 4228341807) (lf 4228341807))))) (node (node (node (node (lf 1204357) (lf 69823216705583) (lf 3424613) (lf 1204357)) (node (lf 46732801155093) (lf 22952198166) (lf 475143) (lf 46732801155093)) (node (lf 29140078370853) (lf 8523735143) (lf 14227767354) (lf 29140078370853)) (node (lf 3959857203) (lf 3293455) (lf 3959857203) (lf 3959857203))) (node (node (lf 1220741) (lf 5704884293) (lf 3359091) (lf 1220741)) (node (lf 2080579607) (lf 14832803997) (lf 12080783412) (lf 2080579607)) (node (lf 100616656707747) (lf 7852564533) (lf 16644882534) (lf 100616656707747)) (node (lf 1499191) (lf 3506479) (lf 1499191) (lf 1499191))) (node (node (lf 9887797121271134814212) (lf 7047012421) (lf 3539327) (lf 9887797121271134814212)) (node (lf 7969822190145161560200) (lf 129757943210180) (lf 100065759117336) (lf 7969822190145161560200)) (node (lf 8560118009301034123400) (lf 2105565) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 3825655833) (lf 3473729) (lf 3825655833) (lf 3825655833))) (node (node (lf 927837191354318982) (lf 14027448519) (lf 15301640197) (lf 927837191354318982)) (node (lf 10805829783) (lf 860261) (lf 11275321384) (lf 10805829783)) (node (lf 4228243495) (lf 3260675) (lf 4228243495) (lf 4228243495)) (node (lf 11584834534455804051498) (lf 3424599) (lf 11584834534455804051498) (lf 11584834534455804051498)))) (node (node (node (lf 1335431) (lf 4228325409) (lf 3457383) (lf 1335431)) (node (lf 117108257235091) (lf 14564360344) (lf 15301640199) (lf 117108257235091)) (node (lf 125906229436579) (lf 16040706222) (lf 2031674) (lf 125906229436579)) (node (lf 3959840787) (lf 3162391) (lf 3959840787) (lf 3959840787))) (node (node (lf 188423) (lf 125908377182403) (lf 3342709) (lf 188423)) (node (lf 84022336846697872777953286) (lf 23623073824) (lf 14227767313) (lf 84022336846697872777953286)) (node (lf 127005875364007) (lf 1040503) (lf 2031742) (lf 127005875364007)) (node (lf 93696104730989123407855654) (lf 3473717) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 1679533) (lf 1477237857080344584) (lf 10200743941) (lf 1679533)) (node (lf 3959644179) (lf 1892455) (lf 126454038577176) (lf 3959644179)) (node (lf 58827831894059) (lf 140753327849660) (lf 58827831894059) (lf 58827831894059)) (node (lf 3825541145) (lf 3408201) (lf 3825541145) (lf 3825541145))) (node (node (lf 1187977) (lf 1531287651155091524) (lf 1089642) (lf 1187977)) (node (lf 2214846489) (lf 136904835916005) (lf 125356405981236) (lf 2214846489)) (node (lf 16040468655) (lf 3482023) (lf 16040468655) (lf 16040468655)) (node (lf 4094124077) (lf 3440987) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 1597603) (lf 1441185969646010416) (lf 3285391) (lf 1597603)) (node (lf 117108525703317) (lf 23220420634) (lf 868359) (lf 117108525703317)) (node (lf 6641602578041397330052) (lf 202317522337840) (lf 14227947604) (lf 6641602578041397330052)) (node (lf 93091568025198314593337364) (lf 3211559) (lf 93091568025198314593337364) (lf 93091568025198314593337364))) (node (node (lf 1237127) (lf 581699) (lf 3219847) (lf 1237127)) (node (lf 1253401) (lf 6778806307) (lf 15435874321) (lf 1253401)) (node (lf 26940786663461) (lf 974903) (lf 26940786663461) (lf 26940786663461)) (node (lf 104465954168982) (lf 3178809) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 1433745) (lf 7181279307) (lf 12080021509) (lf 1433745)) (node (lf 2214830101) (lf 130857454854342) (lf 98967321215016) (lf 2214830101)) (node (lf 3020251173) (lf 210015244632126) (lf 3020251173) (lf 3020251173)) (node (lf 136901614297269) (lf 3490125) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1204243) (lf 119311307415701) (lf 1089662) (lf 1204243)) (node (lf 88521290514576) (lf 136355080093864) (lf 12080627764) (lf 88521290514576)) (node (lf 16040583343) (lf 3178761) (lf 16040583343) (lf 16040583343)) (node (lf 12685058205) (lf 3408225) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 172037) (lf 6644359235) (lf 3457393) (lf 172037)) (node (lf 7822122132367603810436) (lf 761933) (lf 1106046) (lf 7822122132367603810436)) (node (lf 30239321546787) (lf 958515) (lf 15301689444) (lf 30239321546787)) (node (lf 103366442524820) (lf 3424553) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 2751668233) (lf 6912794691) (lf 3408255) (lf 2751668233)) (node (lf 6789122479188201341064) (lf 13134604255219359170628) (lf 1032209) (lf 6789122479188201341064)) (node (lf 89464347826477860678582280) (lf 140754200363224) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1515577) (lf 3506491) (lf 1515577) (lf 1515577))) (node (node (lf 1695879) (lf 15906480325) (lf 475141) (lf 1695879)) (node (lf 12684894365) (lf 1908841) (lf 125355600674856) (lf 12684894365)) (node (lf 15906218149) (lf 3187075) (lf 15906218149) (lf 15906218149)) (node (lf 101716973658265) (lf 3473749) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 84672462880915) (lf 118761551593620) (lf 11274616839) (lf 84672462880915)) (node (lf 11208532131) (lf 15906676909) (lf 126456051843126) (lf 11208532131)) (node (lf 401453) (lf 3162383) (lf 401453) (lf 401453)) (node (lf 8523341883) (lf 3514795) (lf 8523341883) (lf 8523341883))))) (node (node (node (node (lf 1335429) (lf 12819218590) (lf 3457381) (lf 1335429)) (node (lf 46732801187861) (lf 188024407769110) (lf 1105978) (lf 46732801187861)) (node (lf 55528894308389) (lf 8523735119) (lf 15301640250) (lf 55528894308389)) (node (lf 3959873587) (lf 3326223) (lf 3959873587) (lf 3959873587))) (node (node (lf 1351813) (lf 6778691653) (lf 3391859) (lf 1351813)) (node (lf 3691192343) (lf 2883676) (lf 12215001142) (lf 3691192343)) (node (lf 127004935774371) (lf 7852433461) (lf 15436071014) (lf 127004935774371)) (node (lf 34638441930775) (lf 3375413) (lf 34638441930775) (lf 34638441930775))) (node (node (lf 1286289) (lf 4765294601) (lf 1105925) (lf 1286289)) (node (lf 1269787) (lf 129757943210148) (lf 10201022488) (lf 1269787)) (node (lf 8560118009301034107016) (lf 2105533) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 3825639465) (lf 3506497) (lf 3825639465) (lf 3825639465))) (node (node (lf 1187857) (lf 16040714439) (lf 15301910628) (lf 1187857)) (node (lf 12819112095) (lf 7047258153) (lf 100067638165556) (lf 12819112095)) (node (lf 91277957943850287122169894) (lf 3350935) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 11584834534455804051482) (lf 3473751) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 1597575) (lf 4094107681) (lf 3506535) (lf 1597575)) (node (lf 99516339626131) (lf 16644776088) (lf 15301927012) (lf 99516339626131)) (node (lf 99517413531813) (lf 24696963176) (lf 1032250) (lf 99517413531813)) (node (lf 1482805) (lf 3277079) (lf 1482805) (lf 1482805))) (node (node (lf 319495) (lf 125908377247941) (lf 3252619) (lf 319495)) (node (lf 100615985504407) (lf 6913040483) (lf 14228267092) (lf 100615985504407)) (node (lf 6715398561535624495238) (lf 8523800631) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 93696104730989123407855638) (lf 3506485) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 918828892453732484) (lf 180326886850568) (lf 10201636888) (lf 918828892453732484)) (node (lf 10604478619) (lf 108203214782563847118798918) (lf 10201415704) (lf 10604478619)) (node (lf 58827831861283) (lf 210015244697710) (lf 58827831861283) (lf 58827831861283)) (node (lf 11511025036863824265240) (lf 3424585) (lf 11511025036863824265240) (lf 11511025036863824265240))) (node (node (lf 1319057) (lf 1531274456545656852) (lf 2031621) (lf 1319057)) (node (lf 270367) (lf 128108608659625) (lf 126455917625396) (lf 270367)) (node (lf 12819226795) (lf 3514795) (lf 12819226795) (lf 12819226795)) (node (lf 33539064504365) (lf 3490139) (lf 33539064504365) (lf 33539064504365)))) (node (node (node (lf 873787397950718084) (lf 1441185969646010400) (lf 3375473) (lf 873787397950718084)) (node (lf 117110136316053) (lf 23220273178) (lf 2031623) (lf 117110136316053)) (node (lf 8412490009117514285188) (lf 24696913968) (lf 16644735060) (lf 8412490009117514285188)) (node (lf 93091568007182266614972436) (lf 3309863) (lf 93091568007182266614972436) (lf 93091568007182266614972436))) (node (node (lf 1368199) (lf 647239) (lf 3416479) (lf 1368199)) (node (lf 10330428900450345598984) (lf 7181492323) (lf 15436226662) (lf 10330428900450345598984)) (node (lf 89464347826477860678582308) (lf 141303956185305) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 101167352037526) (lf 3359035) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1695889) (lf 7181295691) (lf 12080685108) (lf 1695889)) (node (lf 6241394717) (lf 130857454854310) (lf 100066832859176) (lf 6241394717)) (node (lf 4094042157) (lf 1720444884563640382) (lf 4094042157) (lf 4094042157)) (node (lf 101717107875993) (lf 3375445) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1543675923) (lf 121510330671253) (lf 1187847) (lf 1543675923)) (node (lf 2885984291) (lf 1630363545429098570) (lf 12214288438) (lf 2885984291)) (node (lf 3288719401) (lf 3178765) (lf 3288719401) (lf 3288719401)) (node (lf 1564735) (lf 3440993) (lf 1564735) (lf 1564735)))) (node (node (node (lf 303109) (lf 13356277955) (lf 3482023) (lf 303109)) (node (lf 7822230220957683957892) (lf 761885) (lf 10201735192) (lf 7822230220957683957892)) (node (lf 56628540153895) (lf 811059) (lf 16644866148) (lf 56628540153895)) (node (lf 101167217803412) (lf 3457321) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 79790579942186610048679940) (lf 6912860231) (lf 3441023) (lf 79790579942186610048679940)) (node (lf 7969714099905612644488) (lf 13134604255219359170596) (lf 1187966) (lf 7969714099905612644488)) (node (lf 89464347826477860678565896) (lf 140754200363192) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 3825655861) (lf 3375425) (lf 3825655861) (lf 3825655861))) (node (node (lf 1433759) (lf 8707854109071898132676) (lf 1089594) (lf 1433759)) (node (lf 12684861589) (lf 7047274597) (lf 126455112319016) (lf 12684861589)) (node (lf 15906349229) (lf 3195139) (lf 15906349229) (lf 15906349229)) (node (lf 136901614280873) (lf 3490133) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 1220629) (lf 120960574849172) (lf 11275395112) (lf 1220629)) (node (lf 93469629776035) (lf 1957999) (lf 12214681654) (lf 93469629776035)) (node (lf 401449) (lf 3211535) (lf 401449) (lf 401449)) (node (lf 4228309023) (lf 3539297) (lf 4228309023) (lf 4228309023))))) (node (node (node (node (lf 1597573) (lf 4228358177) (lf 3359079) (lf 1597573)) (node (lf 83418980732527781374738436) (lf 188024407769110) (lf 14227767303) (lf 83418980732527781374738436)) (node (lf 99517145063587) (lf 8523735087) (lf 15435874362) (lf 99517145063587)) (node (lf 3691405347) (lf 3178773) (lf 3691405347) (lf 3691405347))) (node (node (lf 1613957) (lf 117111747289283) (lf 3424627) (lf 1613957)) (node (lf 3691175955) (lf 23623073824) (lf 475153) (lf 3691175955)) (node (lf 127005875314855) (lf 1675403389523623988) (lf 2031722) (lf 127005875314855)) (node (lf 31339772698647) (lf 3391797) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 1286277) (lf 180326886850628) (lf 1187845) (lf 1286277)) (node (lf 3959660571) (lf 127558718357668) (lf 116558433779736) (lf 3959660571)) (node (lf 32438747504683) (lf 17248919741) (lf 32438747504683) (lf 32438747504683)) (node (lf 3825639449) (lf 3522881) (lf 3825639449) (lf 3825639449))) (node (node (lf 139273) (lf 14027440272) (lf 15435874309) (lf 139273)) (node (lf 12819095703) (lf 7047258153) (lf 12080070708) (lf 12819095703)) (node (lf 11879702695) (lf 3416479) (lf 11879702695) (lf 11879702695)) (node (lf 1548349) (lf 3490135) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1335443) (lf 3825606689) (lf 3359083) (lf 1335443)) (node (lf 117110136283283) (lf 6241738779) (lf 15435874311) (lf 117110136283283)) (node (lf 125906229469349) (lf 202317522337840) (lf 125358553464916) (lf 125906229469349)) (node (lf 93089501971846011145191444) (lf 3424537) (lf 93089501971846011145191444) (lf 93089501971846011145191444))) (node (node (lf 581639) (lf 954875284410613892) (lf 3449251) (lf 581639)) (node (lf 711652314142883974) (lf 7181475939) (lf 15301640209) (lf 711652314142883974)) (node (lf 8486285992611741450374) (lf 974951) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105015642742935) (lf 3424567) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 9961593105864873607174) (lf 180326886834184) (lf 11274616837) (lf 9961593105864873607174)) (node (lf 1286173) (lf 108203214782563847118798886) (lf 16644243480) (lf 1286173)) (node (lf 10994736874783114616866) (lf 1720444884563640382) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 101717107974313) (lf 3457353) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1450129) (lf 1531287651155091476) (lf 2031749) (lf 1450129)) (node (lf 270365) (lf 136904835915945) (lf 12080463924) (lf 270365)) (node (lf 12819226791) (lf 3547567) (lf 12819226791) (lf 12819226791)) (node (lf 33539064504349) (lf 3318163) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 1089541) (lf 1441185969377509408) (lf 3408241) (lf 1089541)) (node (lf 117110136348821) (lf 1810525) (lf 2031751) (lf 117110136348821)) (node (lf 8412526040113556504708) (lf 974965) (lf 14228111444) (lf 8412526040113556504708)) (node (lf 93091568025198314593222676) (lf 3375401) (lf 93091568025198314593222676) (lf 93091568025198314593222676))) (node (node (lf 1630343) (lf 843847) (lf 3359103) (lf 1630343)) (node (lf 10330428900450345582600) (lf 7181459523) (lf 1187946) (lf 10330428900450345582600)) (node (lf 89464347790445215167578120) (lf 141303956185273) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 855785096552431766) (lf 3391803) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1302663) (lf 7181262915) (lf 12214255621) (lf 1302663)) (node (lf 4093878293) (lf 127558852591782) (lf 11274764328) (lf 4093878293)) (node (lf 11879686309) (lf 2105592) (lf 11879686309) (lf 11879686309)) (node (lf 136901614297257) (lf 3391829) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1812127763) (lf 120960776315076) (lf 1187975) (lf 1812127763)) (node (lf 2886000675) (lf 1630363545429098538) (lf 116560447045686) (lf 2886000675)) (node (lf 401455) (lf 3195149) (lf 401455) (lf 401455)) (node (lf 4228341815) (lf 3473761) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 565253) (lf 111063963566275) (lf 3506545) (lf 565253)) (node (lf 1237015) (lf 6241820749) (lf 11275477032) (lf 1237015)) (node (lf 56628540203047) (lf 1666396741098553394) (lf 15301853284) (lf 56628540203047)) (node (lf 103366241058964) (lf 3162411) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 684626317392527492) (lf 127007486173379) (lf 3473791) (lf 684626317392527492)) (node (lf 7969822186296669536392) (lf 107598678058756990325784612) (lf 92369177608216) (lf 7969822186296669536392)) (node (lf 6789194545579406164104) (lf 140754200232120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 31339772813337) (lf 3408193) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 1695903) (lf 1695823) (lf 14227767301) (lf 1695903)) (node (lf 1302559) (lf 860263) (lf 11275157544) (lf 1302559)) (node (lf 3288719399) (lf 3219847) (lf 3288719399) (lf 3288719399)) (node (lf 136901614280857) (lf 3359063) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 46732801122323) (lf 22952198214) (lf 12080021511) (lf 46732801122323)) (node (lf 1351717) (lf 7449960551) (lf 16644489270) (lf 1351717)) (node (lf 97318457409680) (lf 3244303) (lf 97318457409680) (lf 97318457409680)) (node (lf 8523341879) (lf 3375461) (lf 8523341879) (lf 8523341879))))))
set_option maxRecDepth 65536 in
private def p2069297 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a296c12705ad 0x10cc1be452f86fa 0xb32298c04f06ba 0x8041a74533865e) (w 0x101c1664535865a 0xd6421883748a6f 0x229cc0010086 0xd7c1bb435986b2)) (q (w 0xf521afc37d0086 0x894135437786e2 0x14ee05281ac86fb 0x102a298c5310001) (w 0x5cc031440b883a 0x103e21c840e8a7b 0xb5a29fc2af05e9 0xbda2a0c12505de))) (q (q (w 0x99429e4543855e 0xb1412d822e8a7b 0x38c0794545858e 0x43402080bf0186) (w 0xa8c15081a1009a 0x151e04a81df0692 0x6d22a4c439080d 0x10bc21e454b83a6)) (q (w 0xdb41e8454d87c6 0xcea2a7c24b07a3 0xdc41da455185d6 0x63c18d8196876b) (w 0x65e15682be831f 0xd022a9c439086d 0x154c1e4455583ba 0x156621a83d68aaf)))) (q (q (q (w 0xf6e202841d07b5 0x156e00f801b04e1 0x9da2aec2fb0099 0xdac1ce455f844e) (w 0x15860e981b2873b 0x158e1b8843706a1 0x5f409e4565874a 0xe461fd83908acf)) (q (w 0x93a2b4c4350801 0x15ae00f801905b6 0xcfa1d3c435074d 0xddc21b456d83a6) (w 0xaac1b483f486ef 0xcac1a8456f87b2 0x15ce09382d48ae3 0xdc42bac3f10551))) (q (q (w 0x15e61a88577886e 0x155c1a7457b8656 0x15f62ad845e8aaf 0x118c11b82ad05a1) (w 0x46409382f108ce 0xab4166457f85b6 0x8dc13f45818606 0x8dc2a7840c8b07)) (q (w 0x65a2a7c32f0afe 0xe6a0cbc01f003a 0x74c1a0439b885e 0x1616174813c8aff) (w 0x9b21e5c3cb0ad5 0x15ae00f801b0532 0xb7c1818557049d 0x155e194801f0032))))) (q (q (q (q (w 0xaa2136c56f04d9 0xe3c1b4856f87ea 0x3c400c801b016e 0xcac2b183968b0f) (w 0xf2209cc44f0272 0x119a2b1c4070872 0x7c00c82ef0a9e 0x71c229454f85b6)) (q (w 0x7d42ab84708b13 0x72c227812708ce 0x161c2c485610a96 0x161e0528457013e) (w 0xd9602783650709 0x11b21c2c2370599 0x3a406045878b0e 0xd3c1b5843e8b13))) (q (q (w 0x119c0cb8303080a 0xb6c17882ef08c6 0xffe2a483fe880b 0x7d40ff856108ad) (w 0x163623385570b17 0x7400c82e10acd 0x16460ef833e8b1f 0x15c22c9c54b08ad)) (q (w 0xa2422f855b06ee 0x27c2c5834106ef 0x16562c3844b03be 0x11c22cbc3f30549) (w 0x10405f45958b2a 0x65c2b483ca8b33 0xbc4177846308ce 0x2542cc459b85b6)))) (q (q (q (w 0xd9c1eb855b08be 0x5f409e83998732 0x6400b859b089e 0x27c2238445003a) (w 0xb6c2c3844b03be 0xf2a2ccc595066a 0x156c1e5c3d706ce 0xcfc2cdc28908be)) (q (w 0x112c0ef8599067a 0x10e41ef45998b0e 0x117c1e5856a8b3b 0x112c0ef833d0512) (w 0x77c1a043cb8b0e 0x2542a382788ad7 0x112c2238445002e 0x163423845478b0e))) (q (q (w 0x117c190846305d6 0x27c2b585478a8e 0x15ae2cc85870896 0x46409381ab08ad) (w 0xba4118844f05ae 0xf241d7824f0492 0x10f4233837106d2 0x162c1a88557086e)) (q (w 0x642b5833508e2 0xc6c18b809f003e 0x10bc1f143698b32 0x16362a6827e8ad7) (w 0xf2c2c845998ae2 0xda62c3844b06d2 0xf2e19681ff06a1 0x7c00d83d704e1)))))) (q (q (q (q (q (w 0x10dc1e5847084e3 0x6040ca83a506e2 0x6c0ec84570b3f 0x114c2c3844b003a) (w 0x6c2cf45a186d2 0x167e1b48453003a 0x7d408c84050271 0x7400c81b3036a)) (q (w 0x11c419582db013e 0x167c22b85a10682 0xddc10382a88273 0xfcc1d68471031e) (w 0x9c41ee836706da 0x4e4144845f0ab6 0x161c225801d0036 0x4e6236836908a6))) (q (q (w 0x10dc1b883970b09 0x115c22783cb02fa 0x7400c81d903c2 0x9fc2ce8396831f) (w 0x113c23382370b1e 0x63c1a082f105d6 0x117c231828908e2 0x4e418b83250646)) (q (w 0xda422985870896 0xa242be413988da 0x65c1ff82d0831f 0x118c23382ad046e) (w 0x70422782f105de 0x6a616d81a9034e 0x113c0be8399026d 0x115c2a581190a9e)))) (q (q (q (w 0x7400c80170352 0x112c04f8447088a 0x165419a82db0b0e 0x114c09c846d0376) (w 0xddc10582a8802f 0xf5c1b383f308e2 0x161c2258341031e 0x82420241378376)) (q (w 0x11c418183290626 0x65c2008367082e 0xbc4177846308ce 0x4dc16d81c5089e) (w 0x5e09c846d002e 0x83c16982fd0621 0x105412482a90462 0x10dc1b883c907e2))) (q (q (w 0x162c2ab857108ce 0x117c192845308e2 0x7c00c83410512 0x6ec2c3844b013e) (w 0xcd404f8546826f 0xbc40e2844e831f 0x63c229832308c6 0x4e42368017026e)) (q (w 0x4de0dd833c802f 0x63e1b883df04fd 0x4dc2cd81bb067d 0x164a09bc5870896) (w 0x101c1688119034e 0x8dc12783c906e2 0x114c23182eb08ce 0xa2422f83250642))))) (q (q (q (q (w 0x6419e833f05b6 0x161c225809f003e 0x4dc18c83170376 0x5e2368139002e) (w 0x15c200fc1df0679 0x10741e741378402 0x72401d80b68273 0xba417184da832f)) (q (w 0x6a60938142834f 0x14e2103c1fb06a5 0x31c065825704a6 0x5240a682930522) (w 0xaec1ed826a8413 0x9261ad83588417 0x10a138c2250575 0x7a410a42bb86ea))) (q (q (w 0xd660ee814486a7 0x14da1adc1810359 0xc3420a8439065e 0xa121b4c23706cf) (w 0xd7c0274371814a 0xd76219835c86bf 0xdd614b822104f9 0xc521bbc309059d)) (q (w 0xdbc1e3439982fa 0xeb60fd835086df 0x3c415443c78952 0xf5e180834c879f) (w 0x6a21edc59d0749 0xf76037806b03ae 0xa0a187c17d061d 0x5f409d43df814a)))) (q (q (q (w 0xf7e19983de87ff 0x100601d81050acd 0x10161f084350849 0xec61f383fb0761) (w 0xdb618a836d083d 0x10f4204c42f0811 0xebe21783ae8867 0xf2c222c1ab087a)) (q (w 0x474167444b83fe 0x118e07882a688af 0xc521b6c36d07f1 0xb321b5c36b0836) (w 0x151e17f8537856a 0x10522a7c0950185 0x156e21b85578872 0x16741f8457d861a))) (q (q (w 0x161e1fd83f88b0b 0xfe41fd8441078d 0xa5c25e832b054a 0xdfe1bf804e87f3) (w 0x6b215ec2af0579 0x70c1ef81ff0762 0x16341a6458b814a 0x164e18182370b1f)) (q (w 0xb1a2cac1fb069d 0x106a2cdc10f05da 0x10fc189859f883a 0xf5a2d1c17d0b43) (w 0xb522d2c3010afa 0x106c18645a785d6 0xfc415245a9883a 0x10de21b84390b57))))))) (q (q (q (q (q (q (w 0x167c1e145ad8796 0x16be20583e48787 0xf32166c40b0599 0xb3421f43cd885e) (w 0xe3e217838e859b 0xf62201c42f0805 0x60c0c843d9885e 0xe04209838c8b63)) (q (w 0x9fa1c0c04f0156 0xdea202c31f080a 0xc8c287437b8862 0x60427a45b3864a) (w 0xdf428145b58306 0x1096212831e8b6f 0x15162a28027058d 0x6740cc80dd0135))) (q (q (w 0xa8c150804c8137 0xb36166834e8543 0x14022dcc32b0a49 0x7922ddc3330656) (w 0xc3a2dec1850402 0x49c0d845bf85ca 0xc342ab84068b83 0x10bc1f18282880f)) (q (w 0xbc419e43e3887a 0x170e05284c68aaf 0xc321aec35d0001 0x10741fb45c5882a) (w 0x1076154841b8836 0x8dc29b45c7862a 0xdee1bd804e8a6f 0xea2208c4350821)))) (q (q (q (w 0x8c416b43a9885e 0x156c1a745c98232 0x3c40e382148ab7 0x44e01281128b97) (w 0x45a08ac0250229 0xd40974117804a 0x3ce03680f2825f 0x8ba0bfc06f02fd)) (q (w 0xcc058422f804e 0x4b601a812c8163 0x14f2019c033015d 0xc401f40af806e) (w 0x276011809c807f 0x10204cc0230131 0xdc12040318062 0x1c603882668083))) (q (q (w 0xf2120c2ef07b9 0xb409040198032 0xf601580aa805b 0x160200dc01b010d) (w 0xccc1b840878652 0x486196844a8157 0x2133c3330b15 0xd8c000436186c2)) (q (w 0x10e1bc80428003 0x592027c383009d 0xf4c12c41658746 0xd8e214831e84b3) (w 0xc7a1b8c423063d 0x10ac193431f884e 0xde61fd83e6864f 0x9621c1c3fb07d9))))) (q (q (q (q (w 0x10e41b8425987f6 0xe8e21a83b686e3 0x10921dbc43507d1 0x10bc18f43d3886a) (w 0xe2e218838a863f 0xd821cfc431073d 0x104c0004361885a 0x13e1f7804e8003)) (q (w 0x5202dc05b0029 0xdc00a4035806a 0x15e02b8014806f 0x5202cc0590029) (w 0x121400a43dd88ee 0xfa623e801487cf 0x521f6c48d0029 0x11e400a43ef8922))) (q (q (w 0x104e240801487f7 0x52211c49b0029 0x122400a4425892e 0x260048062802b) (w 0x18a005c00b00c5 0xa400c400d801a 0x8401f401980ce 0xc601080308053)) (q (w 0xf9a01fc44907b9 0x11441f4406388ba 0xf7623283ec80cf 0xfea1f3c46907dd) (w 0x115420943e9889a 0xfbe239842287db 0x521fdc46f0849 0xb74043401588c2)))) (q (q (q (w 0x104e20b8314810f 0x108e07881cb0431 0x10960fb81c10425 0x60c0e281050321) (w 0x66c0ac81148323 0x1322213c08f033a 0x1392214c4f903b2 0xb62215c4c103b2)) (q (w 0x109a16cc037006a 0x1ac0184427801e 0x94011819c8063 0x10be1e584f4885b) (w 0xdde15a832906ed 0x10ba218c22d0591 0x6140d54435875a 0x6460f481908873))) (q (q (w 0xa92224c1fb0aca 0x15641be444b8532 0x11762cb829906fb 0xf4c21d44778532) (w 0xfcc2254479826e 0x4dc101838088fb 0xa941f8855306a2 0x80e13f828304c2)) (q (w 0x80c2ce83f10895 0xa44041807f0192 0x15641db826f0526 0x147c101c29908fa) (w 0x98623b848b095e 0x145c287844909b1 0x11f4274426184c2 0x13a4275829906fa)))))) (q (q (q (q (q (w 0x76419e426184c2 0xe06195851e86fb 0xe0423b832b0a2d 0x11f4281426184c2) (w 0xe042ac85b68703 0x98428185050532 0x161c225851484c3 0x16742d543818882)) (q (w 0x104a23ec27f08ef 0x1402209c2e702fa 0xe9c0c8448183ee 0x5f410944138826) (w 0x6c0dd8192890b 0x9241448387067e 0x172c06380cb097e 0xea41d1836f03ca))) (q (q (w 0x15c421e843b0886 0xac415981fb03d2 0x11ec227818304d2 0x122e21d83ac8913) (w 0x138c244848d87a6 0x14e2209c1830826 0xabc27744918196 0x6cc1e7842a892f)) (q (w 0xa0c0c2809f09ca 0x11042b5831f0b0e 0x125c0fd8571087a 0x53a209c41309e6) (w 0x5d40bc83610742 0x7940f182130196 0xe941d383b5077e 0x12640c881c503d2)))) (q (q (q (w 0x60c0fa844908e2 0x5e615782b30562 0x5e60bc848909c5 0x10ec1a8819109c5) (w 0x5e41b883d3074a 0xe620bcc1f50306 0x10fc158c59f05ca 0x13cc26985710567)) (q (w 0x5e620981f502f2 0xe8600d80010711 0x13c4295844909c1 0xcfa0bcc26102f2) (w 0x4cc14481ab0852 0x172c2d882130992 0xdbc0fd81c503d2 0x10f422183a9075e))) (q (q (w 0x147c0c1851d075a 0x9840bc84db09d6 0x5e60c1848c8267 0xc3210fc22b043d) (w 0xadc0a7426185d2 0x6c1c3839f0492 0x32c07a810302ea 0x78c2d88213018e)) (q (w 0x7a42e5819303ca 0x11b424a81fb038a 0xe8c1d3818304d2 0xeb4221836f0916) (w 0x13c429584e102f2 0x5e617582d281eb 0xe821dac2650081 0x1d4017821b018e))))) (q (q (q (q (w 0x7942e5801d0202 0x16c40c9827f0506 0x15ac18f83a306de 0x10f421d84430752) (w 0x7ec0e281e90ae2 0x64a00ec18304d2 0xe3400d803d037a 0x32c1248001070e)) (q (w 0x86c07c80c9018e 0xa0c0f181e50b96 0xc7c1d1836f04fe 0x10ec22183a90ad6) (w 0x7ec0f48571087a 0x9a400e844f08f6 0x8040d6401d8306 0xe860f48484871b))) (q (q (w 0x10a60fd8413838a 0x13b2215c2b506d1 0xd7a224c2eb046e 0xa7414d815502ea) (w 0x8d41538217042a 0x6ec26080f10146 0x114c19d833d0512 0xa0c22484a108fe)) (q (w 0x15ac2c3836f04fe 0x15c421e84410886 0x7600e84d303f6 0x8dc20282b50a51) (w 0x85e17581558a4a 0x592153c0f10add 0x7e40ba814b04b2 0xa6c12982fd0232)))) (q (q (q (w 0x5e416b852f0442 0xd7412482c70576 0x3fc0818231046a 0xae405180a10102) (w 0x65c2d8827f056e 0xea42b5831f016a 0xec29482a7071e 0xcec14484d101e2)) (q (w 0x7a425d849908e2 0x5540c18217038a 0x7427184f30306 0x2061b78442803b) (w 0x76099801d01e9 0x1444259848f0405 0xd32050c59305d6 0xa6423e40a38a9a))) (q (q (w 0x28605084e90892 0xa6405ac4370759 0x15120aac51101eb 0x4b40b2c01301f6) (w 0xcf40b8828b03b2 0x5540bc82d70676 0x10d20aac27f0462 0xcec19e828b03b2)) (q (w 0x164c0aa83790882 0x88407f82c682ab 0x286050815482eb 0xee41f5820903c5) (w 0x9ac0ba85b082ab 0x7a40aa83d90752 0x11c40ec850103ee 0x6ec0c184bb0932)))))))) (q (q (q (q (q (q (q (w 0xa6419d833d0516 0x60c10b85290a2e 0x149a050c0a109e6 0xe041a681558602) (w 0x74050852b0142 0x5f4211401d8266 0xb0c0ad81128143 0xa6c1524133858e)) (q (w 0x65e15b83d282b7 0x109426881d90a01 0xbac16341f98846 0x93a104c2210407) (w 0x2401a42178076 0x2140c94035801a 0x16c2042c18303de 0x146a0f6c1ed0206))) (q (q (w 0xc0427741ef8602 0xa9e18184ec84b3 0x14e215cc40b06c5 0xc7e2d881ed0202) (w 0xfea03ac0750505 0x4e412343818016 0x3400583ec871f 0x8521dcc4a30012)) (q (w 0x6141c643eb81e2 0x10160638292871b 0x102e15280d50551 0x11260fd81e90b95) (w 0x72202c29d0809 0x161c225401d86ae 0xc4061444b8882 0x56c075835e88a7)))) (q (q (q (w 0x65c0a740eb8552 0x6c1c3839f0492 0x110c1b78428829f 0x27c2c44197875a) (w 0xe1e01882830552 0x53a1cfc09f0505 0x64c0b080f702a6 0x78c0de81210b62)) (q (w 0xe8c0f280cb018e 0x32e0c181e903f6 0x32c26a81d9070d 0xdbc22484bf0512) (w 0x110c1d4856b0b0e 0xd4421e843b0882 0x740fd847b089e 0x136200ec269032e))) (q (q (w 0x760cb801d01ea 0x9fa065c221042d 0x54e124814f8466 0x10c1b882b706c1) (w 0x14aa021c2a5053e 0xf0c1884161803a 0x5e400d82fd0846 0x8c400085250712)) (q (w 0xdc413f82b7056a 0x4040be849908e2 0x64c2ce80750b62 0x60f48183038a) (w 0xba41e083cd0195 0x9e414484d10846 0x114a00dc17d04fa 0x7e426880e90512))))) (q (q (q (q (w 0x41de84230432 0xbec294804d019e 0x5f425e847305f2 0x7140c9807d04d2) (w 0x60f4818309c6 0xb6c03ac36d0549 0x7a42d880ff058a 0x6c14b81c502fa)) (q (w 0x60c0c9807d0002 0x627181c503d2 0x149404f8237050d 0xd0401882eb0182) (w 0x7e426880e90512 0x16741df84230432 0x7a400083a5074e 0x6271817d038a))) (q (q (w 0xadc1e983e102a5 0x11c414f82bb063e 0x2140f684bb0932 0x4040c1819300fe) (w 0x138c0e281e90b62 0x1494104826a8037 0xdc41fa82b507b2 0x12ec24c84710086)) (q (w 0x1fc0f6801b0b56 0x64c2d8810101fe 0x71404281e90306 0x428b852909c6) (w 0x8dc0bc85248003 0xc4c17e827f0462 0xe942cf859d05d2 0x138c0be80010756)))) (q (q (q (w 0x7d41cf81b68003 0x7e410981190a02 0x16741df8135084a 0xeac1d283a7073a) (w 0x147c082819105ca 0x5f40e281e90002 0xba418a400189c6 0x7400081608037)) (q (w 0x10e0fd83ea8003 0x167c269817d0035 0x13cc0fd8351087e 0xbe42ae40018002) (w 0xb9408282bc8037 0xc1411a858e80ff 0x49c0eb8140810b 0x33e0e981b08197))) (q (q (w 0x16fc0a9c569082d 0x64608782c482c3 0x64e0f881f30099 0x6de11d823d0a61) (w 0xb420f6c5630499 0x7e619782850b5e 0x14ca104c0950335 0xcbc2c1421985fe)) (q (w 0x8ee14c85ac8467 0x117211ec4770465 0x38c079424d8642 0x14ea142c0c3017e) (w 0x5f421242b78666 0xb460f0833e857b 0x5040a2816702fd 0x1240108025028b)))))) (q (q (q (q (q (w 0xbe60ff81aa82cf 0x35e06c80d704dd 0x85406a80d304dd 0x99c23940d381ae) (w 0xd0206ac4590302 0x38c05840d785de 0x6f40fb835281b3 0x99e11a827e842b)) (q (w 0x6f40fe80a90359 0xfea0fec3330302 0xc7e00380050006 0xa24230823b08e5) (w 0x116406a844d08de 0xebc21e83ca867f 0x11ca1a9c47308b2 0x18a1b6c4590796))) (q (q (w 0xdb4221836f042a 0x6b404f80bd01d2 0x11cc0ff833f06a6 0x60406a844d0666) (w 0x1c0028003037a 0x2f622c80230042 0x2f422a81bb0859 0x11640c2806281ab)) (q (w 0x85600380050006 0xebc1e080f10421 0xccc0528215035a 0x67c0f380d508b2) (w 0x19c0be81df07d2 0x8c012819d03ba 0x1400180bd08aa 0x7dc03140bd800e)))) (q (q (q (w 0x1c0028003017a 0x1400183fb08b2 0x57c10940bd800e 0x74c0ce40d582c6) (w 0x57e05e8023004a 0x6cc04f823703f1 0xddc2394163817a 0xec09d83970a92)) (q (w 0x4640b181d907d2 0x7140be82b5017a 0xc003815f07da 0x764019413b800a) (w 0x17409d81b10372 0x4ee00182db017a 0xec11b81ed0431 0x4bc0d881d907d2))) (q (q (w 0xb6c17880670276 0xf9c15a846f017a 0x11ac0038003000a 0x4ee0138025058e) (w 0x9e01380250405 0x18a0b1c16f025d 0x7d4210836f0742 0xfb40e280270276)) (q (w 0xc003846f02be 0x4ee0be8313000a 0xbfc16d82f100ce 0x1c001800507ce) (w 0x57e237802708d6 0x4ee03382e10275 0xf9c17f80bd03ae 0xc002846f004e))))) (q (q (q (q (w 0x4ea0b7c46b000e 0xbfc0af816f02ce 0x11bc01383e708d6 0x9e0038003000a) (w 0x32a09dc16902fd 0x8401280cb85de 0xb6c138415f817a 0xf9c15685690642)) (q (w 0x1c001800502be 0xa0a0b4c02708ca 0x5a40b3416f8656 0x19a0b3c46f0376) (w 0x10b41f68167038a 0x1400180070376 0x2ec07280f282cf 0x4ec09f4169835e))) (q (q (w 0x960248021004a 0x2f40d9809f02dd 0x5a401240498376 0x8c01081c508a2) (w 0x10b41f680bd008e 0x1400180070376 0x11cc0b383e10092 0x940e383e8804b)) (q (w 0x14001842d07da 0xa12012c1bb000e 0x11c01180210512 0xd9c18184728043) (w 0x119416e82ad046e 0x57c1f38023804e 0x841f481c908a2 0x14001842d07da)))) (q (q (q (w 0x541fd81bb000e 0x1c0028003004a 0x27c0fa81b2802b 0x15ac2a9828306a2) (w 0xcac05e83f507e2 0x841f480f10552 0x14001831f08e6 0xa641264021800e)) (q (w 0x11940108461004b 0x2840334021804e 0x1c002800302be 0x14011846907f6) (w 0x11e1e08003000e 0x1402381e900c5 0x1002023c003000e 0x11940af806705ca))) (q (q (w 0xc0038005004e 0x54023839b07f6 0x1c002802308d2 0x74c1fd40158006) (w 0x14001801508aa 0x5605e8021000e 0x5422681d907f5 0x1c00280030042)) (q (w 0xb641f34003817a 0x1600182fd0606 0x1e16f82ff0855 0x26a00ac0030099) (w 0xc15040218006 0x9e00180368047 0x15a01bc00300b5 0xc02c40478006))))))) (q (q (q (q (q (q (w 0xd600180348093 0x64a00dc0030035 0x5ec1af40038006 0x15e14f82a4809b) (w 0x1660c081bd0355 0xd2c13e82c1033d 0x18e177855480b7 0x96c033c15d0029)) (q (w 0x66416282c701ba 0x374033409b833a 0x6ca033c19d0332 0x652050c1b502c6) (w 0x9e205ec2bf063a 0x1e405840dd812a 0x99a09dc0c30182 0x14409d413f8b3a))) (q (q (w 0x160a09dc06d00d6 0x10aa0aec43d0ad6 0x1c25b415f85be 0x67403c802082c7) (w 0x5a6107831482cf 0x159a0bdc2ed0a59 0x64e174803b0396 0x111c026c1770099)) (q (w 0x15e20bbc47500ca 0x6ae19681ff01e2 0x127414481e10275 0xc4a09dc4a50356) (w 0xdcc0bb837b060e 0x91c0768019046a 0x34c1548057049e 0xfc420a83bd0792)))) (q (q (q (w 0x6623a806507aa 0x12d411882ef05a5 0xd54119827f05fa 0xaa2032c5530b3a) (w 0x105400c816982d2 0xb8c112806507e2 0x129419681ff0166 0x4ec25683210262)) (q (w 0x640d5849c8033 0xd5200cc4b9094a 0x16fa032c4b502ba 0xf2c252413b8ab6) (w 0x10fc2cf839882ef 0xb9400c849f02ee 0x45200cc019093e 0x90425c411581f6))) (q (q (w 0x19400c813b093e 0x640fd84a88033 0xc0425b40198656 0x5f42e340198032) (w 0x2ea032c2e701e2 0x6425e413b8162 0x5de17583408033 0xd020d7c1ff00b1)) (q (w 0x2620d9c28903c2 0x1140bb855503c2 0x71e00c84b105da 0xa24139859b0131) (w 0x642588045038e 0xfc02085408133 0xfe404c827d0456 0xfe00c84b100aa))))) (q (q (q (q (w 0xb5a04cc10f06b1 0x1ac04c41c78082 0x6425882f100de 0x26617881b280df) (w 0x1ac02881e10275 0x114037809d00da 0xc0c0c785c4808b 0x12f4035c237065e)) (q (w 0x12c417584b505b6 0x1692036c4b90032 0x27625e806f8656 0x15400980fb038d) (w 0x15418581788277 0x63e00c84b100a6 0x6fc05583db0329 0x114192849d0106))) (q (q (w 0x104008803f095a 0x12940c0818f0462 0x1541dc81330482 0x4ec07f805300a2) (w 0x6425882c70972 0xfe0368163096a 0x272022c01f0515 0xfc2cd849f05d2)) (q (w 0x12c40b184b5096e 0xca42c9403f8032 0x9ac18b834c80a3 0xfd41f883d90aa6) (w 0x12dc1808299054a 0x12f401f84ad0442 0x154020817880db 0x15418580190962)))) (q (q (q (w 0x1b401f822b00a6 0xf1a00cc0190962 0x6425a832902ba 0x8200cc4bd0972) (w 0x10e2007c00f0216 0x2c01a40218402 0x13840938522806b 0x2400683e6807f)) (q (w 0xbe2029c0190016 0xcac1eb4055865a 0x20e195843480db 0x2f2017c02f036d) (w 0xc8c03f409d8646 0x760c6801c80ff 0xd60b880190069 0x151a055c0e7015d))) (q (q (w 0x41426b40af8572 0x61427240bd8a0a 0x4401940ff89ce 0x4602e80610082) (w 0x41620683790465 0xb52096c1710259 0x640da82d70156 0xc0c16f82cc8157)) (q (w 0x19a09dc319062e 0x43c0c882c704b6 0x341c040678032 0x36c104415d8032) (w 0x5600c801481b7 0x8a014c0190051 0x6400640238032 0x2600c8008801b)))))) (q (q (q (q (q (w 0x6a005c0190015 0x64001401b8032 0x6600c809a8007 0x7040c3811b00a9) (w 0x26e00d843080ab 0x46e094812305e5 0x58e16a83b505ad 0x3020c3c1270369)) (q (w 0x42c0ce418f8062 0x5040ab817e832b 0x73c0c341418286 0x2400683ee8287) (w 0x5860b0807e82ff 0xb52063c0c70921 0x4340d041b385da 0x5fe005817e836f))) (q (q (w 0x148a0dfc32f0b71 0xad428841c7865e 0xcb427d41c98a26 0xcb427f41ed8652) (w 0x1404198852483f3 0xcac29541ed83da 0x83e190851c8407 0x139a020c21d0081)) (q (w 0x7a40f240bd817a 0x59c0da42118306 0x13c40c181e482cf 0x96427942138a16) (w 0x8660e8819c842b 0x4ea120c1cf0339 0x4ee27984ed046e 0x91e18183010a41)))) (q (q (q (w 0x1412126c1fb0a11 0x36405f425983f6 0x3fa06cc0c3084e 0x7fc27a40ff8b6a) (w 0x147419184f084b7 0x436086819884cf 0xbe08f80a7005d 0x136a08fc18509fd)) (q (w 0x73c0cc427182fa 0xa860fd8506853f 0x13ba156c4810a19 0xa8200ec509003a) (w 0x9361a8824d0612 0x13f215cc5a10699 0x9341a642bf8796 0x83e1078514849b))) (q (q (w 0x16cc274832109d5 0xb660fd82ac859b 0x9dc13e80950519 0x576004815c84ef) (w 0x16520d0c0910341 0xeb427342dd8b46 0x39407380c085e7 0xade0fb82b681cb)) (q (w 0x1332120c10f0481 0x101c29b42f981e2 0x71e29182ff038e 0x2540ef828901b1) (w 0x1e003851281b3 0xbfe12382ff0a51 0x52183c1c10241 0x70c15b430982b2))))) (q (q (q (q (w 0x74c19e42b7830a 0x112404085708627 0x6f40e184c08103 0x660858018863f) (w 0xe3219fc10f053d 0xb2c17f4353865a 0xd56197838485ff 0x2121acc33108ad)) (q (w 0xad405740858656 0xad60df8350815f 0x155a09fc32b027d 0xb7c1aa435f83c2) (w 0xf94110838e86cf 0xf7c1d882b686db 0xdde26484f906e7 0xde621e856b02dd))) (q (q (w 0x11e21bdc56b0465 0xbc13f4381830a 0x15ac0fe8059035a 0xaa2017c1bd075e) (w 0x1c28841ad81da 0x7f6222834e800f 0x134a1adc1bd06b5 0x137a1c2c1bd0382)) (q (w 0xaa21c3c4cd00ca 0xba426e42f985f2 0xc3c26b438985be 0xd662048358871b) (w 0xb5a1c7c0130265 0xb4a1cbc2d504ca 0x144a01ac2d7006a 0x5c4185439f8602)))) (q (q (q (w 0xc2a0b8c2d705a6 0x7bc28f417382e6 0xd6e1d7835a8743 0x13642878065098d) (w 0xe9e17484d6874b 0x49c0eb80ab0b81 0x44c025822e8757 0xb42025c5450266)) (q (w 0x22c13d41138512 0x5060938140845f 0xb1213dc2e30a39 0x9c421141098212) (w 0xc52138c4c909b6 0xcd40c7415382a6 0xd61758034831f 0xb4612480a70505))) (q (q (w 0xaea0d9c1270365 0xc3c26e42d185a2 0x64617681908763 0x133a1dac1110589) (w 0xe412741c38386 0x13c11c827e8073 0xb41c9839506ba 0x13e14c8516805b)) (q (w 0x1d60be82e900e9 0x77c14480db0185 0xdcc28640db812e 0x93e14c80748473) (w 0x2aa1aec4e30a2e 0xcf2055c5c1024e 0xa64287433d85de 0xe5614c85148727))))))))) (q (q (q (q (q (q (q (q (w 0x8ba1dcc1110029 0xd6c21e422f8512 0x96a1adc3cb03fe 0xd4a12dc2ad05b2) (w 0x1322156c43d075e 0xc0c1a642d987be 0x7b627d850103da 0x8e42684353886e)) (q (w 0x4b416b42398a02 0x414043412d82f2 0xb8c2be4087846e 0x2c004800d07ba) (w 0xd41958005069a 0x2c0068009004e 0x1ac0bf400582fe 0x16002805305be))) (q (q (w 0x2619580a302dd 0x7f421e831d06b1 0x572005c11d069e 0xbb416b4005800a) (w 0x9e1e784ca801b 0x66a01ac37b0879 0xddc282405383a6 0xffc2e4824a80d7)) (q (w 0x28e174839d0272 0x15c208ec29906a5 0xb9425f413986f2 0xcac13f415d8992) (w 0x13ec15b84ca82ff 0x124002424b8a0e 0xc2a002c047006e 0x133201bc2d5072e)))) (q (q (q (w 0x52023c4d10602 0xb141618111045a 0x39c09780ce8093 0x1760e980a100ba) (w 0x812067c2990479 0x2fa02fc05f00c2 0x18614481df012a 0xb5c0b18041071d)) (q (w 0xa8c13c40e7872e 0x4e0098162825f 0x79414a83830775 0x10cc1a641638636) (w 0xb7c18c831706aa 0xa2c0bb423d8606 0xade1dc8198852b 0xb56289831707ad))) (q (q (w 0xc9c1b2814b05ed 0xaa4076830d05c6 0xc640c68503010a 0x144c18084ab090e) (w 0x10fc2cf843b0822 0xb9616a84410b0e 0x13640bd81af09ed 0xb5c186811905d2)) (q (w 0xc0418b827f0462 0x10f42b583af0a26 0x13a416a843f0b3e 0x5ee00382e5059a) (w 0xbbc28785bf09b1 0x10fc2cf817b05d6 0x1454289830105aa 0x4640734007800e))))) (q (q (q (q (w 0x12c11f804082f7 0x145a020c133025a 0x8c40064007800e 0x6be17d83b4801b) (w 0x66a046c08d0009 0x149211fc09103a2 0x1542067c007019e 0x11606782eb008a)) (q (w 0x64400d83470341 0x93c2714191821e 0x8e40ef81910343 0x1160678007008a) (w 0x11417583ab0341 0x5e2022c007019e 0x8dc12540cf85fa 0x10f42b5827f075e))) (q (q (w 0x11418b825b0ae2 0x92e0dd82948343 0x92c09083cf0985 0x68417582d70232) (w 0x15ac2c3827f0462 0x96c2b8843d0882 0x686022831b062e 0x8c418b858d0869)) (q (w 0x7c00c8191025a 0x6840ef804505d6 0x4b422582b4825b 0x4b6022825b000e) (w 0xc5c0c8c3e30499 0x66408580a1013e 0x46416783b08343 0x2e4204859f0a96)))) (q (q (q (w 0x91c2b6843d087e 0xc6418b8345049a 0xbac17881a105b6 0x2e6022812d03a6) (w 0x654050809f0321 0xc5c17582f10172 0x116096804503a6 0xc4c05cc3450335)) (q (w 0x8a400a419183a6 0x6c00281af0586 0x640c880910112 0x11609681d3008a) (w 0x4b4022828b0afd 0x15b403c80b88123 0x174050828b0066 0x3c04882eb05e2))) (q (q (w 0x3e09681d3008a 0xb72019c4370869 0x43c0a2404585d2 0x1e611880ce80bb) (w 0x39c08c831b060d 0x246007813105d6 0x24427682a706d1 0x1c19282e90632)) (q (w 0xc9400784f3001e 0xbf415c4091800e 0x4cc0be821d05a6 0xbac07381290096) (w 0xba4279805109da 0xc5c098809109ca 0x12e0038325001e 0x1392028c2f10755)))))) (q (q (q (q (q (w 0x12c26980510476 0x1c192800f09e6 0xc9411e84ec8097 0xc94279804b000e) (w 0x1b2007c00f000e 0xe4c152404b86f2 0x9642b884410b0e 0x147c0038321001e)) (q (w 0x3e003800f0642 0x13c4087807509c1 0x1c1078395064a 0x106c1304051801e) (w 0x161c2314075854a 0xcc2954091878a 0xce0078395062e 0x167c18a82db058d))) (q (q (w 0x9b4155822107ee 0x7440be84cf01e2 0x67c0cc84e100fa 0x83c1ca8051053e) (w 0xc9400784f10066 0x24421140a1800e 0x5b40a8409182fa 0x1408d80fd0362)) (q (w 0x22416482c50452 0x71a044c1d10432 0x149c0b3812705b6 0x133c04884e1039e) (w 0x7c4001808903ce 0xe5405081f30036 0xc94278803300a2 0x2e60078007041e)))) (q (q (q (w 0x73c05c802900b9 0x224267809109c2 0x7c40f980030036 0xe5401980a103ce) (w 0x1c19284f1041e 0x1392003c051001e 0x3e26084e706e6 0x2a019c07b0009)) (q (w 0x134c27982a703fe 0x1fa005c3310596 0x146174817d02a6 0x176154858507bd) (w 0xd6a03dc1e10679 0x55c08b407f865a 0x35a044c0cb0352 0x222048c28903c2))) (q (q (w 0xa12044c2ef03ae 0xb9c10540a1812a 0x39a05cc299044a 0xa2400f804102ca) (w 0xdf42a8835f05d6 0x25410c401f85d6 0x38c11780b08083 0x1840ef82890a9e)) (q (w 0x824184819c80c3 0x36c03080d9045a 0x18604a81df0062 0x6600c808d0335) (w 0xc52046c10506cd 0x104c26240b1809a 0x1cc00240cb897e 0x22e045800480e7))))) (q (q (q (q (w 0xd32002c08f0009 0xcb41c0408f8656 0x2e619080b8819f 0xba06cc32d03f9) (w 0xccc168402f8662 0xba401f82d681c7 0x13c207ec52305b6 0x10f403383af00b2)) (q (w 0xbf406c85350376 0x80c16b82d30232 0x1662858201030a 0x22a033c2030b31) (w 0x8c4033408b8212 0x142c27f820100b2 0x5cc00881b880b3 0x2ac13281d5006e))) (q (q (w 0x1642b9803f01fa 0xb7c174852309c2 0x5fa008c2db04f6 0x14aa01bc43d0ad6) (w 0x25c09740118022 0x22c00a403f8092 0x6c161822d0456 0xca412640598126)) (q (w 0x19e2868507006a 0x172045c2890681 0x5d40c9409381e2 0x72c01d839d0146) (w 0x2c617180b08147 0x1314078813f0ae9 0x105206cc0670122 0x3641d3838d027e)))) (q (q (q (w 0x91414340d9860a 0x27c0e2813d013a 0x30427380bd00fa 0xcac074854f0186) (w 0x7640bb82a90a0a 0x135c01883a7085e 0x140c03380910512 0xf3c262409d8532)) (q (w 0x161c0d6804d013a 0xe6c1d4856b0aa6 0x106420a841f0806 0x36422d84a70906) (w 0xe6204ec2990a06 0x142205ec4d7074e 0x3061f8855300da 0x30e26280f10552))) (q (q (w 0x27406180910179 0xa6c14c850300ce 0x3ca033c50d053a 0x2fc06d854f015a) (w 0x24414480950062 0x244030409d83a6 0x28e05183f6815b 0x143403380c10549)) (q (w 0x2f60e8820880cf 0x169a05fc2ef0ae5 0xe1400540c18232 0x134c17084ed09ca) (w 0x98426a400b89da 0x6c13a82c88187 0x67c01181110546 0x8c0f880230222))))))) (q (q (q (q (q (q (w 0x14e0f3805281b3 0x282079c2ff0a49 0x2860ef828901b6 0x138a06dc40b01d5) (w 0x144279406580ca 0x19426840eb8142 0xc405c851701d6 0xe8415782ef09c6)) (q (w 0x2e629480f305d6 0x91c17580250741 0x3ae05c839f0172 0x7207ec2b3057d) (w 0xe1c05082150646 0x3ac17583a10062 0xcac05c824705de 0x7605c83010172))) (q (q (w 0x15ac0bc823102fd 0xa9401283f503de 0x91c17e839f0532 0x7bc06081208173) (w 0x13f410a80fd0302 0x6ec0ec81df09be 0xc0417e808b0122 0x2e6123801d0172)) (q (w 0xbe2060c1ab09f9 0x91c1c381ef0146 0x2e418084df008e 0x11c06080bf003a) (w 0xc0412382fd0172 0x4ca05cc0f3008f 0xd72060c2c701f6 0x16ec13f40eb808e)))) (q (q (q (w 0x15ac0bc81b30462 0xa9401283f50a3e 0xbf428b80eb009e 0x1402075c0470172) (w 0x134407880bf00ba 0x11c05c82fd0122 0xdb413f40f381d6 0x5e407382310182)) (q (w 0x28410a80510a3e 0x14042dd809309a2 0x14a405c801d05fa 0x138c174803101d6) (w 0x22a07dc04701e6 0x28c28f40fd83b2 0x134407880650552 0x3cc27180fb01fa))) (q (q (w 0x2e4023801d01d6 0x118c03e8374803b 0xf442c380b7042e 0xec17480f10722) (w 0x384140403b8396 0xc341888243009a 0xa4c111825501a2 0x167c135826f0522)) (q (w 0xfdc1ec856b076e 0x126415283f507e6 0x13c00384bb08e2 0x11e294801d04d2) (w 0x38a027c0610471 0x4d40a781010206 0xa7414d839b0ad6 0xc3c03a81190832))))) (q (q (q (q (w 0x11c424c80e705d2 0x138c0e0817d0976 0x13cc0b0851f09e6 0x140427185bb009e) (w 0xc3c01d841e809f 0x13c07e84d105d2 0x5ac0a0403b89c6 0x75c027c0bf0352)) (q (w 0x1344078805d0a02 0x7401d80910052 0x95406d403b8a52 0x19c26881490296) (w 0x161c05085430a7e 0x105c20f84f30822 0x14a400e830f00a2 0xb6c25d84710932))) (q (q (w 0x147c177803109c6 0xee28b803b05d6 0x7401d815f0a49 0x6a01dc0470a52) (w 0x11e1a5805b012e 0x14606c809504f9 0x28202dc2ad026d 0xc0cf405d8062)) (q (w 0x19606c827d045a 0x129c0fd80690af5 0x12c24940698976 0x142a015c02b0932) (w 0x6ac260404b823e 0x28e03482ba8143 0x2de015806906fd 0xd8205cc02b0491)))) (q (q (q (w 0x1a406340bf8056 0x1a402640c78056 0x1a4017404d8056 0xac03480e2805f) (w 0xac034802c81a3 0xac03480b0805b 0x1a605c80a28057 0x552032c09700c9)) (q (w 0xb0413e40a3803a 0x98c038406580ca 0x54002825d043e 0x25c16481110216) (w 0x1c600380d904fa 0x192026c0ed0099 0x6e00d8007012e 0xd2a032c2f309e5))) (q (q (w 0xc5c21a40b18036 0x1c06c80b08173 0x1c06c801a8163 0x672038c0710037) (w 0x18c0ee859b04e6 0x49400940db821e 0x38617484d28027 0x2540ed810f0339)) (q (w 0x147c2bb83ac81c7 0xc5c14484c901e2 0x13e2075c00700ce 0x147c0ef815d0356) (w 0x3ac1a085550afe 0x3ae13d82e305b6 0xa4044809309f1 0x146404880130992)))))) (q (q (q (q (q (w 0x1c16d82e305be 0x4e0758267034e 0x10fc2cf81210185 0x39c00e84350232) (w 0x22c0dd803b0712 0x4c18d831701fa 0x32a044c00705b6 0x22e03381fb0892)) (q (w 0xec1a6844306de 0xc5c04480e1003a 0x84414782a48113 0x3e033825b001e) (w 0x9a049c0a109c9 0x2862b585870466 0xb7c0eb804f004d 0x10ec1d18029001e))) (q (q (w 0x742ca84410b0e 0x4c0448099062e 0x1c16d803b00ce 0x2c419c8018801f) (w 0x8ac0018049007e 0x3c00d8071045a 0x4c16d8251000e 0xb6427c400f8022)) (q (w 0x136c19184d28027 0x6e007830c8033 0x432002c00504f1 0x76c0db4027839e) (w 0xfe2c383ce8053 0x25401183490051 0x10f405084408093 0x1c60fd8066809f)))) (q (q (q (w 0x174024c04901b9 0x6a02ec2890b22 0xd3421f859f003a 0x2aa00dc317003a) (w 0xea044c1d705de 0x1bc295401b8036 0x6c293801b001e 0xc3401f841e801f)) (q (w 0x1e4047401b803a 0xfc42b5855302fe 0x524034403f87ea 0xbdc0c4825704a6) (w 0x1a6207837105ea 0x19c000832b0075 0x146116805080f3 0xcec1a1805904f1))) (q (q (w 0x28c0b040598512 0x28628084f909fa 0x77c27281e109aa 0x9427b405980b2) (w 0x2c608e84f68157 0x2c414c803f0549 0x13e201fc4f70a02 0x106201fc03f0156)) (q (w 0x13ec00e80c306f6 0x2ac17580a08157 0x139408984d50676 0x28601f82890b22) (w 0x13e427e801d02c1 0x1641a040ab89aa 0x7b202cc03f0512 0xc0c06184150aa6))))) (q (q (q (q (w 0x2ac0bb84fb0a02 0x16419b803f0512 0x21c28040ab8142 0xbc406b84f909f6) (w 0xcdc01f82890156 0x12202cc0a100b2 0x18401f80a10512 0x164272403f807e)) (q (w 0x20c280403f807e 0x3c415483f10aa6 0x1a201fc03f0986 0x12024c3d30316) (w 0x8fc15b40058abe 0x14aa02cc1d10006 0x19c28540618076 0xde01b857080d3))) (q (q (w 0xabc17185a906c5 0x20e00e84c9099a 0x182050c3df097d 0xb8c041857d0172) (w 0x19c01f8185003a 0xdc11881708107 0x2ae0fa803b00be 0x158404f800900c1)) (q (w 0x2ae00e82eb0156 0x15ac21e834d00c1 0x11602280608163 0x2ac01f80b10142) (w 0x28603380db003a 0xfc03583730105 0xc32035c0a100ce 0x69c00d4083883a)))) (q (q (q (w 0x6c02284be8037 0x2840358089003a 0x274056401b80ce 0x1ae1958060808b) (w 0x34200dc0450036 0x15415e821b03d6 0x12fc06980cf00ae 0x15ac2c3836f04fe)) (q (w 0x170c05283d9075e 0x10f42208443002e 0xfc12d843500b6 0x6ec0ee81df03a6) (w 0xec195800700ce 0x39419a82d2808b 0x814018823102e6 0x50c0bf812b00be))) (q (q (w 0x27c2b5854b0ac2 0x740478009087a 0x63a004c03b03be 0x51c05b403185de) (w 0x78c07c80bf018e 0x8340ad81850b7a 0x464010817104be 0xaa4074803105ae)) (q (w 0x2a41d783a30b0e 0x8c404f8017014e 0x10f421d84410436 0x10d406780370272) (w 0xec004803f04b6 0x6c0ef800700ce 0x8605a803a8013 0xa6403a802509b5)))))))) (q (q (q (q (q (q (w 0x105c0248414804b 0x143c2898261055e 0x74012845f09b2 0x3bc012c00700ce) (w 0x2400f807b0036 0xedc20280248063 0x19c01882a907e6 0x2400f807b0036)) (q (w 0x14c138400980d6 0x9ac03e82250026 0xf642b5836f04de 0xa6415283f507fa) (w 0x1c1458063074a 0xd02009c01b0012 0x4c175828b008a 0x132004c01b0012))) (q (q (w 0xd41d6401381de 0xec027824c8037 0x7e02e8009037e 0x19c01d81bf0169) (w 0x72404640258012 0x7c01282990a22 0x10fa004c01d0012 0x1c40be835106d6)) (q (w 0x69c19580010032 0x76033803b0012 0x134c07082170981 0x110c1e6836f0116) (w 0x2403383ad087a 0x304110803b0656 0x7417580fd01ce 0x8f426e401d8012)))) (q (q (q (w 0x110c1b7813b0826 0x6fc00081fb056a 0x7400480670076 0x6b411a802a803b) (w 0x161c01b829b053a 0x2d421f84410b3e 0xec0df81fb075a 0x24404c84670a32)) (q (w 0xa84040401f80ce 0x22403080670996 0x24276801d003e 0x6a00fc01d0112) (w 0x74044803b037e 0x61a00dc067003e 0x8cc276401d83ae 0x15ac0b7809f003a))) (q (q (w 0xcac1d68001087a 0x6c00380670076 0x2403c40018012 0x6c0038089003b) (w 0xa640108066803f 0x144a010c01f037e 0x1c11b82df015e 0x7c0108511065e)) (q (w 0x19c00d80010306 0x3dc017802c8003 0xe8c1b781e301aa 0x1dc06480078ad6) (w 0x10f421d8443002e 0x48403f819702c6 0x16ec12d80ff075a 0xe1400e800f0076))))) (q (q (q (q (w 0x7a40048001007e 0xbac0bd400f80ce 0xe14007800b0242 0x2400080ff007e) (w 0xac4275400b8076 0x6409b8197087e 0xec2dd801d0016 0x24000803f00ce)) (q (w 0x24414c84e88017 0x161c04382a509da 0x2c04982f30882 0x401f80090666) (w 0x161c0b4400f80c2 0x19421f84410b3e 0xfc004833305c6 0x3427640198002))) (q (q (w 0x4642b5823304fe 0xec0328121087a 0x2c07f800f09d6 0x401f80090666) (w 0x13a407a803a801b 0xc7c00c84eb0132 0x240338333001a 0x360058001007e)) (q (w 0x2a405380070241 0x10f421d8443002e 0x2407f813700b6 0x7a40fb800b0262) (w 0xcb400681bd00ce 0x60308001007e 0x13fa003c0d9008d 0x133a004c0010386)))) (q (q (q (w 0x4278400b8002 0x3e0008514801b 0x13fa00bc0010519 0x429340198002) (w 0x7600083568037 0x138200fc00108d9 0x410940218002 0xae00081f8804b)) (q (w 0x9ea016c00104ed 0x4008402f8002 0x6000804a8023 0xc600c81c10041) (w 0x31a01ac05100b1 0xde00f814f02b6 0xee00480e30061 0x9f405d82210071))) (q (q (w 0xa94154829701d2 0xa201cc3d10b0e 0x6ec0cd402983e2 0xeea01fc009012a) (w 0x69401781e50072 0xec00c800100d2 0x41c01980c503ce 0x89c04f81bb033a)) (q (w 0x8c13e803f0006 0x2401880950052 0x167c1fa81688003 0xa0c01783e50ad6) (w 0x600085bb0076 0x18409c81fb00d1 0x660f880268013 0xcfc04b809b0005)))))) (q (q (q (q (w 0x72c0108241021e 0xb2013c0350016 0x72c01080190046 0x6d2014c0010016) (w 0xa413980050246 0x8c004809f0376 0x2c0e580210032 0x5c13c40058002)) (q (w 0x8400c8023000a 0x16000800b0396 0xc00a80970335 0x72c0108019000a) (w 0x1600081bb0016 0xcc01e80df0199 0xecc113838b00e6 0x4c408381cd04fa))) (q (q (w 0x2404f81a3031a 0x8c0f980030166 0x405e804102b2 0x6d2001c005012a) (w 0x2f40ac8003022a 0x2404f80050082 0x600080270376 0xac00d80110b49)) (q (w 0x1601780828007 0x12001c00300c1 0x18400e80a3000e 0x81a002c00b01e2) (w 0x28c02183bd0aa6 0x14030806903ce 0x182000c00b0002 0x401a802f00de)))) (q (q (w 0xda000c01b0006 0x940f18149029a 0x11042b583a30b0e 0x1ac2b8843d0876) (w 0x340f481830036 0x18403481fb0002 0x184036801a8003 0xc4400982a88007)) (w 0x161c21f859f010a 0x3c00f80570882 0x161c03080a30002 0x30882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2069297 : (runProg 5 (evenMask 217) (s2069297,get4 s2069297 0) p2069297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have good : Claims4 f s2069297 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1547,Z3776,(R (R u1 Z18 1) u5 5)⟩,⟨Z433,(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3948,Z433⟩,⟨Z847,(R u56 Z2808 56),(R Z4076 u127 127),Z847⟩,⟨(R u57 Z1220 57),Z3386,(R u57 Z1220 57),(R u57 Z1220 57)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1693,Z3832,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u43 Z478 43),(R u126 Z2372 126),Z3983,(R u43 Z478 43)⟩,⟨Z921,(R u57 Z2954 57),(R Z4153 u117 117),Z921⟩,⟨(R Z1321 u122 122),Z3521,(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1794 u100 100) u107 107),Z3885,(R Z190 u100 100)⟩,⟨Z578,Z2586,Z4016,Z578⟩,⟨Z1001,(R (R Z3102 u122 122) u123 123),Z1001,Z1001⟩,⟨(R u32 Z1380 32),Z3616,(R u32 Z1380 32),(R u32 Z1380 32)⟩⟩,⟨⟨(R u71 Z313 71),(R u7 Z1971 7),Z3918,(R u71 Z313 71)⟩,⟨(R u7 Z697 7),(R u56 Z2654 56),(R Z4045 u60 60),(R u7 Z697 7)⟩,⟨(R u7 Z1122 7),Z3321,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1421,Z3718,Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1592 32),Z3787,(R u65 Z25 65)⟩,⟨Z450,Z2265,Z3958,Z450⟩,⟨Z878,Z2817,(R (R Z4085 u93 93) u117 117),Z878⟩,⟨(R u57 Z1234 57),Z3417,(R u57 Z1234 57),(R u57 Z1234 57)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1725,Z3839,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u43 Z493 43),(R (R u48 (R (R (R Z2460 u40 40) u44 44) u47 47) 48) u64 64),(R Z3988 u93 93),(R u43 Z493 43)⟩,⟨Z939,(R u57 Z3010 57),(R (R Z4161 u117 117) u127 127),Z939⟩,⟨Z1332,Z3566,Z1332,Z1332⟩⟩,⟨⟨(R u70 Z275 70),(R (R (R u36 Z1821 36) u40 40) u44 44),Z3902,(R u70 Z275 70)⟩,⟨(R u45 Z596 45),(R (R Z2592 u113 113) u122 122),Z4025,(R u45 Z596 45)⟩,⟨Z1013,(R u126 Z3200 126),Z1013,Z1013⟩,⟨Z1389,Z3652,Z1389,Z1389⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2117,Z3928,(R u7 (R u6 Z317 6) 7)⟩,⟨Z739,(R u56 (R u36 Z2666 36) 56),Z4052,Z739⟩,⟨(R u71 Z1144 71),Z3333,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R u32 Z1482 32),Z3735,(R u32 Z1482 32),(R u32 Z1482 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1608 32),Z3803,(R u65 Z32 65)⟩,⟨Z459,(R (R (R u45 (R Z2297 u41 41) 45) u47 47) u61 61),Z3968,Z459⟩,⟨Z889,(R (R u56 (R (R Z2883 u40 40) u54 54) 56) u64 64),Z4117,Z889⟩,⟨Z1291,Z3437,Z1291,Z1291⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1746,Z3866,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z526 u107 107),(R u57 Z2496 57),Z4002,(R Z526 u107 107)⟩,⟨Z951,(R u57 Z3014 57),Z951,Z951⟩,⟨(R (R Z1370 u89 89) u123 123),Z3578,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z301 71),Z1852,Z3906,(R u71 Z301 71)⟩,⟨(R u6 Z638 6),Z2618,(R Z4031 u127 127),(R u6 Z638 6)⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z1054 u69 69) u93 93) u117 117),(R (R (R Z1054 u69 69) u93 93) u117 117)⟩,⟨Z1404,Z3658,Z1404,Z1404⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z2141 u41 41) u44 44),(R Z3937 u127 127),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u48 (R u32 Z758 32) 48),Z2688,(R Z4060 u60 60),(R u48 (R u32 Z758 32) 48)⟩,⟨(R u71 Z1155 71),Z3341,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u126 Z1525 126),Z3758,(R u126 Z1525 126),(R u126 Z1525 126)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u32 Z1613 32) u64 64),Z3828,(R u6 (R u1 Z36 1) 6)⟩,⟨Z468,(R u48 (R u45 Z2330 45) 48),(R Z3977 u127 127),Z468⟩,⟨Z898,(R u57 Z2916 57),Z4147,Z898⟩,⟨(R (R Z1317 u89 89) u122 122),Z3509,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z141,(R u43 Z1757 43),Z3881,Z141⟩,⟨Z557,(R u57 Z2506 57),(R Z4010 u60 60),Z557⟩,⟨Z975,Z3097,Z975,Z975⟩,⟨(R (R Z1374 u89 89) u123 123),Z3593,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1926 u40 40) u54 54),Z3910,(R u71 Z309 71)⟩,⟨(R u6 Z653 6),(R (R Z2646 u113 113) u123 123),Z4037,(R u6 Z653 6)⟩,⟨(R u70 Z1100 70),Z3317,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1411,Z3710,Z1411,Z1411⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z2166 u105 105) u122 122),Z3944,(R u65 Z396 65)⟩,⟨(R u1 Z811 1),(R u126 Z2796 126),Z4070,(R u1 Z811 1)⟩,⟨(R u32 Z1174 32),Z3375,(R u32 Z1174 32),(R u32 Z1174 32)⟩,⟨(R u32 Z1536 32),Z3762,(R u32 Z1536 32),(R u32 Z1536 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1549,Z3778,(R u65 Z21 65)⟩,⟨Z437,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47),(R Z3951 u93 93),Z437⟩,⟨Z856,(R u56 Z2811 56),(R Z4079 u93 93),Z856⟩,⟨(R u57 Z1223 57),Z3388,(R u57 Z1223 57),(R u57 Z1223 57)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u36 Z1704 36),Z3833,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u43 Z481 43),(R u126 Z2374 126),Z3984,(R u43 Z481 43)⟩,⟨Z926,(R u57 Z2955 57),(R Z4155 u60 60),Z926⟩,⟨Z1322,Z3542,Z1322,Z1322⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u36 Z1802 36),Z3886,(R u6 (R Z264 u5 5) 6)⟩,⟨Z579,(R (R Z2588 u113 113) u122 122),Z4017,Z579⟩,⟨Z1002,(R u126 (R u125 Z3187 125) 126),Z1002,Z1002⟩,⟨(R u32 Z1381 32),Z3617,(R u32 Z1381 32),(R u32 Z1381 32)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u71 Z1991 71),Z3925,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z717 71),(R u56 (R u36 Z2659 36) 56),(R Z4047 u127 127),(R u71 Z717 71)⟩,⟨(R u7 Z1127 7),Z3323,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R Z1450 u61 61),Z3719,(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1593 32),Z3789,(R u65 Z26 65)⟩,⟨Z451,(R (R (R Z2271 u100 100) u107 107) u112 112),Z3965,Z451⟩,⟨Z880,(R (R (R Z2856 u117 117) u120 120) u127 127),(R (R Z4087 u60 60) u93 93),Z880⟩,⟨(R u57 Z1235 57),Z3422,(R u57 Z1235 57),(R u57 Z1235 57)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1727,Z3849,(R u7 (R u1 Z99 1) 7)⟩,⟨Z495,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3993,Z495⟩,⟨Z942,(R u57 (R u43 Z3011 43) 57),(R (R Z4166 u60 60) u127 127),Z942⟩,⟨Z1344,Z3568,Z1344,Z1344⟩⟩,⟨⟨(R u70 Z279 70),(R (R u36 Z1823 36) u44 44),Z3903,(R u70 Z279 70)⟩,⟨(R u45 Z599 45),Z2594,Z4026,(R u45 Z599 45)⟩,⟨Z1019,(R u126 (R Z3210 u122 122) 126),Z1019,Z1019⟩,⟨(R u32 Z1392 32),Z3653,(R u32 Z1392 32),(R u32 Z1392 32)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z2138 u41 41) u44 44),(R Z3930 u117 117),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u48 Z746 48),Z2675,Z4056,(R u48 Z746 48)⟩,⟨(R u71 Z1146 71),Z3335,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R u32 Z1483 32),Z3737,(R u32 Z1483 32),(R u32 Z1483 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u32 Z1609 32) u64 64),Z3823,(R u65 Z33 65)⟩,⟨Z460,(R (R (R u45 (R Z2299 u41 41) 45) u47 47) u61 61),(R Z3969 u117 117),Z460⟩,⟨Z892,(R (R u56 (R Z2884 u40 40) 56) u64 64),(R Z4118 u117 117),Z892⟩,⟨Z1292,Z3500,Z1292,Z1292⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u43 (R u36 Z1748 36) 43),Z3868,(R u71 (R u65 Z125 65) 71)⟩,⟨Z527,(R u57 Z2497 57),Z4003,Z527⟩,⟨Z952,(R u57 (R u43 Z3015 43) 57),Z952,Z952⟩,⟨(R (R Z1371 u89 89) u123 123),Z3581,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z302 71),(R u45 Z1860 45),Z3907,(R u71 Z302 71)⟩,⟨(R u6 Z644 6),(R (R Z2641 u113 113) u123 123),Z4032,(R u6 Z644 6)⟩,⟨(R u6 Z1063 6),(R (R (R Z3235 u47 47) u61 61) u64 64),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1405,Z3677,Z1405,Z1405⟩⟩,⟨⟨Z368,Z2158,(R Z3938 u127 127),Z368⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z2698 u100 100) u120 120),(R Z4062 u127 127),(R (R Z789 u96 96) u112 112)⟩,⟨(R u71 Z1156 71),Z3351,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u126 Z1526 126),Z3759,(R u126 Z1526 126),(R u126 Z1526 126)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u1 Z1656 1),Z3829,(R u6 (R u1 Z40 1) 6)⟩,⟨Z469,(R u48 (R u45 Z2331 45) 48),(R Z3978 u127 127),Z469⟩,⟨Z900,(R u57 Z2918 57),(R Z4148 u117 117),Z900⟩,⟨(R (R Z1318 u89 89) u122 122),Z3510,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u36 Z161 36),(R u43 Z1760 43),Z3882,(R u36 Z161 36)⟩,⟨Z574,(R Z2562 u54 54),(R Z4013 u127 127),Z574⟩,⟨Z976,(R (R Z3099 u122 122) u123 123),Z976,Z976⟩,⟨Z1375,Z3595,Z1375,Z1375⟩⟩,⟨⟨(R u71 Z310 71),(R u70 Z1950 70),(R Z3911 u93 93),(R u71 Z310 71)⟩,⟨(R u70 Z673 70),Z2647,Z4041,(R u70 Z673 70)⟩,⟨(R u70 Z1102 70),Z3318,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1415,Z3712,Z1415,Z1415⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z2167 u105 105) u122 122),Z3945,(R (R Z417 u89 89) u105 105)⟩,⟨(R u65 Z821 65),(R u126 Z2797 126),Z4071,(R u65 Z821 65)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z3382,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,⟨(R u32 Z1538 32),Z3763,(R u32 Z1538 32),(R u32 Z1538 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1584 u93 93) u96 96) u127 127),Z3780,(R u65 Z22 65)⟩,⟨Z440,(R (R u43 (R Z2194 u41 41) 43) u44 44),(R Z3952 u93 93),Z440⟩,⟨Z860,(R u56 Z2814 56),(R Z4083 u93 93),Z860⟩,⟨(R u57 Z1229 57),Z3390,(R u57 Z1229 57),(R u57 Z1229 57)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u36 Z1707 36),Z3835,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u43 Z484 43),(R (R u48 (R (R (R Z2456 u40 40) u44 44) u47 47) 48) u64 64),Z3986,(R u43 Z484 43)⟩,⟨Z928,(R u57 Z2956 57),(R Z4157 u127 127),Z928⟩,⟨Z1328,Z3563,Z1328,Z1328⟩⟩,⟨⟨(R u70 Z271 70),(R u36 Z1803 36),Z3896,(R u70 Z271 70)⟩,⟨Z580,(R (R Z2589 u113 113) u122 122),(R Z4018 u93 93),Z580⟩,⟨Z1003,(R u126 (R u125 Z3188 125) 126),Z1003,Z1003⟩,⟨(R u32 Z1386 32),Z3618,(R u32 Z1386 32),(R u32 Z1386 32)⟩⟩,⟨⟨Z315,(R u71 Z2003 71),Z3926,Z315⟩,⟨(R u71 Z720 71),(R u56 Z2660 56),Z4048,(R u71 Z720 71)⟩,⟨Z1132,Z3328,Z1132,Z1132⟩,⟨(R Z1451 u61 61),Z3721,(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1599 32),Z3791,(R u65 Z27 65)⟩,⟨Z453,(R (R (R Z2274 u100 100) u107 107) u112 112),Z3966,Z453⟩,⟨Z882,(R (R u56 (R (R Z2880 u40 40) u54 54) 56) u64 64),(R (R Z4089 u93 93) u127 127),Z882⟩,⟨Z1269,Z3427,Z1269,Z1269⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1736,Z3854,(R u7 (R u1 Z100 1) 7)⟩,⟨Z506,(R u57 Z2490 57),Z3994,Z506⟩,⟨Z945,(R u57 Z3012 57),Z945,Z945⟩,⟨Z1345,Z3569,Z1345,Z1345⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R u36 Z1824 36) u40 40) u44 44),Z3904,(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z2615,(R Z4027 u117 117),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,⟨Z1022,(R (R (R Z3232 u47 47) u61 61) u64 64),Z1022,Z1022⟩,⟨(R Z1399 u60 60),Z3654,(R Z1399 u60 60),(R Z1399 u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z2139 u41 41) u44 44),(R Z3933 u60 60),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u48 (R u32 Z749 32) 48),Z2677,Z4057,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u71 Z1150 71),Z3337,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1486,Z3739,Z1486,Z1486⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u32 Z1610 32) u64 64),Z3826,(R (R u65 Z34 65) u69 69)⟩,⟨Z463,(R (R (R u45 (R Z2302 u41 41) 45) u47 47) u61 61),(R Z3973 u60 60),Z463⟩,⟨Z894,(R (R u56 (R (R Z2885 u40 40) u54 54) 56) u64 64),(R Z4120 u60 60),Z894⟩,⟨Z1293,Z3505,Z1293,Z1293⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u43 (R u36 Z1751 36) 43),Z3875,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z552 u44 44),(R u57 Z2499 57),Z4004,(R Z552 u44 44)⟩,⟨Z973,Z3095,Z973,Z973⟩,⟨(R (R Z1372 u89 89) u123 123),Z3589,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z303 71),(R u45 Z1866 45),Z3908,(R u71 Z303 71)⟩,⟨(R u6 Z648 6),(R (R Z2642 u113 113) u123 123),Z4033,(R u6 Z648 6)⟩,⟨(R u6 Z1071 6),(R (R Z3236 u47 47) u64 64),(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1409,Z3707,Z1409,Z1409⟩⟩,⟨⟨(R u1 Z370 1),Z2161,Z3940,(R u1 Z370 1)⟩,⟨(R u1 Z798 1),(R (R Z2721 u54 54) u61 61),(R Z4063 u93 93),(R u1 Z798 1)⟩,⟨(R u32 Z1168 32),Z3372,(R u32 Z1168 32),(R u32 Z1168 32)⟩,⟨Z1534,Z3760,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u65 Z1670 65),Z3830,(R u6 (R u1 Z41 1) 6)⟩,⟨Z472,(R u48 (R u45 Z2333 45) 48),Z3980,Z472⟩,⟨Z907,(R u57 Z2927 57),(R Z4150 u60 60),Z907⟩,⟨(R (R Z1319 u89 89) u122 122),Z3512,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z162,(R u43 Z1763 43),Z3883,Z162⟩,⟨Z575,(R Z2563 u54 54),(R Z4014 u127 127),Z575⟩,⟨Z977,(R (R Z3100 u122 122) u123 123),Z977,Z977⟩,⟨(R u32 Z1376 32),Z3614,(R u32 Z1376 32),(R u32 Z1376 32)⟩⟩,⟨⟨(R u71 Z311 71),Z1952,(R Z3912 u93 93),(R u71 Z311 71)⟩,⟨(R u70 Z676 70),(R u56 Z2648 56),Z4042,(R u70 Z676 70)⟩,⟨(R u70 Z1103 70),Z3319,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1416,Z3713,Z1416,Z1416⟩⟩,⟨⟨Z421,(R (R Z2168 u105 105) u122 122),Z3946,Z421⟩,⟨(R (R Z840 u89 89) u113 113),Z2806,(R Z4072 u117 117),(R (R Z840 u89 89) u113 113)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z3384,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,⟨(R u32 Z1540 32),Z3764,(R u32 Z1540 32),(R u32 Z1540 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u32 Z1590 32),Z3784,(R u65 Z23 65)⟩,⟨Z443,(R (R (R u43 Z2195 43) u44 44) u47 47),Z3957,Z443⟩,⟨Z873,(R u56 Z2815 56),(R Z4084 u93 93),Z873⟩,⟨(R u57 Z1231 57),Z3412,(R u57 Z1231 57),(R u57 Z1231 57)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1724,Z3837,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u43 Z490 43),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),(R Z3987 u93 93),(R u43 Z490 43)⟩,⟨Z933,(R (R Z2972 u60 60) u62 62),(R (R Z4159 u60 60) u117 117),Z933⟩,⟨Z1330,Z3564,Z1330,Z1330⟩⟩,⟨⟨(R u70 Z274 70),(R (R (R u36 Z1820 36) u40 40) u44 44),Z3900,(R u70 Z274 70)⟩,⟨(R u45 Z590 45),(R (R Z2591 u113 113) u122 122),Z4021,(R u45 Z590 45)⟩,⟨Z1006,(R u126 Z3199 126),Z1006,Z1006⟩,⟨(R u32 Z1387 32),Z3619,(R u32 Z1387 32),(R u32 Z1387 32)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3927,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z729 71),(R u36 Z2663 36),(R Z4049 u93 93),(R u71 Z729 71)⟩,⟨(R u71 Z1142 71),Z3331,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1481,Z3722,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1604 32),Z3801,(R u65 Z31 65)⟩,⟨Z457,(R u45 Z2285 45),Z3967,Z457⟩,⟨Z886,(R (R u56 (R Z2881 u54 54) 56) u64 64),Z4116,Z886⟩,⟨Z1290,Z3434,Z1290,Z1290⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1741 u100 100),Z3861,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z522 u107 107),(R u57 Z2493 57),Z4001,(R Z522 u107 107)⟩,⟨Z947,(R u57 (R u43 Z3013 43) 57),Z947,Z947⟩,⟨Z1365,Z3575,Z1365,Z1365⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u36 Z1825 36) u40 40) u44 44),Z3905,(R u7 (R Z298 u5 5) 7)⟩,⟨Z633,Z2616,(R Z4029 u60 60),Z633⟩,⟨(R Z1027 u5 5),(R (R Z3233 u61 61) u64 64),(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1403,Z3656,Z1403,Z1403⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z2140 u41 41) u44 44),(R Z3934 u60 60),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u48 (R u32 Z755 32) 48),Z2682,(R Z4058 u117 117),(R u48 (R u32 Z755 32) 48)⟩,⟨(R u71 Z1153 71),Z3339,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1487,Z3756,Z1487,Z1487⟩⟩⟩,⟨⟨⟨Z35,(R (R u32 Z1612 32) u64 64),Z3827,Z35⟩,⟨Z466,Z2329,(R Z3974 u60 60),Z466⟩,⟨Z896,(R u57 Z2914 57),(R Z4122 u127 127),Z896⟩,⟨Z1295,Z3508,Z1295,Z1295⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u43 (R u36 Z1754 36) 43),Z3880,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z553 u44 44),(R u57 Z2505 57),(R Z4006 u117 117),(R Z553 u44 44)⟩,⟨Z974,Z3096,Z974,Z974⟩,⟨(R Z1373 u123 123),Z3591,(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩,⟨⟨(R u71 Z308 71),(R u45 Z1869 45),Z3909,(R u71 Z308 71)⟩,⟨(R u6 Z650 6),(R (R Z2644 u113 113) u123 123),(R Z4034 u93 93),(R u6 Z650 6)⟩,⟨(R u70 Z1095 70),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u127 127),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1410,Z3708,Z1410,Z1410⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z2164 u105 105) u122 122),Z3942,(R u1 Z379 1)⟩,⟨(R u1 Z804 1),(R (R Z2722 u54 54) u61 61),Z4066,(R u1 Z804 1)⟩,⟨(R u56 (R u32 Z1172 32) 56),Z3373,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,⟨(R u32 Z1535 32),Z3761,(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z1687 u105 105) u113 113),Z3831,(R u6 (R u1 Z42 1) 6)⟩,⟨Z474,(R u48 Z2340 48),Z3982,Z474⟩,⟨Z916,(R (R u57 (R Z2929 u41 41) 57) u61 61),(R Z4152 u127 127),Z916⟩,⟨(R (R Z1320 u89 89) u122 122),Z3517,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R Z189 u100 100),Z1784,Z3884,(R Z189 u100 100)⟩,⟨Z577,Z2565,Z4015,Z577⟩,⟨Z998,(R (R Z3101 u122 122) u123 123),Z998,Z998⟩,⟨Z1378,Z3615,Z1378,Z1378⟩⟩,⟨⟨(R u71 Z312 71),Z1958,Z3917,(R u71 Z312 71)⟩,⟨Z686,(R u56 (R u36 Z2653 36) 56),(R Z4043 u117 117),Z686⟩,⟨(R u7 Z1116 7),Z3320,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1417,Z3716,Z1417,Z1417⟩⟩,⟨⟨Z431,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47),Z3947,Z431⟩,⟨Z845,(R u56 Z2807 56),(R Z4074 u60 60),Z845⟩,⟨(R (R Z1213 u96 96) u120 120),Z3385,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,⟨(R u32 Z1541 32),Z3775,(R u32 Z1541 32),(R u32 Z1541 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2069297 ok2069297)
