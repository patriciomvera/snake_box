import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2166896 : Store4 := (node (node (node (node (node (lf 548883) (lf 3825655849) (lf 69825364418591) (lf 1917034)) (node (lf 119309428007063) (lf 7121298999747529801888) (lf 130857723322570) (lf 119309428007063)) (node (lf 1335331) (lf 129207314784459) (lf 8892402629997261095088) (lf 1335331)) (node (lf 7315365933) (lf 122060287959190) (lf 3277079) (lf 7315365933))) (node (node (lf 1679517) (lf 104466222637210) (lf 140202699579599) (lf 126456320278586)) (node (lf 120407194820755) (lf 598085) (lf 16175177933) (lf 120407194820755)) (node (lf 56627600613411) (lf 15906480331) (lf 140753327849660) (lf 56627600613411)) (node (lf 11879702699) (lf 6510288969) (lf 3211591) (lf 11879702699))) (node (node (lf 1220629) (lf 35738356244511) (lf 9445746396616225063072) (lf 123159664394326)) (node (lf 14832345243) (lf 118211393167559) (lf 110620845065368920025317422) (lf 14832345243)) (node (lf 127005875364007) (lf 16040714443) (lf 17249067233) (lf 127005875364007)) (node (lf 11215908654132681343016) (lf 121510733373595) (lf 3252619) (lf 11215908654132681343016))) (node (node (lf 100615985504407) (lf 105015911309471) (lf 130857387475110) (lf 100615985504407)) (node (lf 14966841503) (lf 128107668906183) (lf 8855513644349823500462) (lf 14966841503)) (node (lf 102815948431523) (lf 132505178579145) (lf 3195149) (lf 102815948431523)) (node (lf 34638307581975) (lf 15101305051) (lf 102265856147496) (lf 34638307581975)))) (node (node (node (lf 1597587) (lf 4362543129) (lf 140202833862875) (lf 105565330604086)) (node (lf 7969822190145161576584) (lf 9445602264933327044768) (lf 130857655943338) (lf 7969822190145161576584)) (node (lf 11476967587) (lf 129207314768067) (lf 1040443) (lf 11476967587)) (node (lf 15906218155) (lf 1777753) (lf 3178789) (lf 15906218155))) (node (node (lf 1433759) (lf 1548349) (lf 1843297) (lf 109964048269376)) (node (lf 981871590655615122) (lf 13691822274) (lf 62129856929895) (lf 981871590655615122)) (node (lf 56628540137507) (lf 15906611405) (lf 8523604031) (lf 56628540137507)) (node (lf 12819226795) (lf 123709622509769) (lf 3195211) (lf 12819226795))) (node (node (lf 86321931657363) (lf 69823350956087) (lf 7248314404) (lf 139652339056726)) (node (lf 8117414157133615939732) (lf 127007486173379) (lf 132507192090831) (lf 8117414157133615939732)) (node (lf 26940786663461) (lf 1712209) (lf 17248952545) (lf 26940786663461)) (node (lf 106114751783081) (lf 999920078253801626) (lf 3277179) (lf 106114751783081))) (node (node (lf 118209782210711) (lf 140200551833775) (lf 132506789159081) (lf 118209782210711)) (node (lf 53330676293661) (lf 8560262142083443769540) (lf 62129856716849) (lf 53330676293661)) (node (lf 129204361715875) (lf 1080987069898670284) (lf 3326221) (lf 129204361715875)) (node (lf 279253966913847318) (lf 15101305037) (lf 123156577386536) (lf 279253966913847318)))) (node (node (node (lf 40134926082057) (lf 106115288604825) (lf 123710025162911) (lf 126456051843126)) (node (lf 10404224882845128286226) (lf 13356277955) (lf 7584194637) (lf 10404224882845128286226)) (node (lf 2751766563) (lf 5436448837) (lf 1702429935492874298) (lf 2751766563)) (node (lf 15906218149) (lf 6510288983) (lf 3211559) (lf 15906218149))) (node (node (lf 1204243) (lf 106115557187741) (lf 436900847076180000) (lf 128655746220096)) (node (lf 4093911069) (lf 56630687899719) (lf 62129856897103) (lf 4093911069)) (node (lf 100616656707747) (lf 6376005711) (lf 141304358756543) (lf 100616656707747)) (node (lf 16040583343) (lf 123159866687640) (lf 3342685) (lf 16040583343))) (node (node (lf 47830836387863) (lf 106115691405487) (lf 7382818854) (lf 128658296356966)) (node (lf 6375596055) (lf 1035941177416278210) (lf 140203907735727) (lf 6375596055)) (node (lf 128105521160359) (lf 62128917192781) (lf 3162371) (lf 128105521160359)) (node (lf 132504104607913) (lf 6510321755) (lf 102264782405656) (lf 132504104607913))) (node (node (lf 1253401) (lf 1581121) (lf 131957033337000) (lf 1253401)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 508967238280806448) (lf 106113677893785)) (node (lf 1053937981860438178) (lf 50583441014804) (lf 3260687) (lf 1053937981860438178)) (node (lf 104465954168982) (lf 53332690034767) (lf 1490998) (lf 104465954168982)))) (node (node (node (lf 368669) (lf 105016045559963) (lf 140202699612375) (lf 105565599039546)) (node (lf 102814874558611) (lf 1613893) (lf 132507057873101) (lf 102814874558611)) (node (lf 95119098552483) (lf 7315628109) (lf 17248919773) (lf 95119098552483)) (node (lf 3288719399) (lf 794713) (lf 3309873) (lf 3288719399))) (node (node (lf 14295127719955) (lf 12953559213) (lf 8302034753247350751392) (lf 123158724870216)) (node (lf 6241624093) (lf 12027736546106405347394) (lf 69826438324327) (lf 6241624093)) (node (lf 127005875314855) (lf 14966989007) (lf 140754602934462) (lf 127005875314855)) (node (lf 35737416605737) (lf 6376104027) (lf 3342701) (lf 35737416605737))) (node (node (lf 47832447049751) (lf 140200686117047) (lf 130857454854342) (lf 139653681234026)) (node (lf 12819095707) (lf 396360752573218824) (lf 140203773485263) (lf 12819095707)) (node (lf 1400875) (lf 114912858317001) (lf 3227907) (lf 1400875)) (node (lf 1080969475564880040) (lf 6510321741) (lf 128653061865496) (lf 1080969475564880040))) (node (node (lf 88520954929289) (lf 292768064398032928) (lf 495455339819909162) (lf 88520954929289)) (node (lf 864779649745649816) (lf 120410416455883) (lf 132507192074449) (lf 864779649745649816)) (node (lf 4094042157) (lf 51682952798230) (lf 3227925) (lf 4094042157)) (node (lf 1515577) (lf 53332690001951) (lf 1753174) (lf 1515577))))) (node (node (node (node (lf 548899) (lf 3825655833) (lf 105785658228184424664121374) (lf 1966192)) (node (lf 119309428007061) (lf 9445602264933595545776) (lf 130857723322538) (lf 119309428007061)) (node (lf 2617548835) (lf 120410416439491) (lf 9445818464107209818288) (lf 2617548835)) (node (lf 11879686315) (lf 118761685827734) (lf 3195163) (lf 11879686315))) (node (node (lf 1679533) (lf 855787295844155546) (lf 140202699579551) (lf 128655343566906)) (node (lf 120409073901723) (lf 630853) (lf 16175177901) (lf 120409073901723)) (node (lf 56628003282983) (lf 14027432133) (lf 2089087) (lf 56628003282983)) (node (lf 12819243183) (lf 53332287234073) (lf 3227975) (lf 12819243183))) (node (node (lf 1946329107) (lf 69823350956091) (lf 884804) (lf 126458199326806)) (node (lf 10805813397) (lf 127007486189767) (lf 110621361574202983892762670) (lf 10805813397)) (node (lf 819750800968704162) (lf 14966972615) (lf 17249067201) (lf 819750800968704162)) (node (lf 11216124826914795126824) (lf 122610245001371) (lf 3187075) (lf 11216124826914795126824))) (node (node (lf 118208171548823) (lf 140200551866551) (lf 132506789404873) (lf 118208171548823)) (node (lf 1318945) (lf 128107132035269) (lf 9372026984762097385646) (lf 1318945)) (node (lf 129204227498147) (lf 132506252353741) (lf 3244301) (lf 129204227498147)) (node (lf 34088619008038) (lf 123709890977949) (lf 105564391079976) (lf 34088619008038)))) (node (node (node (lf 1597603) (lf 106115288719529) (lf 123710025195679) (lf 109963377180726)) (node (lf 7969822190145161560200) (lf 9445602263833815416992) (lf 1941613) (lf 7969822190145161560200)) (node (lf 11476983971) (lf 981897982156300482) (lf 876635) (lf 11476983971)) (node (lf 12685025453) (lf 6510288983) (lf 3195173) (lf 12685025453))) (node (node (lf 1695903) (lf 35738222026797) (lf 53332690051105) (lf 117660629778496)) (node (lf 1286173) (lf 13691846853) (lf 69826572574827) (lf 1286173)) (node (lf 56628540203047) (lf 8707854109071898132676) (lf 69826371108926) (lf 56628540203047)) (node (lf 16040452267) (lf 123709622509721) (lf 3342667) (lf 16040452267))) (node (node (lf 1237015) (lf 69823350956079) (lf 1892455) (lf 126458870415456)) (node (lf 1302559) (lf 127008023044291) (lf 132507192090799) (lf 1302559)) (node (lf 252227970163589156) (lf 53331750412361) (lf 17248952513) (lf 252227970163589156)) (node (lf 132503030849705) (lf 120960977551514) (lf 3309947) (lf 132503030849705))) (node (node (lf 819742003801809042) (lf 140200551833759) (lf 131957033582792) (lf 819742003801809042)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 62129722499121) (lf 53330676293657)) (node (lf 129205167055019) (lf 6174736452) (lf 3162383) (lf 129205167055019)) (node (lf 101717107859607) (lf 15101304989) (lf 128654135607336) (lf 101717107859607)))) (node (node (node (lf 145138219417609) (lf 105565532782744) (lf 140202833862863) (lf 128655075131446)) (node (lf 10404368998033204142098) (lf 13624713411) (lf 7584194605) (lf 10404368998033204142098)) (node (lf 3020202019) (lf 6241787981) (lf 2105581) (lf 3020202019)) (node (lf 15906349229) (lf 5973401673) (lf 3309863) (lf 15906349229))) (node (node (lf 1543675923) (lf 12953559227) (lf 436900846807679008) (lf 131954281152576)) (node (lf 6241394717) (lf 56630687883331) (lf 62129856897071) (lf 6241394717)) (node (lf 127004935774371) (lf 7449731143) (lf 140203773386943) (lf 127004935774371)) (node (lf 1450033) (lf 119311374549144) (lf 3318163) (lf 1450033))) (node (node (lf 47832447000599) (lf 106115691405471) (lf 6912786470) (lf 131956831289446)) (node (lf 10805829787) (lf 1035945575865442498) (lf 140203773485287) (lf 10805829787)) (node (lf 6789194545579406164104) (lf 62128917192777) (lf 3187075) (lf 6789194545579406164104)) (node (lf 864788446912544936) (lf 53332555817037) (lf 105563317338136) (lf 864788446912544936))) (node (node (lf 3246879176145877778452) (lf 35738356162593) (lf 1925227) (lf 3246879176145877778452)) (node (lf 123705863938201) (lf 1663051) (lf 62129789599792) (lf 123705863938201)) (node (lf 1417261) (lf 1761367) (lf 3293455) (lf 1417261)) (node (lf 101167352037526) (lf 53332690034719) (lf 1523770) (lf 101167352037526)))) (node (node (node (lf 630829) (lf 103916399583387) (lf 122610245099679) (lf 109963645616186)) (node (lf 120407060603027) (lf 5167947843) (lf 132507057873069) (lf 120407060603027)) (node (lf 11544076450) (lf 14027432139) (lf 17248788669) (lf 11544076450)) (node (lf 4228243495) (lf 6510288921) (lf 3277117) (lf 4228243495))) (node (node (lf 10134659219) (lf 12953559197) (lf 9445746397716005191840) (lf 128656283091016)) (node (lf 3394471143134332141588) (lf 113812943986883) (lf 61030076833839) (lf 3394471143134332141588)) (node (lf 100617059360931) (lf 16040730831) (lf 1153061708313116862) (lf 100617059360931)) (node (lf 62125695672361) (lf 423388948615217178) (lf 3285391) (lf 62125695672361))) (node (node (lf 10256632915856673923090) (lf 140200686117039) (lf 130857454854310) (lf 139654083887216)) (node (lf 14966579355) (lf 128106595147973) (lf 140203773485231) (lf 14966579355)) (node (lf 10994520702001000833058) (lf 123709085573321) (lf 3350935) (lf 10994520702001000833058)) (node (lf 1499191) (lf 6510321693) (lf 139648178307096) (lf 1499191))) (node (node (lf 119307817394327) (lf 292766964886405152) (lf 131407546245323) (lf 119307817394327)) (node (lf 1008894837821505688) (lf 129206509478091) (lf 141303419347177) (lf 1008894837821505688)) (node (lf 7315267629) (lf 48384350666774) (lf 3277077) (lf 7315267629)) (node (lf 35737953558569) (lf 69825498701903) (lf 1785946) (lf 35737953558569))))) (node (node (node (node (lf 141841429446674) (lf 35737953443865) (lf 123710025195735) (lf 2080894)) (node (lf 6789122479188201341064) (lf 9445602264933595545760) (lf 1071986469458493610) (lf 6789122479188201341064)) (node (lf 23092294615075) (lf 129206509461699) (lf 1040491) (lf 23092294615075)) (node (lf 11611234469) (lf 999917878962077846) (lf 3277083) (lf 11611234469))) (node (node (lf 13691617436) (lf 103366643761306) (lf 8265145767599913156766) (lf 131953878499386)) (node (lf 120409073868947) (lf 112163609419970) (lf 1080994218401956012) (lf 120409073868947)) (node (lf 56628540153895) (lf 15906513101) (lf 8523735135) (lf 56628540153895)) (node (lf 16040468655) (lf 6510288921) (lf 3293511) (lf 16040468655))) (node (node (lf 1946361877) (lf 35738356211759) (lf 884772) (lf 128657222615126)) (node (lf 12684894365) (lf 127008023060679) (lf 132507192090855) (lf 12684894365)) (node (lf 1035923583082487970) (lf 16040714439) (lf 141304358904033) (lf 1035923583082487970)) (node (lf 106114751783085) (lf 122060556427466) (lf 3195259) (lf 106114751783085))) (node (node (lf 118209782161559) (lf 140200551866543) (lf 132506789404841) (lf 118209782161559)) (node (lf 35736342749209) (lf 128107668906181) (lf 1974385) (lf 35736342749209)) (node (lf 129205167038635) (lf 132506252353737) (lf 3260685) (lf 129205167038635)) (node (lf 34088619008022) (lf 14832853197) (lf 109962437656616) (lf 34088619008022)))) (node (node (node (lf 13020446866) (lf 106115288719513) (lf 123710025162959) (lf 117659958689846)) (node (lf 17044376608787) (lf 4765294659) (lf 7584194667) (lf 17044376608787)) (node (lf 93469629776035) (lf 1053955576194228418) (lf 876603) (lf 93469629776035)) (node (lf 15906250925) (lf 729175) (lf 3227941) (lf 15906250925))) (node (node (lf 1695919) (lf 1423171021246398492) (lf 53332689952801) (lf 123158187999296)) (node (lf 1946378261) (lf 1630279) (lf 62129856929839) (lf 1946378261)) (node (lf 10846928735012546469922) (lf 1695823) (lf 141304358887647) (lf 10846928735012546469922)) (node (lf 12819226791) (lf 119311441666201) (lf 3342673) (lf 12819226791))) (node (node (lf 30238247673875) (lf 69823350956063) (lf 61029808136231) (lf 128657893703776)) (node (lf 2214846487) (lf 127008023109831) (lf 140203907735783) (lf 2214846487)) (node (lf 252227970163572744) (lf 62128917192783) (lf 17248821441) (lf 252227970163572744)) (node (lf 106114751766697) (lf 122060489179290) (lf 1245208) (lf 106114751766697))) (node (node (lf 963857191877664914) (lf 7084410014100092207262) (lf 131957033582760) (lf 963857191877664914)) (node (lf 10625612834976808796184) (lf 8560226109437932765320) (lf 62129789829200) (lf 10625612834976808796184)) (node (lf 129205167022243) (lf 6174736404) (lf 3211535) (lf 129205167022243)) (node (lf 105015642742935) (lf 1826911) (lf 131952670539816) (lf 105015642742935)))) (node (node (node (lf 145140366901257) (lf 1531963) (lf 140202833862815) (lf 131953610063926)) (node (lf 102815008792731) (lf 13624729795) (lf 13429734148749316948012) (lf 102815008792731)) (node (lf 3020234789) (lf 7315529805) (lf 2105565) (lf 3020234789)) (node (lf 8707709976289488486564) (lf 5973401625) (lf 3195179) (lf 8707709976289488486564))) (node (node (lf 1812111379) (lf 12685107373) (lf 436899747296051232) (lf 139650862661696)) (node (lf 4093878293) (lf 56630687948871) (lf 69826572574799) (lf 4093878293)) (node (lf 100617059377319) (lf 7449862223) (lf 140754603065566) (lf 100617059377319)) (node (lf 35737416622121) (lf 123159866572952) (lf 3342687) (lf 35737416622121))) (node (node (lf 47830836371475) (lf 140200686117051) (lf 60480052314150) (lf 139653412798566)) (node (lf 14966595743) (lf 1646665) (lf 131407411994831) (lf 14966595743)) (node (lf 8560118009301034123400) (lf 12396644407632502292552) (lf 3195139) (lf 8560118009301034123400)) (node (lf 1080961229026328744) (lf 53332555816989) (lf 109961363914776) (lf 1080961229026328744))) (node (node (lf 3246879176145877778440) (lf 292768064666533936) (lf 7449960523) (lf 3246879176145877778440)) (node (lf 123708011454621) (lf 12175328513094859710530) (lf 62129655382064) (lf 123708011454621)) (node (lf 3288703019) (lf 52232641372183) (lf 3326223) (lf 3288703019)) (node (lf 855785096552431766) (lf 53332690001999) (lf 1572928) (lf 855785096552431766)))) (node (node (node (lf 147339658756124) (lf 105015911211163) (lf 140202699612367) (lf 117660227125306)) (node (lf 120409073885339) (lf 565315) (lf 15906726093) (lf 120409073885339)) (node (lf 1368103) (lf 13758980293) (lf 1941725) (lf 1368103)) (node (lf 7449468967) (lf 729161) (lf 3350935) (lf 7449468967))) (node (node (lf 10403111059) (lf 1564735) (lf 9445746397716005126304) (lf 131954818023496)) (node (lf 10805813403) (lf 118210990497987) (lf 69826438291535) (lf 10805813403)) (node (lf 127005338427555) (lf 13893198023) (lf 140203706269886) (lf 127005338427555)) (node (lf 62126769446957) (lf 122610379350219) (lf 3309935) (lf 62126769446957))) (node (node (lf 10256777031044749778962) (lf 140200686117023) (lf 127558852591782) (lf 10256777031044749778962)) (node (lf 12819095703) (lf 119311039013063) (lf 140203773452495) (lf 12819095703)) (node (lf 102816082665643) (lf 132506252353743) (lf 3227913) (lf 102816082665643)) (node (lf 34638441930791) (lf 12839366271999406604316) (lf 1376296) (lf 34638441930791))) (node (node (lf 101715094462601) (lf 141300197744801) (lf 130307900137643) (lf 101715094462601)) (node (lf 1008911880453079196) (lf 120410282221763) (lf 141303419314385) (lf 1008911880453079196)) (node (lf 4094009381) (lf 122609976533143) (lf 3162391) (lf 4094009381)) (node (lf 35737953558553) (lf 69825498701855) (lf 1835104) (lf 35737953558553))))) (node (node (node (node (lf 1335443) (lf 4362543145) (lf 123710025195727) (lf 102266795671606)) (node (lf 7969822186296669536392) (lf 9445602264933595480224) (lf 129758144315562) (lf 7969822186296669536392)) (node (lf 11208532131) (lf 129207314800843) (lf 1040475) (lf 11208532131)) (node (lf 12684992683) (lf 122060220711062) (lf 3277089) (lf 12684992683))) (node (node (lf 148439304618014) (lf 104466155389082) (lf 9371954918370892693662) (lf 139650460008506)) (node (lf 837756402579759250) (lf 13423386818) (lf 1957999) (lf 837756402579759250)) (node (lf 56628003266595) (lf 14832738501) (lf 8523735103) (lf 56628003266595)) (node (lf 11745452199) (lf 5973286937) (lf 3342663) (lf 11745452199))) (node (node (lf 1243008891927830546) (lf 35738356211743) (lf 557092) (lf 131955757547606)) (node (lf 14832607389) (lf 118211393151171) (lf 140203907735787) (lf 14832607389)) (node (lf 1384489) (lf 16040845519) (lf 141304358772929) (lf 1384489)) (node (lf 132503030849709) (lf 122060556427418) (lf 3219847) (lf 132503030849709))) (node (node (lf 118209782145171) (lf 140200551866527) (lf 128108608430249) (lf 118209782145171)) (node (lf 53330676293663) (lf 128107668971721) (lf 62129856946257) (lf 53330676293663)) (node (lf 102816082649251) (lf 1008921229322191048) (lf 3293453) (lf 102816082649251)) (node (lf 30790016876566) (lf 14832853149) (lf 117659019165736) (lf 30790016876566)))) (node (node (node (lf 1122313) (lf 101717107875993) (lf 140202833862871) (lf 123157516910646)) (node (lf 32437539397651) (lf 40686628405315) (lf 62129722712109) (lf 32437539397651)) (node (lf 1351717) (lf 1679437) (lf 745531) (lf 1351717)) (node (lf 12684992677) (lf 53332287348809) (lf 3309861) (lf 12684992677))) (node (node (lf 13825851550) (lf 106115557187757) (lf 436900847076180048) (lf 126456722931776)) (node (lf 2214830101) (lf 47834058006599) (lf 69826572574823) (lf 2214830101)) (node (lf 10847144907794660253730) (lf 5436465223) (lf 141304358887615) (lf 10847144907794660253730)) (node (lf 16040452263) (lf 123709622395033) (lf 3195229) (lf 16040452263))) (node (node (lf 30238650343447) (lf 106115691405495) (lf 7382818886) (lf 131956428636256)) (node (lf 4228128799) (lf 963883583378350274) (lf 140203907735759) (lf 4228128799)) (node (lf 128104984289447) (lf 53331750395977) (lf 1157564758318907584) (lf 128104984289447)) (node (lf 132503030833321) (lf 1810525) (lf 100065759117336) (lf 132503030833321))) (node (node (lf 963870386419851410) (lf 9371810785588483047582) (lf 128108541313192) (lf 963870386419851410)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 62129789829168) (lf 123705863954585)) (node (lf 837765199746654370) (lf 5906137108) (lf 3244303) (lf 837765199746654370)) (node (lf 104465954168998) (lf 53332690034775) (lf 139649252048936) (lf 104465954168998)))) (node (node (node (lf 110512261243017) (lf 279256166205571098) (lf 122610245099727) (lf 139650191573046)) (node (lf 120407194837147) (lf 111063963566275) (lf 16175177963) (lf 120407194837147)) (node (lf 1315075283132653602) (lf 6241755205) (lf 2105533) (lf 1315075283132653602)) (node (lf 1433647) (lf 6510288969) (lf 3211569) (lf 1433647))) (node (node (lf 1812127763) (lf 12685107357) (lf 9445746397716005191888) (lf 117661166649416)) (node (lf 6241361941) (lf 12027664488512367419458) (lf 69826572574767) (lf 6241361941)) (node (lf 127005338443943) (lf 14027448523) (lf 140754603065534) (lf 127005338443943)) (node (lf 62126769446959) (lf 1794139) (lf 3309933) (lf 62126769446959))) (node (node (lf 47832446984211) (lf 106115691372703) (lf 131407143297191) (lf 131957099724906)) (node (lf 10671579287) (lf 396360752573235268) (lf 131407411994799) (lf 10671579287)) (node (lf 8560118009301034107016) (lf 12396716465226540220488) (lf 3219847) (lf 8560118009301034107016)) (node (lf 1080969475564880044) (lf 6241869901) (lf 117657945423896) (lf 1080969475564880044))) (node (node (lf 3246879176145877762056) (lf 292768064666533920) (lf 7449960491) (lf 3246879176145877762056)) (node (lf 123708011454617) (lf 12175328519692063703115) (lf 141303419363561) (lf 123708011454617)) (node (lf 3288703013) (lf 51682952798278) (lf 3178773) (lf 3288703013)) (node (lf 104465886920854) (lf 69825498701911) (lf 1638472) (lf 104465886920854)))) (node (node (node (lf 1417373) (lf 104466222637226) (lf 140202699612319) (lf 123157785346106)) (node (lf 102815008776339) (lf 5167980613) (lf 15906726061) (lf 102815008776339)) (node (lf 30239321546787) (lf 14832738507) (lf 1941693) (lf 30239321546787)) (node (lf 7449600047) (lf 729113) (lf 3162439) (lf 7449600047))) (node (node (lf 84672462880915) (lf 35738356244535) (lf 9445746397715736690848) (lf 139651399532616)) (node (lf 12684861595) (lf 127007083520195) (lf 69826438291503) (lf 12684861595)) (node (lf 127005875298467) (lf 14966972619) (lf 17249067249) (lf 127005875298467)) (node (lf 62126769446953) (lf 122610379350171) (lf 3342703) (lf 62126769446953))) (node (node (lf 118207768879251) (lf 105015911309487) (lf 1071984270166769830) (lf 118207768879251)) (node (lf 14966579351) (lf 128107132035271) (lf 140203773452463) (lf 14966579351)) (node (lf 129204361732267) (lf 123709085556937) (lf 3178765) (lf 129204361732267)) (node (lf 34638441930775) (lf 123709890977997) (lf 100066832859176) (lf 34638441930775))) (node (node (lf 119307280507017) (lf 141300197630113) (lf 131407411765419) (lf 119307280507017)) (node (lf 1008911880453079192) (lf 129206375243971) (lf 9445818464107210014928) (lf 1008911880453079192)) (node (lf 7315234853) (lf 122060287959238) (lf 3227927) (lf 7315234853)) (node (lf 4362543159) (lf 69825364418639) (lf 1884262) (lf 4362543159))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19761cc838d0c81 0x17c432fc1ff0be9 0xe441c986388cc3 0x19041d086368cc7) (w 0x15b401346418cc6 0x15542e3856c8cc7 0x4ac332c005004e 0x145429c46678252)) (q (w 0x19ae18182968cd3 0xb141bf42bb8576 0x19be20e83c48cdb 0x12740124671860e) (w 0x15440024673893e 0x19d625484508aa3 0x158233bc1af005d 0x15b42abc01d0aae))) (q (q (w 0x136c26c802e8ac3 0x19e618080248adb 0x43233dc09d0ce5 0x19cc241467d835a) (w 0x64c19080248cff 0x92340c4830912 0x19ca341c237046a 0x9941134685846e)) (q (w 0x1a261f280248d0f 0xba345c2b1089d 0x882346c41f083a 0x4940f1468f8a66) (w 0x1a4e02981e48d23 0xf1a34ac0a5078d 0x15c333469781c2 0x1234221469980b2)))) (q (q (q (w 0x1a7629f85348d37 0x994017469f899e 0x57411146a184ce 0x1a96051802e8d47) (w 0x1142353c3410789 0x6c401746a9824a 0xa8422346ab868a 0x168e2e085a28d5b)) (q (w 0xad41bb8335089d 0x1ac620c83868d5f 0xe1a11cc2390049 0x8cc11046b38836) (w 0x160e2e385828d6b 0xe1235bc0e104dd 0x128c01246b9858a 0x1af620283808d77))) (q (q (w 0x113a35fc3a90701 0x6b401746c1855a 0x1b1616284588d87 0x1084363c4dd0a69) (w 0x1b2e12781f08d93 0x114a366c4af08a1 0x12bc22746cf8562 0x128625086ba8da3)) (q (w 0x89a35dc3fb0a55 0xd4c16c46d3814a 0x1b5e1a984328dab 0x1b6613c84e90865) (w 0x156e013855b0ae9 0xa0a2bac11d08c1 0xb0c22c41d183a2 0x96612c85388db7))))) (q (q (q (q (w 0xe1a344c3e70d11 0x29a16ec38105ba 0xf141c3803d07ce 0xc9c15446dd879a) (w 0x1b861f580248dbf 0x97435543298652 0x10ea371c5350a72 0x8e207ac0f507d6)) (q (w 0xc7415442398476 0x16f2372c29307d7 0x9c26085730b66 0x1b9e15084428983) (w 0x1542374c2b106ed 0x157c00e45518aa6 0x157e24686e68aa7 0x9ea375c11d08a1))) (q (q (w 0x9a376c17d02ee 0x171c2aa45618ac2 0x1bbe15184428aab 0x14c378c23f03c9) (w 0x1bd61a984f48de7 0xf3236ac2a10da9 0x129c22746f7861a 0x1bee1f7842e8df3)) (q (w 0x13ba37ec2a106d5 0x14c1bc46ff837e 0x1c0e1c683788e03 0xdda382c0eb0861) (w 0x4a42284707855a 0x1c2e05784308e13 0x10ba386c0650111 0xe6c382470f86a6)))) (q (q (q (w 0xd4c1d0842e8737 0x1c46254844e8e0b 0x792389c2630a6d 0x123422247158096) (w 0x2405286f68e2f 0x9662a182588def 0x78a2b7c56f004d 0xb5a38cc1e50d32)) (q (w 0xe3c387471b86a6 0x14fc26685348e1f 0xb5e15082d68e3b 0x111238fc1bf09e9) (w 0xac416b47218926 0x98c0fb42d786a6 0x15c42dd85808e47 0xc32392c02700b6))) (q (q (w 0x170c2b547278526 0x1ca628686208ad7 0x1bf2395c50d0c89 0x99429b472d872e) (w 0x14342f9472f89a2 0x78a399c6010e63 0xe2c1b54735847e 0x1b861f486e08e6f)) (q (w 0x167a39cc13f03ed 0x2fc340459f8b86 0xde239dc227043e 0x2f407d473d87ee) (w 0x106429e40fb81a6 0x1d060b6821e8e7f 0x87a084c1090235 0x1554002474382d6)))))) (q (q (q (q (q (w 0x742d985668aab 0x67c0ce81e28acf 0x1d1622681e2833f 0x9a207c40f0a71) (w 0x59410f456b8ad6 0x126424d80248e8f 0x1d2e06d82208e93 0xf2a3a6c0bd0509)) (q (w 0x5c178447d88fa 0xc1c26a84808e9f 0x1d4e078828a8ea3 0x75a3aac2cd08c1) (w 0xe5438041d78306 0x1c9e18e87268e03 0x3d2084c1850211 0x156400240f58a9a))) (q (q (w 0x6162b2801c800b 0x722acc5630039 0x15c4013401d8ad2 0x9e2b980268ac7) (w 0x14422b2c5cb0a21 0x172428845698b8a 0x15c62e1857c8a23 0x16522b9c5c70b15)) (q (w 0x171c2d4457d8b8e 0x16562e385ae8b17 0x15722b4c5c70ad1 0x17042bc455d8b82) (w 0x15fe2e0857e8af3 0x122c6c5c10b19 0x16ec0c240058b82 0x158e2dd8562830b)))) (q (q (q (w 0x9a2d2c5b30b49 0x167400e40278b66 0x75e0d081d6803b 0x11122cec24f0d69) (w 0x7ec34845a9822a 0x81413d45af847e 0x62424445b381d6 0xc2414b41898902)) (q (w 0x13dc27d84808b77 0x5b43a4848289f7 0x170e09e84608b83 0x6be0d581af0219) (w 0x17161a8834d0ac1 0xbc22e3c16d0e75 0xba19cc3390686 0x172e21085c98846))) (q (q (w 0x1ad62ee82010be1 0x1d262fa82070bb9 0x1d5e2fd83ef0bf1 0xf643acc2a306d5) (w 0x3b40c285868eb7 0x1d7e0df84f28ebb 0x9d23b0c06503e1 0xd3c2174763837e)) (q (w 0xe021e9c3d3069f 0x742dc476580ca 0xf641a745b9892a 0xf6c1ec8556869f) (w 0x12441a884ec8ecf 0x1dae07382768ed3 0x11223b6c1630905 0xa6c1b544498542))))) (q (q (q (q (w 0x1d9c15183708537 0xdc62b586630aa6 0xe0a3b7c2cd005d 0x5ba3b8c3ad058a) (w 0x1d9c14d47738216 0x198c2b780050aa6 0xb1423047758ad6 0x154c14d85548eef)) (q (w 0x1de623186c48537 0xa742a980430aa9 0x1d9c1b6836b0546 0x1dee1cc856b0cc6) (w 0x17fa3bec0eb0b99 0x18123bfc603095e 0xa6c33147818a12 0xccc1bb429b8ad6))) (q (q (w 0xde01b83788667 0xde21a5c34b0865 0x15c402d47838066 0x13cc0bd81c080b7) (w 0x11822b8c35309da 0x158c2c347858282 0x36c1e540ed81da 0x1c3c05984328b0f)) (q (w 0xf121c7c38f06a6 0xcf418645878b0e 0xa4416d82a48e1f 0xa9624984ee8523) (w 0xb6e24085190789 0x9e202ec03300b9 0x1e26102878781d6 0x1162336c3a90cd9)))) (q (q (q (w 0x742d6447188e2 0x1aa1aac3550b5b 0x137429e478b81ae 0xc7c012478d8842) (w 0x31e1e383cd018e 0x89a3c7c263043d 0x19923c8c221030e 0x14da332c2b3056a)) (q (w 0x6fc0a5479389a6 0x21607180848f2b 0x78a3cbc4130d3d 0x5ac24147998492) (w 0x6dc0cf84ee8f37 0x1e7e08980048f3b 0x1e8605c80b506d9 0x9dc05980af06d9))) (q (q (w 0xc4c1b547a38f42 0x150429a43118622 0x9e405882748627 0x1e9e1c6836c8f4b) (w 0x1b8a35dc4b50d75 0x150c29c46e38a86 0x1eae119821e8f53 0x9742a384150a71)) (q (w 0x1ebe2a185348f5b 0x113a3d8c05906f1 0x152c0e847b3856a 0x1ed634c837883a3) (w 0x1c020c2c1850b35 0x6ac29b459b87de 0xffc15783768f6f 0xffe0b58686855f))))))) (q (q (q (q (q (q (w 0x1af2343c1b104dd 0x5ac11346bd8e2a 0x1ee60bb82748e2b 0xa3a3ddc265043d) (w 0x66413a47bd853a 0x98c29e419b8336 0x14f427b85388f7f 0x136420e853c89ef)) (q (w 0xf141a384808f83 0x1f1626484808f87 0xfbc1bc47c7860e 0x1f2e29f85388f93) (w 0x114a3e6c1b70b89 0xd2417647cf855a 0x1f4e03481f68fa3 0x1f560dc81150295))) (q (q (w 0x14da3ebc0d700d9 0x135c3cd47d98a7e 0x1f6e1fb842e8f37 0x1f76200824d0a55) (w 0xdda3efc4d308c1 0x6f42b047e1851a 0x1f9625486008fc7 0x1f9e07483db0861)) (q (w 0x1f6e1a883d90fb5 0x1fa626f825b0a6d 0x97429c47eb8a86 0x4de09b845a8fdb) (w 0x1cea3f7c0bd0151 0x19f623d81910cfa 0x1bf22dfc55b0b7d 0x8ec33947f1873a)))) (q (q (q (w 0x22401d806e8477 0x2941e5403b8116 0x2bc2d6835680df 0x2be05282248117) (w 0x5460fb815103e1 0x9ea1abc17b04e9 0xc241e245ad837e 0x1a4e12486928fe7)) (q (w 0x100a199c3350665 0x1a4a201c55b0b6a 0x6dc3f145b583fa 0x1f8e08184448d27) (w 0x46a3fac29505a1 0x41e0ab8155020e 0x1cf208dc4930aa5 0xfec1a5473d8716))) (q (q (w 0x70e0bc81c28697 0x1fde18c83150869 0x1fe60bd818104f5 0x13ba3fdc13903e5) (w 0x123427647fd891a 0x130a400c3530fff 0x150c13645bf8b7e 0x4c609881ee9007)) (q (w 0x8b2402c16d0905 0xe443e44185830a 0x5f40bc814a845b 0x5e613181ee8297) (w 0xba3ebc03d0fad 0xf43c546db8db6 0x1fd619e87f48f17 0xd3a3b9c1a70ee5))))) (q (q (q (q (w 0x1a41c0434f872e 0x68e0d18154900f 0xbbc17883230551 0x202e15987189013) (w 0x1382406c2c106fd 0x136c29b480f8362 0x204e26c85349023 0x1cea40ac2691021)) (q (w 0x5c043481782d6 0x21e07e80ff0186 0xda2061c38b05ad 0x18f207ec3370636) (w 0x1f942ff42d78dce 0xe5c38d43378c06 0xf405343978542 0xf1406080a68e37))) (q (q (w 0xe2c37d47e5879a 0x206618f830c8df7 0x180240dc407005d 0x14242f9481d8906) (w 0x9433e800c903f 0xc24180809d014a 0x6bc0c7821e8cfb 0x5a433e84830362)) (q (w 0xc240178025001a 0x27405183070602 0xf142fd418f814a 0x11641a186c2835f) (w 0x17da33ec0e108b6 0x8cc40f48218dce 0x209628286009047 0x209e12e825b005d)))) (q (q (q (w 0x14d20e3c1c70a05 0x5c1d84829899e 0x18c160802e9057 0xe042e6837f0bee) (w 0xe241d2865d0742 0x1e742b5482d8bfa 0x4a408b479d8aa6 0x143c2fd482f824a)) (q (w 0x1dea419c7511063 0x44413c84ad01ce 0x17740df87d50dfe 0x1184233811d0e92) (w 0x12342fb82c308b2 0xcb413887170abe 0x98c41985f2895b 0xa842fb84670286))) (q (q (w 0x11841e8810b06d6 0x1d4419e85fb08b2 0x12b430084810906 0x144c2a085fd105a) (w 0x8f401684dd0a6a 0x17ca256c71d0c06 0x36413383c71062 0x120c0d4802f1067)) (q (w 0x20d629a85150a26 0x20de01782650e61 0x180429a85151066 0xba419c4ad106a) (w 0x20ee135883984d2 0xbc30082670e61 0x12b441981b109a6 0x20ce26e802e895b)))))) (q (q (q (q (q (w 0x150c12e825b0a6a 0x1802256c4ad0bea 0x14d42f984d90a1a 0xe241ec54304aa) (w 0xadc02c808d0086 0x167c2b585510ace 0x6dc08b85890b1e 0x13bc384844f02ee)) (q (w 0xa8c150829d088a 0x23624686a90d36 0xe241c6837f0bf1 0x17c413187308b13) (w 0x129c26c8601011a 0x180c19684ad0bfe 0x20fe41e85f50d3e 0x143430086711061))) (q (q (w 0x14542f882630be6 0xbaa420c83f0a6a 0xfc07f807900f6 0xa8402085f70192) (w 0x341e8836b06da 0x5940b685fb004a 0x1b9417d8305043a 0x1204241867101fa)) (q (w 0x20b428a85170a26 0x20fc29a85410bfa 0x21040ed826d0d3e 0x1e6016802b107a) (w 0x17fc30083370119 0xcf403c408d8c06 0x144c420808d0902 0x20f42fa883f0a6a)))) (q (q (q (w 0x1e6256832d0d3e 0xe1c2fc86af1015 0xbc15680dd0b12 0x8f425381b1089e) (w 0x17fc03c883b0be2 0x197c41a80ff895a 0x162603c883b0be2 0xcdc246834d09d9)) (q (w 0x14fc2fe8603011a 0x3fc30085350a82 0x209c2fa865f0b12 0x12b403c883b0be2) (w 0x1e4070883680f3 0x17e432e8376811b 0xa5418584190812 0x1c6207fc3ed055a))) (q (q (w 0x10242fc865d0d5e 0x143c14e85fb0832 0x3fc23085ff0886 0x209c32f86c3047a) (w 0x20ec2f882650be6 0x122424183210916 0x6a4299808d0c02 0x23603c80e1005e)) (q (w 0x3fe2ff880b06ed 0x954256c50f0be5 0xfb411e80ff0cbe 0x17ec209865d065a) (w 0x23421085f9083a 0x98c25640ff80f2 0x10742fd80ff0be2 0x1e7207fc079011a))))) (q (q (q (q (w 0x1bd41c783d3037a 0x7a430185f700b2 0x17d432f846508ce 0x98c12a85f10286) (w 0x118408e810b0ee6 0x62424580ff0cfa 0xfb411e84890902 0xd0c196802d0a66)) (q (w 0x104c32e85fd067e 0x10842fc841d0bf6 0x180207fc079011a 0x17ec07f81898a16) (w 0x1e603c808d083a 0x206a046c5070bf5 0x80c2f840ff81c2 0x17d412b85f083d3))) (q (q (w 0x203212bc2090406 0x3741c043d3881a 0xab41f6837e88cb 0x180c25786d10a56) (w 0x8f42828601092e 0x180424180790c0a 0x6a43bb85ff0a0a 0x1e430281b1035a)) (q (w 0xbc07084648a67 0x1e1c2fa44658a66 0x13fc280854b0366 0x18043688603092e) (w 0x1e4302823d0a0a 0x17fc37c82570bfa 0xb7415682c505c2 0xbc07080dd070e)))) (q (q (q (w 0x171212bc4650752 0x13bc27683fd02ee 0x180c05584af0a56 0x122c22284970ce6) (w 0x17fc28286010906 0x6c40d681a90eee 0x1e4302823d032e 0xeb412b85cc85bb)) (q (w 0x11941d485fd05ba 0x1a240b2848284af 0x1a5c01742dd8a3a 0x892170c1a9043a) (w 0x120c244851f031e 0x17cc30082dd05c2 0x14ac2848505094e 0x8f428385fb07ee))) (q (q (w 0x8920c7c0790c0a 0x17cc17082dd813a 0x17f41f086730a12 0x17e428385fb031e) (w 0x147c03c860504ae 0xb8603c8605104a 0x3fc232c0d9078d 0x180424181a9005e)) (q (w 0x17ec1f082e10a0a 0x17f403c86050a0e 0xb8612b85f9031e 0x3fc06c83e1078d) (w 0x141c2fd81b1005e 0x63c2fe80790c0a 0x3fe12b85f905c2 0x18120c7c5051039)))))))) (q (q (q (q (q (q (q (w 0xb8603c82578a0e 0x63a232c0e108c9 0x119401781b10352 0x181424583e1031f) (w 0xb842fd85fd00f2 0x14ce07f88208a3f 0x63c2fd451f8a3e 0x1e430283cf07a2)) (q (w 0x1fc4299848b0a3e 0x6ba07fc0ff0bee 0x8f4295850707da 0x18020c7c0790c0a) (w 0x142428285f30cf6 0x147403c86050796 0x147e03c8605011a 0xf3410e84871049))) (q (q (w 0x1e430284170dba 0x17ec28f80ff0056 0x1f14300421d85c2 0x3fc03c86050a0a) (w 0xf842fe45338a3e 0x8f4295818f07ee 0xb842fd80790c0a 0x12ac2408600831f)) (q (w 0x14cc301818f094e 0x1e4302821d0bf2 0x1204412418f8a3e 0x181428f818f068a) (w 0x20920c7c0ff00f2 0x181428385fb060e 0x3fe07f818f00f2 0x1c6a0c7c5050c09)))) (q (q (q (w 0x137c29e421d81ae 0x147e03381f685c3 0x1554021808f0071 0xc140b840398aae) (w 0xa54185408f8016 0x6a40b74305867a 0x14ce0ff87188617 0x6f41524589847e)) (q (w 0x12040d5816e854b 0x924295416f890e 0x19ee070874a8cbf 0xf14060c0c10439) (w 0xd0433ec3cd0d62 0x1a2417e83c48d2f 0xeb403546dd804a 0x7da37cc37f070e))) (q (q (w 0x1c3238dc5370cee 0x274012470d841e 0x1d2e10f822102ca 0x13243b9c4cb005d) (w 0x63e0c786008993 0x47e0fd811f0f31 0xd5a3bbc17d0f71 0x8bc01241818302)) (q (w 0x13f421d422f8462 0x5a60b4802e8463 0x1bea1abc1bf0f11 0x80c30444fd87a2) (w 0x7fc2e742038412 0x103a101c2030ba6 0x8d43a3440f8a82 0xf1404e86788b9f))))) (q (q (q (q (w 0xe341bd45d3878e 0x19e62e5838686f7 0x1bee26e84df005d 0x4fc01784dd0ea9) (w 0x1a422b8386827f 0x16342ac47478846 0x135c26a802e8b1b 0x1e1e03383868eab)) (q (w 0x5363bb81b90299 0x11823ccc2390a41 0x984017479d8596 0x1f1616687b984be) (w 0x17523e9c26b0fa5 0x32405c39f073a 0x1f4c28f86fb0f3a 0x1f4e03486fa8f3b))) (q (q (w 0x19e2406c2cb0019 0x7d2163c02f058e 0x9ac01741f5826a 0x206e26887d88cf3) (w 0x2076364883b0a71 0xb1c0f6c1ed08c1 0x14bc09f876f001a 0xe1a09fc26904d6)) (q (w 0x14f43e98739101a 0x115c28f413f827e 0x1dba163c7870a7a 0x1e1c163826904d6) (w 0xb1c09f881c858f 0x108426f85c8827f 0x20e429b42c7827e 0x4fc2108423058e)))) (q (q (q (w 0x1e741be85c2858f 0x14b42e4814103ee 0x4fc21082c70a62 0xb1e37282ec827f) (w 0x1b12176c2070ec5 0x134c29e437d89a6 0xfbc1c883768843 0x14be11b802488af)) (q (w 0x14c6301869b0c01 0x1726323869b0c89 0xac632982b10c79 0x120a362c5050ca1) (w 0x195a3b1c1b10352 0x99c01747878a0a 0x20761ce863a8f3b 0x2086313850d0cb1))) (q (q (w 0x20b628485050c45 0x49433a48219042 0x20d6052800c824b 0xd9a41bc6e50796) (w 0x1b2171c2e30646 0xb41364839807a 0x20fe284861c907b 0xdaa420c1b10901)) (q (w 0x8741e64843871a 0xe342eb4845870a 0x19741b54847873e 0xf8e1f180249093) (w 0x138a100c2010d21 0x5942418487060e 0x10641bf484b8ec6 0x213e0b28486909b)))))) (q (q (q (q (q (w 0x195a421c8430b91 0x194225cc6530972 0x12ae25c84af0956 0x3fc27b881b0d19) (w 0x175c1c985d48973 0x12e625c88208727 0x284012876d0019 0x5a424145d5812e)) (q (w 0x175e26387d882d3 0x1b942c384c90901 0x1c9a25cc6df0972 0x1db629e83c50682) (w 0x7bc0fb820f1071 0x120a0f7c02f026a 0x17523ecc4db02be 0x18822eac02909c6))) (q (q (w 0x1f6401248398a12 0x12040d584868fb3 0x214e14c853090a3 0x1c0b744b98972) (w 0x8401183cb014e 0x12e436f82a90dca 0x1c9c18082a8800f 0x1b7c003802b0b0e)) (q (w 0xdbc05b836a800f 0x2de2c681168047 0xa0c143821101f5 0x5be04d800c81f7) (w 0x1f6225cc0bf0e99 0x18aa2c6c02f0136 0x16b62f386470b5a 0x5ee279817b09d9)))) (q (q (q (w 0x1b7e30f850d0c99 0xf1c1e5841d0e4d 0xc1c20383c48e4f 0x102c2ea83c68e9b) (w 0xc1c3e145d58e9a 0xe9c1ca86368f87 0x1aa42f843938726 0x1aa21d3c5dd072b)) (q (w 0x214427147d9895e 0x92413b44e38902 0x89a42ac6310c26 0x118c153485782da) (w 0xfac1e242a790a6 0x20de41b800687d7 0x216601780a3044d 0x1d443cd883702da))) (q (q (w 0xa9e00380ff054e 0xba3a8c0ff0ed9 0x3fc3a8841d1036 0x214c00387270146) (w 0x86c2434727831e 0xf0c110421b8796 0xaa418e84fa8ea3 0x1a0a154c7270a42)) (q (w 0x1c9c10dc21b063a 0xfaa154c2a9000e 0xc7607f80070ea2 0x138c240852d0a41) (w 0x1c9c1f587c3063a 0x1c10d82a70552 0x214401740078e4e 0x1ba210dc5870f86))))) (q (q (q (q (w 0x18ec3288645103a 0xaa61ce8638854f 0x1c149821b031d 0xbc40d8530863b) (w 0x3fc14c831d083a 0x1c149821b0b0e 0x8c61188438863b 0x1c149831d0789)) (q (w 0x87c0d08282800f 0x101c205802e8527 0x105c20d802e863b 0xf3c14c884887d7) (w 0x214418e83eb0873 0x208218ec007077a 0x13440e344fb8f22 0x107c29f82e3005e))) (q (q (w 0x1c1f08689083a 0xefc07f84fa838f 0x71c0038689063a 0xb8e11a86a2838f) (w 0x210a27dc3eb1042 0x71c18e83cf0532 0x13ec34441c7800e 0x106407f8007077e)) (q (w 0x88a0e3c31d038e 0xc9c1554223845e 0x1a24427818e863b 0xdaa27dc6e5000e) (w 0x10e2296c3cf0532 0xa4415582e5108a 0x71c1f384fb07c2 0x19a43728007064e)))) (q (q (q (w 0x1e00381c701fe 0x71e01780a30799 0xba148c3990551 0x132c40b42a98606) (w 0xf7c1f142ab8ec6 0xc0e3b1874285cb 0x10ea15dc2bb0019 0x882173c43d05ce)) (q (w 0x92063c791018e 0xf1c1e2809d05fa 0x12041a284e285fb 0x20a2193c309052e) (w 0xa5c00643e3883a 0x26e04d83c6852f 0x18542ef82ed0c11 0x13ee1ce861a8873))) (q (q (w 0x2f606980bd01f1 0x114a298c2330a41 0xe0018121056e 0x16a2090c3fd0ef5) (w 0x1dac33141818302 0xa2c3c557030a 0xc0419540038b46 0xc0411c80f88b53)) (q (w 0xebc1e383c501a6 0x14841738437018a 0x125c1f0854906ca 0xb9e34485d2818b) (w 0x126418083df0655 0x177e0b2802487bf 0x113a334c3190885 0x12fc22846a38a4a))))))) (q (q (q (q (q (q (w 0xc2b741238246 0xfdc1fd83fd0242 0x1c1ef40038246 0x173c34441218932) (w 0xb5400185fc87bf 0x187a001c3ed018a 0x1a8a24cc78105ce 0xff42b785a3056e)) (q (w 0xa7424c83f707f6 0xc0b98115088e 0x48c1f680c505aa 0xc0c35282248007) (w 0xb9c0b282350f8e 0x14242f04115892e 0xe1f68003022a 0xfb400181151071))) (q (q (w 0x161a001c82508de 0x14242958181097a 0x6840c581d2822b 0x8e43b985030906) (w 0x1484090840b080e 0xf842a48365018a 0x173c2974181892e 0x6862f9818b8e96)) (q (w 0xcaa0e9c54b0f31 0x125c180836107ca 0x45411e81a086c3 0x1d6c28482070fce) (w 0x22a08ac1230732 0xdb4218842f02e6 0x17d2045c3cf0d12 0xcbc227412383a6)))) (q (q (q (w 0xf3c045842f097a 0xe643ad81150246 0xb542fe849709ca 0x60424b800706c2) (w 0xc412846f0bba 0x12f43d940038bfe 0x11602280728117 0x174a039c09d078d)) (q (w 0x464006411585ca 0x71a091c195015e 0x60618487c70556 0x68610880f70515) (w 0x58e08c81630329 0x1f1c01784cb02d1 0x4861b1812083a7 0x1d343f982d106fd))) (q (q (w 0xa2e1c4829107c2 0x8d40e781650245 0x48e24b818105ce 0xc640c0c17f0b71) (w 0x1ab43f886e70046 0x1424155c61b0542 0xa2c23984e50246 0x57c33f428b87da)) (q (w 0xd740afc025005e 0x10dc07980ef09f2 0xf842a481210462 0x3ce1c483930c82) (w 0x132c21e80d3005d 0x940c3868109f2 0x14843e383c7017e 0x125c1f085490242))))) (q (q (q (q (w 0x18dc1fb86388463 0xc66011818085cb 0xa8435686e70eb6 0x139411882e50bfa) (w 0xa2c1f6847308d2 0x11a414580f308d2 0x186a079c00307da 0xc62145c5090fe2)) (q (w 0xa8437386ad069e 0x14242fe81230c36 0x11cc27282310522 0x3ce079800308d2) (w 0x1a241de884f0515 0x1482091c497079e 0x152409082318d06 0xf6c0c0428b892e))) (q (q (w 0x17dc3f886e70d5a 0x17f423984e50eb6 0x48c14582910516 0x142427d82aa8247) (w 0x11cc23484e50246 0x8a079c00301e6 0x18ea091c2b7053a 0xa2e3f881818a0a)) (q (w 0xa4428286fd0c75 0x2152155c3cf07c2 0x1ec0a886610a0a 0x10f421b80e301f2) (w 0x8cc341821906c6 0xf1c29080a30452 0x1ce2a480730942 0xa2c1ed83d90b71)))) (q (q (q (w 0x193435686e702fe 0x13940c080730a0a 0x11a407982ab08d2 0xf6c2b340738006) (w 0xd3c24a86fd0b6e 0x1cc410407b8c9a 0x5fc03d407381e6 0xa9c35686e7080a)) (q (w 0xfb40c08505103a 0xc039846909ca 0x3bc1d9400381e6 0xe1c21e8437005e) (w 0x120c16884f90996 0x61c3f980c50f8e 0x8d400f83c7043a 0xf1a039c4a30a42))) (q (q (w 0x125c0128521017e 0x57410f407b8242 0x3160d48220817f 0x1ea079c2dd013a) (w 0xc302407380e6 0x94407d82208007 0xea41bf407b8466 0x3ee29481e481f3)) (q (w 0x7600e85b107b9 0x127c1f2884b0315 0x11f416e41218d12 0x1f8c05b4151813a) (w 0x866341881e8303 0x138a145c16b0449 0x48440f42a786b2 0x59405741218006)))))) (q (q (q (q (q (w 0x17f41d285cc815f 0xb46181802e8557 0x1f0c16842e58472 0x86440f83270baa) (w 0x153c10c852085a3 0xa9c2d4421985a2 0x86610c82a78602 0x8e43a5825305c9)) (q (w 0x48410c881f0f86 0xa9c001846b000e 0x1c001846b0242 0x86628285d88243) (w 0x2092090c1211049 0xd52153c689093e 0x1b441518177065e 0x111422184ef09da))) (q (q (w 0x602168c2d50852 0x13bc3b486cd02ee 0x1dfc16885fd088a 0x1a140a841818c06) (w 0x19cc055818082a3 0x11ac090848b028e 0xe412800308da 0x19cc28481510c41)) (q (w 0x1b140018121054e 0x1142001c6050006 0x6642774121824e 0x45a093c4b308a2) (w 0x14ea0a8c5970ae6 0x14d20c0c25d083e 0xf8c01741998832 0x210401742a784ce)))) (q (q (q (w 0x14840c3868085a3 0x14dc20f82d1077a 0x7c29f83e30a6a 0x8c2168c003098e) (w 0xc29f83610d12 0x1e168846f000e 0x120c23281d30615 0xb4400386890bae)) (q (w 0xa9a003c003098e 0xc2eb853f04ca 0xb9629f800285a3 0x14d210dc3090435) (w 0xf840394319898e 0x140a039c0030812 0x1a241f281cf06ce 0x120c0c3830a864f))) (q (q (w 0x107c0e983270a42 0x1cc1f185350a6e 0x11a400184c705ca 0x29a003c2d1000e) (w 0x171c006407382de 0x125c00340a784ca 0x5be1348536800f 0x1cca0c3c4d1005d)) (q (w 0x61c29a4007800e 0x1c27b826707c6 0x720e9c00305ca 0xa9c29b42d18046) (w 0x107400381870e5e 0xc17281d3083e 0x61e1e1832a800f 0xba0e9c50d0c39))))) (q (q (q (q (w 0x14fc18c42a784ba 0xc2e24b876285cb 0xf3218cc2651035 0xbe4012431f863e) (w 0x3460688402864f 0x58a197c1cd0501 0x43608c810d029e 0x124c222817709dd)) (q (w 0x213201cc6630072 0xd1434b41198582 0x58e2a387ec829f 0xd3e015802909c1) (w 0x1ca18bc3170cd1 0x1194180858d02d2 0xb6c1e387f30ce2 0x14d429e85150a26))) (q (q (w 0x1e429c40738006 0x3203cc0030a2a 0x25c0508025021a 0x25c28b8538812f) (w 0x11ec23f802f08ca 0xf1c3f983c50602 0x1cc26d84d900f2 0xe003846d0006)) (q (w 0x1e19b87fd0c05 0x20f2039c2690a79 0x143430940798056 0x18c40ff8612812f) (w 0xe00187328143 0xf141a0880f0a71 0x43618983e10a82 0xf321acc50d0cad)))) (q (q (q (w 0x203a060c3c50182 0xd3c0c0435d829e 0x14d41ae85388303 0xd76284861a869f) (w 0xd862ee86ff0be9 0x19421b1c48d0c01 0xba21b3c6210a1a 0x1bca1a4c2ad0692)) (q (w 0x1e429e41fd83fa 0xe9628686308727 0x18b431888010c51 0xef615687d08767) (w 0x12ec1f1c12b08a1 0xddc1fa82f68807 0x12c4331428f851e 0x12cc0cd845085ef))) (q (q (w 0x48625981208337 0xfe421ec0e70861 0xdc43cf856e888f 0x1bb421684f486e3) (w 0x1542216c17702fe 0x155c2a986630242 0x34e06987ee88df 0xc4a047c02d011d)) (q (w 0x5043b743138812 0x29e26d80a68283 0x1f6a23dc4190cf9 0x944149447d8716) (w 0x1ee0e4807a8527 0x12243b183210609 0x1b0c230802f0352 0x1e4c36485350846))))))))) (q (q (q (q (q (q (q (q (w 0x1d3a182c4d30332 0x13c2190c3af06ca 0x2002198c3350662 0x15a433143358952) (w 0x204223fc0590847 0xc2c40d449584b6 0x126610781f48617 0x205a250c6990ce9)) (q (w 0x154a251c26509b6 0x1222152c56b054a 0x136c0b580a70612 0x71e18481c6814f) (w 0x29e05380a507fd 0x10cc295827309e5 0x107c133853884e7 0x1226159844e87ff))) (q (q (w 0xae225dc79102e1 0x19ec13744bd8fc2 0x1a0c180806e84df 0x6940aa406f8a36) (w 0x12fe3c583cc834b 0x132e309848d0c29 0x18ca271c3630c05 0xcd430543b38766)) (q (w 0x184c308860f0c2a 0x7ee0fd85dc89e3 0x123419a86ff0bc9 0xf3440c83c6866b) (w 0x18e42af864c89ef 0xc8c1b444f98c9e 0x12fa177c2f105de 0xbc61bf83810fea)))) (q (q (q (w 0x552062c0c50449 0x14e20e5c1cb026a 0xac0e3432384aa 0xbf400641c78052) (w 0x57634a816702ba 0x116217ec0bf0049 0x18ea1b4c45d0cee 0x42c42c445d872e)) (q (w 0xf1209ec45b027a 0xaa6016802b0552 0x195a164c2c90cd5 0x31a22ec64d08ba) (w 0x1aac22d40c78146 0x1bda22dc3690d86 0x584112431f863e 0xf241f286890d06))) (q (q (w 0x29418f869482c3 0x12fe2af85f6863f 0x120a281c6030c02 0x18fa24dc1650936) (w 0x14be32d86590abe 0x116225dc4bb044d 0xb822a7c343068e 0xafc22c456784ca)) (q (w 0x4f215fc4df001a 0x4f601786a109be 0xbc16784df0b85 0xa425d45698016) (w 0x1f922c3c0a304ce 0x135c09b458d8612 0x16a620e86c68b2f 0x1e413686c30345))))) (q (q (q (q (w 0xbc33b81a480f3 0x6963eb81f68347 0x8721c9c4dd0725 0x30418684f70042) (w 0x87637a85f68043 0x874301430d837e 0xb24017421d8bfa 0x61e0c382208593)) (q (w 0xbc0b386a1043d 0x55c0c8850082cf 0xf0c14b4157839e 0x99406280a50442) (w 0x59e20e841f02ce 0x19d42778177105d 0x3cc17e41918952 0x4de233813681e7))) (q (q (w 0x12a4093815b08f1 0x5760ae87ba82b7 0x13da05fc265017d 0x17320e7c33d052a) (w 0x5c0e541e983d2 0x4ec0fb41cb841e 0x99c29e413b84d2 0x73e0e783cc852f)) (q (w 0xa4016845b0841 0x3ce34180f285fb 0xb8a1e1c4bf0c05 0x3ca171c689077e) (w 0xb8c2898517030e 0x61e1bb85f881e7 0x1b4c0d3845f055a 0x59a09ec13d057e)))) (q (q (q (w 0x99428b80f305be 0x99426f85370532 0x107c20e813d0d36 0xfb420c826509be) (w 0x106432e85030c02 0x143431240f38c06 0x3cc399413d8cae 0x154c02a855081e7)) (q (w 0x1c0c0de86930fc6 0x122422787e7056a 0x17e400384510ed2 0xcdc1b185f50bfe) (w 0x180c02ac6010bfa 0x3cc1f6865d02cf 0x143430f40f38832 0x181c35784a0857f))) (q (q (w 0x44c22242df8c42 0x11bc33284930227 0xb8e159805900ae 0x3ce07983190e65) (w 0x1edc10f43198fd6 0xcde2a1825b0466 0x143431082b305bd 0x107c20e871a85bf)) (q (w 0xb7a1dfc54304b6 0xefc19b84190cba 0xb7e07983190096 0xf6e1ed870b06d9) (w 0x184c357875b05c6 0xddc16f864d0ca2 0x1974381804b077e 0xc641f681970832)))))) (q (q (q (q (q (w 0x3cc19b813d01e6 0xb7e079825b1036 0x1914079833703a5 0x120a079c41905be) (w 0xab43ef81a70a26 0x3cc26d83ed06ee 0xc6620c85f885bf 0x19743c982df0bf1)) (q (w 0xc6216fc0f30832 0x1f7c156831986ee 0x19741f682df035a 0x11fa16fc0f30832) (w 0x181c1bb8379056a 0xc6219bc6210c3a 0xacc2c4431987da 0xefe325860f056a))) (q (q (w 0xad415985890be1 0x29c19b85ff083b 0x10640cb80f308e6 0x17e41db852307da) (w 0xc662fa83190832 0x107e07980a70be5 0x341b782990b75 0xd8222dc0310f06)) (q (w 0x173427584e90932 0x904028843304f2 0x9ea028c04b01ce 0xf643b386930456) (w 0x198c392839b01d6 0x1f9c0ed819700a2 0x7e40fa874880a3 0x7d4028860283eb)))) (q (q (q (w 0x17f42ff82b508b6 0x9a4381804b0276 0x10640c385f9055a 0x17d4079831907da) (w 0x106416f865d083e 0x1252028c0f30616 0xb8c381413b8a86 0x61e1ed83770d5e)) (q (w 0x1a34079813b00a1 0x3ce3ef86de80a3 0x13ba0fac2950fc9 0x6fc24583310b7e) (w 0x4dc32685e90906 0x148c0fa82cf057e 0x112c0cb8029005a 0x6b407981a909be))) (q (q (w 0x906028856705c2 0x26e33f85190135 0x90415f864d0906 0x16407982ad06ee) (w 0x183c32781ff03ca 0x14d438e85670cba 0x6a40d6823d09be 0xdcc02882e104d2)) (q (w 0x137c383846081e7 0x14432e82e1035a 0x7d4230424186e6 0x1d9c14d40098012) (w 0x540f1812f029a 0x198c2b785930aba 0x15c02987a3004e 0x8ac2ab401583fe))))) (q (q (q (q (w 0x10e4331875b0f42 0x4dc1bd80150c0e 0x4042b482ad05aa 0x65c014800d08c2) (w 0x6b4134823d0896 0x56016837309be 0x1d6c2ab842d0e41 0x8ac13a412f8c4a)) (q (w 0xdb209bc6930aae 0x158c2bd83d9008e 0x9d40ba821683eb 0x7d42a941758456) (w 0x24c097817503fa 0x158c331856b0b0a 0xfd41fc81ff0f46 0x4be3d181368127))) (q (q (w 0x181c331875b0cc2 0x5401880930c2a 0x8f43f58197076e 0x561fa83f904d2) (w 0x90209bc75b025d 0x1c7432e80f3002a 0x6b401485670012 0xdcc26f805105c2)) (q (w 0x3ce3ef83a4802b 0x178c27781bb0aad 0x19fc233848b0156 0x130c31882fd0906) (w 0x9c33185bd0a1a 0xb3c1bb83f907ea 0x18cc3ad80f3055a 0x2400a862d0c32)))) (q (q (q (w 0x1c743f581ad0352 0x112c170856709be 0xa401680510a46 0x261b9865d032e) (w 0x5615982b50f69 0x2fe0ae80bf0d11 0x1622079c0fd058d 0x134434e415d8912)) (q (w 0x59e1b9816682eb 0x9940d6c0510a79 0x1c5c21681168377 0x17c40928709022f) (w 0x9c433080270b1e 0x1abc2fe860307f2 0xcd415841258bfe 0x20403e846d05de))) (q (q (w 0x7dc113806d03de 0x18042fe812502f2 0x59c2ff844f055a 0x129c33b81ab0da6) (w 0x65c014802d0376 0x9c41b980090cba 0x1712036c265014e 0x1cc203ec75f091e)) (q (w 0x8fc09b416780da 0x59e0b38600826f 0xdcc1bb841d066d 0x159409b85f08377) (w 0x9c433080270cc6 0x17f40dd83f507f2 0x1abc06841378bfe 0x187c1df837706f6))))))) (q (q (q (q (q (q (w 0x4bc33140d18c96 0x6ee14e828e825f 0x8fc2c480010125 0x5c03c409387ea) (w 0x1cc239813680f3 0x1b4028816709b6 0x65c1b9865d0012 0xdda09bc3b70a46)) (q (w 0x7fc39a8093002a 0x4dc32986250c2a 0x59c26d807301a2 0x65c0288523076e) (w 0x241b9806d0cba 0x5dc0a881c080db 0x123408184ef0292 0x12a433a81038e2e))) (q (q (w 0x5462ff8601026f 0x18ca0b3c2650f51 0x65c053816702a2 0x144004817500da) (w 0x85e12d87a88383 0x8ae0cb81370e51 0x14411582170c61 0x114c0dd8666842f)) (q (w 0x6ee1fc837500ae 0x7940fc80790405 0xfe42ad85ab0376 0x8f410085e3030e) (w 0x1d6c35786290a7a 0x18bc31686090186 0x11cc26d813b00e6 0x65c01483b7042e)))) (q (q (q (w 0x1440ba800300da 0xdcc32e80090382 0x189409d83588013 0x5d403680090c66) (w 0x1ec2004c1c100a2 0x11340f3406d87f2 0x159c2ff407386f6 0x242fc407980a2)) (q (w 0x17ac19a85ec8277 0x1fc04086a90346 0x1ac27883b308d6 0xab4358837f0df2) (w 0xc7c2b38029089e 0x129c0168051014e 0x17f409d82650e7e 0x1e4028817502ce))) (q (q (w 0x39c03e86fe80ff 0x7bc2d685e701d2 0xb4322862b0c8e 0x56a03ec1970052) (w 0x15f41b18007037a 0x51c09685910bea 0x180c10982f308a2 0x1f403283c50c02)) (q (w 0x1b7400681010bfa 0x146c11b823503f2 0x5e40fb86d30452 0x19dc0d580bf044e) (w 0x76c3df8539094e 0x59c0ba807900fe 0x240cb8029005a 0x1442b380a7042a))))) (q (q (q (q (w 0x1cac30e400784ca 0xe0415e80208013 0x1e61c48291109a 0x187c307823f0c59) (w 0x1804003873080fb 0x2061cb85f680ff 0x29e014858d0019 0x14d40d4809b0ec5)) (q (w 0xba204dc4db0a7a 0x1b9407e80f31056 0x26e04d80a6817f 0xb4053c51302d1) (w 0x136c29a809b0052 0x1e028800700fe 0x14f400380c71065 0xc74164407f80a2))) (q (q (w 0x14541e2409b8552 0x4cc230833d018f 0x26e29a809b001a 0x3ce13380a50f3a) (w 0xf3c42182a10bed 0x3ce38e80f3078e 0x12342af830d0bc9 0x13e407986010bea)) (q (w 0x1c028871d00fe 0x20cc028871d0c06 0x3ce03f8267000e 0x40600384670db5) (w 0x6541e282dd064d 0x14d428985150a2e 0xb0c15d84610216 0x4ce0f285f0825b)))) (q (q (q (w 0xdb4020803f0096 0x4b434a80a5079e 0x1c5c34d810f0532 0x1804330871d03b2) (w 0x1974003823d0f3a 0x1fc13380f30202 0x1ddc22240a580a2 0x1c74052860281e7)) (q (w 0x99c003883300a2 0x138c23c407f80fe 0x5640b082f30c02 0xbc05182270976) (w 0x1efc13184a709ba 0x14438e800700fe 0x1ffc3e684ee80ff 0x143430340a5891a))) (q (q (w 0x67c199812e8203 0x1fc399410f847e 0x4b61fa837680ff 0x150c29c86c7054d) (w 0x1fe003805100fe 0xba097c4a907c5 0x17fa09dc4e1052e 0x49402a41598952)) (q (w 0x139424684ef036e 0x4bc304405582b2 0x1fc02a862f02a2 0xc4434940558cba) (w 0x45a092c4ef09da 0x163a08bc6630ae6 0xa740c882b70b4a 0x172424687170abe)))))) (q (q (q (q (q (w 0x4ec196871109ca 0x14402a860d0c86 0x156272807f000e 0x15cc24681910e2d) (w 0x19d4036812b0cc6 0x1ca4080812f8d5e 0x197402a81d3057e 0x1b4211405580fe)) (q (w 0x4ac12281e28203 0x148c1db81010277 0x85432886310c9a 0x4b615a812c8203) (w 0x1e8c087800103e9 0x5740fe8589033e 0x4b40808623047e 0x184c050865100da))) (q (q (w 0x15432686450c62 0xba02ac07f0cba 0x14fc1ff80a18d3e 0xdc2087c6530203) (w 0x19943f38105008e 0x15dc22982b306ea 0x14e02b80530ad6 0x14c22687bd0d31)) (q (w 0x1b4039847708ea 0x8f438c4053825a 0x14c24486030f96 0x17f420185f5025a) (w 0x1fc02a810f0cba 0x14e3308051000e 0x14402981010c29 0x14e3988055000e)))) (q (q (q (w 0x14c323810103a5 0x180402a800700a2 0x111c1e7866e80a7 0x1ce246812680ab) (w 0x1bfc09387e3022d 0x154381867506c6 0x5e40fb81f90096 0xcb41a08675023a)) (q (w 0x17f42ff84a709c2 0x98c27280510f7e 0x197403f8053000e 0x1cc09b40558c02) (w 0x1fc2ff80550c62 0x19e429e40558bf2 0x1cca080c4e100e7 0x19e43e5405580aa))) (q (q (w 0x40602880070202 0x1fc080869f0c05 0x14e02a805300a2 0x40a02ac5430645) (w 0xafc09784cb024e 0x40627284a90cea 0x114433380310fc9 0x14d405f84a70912)) (q (w 0x184c02a85430dc6 0x8f410085eb04b2 0x30c036863b0a72 0xd9c080864d0c26) (w 0xbc196800304e2 0x150c272818100aa 0x1fc028805304b2 0x15400480070cba))))) (q (q (q (q (w 0x282004c05100a6 0x2409e853904ba 0x144029854300aa 0x5942424009800e) (w 0xc1c33782e70a32 0x14d414b802f0063 0x14e0288009000e 0x34173806f015d)) (q (w 0xbc0e380a310ae 0x1e7402880070a72 0x2402984d9000e 0xc0405183c880a7) (w 0x173c0c5802f0d12 0xc429a40558f82 0x99c02a403189b2 0x4ac0f14055805e))) (q (q (w 0x18b403e80d103fe 0x8fc122842280df 0x1134049837680fb 0x1f40f1815d0256) (w 0x119203fc1ff025a 0x28629a80938a2a 0x1ebc003805304da 0x192a057c1ad00a2)) (q (w 0x1f4299406f80de 0x188430c812d0912 0x1fc2ff407d80da 0x1fe037807d00da) (w 0x4ac34c875b0071 0x4b4384848908a2 0x1f403f86330c5e 0x16ea01cc06f00da)))) (q (q (q (w 0x17c2037c7f30a5a 0x11cc29183b70072 0x134c32e8053094e 0x2402882e5015e) (w 0xe441387a88073 0x19e4210403980a2 0x144003807280fb 0x1c03e85fe80e7)) (q (w 0x1b04037407f80a2 0x2be003802e80df 0x3f437282e90bed 0x7dc03083b10182) (w 0xb943458451023a 0x1bc16980af094e 0x1cc253800300fe 0x1c01c807d00a6))) (q (q (w 0x19e432e800900a2 0xe2fc8039000e 0x14418382db0a69 0xe004800309b2) (w 0x13da004c10b0285 0xbc05185870016 0x292005c00700a2 0x18642e880eb008a)) (q (w 0xe630f86230c4a 0xe404b86f10749 0xf1c101868902e6 0x1acc025806301ae) (w 0x1e401780cb0596 0x14e42a184a70016 0x1cfc02887cb09c2 0x186a01cc0070006)))))))) (q (q (q (q (q (q (q (w 0x187c31186251002 0x14c286845c80a7 0x8435882ad058a 0x1384253800b0072) (w 0xc39f80510f96 0x147c406400b800e 0x1f4c3a386b10e72 0x1cfc3e584e10016)) (q (w 0x1440038003005e 0x3640e786b08017 0x1c017800b01ba 0x18e2005c0510006) (w 0x24c18240218fe2 0xc005802f0842 0x17fa01cc051000e 0x129c1568053889e))) (q (q (w 0x1be01c80030e7e 0x17cc2f886f10be9 0x1acc02580630406 0x1c02a802f00de) (w 0x2c02880030f52 0x47422a85fe8017 0x1a435882ad03ee 0xe4003802f0016)) (q (w 0x2e001873f094e 0x144003802f0142 0x154253805280ab 0xe406e86b1055a) (w 0xc003802f0016 0xeb404d84708017 0x137434f802b00be 0xe6166837f0d62)))) (q (q (q (w 0xe403585150d29 0x150c01580070726 0x2c16686b10b52 0x1ac40f6800300a2) (w 0xc3c682cd09ba 0xd0406340398016 0x1a7c28140538a72 0x46202ac0510016)) (q (w 0x2c0018055075a 0x17e1da82f080ab 0xf3428a83410331 0x1ac437c878b0d2a) (w 0x14402a805f0582 0xe4005802b0006 0xd3c401873e80ab 0xac0038055029e))) (q (q (w 0x2c00180510d3e 0x14c3df40078072 0x144003800b04c6 0x20430140078e66) (w 0xf3c15682c10042 0xc1c338803108f6 0xc028869f000e 0x13440b740038016)) (q (w 0x2e2a08002800f 0xc4c0ba84df0219 0x14e2010c0030812 0xc20483130362) (w 0xc61f084648057 0xe600184090a72 0x10241f086a70625 0xe4010802f0006))))) (q (q (q (q (w 0xc400140218016 0x10240158539005e 0xa1a015c00b0006 0xaa018c18d0326) (w 0xc204800b1026 0x18c01740038042 0xd1c21f400b8702 0xa641de40218676)) (q (w 0xe3439b8457085e 0x109a015c3d107de 0x180201cc4250006 0x415c40518e2e) (w 0x169c1bc83770e4a 0x37c01c40538ab6 0x104420686c280ab 0x17e3b281f303e2))) (q (q (w 0x1f8c0bb8149016d 0x46a035c44509de 0x1424303406f8922 0x87c06c868680e7) (w 0x75c0a94079844a 0xea435c407d8212 0x7c0b2867e80ff 0x25e17a83ba8127)) (q (w 0x45204dc49305a1 0xe8c21a40a182ca 0x104c40940a581d6 0xe4421840af805e) (w 0x1c3406a8086816f 0x21e00b876500ca 0x1fa205fc18303a9 0xb141da40c18a8e)))) (q (q (q (w 0xba061c3870702 0x37c01d40c784a6 0x3462a783688077 0x29206bc16d0449) (w 0x17f42fa85f706a6 0x1aa052c6030b9a 0x97c38a406b8926 0x1cbc070802e81b3)) (q (w 0x121a06ec5350a6e 0xba06fc4830682 0xd1c01c40fd882a 0x3f620980fc8203) (w 0xe2081c23d06ad 0xc302410581c2 0x4262fc875707ee 0x42e07b83af0881))) (q (q (w 0x4360df84e50439 0x38629b80e10a69 0x43e40d80fd0f95 0x19e201fc03f0019) (w 0x1e3cb810f000e 0x43a08ac3e90471 0x1cb2087c7970cf2 0x12dc0bd411787a2)) (q (w 0x8dc01e80a88233 0x1c6c0d5878f044e 0x17d412486048153 0x4b607484328237) (w 0x2da02fc06500bd 0x212058c0b10172 0x167c15c40858082 0x12741ef821a8173)))))) (q (q (q (q (q (w 0xf4006817101a6 0x60c01286cb0262 0xa0c14284b9017e 0x1eac2ce82330526) (w 0x135436d403d849e 0xe341bb40bf805e 0x2fe2cb80be81a7 0x2be40a826b015d)) (q (w 0x1c0a08dc11b0be1 0xa7c1b5405980b2 0xf4421e412f87ae 0x126024800c8263) (w 0x32033c0670019 0x264006409f813e 0x2661d086d6801b 0x1aa097c39d025d))) (q (q (w 0xeac3b2401b8036 0x205407e853880d7 0x21a057c541015e 0x1d62043c20f075a) (w 0x3841364137862e 0x131c24b85d70ec6 0x1eb40174007800e 0x612070c0fd0d8e)) (q (w 0x6fc07585b30ff2 0x39413c413d840a 0xcfc08240e5848e 0x50e1568456820b) (w 0x3062a380c101c1 0x17e1d5820d00bd 0xe0c1bf806301a1 0x1034208802e81a3)))) (q (q (q (w 0x52607e853481c3 0x113a0a7c5450e5e 0x201a0a8c453033a 0x1e7429c41538822) (w 0x14d413280fc82b3 0x12cc17b415b8a6e 0x59411a807882bb 0x14ac1f682e70126)) (q (w 0x14240c785fb0be6 0x586291811b0a0e 0x59e2fd8003031d 0xea430183570bf9) (w 0xc3c3a5416f8ef2 0x15ac1148553103e 0x12dc17687a501ca 0xc30281bf096a))) (q (q (w 0x207a072c5f50bf6 0x101424b84830142 0x129c00186050bfa 0x1302050c5fb0bf2) (w 0x1d41a581b5009e 0x180c05080eb0f12 0x17dc008814d01ca 0xe240b3847302de)) (q (w 0x129c08d844b0b9a 0x17e42f881fb02c2 0x17ec001860501fe 0x1dd2050c5dd0bea) (w 0x6d4026804f016a 0x1d403b82770696 0x17dc00880eb0f12 0x1e2430181b90ef2))))) (q (q (q (q (w 0x1af42fe82ab06ae 0x17342fc811f0142 0x18140b084a70236 0x17d40fd85fb0006) (w 0x17d2008c5dd0be2 0x173400186050b6a 0x462fd80110be2 0x1b2418280dd0e65)) (q (w 0x4412b84cd0a7e 0x13e12b8010809b 0x1d62a083050311 0x2943fb83d50279) (w 0x17f40758603021a 0x14203bc5cd0bea 0x52c0be811d0fbe 0x1fdc38f4051858a))) (q (q (w 0xdb2050c1850b8a 0x14405080b507aa 0x91411f85b300ee 0xaac0758357048e) (w 0x6fc02780750bfa 0x7ec2ee804d0c06 0x442e685f10bea 0x13e2cd85f8809b)) (q (w 0x137c028c0fd02b1 0x17f42a0815b09ba 0x7f42f98257009e 0x17d42f8804d0bf2) (w 0x17c2008c0110b9a 0x1774001811b0402 0x180a026c0110bfe 0xfb434e853d0206)))) (q (q (q (w 0x17742fe83d10736 0x15040ad404f8bea 0x17d42d785f3009e 0xe5425385dd0bfe) (w 0x442ff85cd0be2 0x13602685fb0bba 0x17fc026811b0401 0x462f885dd0022)) (q (w 0x1e4026c7b9043d 0x10bc1a48376809f 0x1d639b838b0532 0x10ba03bc3f30261) (w 0x52203cc34d07e2 0x2863d684c9092a 0x14dc29a825b01f9 0x1a60348754814b))) (q (q (w 0x142006c00d0049 0x15140a7872f099e 0x2d63a2852a80a3 0x27c04a82ff0049) (w 0x17f206ec16d02ca 0xe7431b40e58212 0xe343064103871a 0x14d43b185ca821b)) (q (w 0xeb4068411f8a6e 0xdb2068c467058a 0x189a098c3d10732 0xe34323413d8a1e) (w 0x2fe23380be8293 0x3f20a5c1eb007d 0x414240414d8946 0x12d433141058a6e))))))) (q (q (q (q (q (q (w 0xe406a8088829f 0x15ba02ac33900aa 0x2206ac05d0afe 0x27c1104009834e) (w 0xd4056809082b3 0x2462ae8558806b 0x18607780610111 0x1d4a056c03303c9)) (q (w 0xfbc05b40ef8422 0x56e26d85ca816f 0x58613a80cf04f5 0xba004c0090905) (w 0x8c023416f82d6 0x25c288404786de 0x1f2c34f883a812f 0x5ce1af810a82e3))) (q (q (w 0x31a052c5470149 0x23c00640c784a2 0x59406e802f05f6 0x24c370400d82d6) (w 0x40406d868e811f 0x150c12a83230a6e 0x1d7421940dd8466 0x27c0a041758b8a)) (q (w 0x7dc39c80830296 0xe1c16587c50ec2 0x154a041c0650eca 0x1a0c13d830f01d2) (w 0xc418409f8452 0x52e00185fa8283 0x5de241800d0901 0x98c00180a90e25)))) (q (q (q (w 0x282014c029005a 0x144003402d8a8a 0x412003c02d0a8a 0x1c263869d023e) (w 0x7ca003c4970a7e 0x4d4016c065041e 0x7c2028c06b01c2 0x125c3e3802f04c2)) (q (w 0x141c2fd83790096 0x11a40e581f9103e 0x3941c486610e92 0x20941d685f9075e) (w 0xc01585fa80d7 0x17f42fc806b0c0a 0x5c23483af075a 0x1540b8402b8e92))) (q (q (w 0x72c00b810f010e 0x1fcc404406b88d2 0x1d42fd82ad079e 0x1414300850706ee) (w 0x197408485f900aa 0x5c23485fd010e 0x1d24015806b0c0a 0x10da02ac1f90cc2)) (q (w 0xd0c27f81570652 0xc842a4802f068a 0xac02a806106ca 0x11a40e5801703f2) (w 0x2da015c6610e92 0x12c1e887a7010a 0x17f432e81f90f92 0x17d410485cd002e))))) (q (q (q (q (w 0xdcc00185fb0e92 0x18143bf84508007 0x8242e6802b0006 0x4e42ff811d0bea) (w 0x17da001c7490cc2 0x4e42ff80030d9e 0xe3a48661023a 0x17d4104802d0b99)) (q (w 0x1812015c6610e92 0xe1c2e583eb011a 0x1d24330813500ca 0x1943fd85ff0f9e) (w 0x7e42fa82090b9a 0xac3a48661023a 0xde402581f28057 0xc072865d03f2))) (q (q (w 0xe01586610bf2 0xf4a006c16d0019 0xc042fd402b8752 0x15618485fa805b) (w 0x17ea030c2f90bf5 0xc1c2fd4065882e 0x1d61f085fa80d7 0x17ea042c4050bf5)) (q (w 0x102c2fd4087880e 0x28620d85fa811b 0x17ea054c3e50bf5 0x2742fd40a38146) (w 0x2de1e085fa813b 0x17ea082c3e70bf5 0xf1c2fd410f906a 0x4d61e585fa823f)))) (q (q (q (w 0x6a09cc80502ed 0x1a0c02640198032 0xbac1af835b00fa 0x13ca00dc3af002e) (w 0x1732026c4ef062a 0xa2407b807d8e02 0x3f412d854707da 0x55c108807c82af)) (q (w 0x17c407e83ed0392 0x58c2b6818880fb 0x3f60a585470a76 0x17fc1d384a70149) (w 0x3f406085f900fa 0x37203ec0ff081e 0x1f4285860102b6 0x150c29c85370296))) (q (q (w 0x1f60a085f304aa 0x167401480db005d 0x14dc29c834700fa 0x150c0a085f304aa) (w 0x1f60c4814a8053 0xa433080af0005 0x53429c40a580fa 0x12b42a0807d01fe)) (q (w 0x4842ad40af8296 0xadc2d085a70aaa 0xe641e880788183 0x1f400386030296) (w 0x49a03cc0af0bfa 0x167c021855b00de 0x1dc15b80c10b4e 0xe641e8836b053a)))))) (q (q (q (q (w 0x17fc01485f50262 0x17f403e80070c06 0x10e0a58079015e 0x14f43df823d0265) (w 0x52c052850f0be6 0x162c01a809680f3 0xfb40ae85630b06 0xdac14e82a300ee)) (q (w 0x4c41e880790732 0x113c0a884a70962 0x17fc291822d0086 0x180c01485f508e6) (w 0x2bc2fe807d000e 0x35201ac14b0a1e 0xe641e880770736 0xa42fa814b0262))) (q (q (w 0x12cc25880af0bfa 0x1f400386030bfe 0x574089855480f3 0x1f9c3c184e70b8a) (w 0x12cc09884fd00ee 0x1e422b82b30722 0x180c01485f50bfe 0x2bc2fe807d000e)) (q (w 0x2b400240778296 0x4c41cc836b053a 0x17c422981e10252 0xee43df856f0086) (w 0x1dc1f683f307de 0x2942ff84b10966 0x17f403e80070c06 0x52c28785f3015e)))) (q (q (q (w 0x5439185f0800b 0x47402183ef0722 0x17f42ff8451089e 0x52c28785f3015e) (w 0x542538004802b 0x52c08b80350096 0x1c12002c0af0bfa 0x1c301814b07a2)) (q (w 0xfb407f8420800f 0x52c0c48005000e 0x11640a185f8800f 0x17dc0a584d306fa) (w 0x52c0c48005000e 0x79c37d8574802b 0xe1401ac04b00c6 0x4fc2f88011075a))) (q (q (w 0x119c1f68109058a 0x5401484290006 0x10e00280070bee 0x17c400880350ee1) (w 0xc23382c5027e 0x17dc00a80290852 0x2ea008c005000e 0xdc07483d50162)) (w 0x16842aa85570066 0x1f241a683510572 0x3388ae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15033958457),(2,2089190),(3,17113555017),(4,8781713157802637459623),(5,8191327264457878782105),(6,1058457525413044379),(8,17114521697),(10,17114660961),(12,62129789313063),(13,2676395711354773418129468306438202393714016409),(14,3542193746400703250460),(16,9445809449759787311264),(17,5906137117),(19,222656339492894),(20,2089153),(21,123709488226505),(22,129206375243866),(24,9445800424966601416864),(25,10322992783699805561785516714328130270410215620642),(28,1008928926440472734),(29,4523512196395614359763882800767112),(30,9445813935765282291895),(31,873787398487720084),(33,17113555039),(34,3246879176146146238486),(35,1243041880229478418),(36,873787398689071253),(38,62129789575216),(39,76775608017043274732101802),(40,1013428125940654233),(41,16949563710664164565363301988752932888),(42,129206240960602),(44,51682885427231),(45,14351810100220194381842),(46,10256777031044749778965),(47,1013428126611857561),(48,113813212455002),(50,122609976598618),(51,968380584794800279),(52,8818602140153620652183),(53,129206509461594),(54,436897548205482015),(55,213312839983132),(57,102266796236854),(58,15101304922),(61,9445741878171244290217),(63,8523409194030191943830),(64,109958746873926),(65,8523395679381139939481),(66,123710025162842),(67,123710025097306),(69,69825901289551),(70,123710024704090),(71,1071985919031746747),(72,145690391314460),(73,130857655820461),(76,508960090515644448),(77,279807395649274187173721636932),(78,102814874558554),(79,960698599129951053019338899500),(80,122609976205402),(81,102815008776282),(83,9482698439804465733790),(84,14832738394),(87,2089185),(90,38387195225421062261375031),(91,121509659238490),(92,14352026299393808851010),(94,105563922063512),(95,1058472919515340958),(97,8523404690430564171926),(98,103366643802266),(99,113262651236539),(104,1040449724912836761),(105,6308945990),(107,1058449279075770522),(108,1058448729051619482),(111,129758144356522),(112,123710025162926),(114,15034138719),(118,23576414872910430543773720),(119,77378373745322217379700889),(121,486424498045124653),(122,1013431976446140573),(124,1013431976379097286),(125,572009383236919318),(127,191),(128,1076483471210889374),(129,14362935385),(130,14832345178),(131,8560118009301235474568),(132,14362091615),(133,77379554481075717200683161),(134,117659958714422),(135,873801142919979098),(138,123709890764989),(140,572019280452116525),(141,139650863120447),(143,122060555894874),(145,98530701312901704359403549),(146,279807698323428424003294052380),(150,3579091737048506703901),(151,6107537481),(154,120959836307546),(155,720973),(156,1071986469458370715),(157,463906499505610799),(158,139650460008539),(164,131955757547609),(165,2089050),(167,14462819373070820950046),(169,1013428677844066463),(172,7158192487895150117023),(175,8781708638261567799452),(176,292766964886405151),(179,1917018),(180,8781713157804248031390),(183,1058459174680486046),(185,77379554481074067933241497),(186,153823748644477480752527491108352267878424),(194,342307110677479452),(199,2081002),(205,4169428067158132719663),(207,61026653888559),(208,77379554359467530467483801),(210,7896062248093343768728),(215,122060556288090),(225,11216124833512066236456),(232,8892199942722308997289),(244,12215058489),(268,128653062037528),(273,7527140881267734954138),(279,112163139592379),(280,1153051261744545979),(284,13691789501),(285,130307900055741),(299,2080859),(311,628940944655826710425184420014),(313,314470926191611300161472036929),(325,1058449279075868826),(338,279807697216569729237091860508),(343,572005537026793545),(363,131954818023532),(385,1062978717293699247),(407,58337681405931763935813792),(409,61028801634383),(426,29017208394613598349262876),(430,109963646066760),(455,4169401061505099178013),(481,16107765867),(548,7248355364),(555,53332421566534),(574,572019281593294925),(580,60480052453443),(589,1085498367852109997),(597,1080992568865448047),(598,1523803),(606,6612318098971462555539695194398789),(608,33854018603831621241389086),(612,132507192090782),(637,109963645755450),(663,1144046262452551806),(664,1153051261744455867),(683,216059135492124),(685,224855362748446),(688,2878034374362090684444),(689,220457316237342),(693,213860246470686),(695,217708537167902),(696,752701700098635905929279029288),(700,3252501),(714,3219805),(718,106115422937242),(721,3252551),(729,3578961117264002490393),(736,8892402629444485013660),(743,129205368479917),(751,1058458075168858268),(814,15034138713),(815,572017632124346423),(816,12886392889),(817,215509513912350),(822,1040455223880638665),(825,15906726044),(829,122608164495519),(833,13691756731),(840,463904850238169129),(841,34155032438498081972142108),(844,31133049939862585220587543),(852,60480052191273),(854,598052),(855,56630755123279),(858,12215189561),(859,9371950397727291392174),(861,572019281593229374),(863,1013431976379097238),(870,69826572509222),(872,69826572509254),(874,508960090112991240),(876,2292187137221279622220187380940832),(880,15101305004),(883,884809),(885,11208081511),(887,884813),(888,292766415130648598),(896,51682885427225),(898,508960090515800137),(903,1053954476615459010),(911,508966136890007593),(921,1917114),(925,1071985916682657962),(926,69825498636310),(928,1058450378654703779),(932,12886278201),(938,131407411994782),(941,6510280781),(942,22971951954095916701679640),(943,508967236401635369),(945,129758144225455),(946,999917878961954969),(947,216060545179692),(948,62129789739085),(952,1040449724912705686),(955,292768064398008357),(958,83569393803297),(959,131956831412335),(960,2080827),(962,1071983718196240559),(963,131957099847792),(970,4169256925423215099940),(973,1062978720179380399),(977,396352505497714717),(978,292768064398032925),(981,106115624296618),(996,436899197540294678),(1002,292764765124894758),(1004,572019281995685929),(1006,572017631654584351),(1007,1148547113099509926),(1008,423386749323485251),(1011,436900846807556125),(1016,753737),(1026,1071986469458370723),(1029,13423018073),(1039,1523839),(1041,12953559167),(1042,1917055),(1046,15704998015),(1055,117660227461206),(1059,14362542169),(1063,1062978718233223341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2166896,get4 s2166896 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2166896 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1d7c03783330171 0x115c019812d0e3e 0x5842d9805a8067 0x98c1108229013e) (w 0x17cc09c800903b6 0x1f84221850f0916 0x1e5408880330002 0x134c3ef811d0faa)) (q (w 0x115c156850b0c02 0x442fc865d0f92 0x180c2ee81bf0086 0x17dc00a846308ce) (w 0x52c2148003000e 0x1422580290bea 0x1405785fc800b 0x3a40738560800b))) (q (q (w 0x284032802e800f 0x462a585308013 0x9200ac0a30441 0xa5438740298152) (w 0xd6087811e8067 0x3b201bc075035d 0xde4066875d0232 0xd4c1c78099055e)) (q (w 0x10e23e83f70722 0x15e42d184bd008d 0xde4029856f00ae 0x27409a405386ee) (w 0x1b405f861080af 0xccc25b80530196 0x17dc2828601095e 0x1c430183910086)))) (q (q (q (w 0x1ad4214800304e2 0x1b84220404383d2 0xec21d40538a9a 0xb40d7403b8112) (w 0x124425b817480b7 0x6cc27a84f30926 0x38c05980cf0502 0x9c429487050132)) (q (w 0x18e11e83530742 0x1202030c061035d 0x64c0d0406580d6 0x15409a406d839a) (w 0x27406b80c90092 0x1de00282568093 0x17ca03cc0050f01 0x1dc03c81050092))) (q (q (w 0x1984339823b01e2 0x1294192805280f3 0x63a036c54d00da 0x12203cc00500f2) (w 0x1b203ec0f1020a 0x38401d406d81ee 0x3bc28e80f50392 0x3dc2a686730476)) (q (w 0x1e603c81e88077 0x1430288230cc1 0x22407f81d08113 0x22635a866103f2) (w 0x25e2a680750a41 0x1cf402181df0a55 0x8cc04b85fd01ca 0x17e428485070be6))))) (q (q (q (q (w 0x181404480790cc2 0x17da021c5f1000a 0x11442ff846700c6 0x1c433081f903ba) (w 0x1ad4002860503d2 0x24400940638be2 0xd4c16c80230926 0x17dc150875b0dce)) (q (w 0x7a4038814708ce 0x11a009c3990d6a 0x15c415b8001051a 0x9c2bc85a30b32) (w 0x1144227812b0ade 0x18c35d852b07fa 0x1c40a3866104e2 0x1ad4002860503d2))) (q (q (w 0x17c400985ff0732 0x25c2fe80130efe 0x142428385f30466 0x1430280790cc2) (w 0x22402183730c06 0x141c11980968003 0x1e433085090be6 0xa2009c0050c0a)) (q (w 0xa0c28380f1039a 0x181429080ff050a 0x1bac2ff4029800a 0x11e00b80d102aa) (w 0x11c1e185cf0c01 0x8cc014827f04fa 0x7e435a81e900f2 0x3c36a40638cc2)))) (q (q (q (w 0x18c02381070bee 0xa413f80010086 0x180c28485f30466 0x17f41cc80050c0a) (w 0x7a403c80890026 0x3e33081f90d6a 0x8cc0fc80ff065d 0x1430285090be6)) (q (w 0x182014c6610d6a 0x28c0e4802f0012 0x2a407f82210502 0xa401240478466) (w 0x41402488248053 0x10c28380470052 0x17cc11981e903f2 0x1ad400286050a12))) (q (q (w 0x202007c00f0cc2 0x34422c8029855a 0x3c253877f0086 0x7a400080130bfa) (w 0x180c35a80050c0a 0x38400540018112 0x3e01680248017 0x1b82009c4810936)) (q (w 0x15340d08521039a 0x3e00784808087 0x53a023c4d500c9 0x8bc0ac4049896e) (w 0x15401680c7005e 0x1e6c402848100d6 0x31c00a802e80c3 0x8cc030879b09aa)))))) (q (q (q (q (q (w 0x31c05b8222802b 0x8e2030c165109e 0x10c08a810b06be 0x37c03040638a9a) (w 0x1c602a848080cb 0x27403885c1021d 0x20603581ae80f3 0x17ba044c1ff00e5)) (q (w 0x1732048c635040e 0x132204cc5f50412 0x4d403cc0790146 0x1df42fa409f805a) (w 0x1804282852e8143 0x2b60428036814b 0x204016809d02bd 0x21403a80ad023e))) (q (q (w 0x72057c0cb0a0e 0x1ab416b802302fe 0xa8428387f1026e 0x7631e839d0852) (w 0x9401a809d01ad 0xdc01680550d06 0x2c6042803780ea 0x129c04980b38a0e)) (q (w 0x5ac12f873a816f 0xdc0468087005e 0x19cc00740b98126 0x1bc0798556801f) (w 0x2e628380b88177 0x2fe3d1806f0dcd 0x1fc409b802307b9 0x1bc22140c18542)))) (q (q (q (w 0x326150856b0046 0x2fe000856b017d 0x7fc3d181370175 0x1242b580bf0c16) (w 0x2ee08184b7096a 0xba02cc40100b1 0x21c11b809d0516 0x32c0498037001e)) (q (w 0x2ee25380bb0a0e 0x12dc25a80c906b9 0x16441f40bf8206 0x1ce05d80bf00e6) (w 0x129c05cc0b9103d 0x1ce052801d00e6 0x155c03787770891 0xa84060812f0046))) (q (q (w 0x2241ae8595073a 0x1242b58429016e 0x129c05c84b5096e 0x124057881e8093) (w 0x740528073094e 0xbc051811e8093 0x22626b84d500e7 0x1d40448093006d)) (q (w 0x1fc404d86e6806f 0x13ca04dc1370542 0x494349849306aa 0x141c04d85f6815f) (w 0x201205bc4290206 0x43c3418673009e 0xb402a800d013a 0x1d4056811f0102))))) (q (q (q (q (w 0x14ac28385f307da 0x7402480b70a12 0x2340174049814a 0x26e283809a809f) (w 0x135c26a804f0111 0x2dc2e780b2809f 0x13ec04d4089847a 0x29421480890c36)) (q (w 0x760248243003a 0x10a4024c39d0135 0x7600e86290c66 0x8dc04e80c5005d) (w 0xdc007808d010e 0x181201bc04f0126 0x1d401b401d803a 0x13e40f8507006f))) (q (q (w 0x43c10f81b102d1 0x8d40b280a3005e 0x21408f808100aa 0x21e03a80ad0162) (w 0x63c28380370efd 0xd7c016832a8113 0x8f414c85cf004a 0x2ac3d180230ce6)) (q (w 0x10a42ff808b015e 0x1d41c6801d05aa 0xa6400d408d806e 0xab4057811d0046) (w 0x1d24227808b0d9a 0x7e404c85ff0002 0x1f7401b8137011a 0xb54214838d0a0e)))) (q (q (q (w 0x180c0c785f9003a 0x61200dc5f50112 0x6dc0cd87a5009a 0x1bc37740238496) (w 0xde331856b0aae 0x6e302801b103d 0x13613c81c304ed 0x141c058849f010d)) (q (w 0x21e00d818f00df 0x3843364089903e 0x1812045c2c50f0a 0x1a403f4087810e) (w 0x21435f40698116 0x185c378804b0a1e 0x6c04380890c4e 0x135c070407f803a))) (q (q (w 0x10ea034c08b00d2 0x15405e8067014e 0x54c04087650702 0x1d404280ad023e) (w 0x189c1d484a70a1e 0x63c00d807f010e 0xdfa02ac089003a 0xab409e8067810a)) (q (w 0x1a432a8055089e 0xea4043808900fe 0x7600e818f0036 0x6c284806f0c31) (w 0x7600e8635031e 0x7202ac06f103d 0x1442ed40698002 0x82403480550122))))))) (q (q (q (q (q (q (w 0x17d400e801b031e 0x7640f86048037 0x152403a809f0461 0x6c0c78507092e) (w 0x17f400dc01d0c0a 0x139c003843280a3 0x1d9c21a40698922 0x1c36c406f800e)) (q (w 0xe6409b84450eee 0x149429384b7096a 0x1c2498068800f 0x12dc25a83990a4a) (w 0x180c00d86050006 0xd34139400780a2 0x92c152406987f6 0x42429587e7049a))) (q (q (w 0x181403487690732 0x14430180698732 0x1dc4014407f800e 0x79402580c3070e) (w 0xc29483ed0be2 0xa432f85f08053 0x12c02286928053 0x173405080c304f2)) (q (w 0xfec1f6881f0106 0xc1cc852907fa 0xd3415240458ed2 0x9cc3f3824d0496) (w 0xa402280838a56 0x180c00d86050ed2 0x1fc00380510732 0x31400440078bea)))) (q (q (q (w 0x41411b809d023e 0x1dfa014c093001e 0x48a022c605000e 0x156c03785a706a6) (w 0x6401180370cc6 0x14242ff84510da2 0xff41fd87690732 0x1da403483730106)) (q (w 0x17f402286030732 0x6c30280070006 0x2a402d40078bea 0x67c05a84c08033) (w 0x16429580d30666 0x2a42ef402387ee 0xd201bc225020a 0x1a0c11086b7020a))) (q (q (w 0x1e43cd88050026 0x1314240802d00e2 0x207c0c78007092e 0x10ac02e836c8027) (w 0x16042cc804d01d6 0xfec1fe8563004e 0x884062826e804f 0xf3c01a809f0d06)) (q (w 0x201401f804106da 0x9c29584a700e2 0x1a440f2813b0096 0x1e423984e50046) (w 0x17c40c78007092e 0x17f400980030bfe 0x207c2fa811b0036 0xe642fe40038c0a))))) (q (q (q (q (w 0x92001c01b0006 0x4e00c811f020a 0x94035810500ad 0x8941308165005e) (w 0x6e06c86830442 0x1e400d80a9013d 0x63c001881f092e 0x18142838605000e)) (q (w 0x1e33d80388007 0x19ca001c0050005 0x94c2908221012a 0x63a00dc0030466) (w 0xde2011c605009e 0x1abc244869901f6 0x17fc3bf85f10d9a 0x62fc86030002))) (q (q (w 0x82c0b581450349 0xf43d58741041a 0xc119824f0b3a 0x4001854d103e) (w 0x6302818f0046 0x19b424586e70c75 0x8cc04280970a0a 0x207c00085070006)) (q (w 0x21407c863a8047 0x113c15685070092 0x421485050ca2 0x181401187870956) (w 0x8c02a80008047 0x8e00d816e8003 0x10a000c0010c09 0xe7c10c800300da)))) (q (q (q (w 0x9e1c480030466 0x19c21b831b0065 0x153403a80ad010a 0x9c40f402d8006) (w 0x84401d40278002 0x40c423801700c6 0x8a00bc0030712 0x31c2e787ab0dc2)) (q (w 0xc2011c0030a9a 0x42c252835b018e 0x153403a809702e6 0xc6001823301ee) (w 0x40c4238507105a 0x141c01640338002 0xb600080330712 0x13541ad809300a5))) (q (q (w 0x3dc40f80030046 0x41c48103108e 0xd601680550006 0xe3432187d90bcd) (w 0xcc00b810d0292 0x194200bc0350002 0x141430985eb0d52 0x9e01a84ab004e)) (q (w 0x1034010808f0875 0x86001854d0046 0x5e00b8055004d 0x83401e838d107d) (w 0x4001854d108e 0xac011881e804f 0xb4013805f1016 0x5e00b80010006)))))) (q (q (q (q (w 0x196428580310e65 0xe7c2ed839d0c7e 0x212011c0170002 0x842a6843b095a) (w 0xa1a010c00301ee 0x1b8428e81c50ec6 0xac0058021022a 0x3dc1c4854d0046)) (q (w 0xe7c2ed839d0c7e 0x41c686490006 0x1d540144001802e 0xc00a85130036) (w 0x9402380608017 0x2c08280a90a3a 0x594032400b8006 0x4140548673004a))) (q (q (w 0x1ac01740178006 0x19cc03d801b00ae 0x6e00b80030a26 0x15c009806b000d) (w 0xc119801f013a 0x4e0408072800f 0x4040038093001d 0xc0c00980090cf6)) (q (w 0x8cc28380170036 0x207c003c0010006 0x1aa42ff4009904a 0x2c007c5dd0efe) (w 0x17e2004c0090a0e 0x17c400485cd0e02 0x400480e48017 0x740c785f10016)))) (q (q (w 0xc119807c8003 0x19cc00a80028013 0x1c2838009001e 0x207c0c785f10002) (w 0x12041a380188003 0x2740178673004a 0x5ac00685070146 0x93c2ce85cf0f56)) (q (w 0x400187810be6 0x60028605031e 0x42002c07702cd 0xc1198079006e) (w 0x52c002801d092e 0x100ee 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h50 h52 h58 h59 h61 h64 h114 h122 h123 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u42 := (R (R (R Z4052 u26 26) u90 90) u106 106)
  have u60 := (R (R (R Z4060 u26 26) u90 90) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2166896 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u60 Z1384 60),Z2401,(R (R Z4058 u26 26) u90 90)⟩,⟨Z563,Z1634,(R (R Z2747 u113 113) u125 125),Z563⟩,⟨Z792,Z1886,Z2908,Z792⟩,⟨(R u6 Z1077 6),(R (R Z2219 u105 105) u123 123),Z3427,(R u6 Z1077 6)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1477 u89 89) u125 125),Z2425,Z4084⟩,⟨Z619,(R u50 (R u42 Z1707 42) 50),(R u126 Z2793 126),Z619⟩,⟨Z902,(R u70 Z1941 70),(R u126 (R Z3208 u125 125) 126),Z902⟩,⟨(R u71 Z1139 71),(R u60 Z2240 60),Z3644,(R u71 Z1139 71)⟩⟩,⟨⟨Z421,Z1537,Z2487,Z4124⟩,⟨(R u70 Z668 70),Z1777,Z2829,(R u70 Z668 70)⟩,⟨Z942,(R u71 Z2000 71),(R u126 Z3293 126),Z942⟩,⟨(R Z1184 u8 8),Z2311,Z3854,(R Z1184 u8 8)⟩⟩,⟨⟨Z506,Z1572,(R (R Z2646 u113 113) u123 123),Z506⟩,⟨(R u71 Z732 71),Z1833,Z2855,(R u71 Z732 71)⟩,⟨Z1035,Z2049,Z3373,Z1035⟩,⟨Z1339,(R u126 Z2358 126),Z4034,Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 Z1394 60),Z2411,Z4064⟩,⟨Z578,Z1638,(R (R Z2752 u113 113) u125 125),Z578⟩,⟨(R u65 Z824 65),Z1895,(R u61 (R u57 Z3118 57) 61),(R u65 Z824 65)⟩,⟨(R u70 Z1093 70),Z2223,Z3488,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1481,Z2435,Z4090⟩,⟨(R Z628 u69 69),(R (R (R Z1744 u66 66) u106 106) u114 114),Z2807,(R Z628 u69 69)⟩,⟨Z913,(R u70 Z1951 70),(R u61 Z3227 61),Z913⟩,⟨(R u71 Z1150 71),Z2254,Z3663,(R u71 Z1150 71)⟩⟩,⟨⟨Z448,Z1541,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4131⟩,⟨Z682,Z1784,Z2835,Z682⟩,⟨Z952,Z2011,(R u126 Z3304 126),Z952⟩,⟨Z1194,(R Z2326 u125 125),Z3870,Z1194⟩⟩,⟨⟨Z519,Z1578,Z2692,Z519⟩,⟨Z755,Z1846,Z2869,Z755⟩,⟨Z1043,(R Z2061 u72 72),Z3380,Z1043⟩,⟨(R (R Z1347 u59 59) u155 155),(R u126 Z2369 126),Z4040,(R (R Z1347 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z161,Z1418,Z2415,Z4071⟩,⟨(R Z601 u5 5),(R u65 Z1670 65),(R u50 Z2765 50),(R Z601 u5 5)⟩,⟨(R u50 Z849 50),(R u6 Z1918 6),(R (R u61 Z3129 61) u62 62),(R u50 Z849 50)⟩,⟨(R u70 Z1102 70),(R u60 Z2229 60),Z3500,(R u70 Z1102 70)⟩⟩,⟨⟨Z368,Z1510,(R (R Z2458 u64 64) u176 176),Z4097⟩,⟨(R u6 Z647 6),Z1754,Z2812,(R u6 Z647 6)⟩,⟨Z926,(R u7 Z1967 7),Z3247,Z926⟩,⟨(R u71 Z1156 71),(R (R Z2272 u106 106) u124 124),Z3749,(R u71 Z1156 71)⟩⟩,⟨⟨Z481,Z1562,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4153⟩,⟨(R u7 Z704 7),(R Z1795 u67 67),Z2841,(R u7 Z704 7)⟩,⟨Z986,Z2025,Z3317,Z986⟩,⟨Z1207,(R u42 Z2330 42),Z4018,Z1207⟩⟩,⟨⟨Z527,Z1587,(R (R Z2699 u114 114) u124 124),Z527⟩,⟨Z777,Z1850,(R (R Z2883 u64 64) u184 184),Z777⟩,⟨(R Z1053 u69 69),(R (R (R u42 Z2143 42) u58 58) u170 170),Z3386,(R Z1053 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2384,(R (R Z4048 u26 26) u90 90),(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1457,Z2420,Z4077⟩,⟨Z612,Z1693,Z2782,Z612⟩,⟨Z872,(R u6 Z1925 6),(R u126 Z3198 126),Z872⟩,⟨(R u7 Z1116 7),(R u60 (R u42 Z2235 42) 60),Z3550,(R u7 Z1116 7)⟩⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u126 Z1522 126),Z2483,Z4105⟩,⟨(R u6 Z653 6),(R Z1769 u3 3),Z2817,(R u6 Z653 6)⟩,⟨Z933,(R u71 Z1993 71),(R (R Z3260 u123 123) u125 125),Z933⟩,⟨Z1174,(R u61 Z2279 61),Z3817,Z1174⟩⟩,⟨⟨Z493,Z1567,(R (R Z2641 u113 113) u123 123),Z4161⟩,⟨(R u71 Z726 71),(R (R Z1825 u52 52) u164 164),Z2846,(R u71 Z726 71)⟩,⟨Z1004,Z2038,Z3321,Z1004⟩,⟨(R Z1214 u72 72),(R u42 Z2340 42),Z4027,(R Z1214 u72 72)⟩⟩,⟨⟨Z558,(R (R Z1612 u64 64) u160 160),(R (R Z2723 u49 49) u181 181),Z558⟩,⟨(R Z786 u72 72),Z1880,Z2891,(R Z786 u72 72)⟩,⟨(R u6 Z1071 6),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3415,(R u6 Z1071 6)⟩,⟨Z1375,Z2389,(R (R Z4053 u26 26) u90 90),Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u60 Z1385 60),Z2406,(R (R Z4059 u26 26) u90 90)⟩,⟨Z569,Z1635,(R (R Z2748 u113 113) u125 125),Z569⟩,⟨(R u1 Z795 1),Z1889,Z2909,(R u1 Z795 1)⟩,⟨(R u70 Z1086 70),(R (R Z2220 u105 105) u123 123),Z3443,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1478 u125 125),Z2427,Z4085⟩,⟨Z622,(R u50 (R u42 Z1710 42) 50),(R u126 Z2794 126),Z622⟩,⟨Z905,(R u70 Z1944 70),Z3211,Z905⟩,⟨(R u71 Z1144 71),Z2241,Z3645,(R u71 Z1144 71)⟩⟩,⟨⟨(R u42 Z428 42),Z1538,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4126⟩,⟨(R u70 Z670 70),Z1778,Z2832,(R u70 Z670 70)⟩,⟨(R Z945 u67 67),(R u71 Z2002 71),(R u126 Z3294 126),(R Z945 u67 67)⟩,⟨(R Z1186 u8 8),Z2317,Z3866,(R Z1186 u8 8)⟩⟩,⟨⟨Z507,Z1573,Z2679,Z507⟩,⟨Z739,Z1837,Z2857,Z739⟩,⟨Z1037,Z2051,Z3375,Z1037⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z2359,Z4035,(R (R (R Z1344 u25 25) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1406,Z2412,Z4065⟩,⟨Z579,Z1639,Z2753,Z579⟩,⟨(R u65 Z830 65),(R Z1900 u69 69),(R u61 (R u57 Z3122 57) 61),(R u65 Z830 65)⟩,⟨(R u70 Z1097 70),(R u42 Z2224 42),Z3489,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1483,Z2439,Z4092⟩,⟨Z633,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2808,Z633⟩,⟨Z916,Z1952,(R (R (R Z3236 u59 59) u64 64) u191 191),Z916⟩,⟨(R u71 Z1152 71),Z2256,Z3670,(R u71 Z1152 71)⟩⟩,⟨⟨Z474,Z1543,Z2594,Z4141⟩,⟨Z686,Z1786,Z2836,Z686⟩,⟨(R (R Z973 u52 52) u148 148),Z2016,(R u126 Z3305 126),(R (R Z973 u52 52) u148 148)⟩,⟨Z1196,(R (R Z2327 u105 105) u125 125),Z3871,Z1196⟩⟩,⟨⟨(R Z521 u67 67),Z1579,(R (R Z2694 u114 114) u124 124),(R Z521 u67 67)⟩,⟨Z758,Z1847,Z2875,Z758⟩,⟨Z1045,(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),Z3382,Z1045⟩,⟨Z1356,(R u126 Z2371 126),Z4043,Z1356⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z1427 u90 90) u124 124),Z2416,Z4072⟩,⟨(R Z602 u5 5),(R u65 Z1673 65),(R u50 Z2766 50),(R Z602 u5 5)⟩,⟨(R u50 Z852 50),(R u6 Z1920 6),(R u126 (R u122 Z3195 122) 126),(R u50 Z852 50)⟩,⟨(R u70 Z1103 70),(R u60 Z2231 60),Z3505,(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z370 1),(R u126 Z1511 126),(R (R Z2460 u64 64) u176 176),Z4098⟩,⟨(R u6 Z648 6),Z1760,Z2813,(R u6 Z648 6)⟩,⟨Z928,(R u7 Z1977 7),Z3257,Z928⟩,⟨Z1163,(R (R Z2273 u106 106) u124 124),Z3756,Z1163⟩⟩,⟨⟨Z484,Z1563,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4154⟩,⟨(R u71 Z714 71),(R Z1798 u67 67),Z2843,(R u71 Z714 71)⟩,⟨Z998,Z2028,Z3318,Z998⟩,⟨(R Z1210 u72 72),Z2331,Z4019,(R Z1210 u72 72)⟩⟩,⟨⟨(R Z550 u140 140),Z1595,Z2700,(R Z550 u140 140)⟩,⟨Z778,Z1852,(R (R (R Z2884 u52 52) u64 64) u184 184),Z778⟩,⟨Z1057,Z2170,Z3388,Z1057⟩,⟨(R (R Z1372 u89 89) u123 123),Z2386,(R (R Z4049 u26 26) u90 90),(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1462,Z2421,Z4078⟩,⟨Z613,(R u42 Z1698 42),Z2783,Z613⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u70 Z1935 70),(R u126 Z3200 126),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u7 Z1127 7),(R u42 Z2236 42),Z3602,(R u7 Z1127 7)⟩⟩,⟨⟨(R u65 Z396 65),(R u126 Z1523 126),Z2484,Z4108⟩,⟨(R Z656 u142 142),Z1773,Z2819,(R Z656 u142 142)⟩,⟨Z935,(R u71 Z1994 71),(R Z3261 u125 125),Z935⟩,⟨Z1176,(R (R Z2298 u41 41) u173 173),Z3823,Z1176⟩⟩,⟨⟨(R Z495 u3 3),Z1569,(R (R Z2642 u113 113) u123 123),Z4164⟩,⟨(R u71 Z727 71),Z1828,Z2847,(R u71 Z727 71)⟩,⟨(R Z1025 u5 5),Z2042,Z3328,(R Z1025 u5 5)⟩,⟨Z1322,(R u42 Z2342 42),Z4031,Z1322⟩⟩,⟨⟨Z560,(R (R Z1613 u64 64) u160 160),Z2729,Z560⟩,⟨(R Z787 u72 72),Z1881,Z2896,(R Z787 u72 72)⟩,⟨(R u6 Z1073 6),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3417,(R u6 Z1073 6)⟩,⟨Z1380,Z2390,(R (R Z4054 u26 26) u90 90),Z1380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1392,Z2409,(R (R Z4062 u26 26) u90 90)⟩,⟨Z574,Z1636,(R Z2750 u125 125),Z574⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1890,(R u61 (R u57 Z3116 57) 61),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,⟨(R u70 Z1089 70),(R Z2221 u123 123),Z3446,(R u70 Z1089 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1479 u89 89) u125 125),Z2430,Z4086⟩,⟨Z625,(R (R Z1742 u66 66) u114 114),(R Z2802 u114 114),Z625⟩,⟨Z907,(R u70 Z1947 70),(R u61 Z3225 61),Z907⟩,⟨(R u71 Z1146 71),(R u60 Z2242 60),Z3649,(R u71 Z1146 71)⟩⟩,⟨⟨(R u42 Z434 42),Z1539,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4127⟩,⟨(R u70 Z673 70),Z1780,Z2833,(R u70 Z673 70)⟩,⟨(R Z947 u67 67),(R u71 Z2003 71),Z3298,(R Z947 u67 67)⟩,⟨Z1191,(R (R Z2323 u105 105) u125 125),Z3867,Z1191⟩⟩,⟨⟨Z510,Z1575,Z2680,Z510⟩,⟨Z745,Z1839,Z2859,Z745⟩,⟨Z1039,Z2054,Z3376,Z1039⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),(R u126 Z2363 126),Z4036,(R (R (R Z1345 u25 25) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1407,Z2413,Z4067⟩,⟨Z581,(R u1 Z1644 1),(R u50 Z2754 50),Z581⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1901 u69 69),(R u61 (R u57 Z3123 57) 61),(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1099 70),(R u60 (R u42 Z2226 42) 60),Z3491,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1506 u26 26) u62 62),Z2444,Z4094⟩,⟨(R u6 Z638 6),Z1746,Z2810,(R u6 Z638 6)⟩,⟨(R Z919 u3 3),Z1958,Z3245,(R Z919 u3 3)⟩,⟨(R u71 Z1153 71),Z2258,Z3696,(R u71 Z1153 71)⟩⟩,⟨⟨Z477,Z1544,Z2613,Z4142⟩,⟨(R u7 Z691 7),Z1789,Z2837,(R u7 Z691 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z2019,(R u126 Z3306 126),(R (R Z977 u52 52) u148 148)⟩,⟨Z1200,(R (R Z2328 u105 105) u125 125),(R (R Z4016 u26 26) u90 90),Z1200⟩⟩,⟨⟨(R Z522 u67 67),Z1581,(R (R Z2695 u114 114) u124 124),(R Z522 u67 67)⟩,⟨(R Z760 u8 8),Z1848,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z760 u8 8)⟩,⟨Z1048,(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),Z3384,Z1048⟩,⟨Z1365,Z2382,Z4044,Z1365⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1428,Z2418,Z4073⟩,⟨Z609,(R u65 Z1679 65),(R Z2777 u62 62),Z609⟩,⟨(R u50 Z858 50),(R u6 Z1921 6),(R u126 (R u122 Z3196 122) 126),(R u50 Z858 50)⟩,⟨Z1105,(R u60 Z2233 60),Z3519,Z1105⟩⟩,⟨⟨(R u1 Z373 1),(R u126 Z1516 126),(R (R Z2461 u64 64) u176 176),Z4101⟩,⟨(R u6 Z650 6),Z1763,Z2814,(R u6 Z650 6)⟩,⟨Z929,(R u7 Z1978 7),(R (R Z3258 u123 123) u125 125),Z929⟩,⟨Z1168,(R (R Z2275 u106 106) u124 124),Z3757,Z1168⟩⟩,⟨⟨Z487,Z1564,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4157⟩,⟨(R u71 Z721 71),Z1799,Z2844,(R u71 Z721 71)⟩,⟨Z1002,(R Z2033 u8 8),Z3319,Z1002⟩,⟨(R Z1212 u72 72),Z2333,Z4020,(R Z1212 u72 72)⟩⟩,⟨⟨(R Z552 u140 140),(R (R Z1609 u64 64) u160 160),(R u61 Z2714 61),(R Z552 u140 140)⟩,⟨Z781,(R Z1875 u5 5),(R (R (R Z2885 u52 52) u64 64) u184 184),Z781⟩,⟨(R u6 Z1060 6),Z2188,Z3390,(R u6 Z1060 6)⟩,⟨(R Z1373 u123 123),Z2387,(R (R Z4050 u26 26) u90 90),(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1468,Z2422,Z4080⟩,⟨Z616,(R u50 (R u42 Z1701 42) 50),(R u126 Z2787 126),Z616⟩,⟨Z898,(R u70 Z1938 70),(R u126 (R u122 Z3201 122) 126),Z898⟩,⟨(R u7 Z1129 7),(R u60 (R u42 Z2237 42) 60),Z3613,(R u7 Z1129 7)⟩⟩,⟨⟨(R u65 Z405 65),Z1534,Z2485,Z4109⟩,⟨(R u70 Z661 70),Z1774,Z2823,(R u70 Z661 70)⟩,⟨Z937,(R u71 Z1997 71),(R (R Z3263 u123 123) u125 125),Z937⟩,⟨Z1178,Z2304,Z3824,Z1178⟩⟩,⟨⟨(R Z496 u3 3),Z1570,(R (R Z2644 u113 113) u123 123),(R Z496 u3 3)⟩,⟨(R u71 Z729 71),Z1830,Z2849,(R u71 Z729 71)⟩,⟨Z1032,Z2045,Z3353,Z1032⟩,⟨Z1327,(R Z2353 u62 62),(R (R Z4032 u26 26) u90 90),Z1327⟩⟩,⟨⟨Z561,Z1623,Z2736,Z561⟩,⟨(R Z789 u72 72),Z1883,Z2902,(R Z789 u72 72)⟩,⟨(R u6 Z1074 6),Z2214,Z3422,(R u6 Z1074 6)⟩,⟨Z1381,Z2392,(R (R Z4055 u26 26) u90 90),Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u60 Z1393 60),Z2410,Z4063⟩,⟨Z577,Z1637,(R (R Z2751 u113 113) u125 125),Z577⟩,⟨(R u65 Z821 65),Z1892,(R u61 (R u57 Z3117 57) 61),(R u65 Z821 65)⟩,⟨(R u70 Z1091 70),(R (R Z2222 u105 105) u123 123),Z3472,(R u70 Z1091 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1480 u89 89) u125 125),Z2433,Z4089⟩,⟨(R Z627 u69 69),(R (R (R Z1743 u66 66) u106 106) u114 114),Z2806,(R Z627 u69 69)⟩,⟨Z911,(R u70 Z1949 70),(R u61 Z3226 61),Z911⟩,⟨(R u71 Z1148 71),(R u60 Z2243 60),Z3651,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1540,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4128⟩,⟨(R u70 Z679 70),Z1783,Z2834,(R u70 Z679 70)⟩,⟨Z951,(R u71 Z2004 71),Z3300,Z951⟩,⟨Z1193,(R (R Z2325 u105 105) u125 125),Z3868,Z1193⟩⟩,⟨⟨Z516,Z1576,Z2683,Z516⟩,⟨Z749,Z1842,Z2862,Z749⟩,⟨Z1041,(R Z2059 u72 72),Z3378,Z1041⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),(R u126 Z2365 126),Z4038,(R (R (R Z1346 u25 25) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z141,Z1409,Z2414,Z4069⟩,⟨Z586,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2757,Z586⟩,⟨Z845,Z1905,(R u61 (R u57 Z3124 57) 61),Z845⟩,⟨(R u70 Z1100 70),Z2228,Z3495,(R u70 Z1100 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1509,(R (R Z2456 u64 64) u176 176),Z4096⟩,⟨(R u6 Z644 6),Z1751,Z2811,(R u6 Z644 6)⟩,⟨(R Z921 u3 3),(R u7 Z1965 7),Z3246,(R Z921 u3 3)⟩,⟨(R u71 Z1155 71),Z2267,Z3743,(R u71 Z1155 71)⟩⟩,⟨⟨Z480,Z1561,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4143⟩,⟨(R u7 Z694 7),(R Z1794 u67 67),Z2840,(R u7 Z694 7)⟩,⟨Z984,Z2022,(R Z3315 u124 124),Z984⟩,⟨Z1202,Z2329,Z4017,Z1202⟩⟩,⟨⟨(R Z526 u67 67),Z1585,(R (R Z2697 u114 114) u124 124),(R Z526 u67 67)⟩,⟨Z772,Z1849,(R (R (R Z2881 u52 52) u64 64) u184 184),Z772⟩,⟨(R Z1051 u69 69),(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z3385,(R Z1051 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2383,Z4047,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1449 u25 25) u157 157),Z2419,Z4076⟩,⟨Z610,(R (R Z1687 u105 105) u113 113),(R u126 Z2781 126),Z610⟩,⟨(R (R Z866 u2 2) u26 26),(R u6 Z1923 6),(R u126 (R u122 Z3197 122) 126),(R (R Z866 u2 2) u26 26)⟩,⟨Z1110,(R u42 Z2234 42),Z3546,Z1110⟩⟩,⟨⟨(R u1 Z379 1),(R u126 Z1517 126),Z2482,Z4103⟩,⟨(R u6 Z651 6),(R Z1768 u3 3),Z2815,(R u6 Z651 6)⟩,⟨Z931,(R u71 Z1988 71),(R (R Z3259 u123 123) u125 125),Z931⟩,⟨Z1172,Z2276,Z3816,Z1172⟩⟩,⟨⟨Z490,Z1566,Z2639,Z4158⟩,⟨(R u71 Z723 71),(R (R Z1820 u52 52) u164 164),Z2845,(R u71 Z723 71)⟩,⟨Z1003,(R Z2034 u8 8),Z3320,Z1003⟩,⟨(R Z1213 u72 72),(R u42 Z2334 42),Z4022,(R Z1213 u72 72)⟩⟩,⟨⟨(R Z553 u140 140),(R (R Z1610 u64 64) u160 160),(R u61 Z2715 61),(R Z553 u140 140)⟩,⟨Z784,(R Z1876 u5 5),Z2890,Z784⟩,⟨(R u6 Z1069 6),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3412,(R u6 Z1069 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2388,(R (R Z4051 u26 26) u90 90),(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1476 u89 89) u125 125),Z2424,Z4082⟩,⟨Z618,(R u42 Z1704 42),(R u126 Z2788 126),Z618⟩,⟨Z900,(R u70 Z1940 70),(R u126 (R u122 Z3202 122) 126),Z900⟩,⟨(R u7 Z1130 7),(R u60 (R u42 Z2239 42) 60),Z3642,(R u7 Z1130 7)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1535,Z2486,Z4112⟩,⟨(R u70 Z667 70),Z1775,Z2824,(R u70 Z667 70)⟩,⟨Z939,(R u71 Z1999 71),(R u126 Z3292 126),Z939⟩,⟨Z1181,Z2306,Z3825,Z1181⟩⟩,⟨⟨Z504,Z1571,(R Z2645 u123 123),Z504⟩,⟨(R u71 Z730 71),Z1831,Z2850,(R u71 Z730 71)⟩,⟨Z1034,Z2048,Z3372,Z1034⟩,⟨Z1328,Z2357,Z4033,Z1328⟩⟩,⟨⟨Z562,Z1633,Z2742,Z562⟩,⟨(R Z790 u72 72),Z1884,Z2906,(R Z790 u72 72)⟩,⟨(R u6 Z1076 6),(R (R Z2217 u105 105) u123 123),Z3425,(R u6 Z1076 6)⟩,⟨(R u60 Z1382 60),Z2399,(R (R Z4057 u26 26) u90 90),(R u60 Z1382 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
