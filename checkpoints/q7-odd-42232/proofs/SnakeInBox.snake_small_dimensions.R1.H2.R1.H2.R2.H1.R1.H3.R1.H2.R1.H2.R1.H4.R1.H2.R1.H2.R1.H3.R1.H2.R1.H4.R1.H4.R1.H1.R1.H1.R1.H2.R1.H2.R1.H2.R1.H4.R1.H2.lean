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
private def s2172568 : Store4 := (node (node (node (node (node (lf 286739) (lf 1531963) (lf 140202699579599) (lf 286739)) (node (lf 7969822190145161560200) (lf 141300197630113) (lf 62129856929895) (lf 7969822190145161560200)) (node (lf 303139) (lf 120410416439491) (lf 69826438225983) (lf 303139)) (node (lf 4228243495) (lf 5973401673) (lf 3309935) (lf 4228243495))) (node (node (lf 1417373) (lf 106115557187741) (lf 9445746397716005126304) (lf 1417373)) (node (lf 6241361941) (lf 1459208065542299714) (lf 140203907735783) (lf 6241361941)) (node (lf 100617059377319) (lf 15906480331) (lf 141304358772929) (lf 100617059377319)) (node (lf 62126769446953) (lf 6241869851) (lf 126456051843126) (lf 62126769446953))) (node (node (lf 1220629) (lf 69823216672815) (lf 132506789404873) (lf 1220629)) (node (lf 10805829787) (lf 127007083520195) (lf 62129856946225) (lf 10805829787)) (node (lf 128104984289417) (lf 16040714439) (lf 3162383) (lf 128104984289417)) (node (lf 34638307581975) (lf 14832853197) (lf 128656283091016) (lf 34638307581975))) (node (node (lf 118209782161559) (lf 140200551866527) (lf 130857655943338) (lf 118209782161559)) (node (lf 10625756967207516225564) (lf 396360752573218824) (lf 1040475) (lf 10625756967207516225564)) (node (lf 837765199746654370) (lf 1080987069898670284) (lf 3277119) (lf 837765199746654370)) (node (lf 35737953558553) (lf 69825364418639) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 1597603) (lf 105015911211163) (lf 1843297) (lf 1597603)) (node (lf 102814874558611) (lf 9445602264933595480224) (lf 62129856897071) (lf 102814874558611)) (node (lf 95119098552483) (lf 981897982156300482) (lf 140203773386943) (lf 95119098552483)) (node (lf 11879702695) (lf 6510288921) (lf 92369177608216) (lf 11879702695))) (node (node (lf 647199) (lf 12953559213) (lf 1892455) (lf 647199)) (node (lf 12684861595) (lf 13691822274) (lf 131407411994831) (lf 12684861595)) (node (lf 127005875298467) (lf 8707854109071898132676) (lf 141303419248833) (lf 127005875298467)) (node (lf 132503030849709) (lf 122610245001371) (lf 1523770) (lf 132503030849709))) (node (node (lf 86321931657363) (lf 106115691405495) (lf 131957033582792) (lf 86321931657363)) (node (lf 12819095707) (lf 118211393151171) (lf 62129789829168) (lf 12819095707)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 3293455) (lf 8560118009301034123400)) (node (lf 105015777091735) (lf 1008927827197264028) (lf 1884262) (lf 105015777091735))) (node (node (lf 963857191877664914) (lf 9371810785588483047582) (lf 7584194637) (lf 963857191877664914)) (node (lf 123705863938201) (lf 128106595131529) (lf 745531) (lf 123705863938201)) (node (lf 3288703013) (lf 51682952798230) (lf 3195205) (lf 3288703013)) (node (lf 4362543145) (lf 140202833862875) (lf 4362543145) (lf 4362543145)))) (node (node (node (lf 145140367032329) (lf 103366643761306) (lf 53332555735073) (lf 145140367032329)) (node (lf 120407194820755) (lf 13356277955) (lf 61030076833839) (lf 120407194820755)) (node (lf 1368103) (lf 6241787981) (lf 1153061708313116862) (lf 1368103)) (node (lf 16040452267) (lf 123709622395033) (lf 100066832859176) (lf 16040452267))) (node (node (lf 1695919) (lf 35738356244535) (lf 6912786470) (lf 1695919)) (node (lf 14832378013) (lf 47834058006599) (lf 140203773452495) (lf 14832378013)) (node (lf 1384489) (lf 7449731143) (lf 3178761) (lf 1384489)) (node (lf 132503030833321) (lf 120960977551514) (lf 128655343566906) (lf 132503030833321))) (node (node (lf 47832447000599) (lf 106115691372703) (lf 1925227) (lf 47832447000599)) (node (lf 14966841503) (lf 963883583378350274) (lf 132507192074449) (lf 14966841503)) (node (lf 129204361732267) (lf 62128917192777) (lf 3277089) (lf 129204361732267)) (node (lf 104465954168982) (lf 69825498701915) (lf 128657222615126) (lf 104465954168982))) (node (node (lf 3246879176145877778452) (lf 292768064666533936) (lf 132507057873101) (lf 3246879176145877778452)) (node (lf 1008894837821505688) (lf 8560226109437932765320) (lf 17248919773) (lf 1008894837821505688)) (node (lf 7315365933) (lf 122060287959238) (lf 3162439) (lf 7315365933)) (node (lf 4362543145) (lf 123710025162911) (lf 4362543145) (lf 4362543145)))) (node (node (node (lf 368669) (lf 4362575917) (lf 436900846807679008) (lf 368669)) (node (lf 981871590655615122) (lf 1613893) (lf 132507192090855) (lf 981871590655615122)) (node (lf 10846928735012546469922) (lf 7315628109) (lf 17249067233) (lf 10846928735012546469922)) (node (lf 8781505959783715651750) (lf 123159866572952) (lf 128654135607336) (lf 8781505959783715651750))) (node (node (lf 10134659219) (lf 35738356211743) (lf 130857454854310) (lf 10134659219)) (node (lf 6375612447) (lf 56630687948871) (lf 8855513644349823500462) (lf 6375612447)) (node (lf 101716705222823) (lf 14966989007) (lf 3195149) (lf 101716705222823)) (node (lf 4026990628) (lf 53332555816989) (lf 126456722931776) (lf 4026990628))) (node (node (lf 100615582834835) (lf 105015911309487) (lf 130857723322570) (lf 100615582834835)) (node (lf 35736342732825) (lf 44535120453641) (lf 9445818464107210014896) (lf 35736342732825)) (node (lf 102816082649251) (lf 132505178579145) (lf 3178801) (lf 102816082649251)) (node (lf 4362543159) (lf 53332690001951) (lf 139653412798566) (lf 4362543159))) (node (node (lf 6789122479188201341064) (lf 292766964886405152) (lf 16175177933) (lf 6789122479188201341064)) (node (lf 11208532131) (lf 129206509478091) (lf 140753327849660) (lf 11208532131)) (node (lf 15906349229) (lf 122060220711062) (lf 3277149) (lf 15906349229)) (node (lf 101717107875993) (lf 140202699612375) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 141841429446674) (lf 279256166205571098) (lf 140202699579551) (lf 141841429446674)) (node (lf 1269787) (lf 7121298999747529801888) (lf 69826572574827) (lf 1269787)) (node (lf 3020234789) (lf 129206509461699) (lf 69826371108926) (lf 3020234789)) (node (lf 7449468967) (lf 5973401625) (lf 3252619) (lf 7449468967))) (node (node (lf 1679517) (lf 12953559227) (lf 884804) (lf 1679517)) (node (lf 6241624093) (lf 112713432342723) (lf 140203907735759) (lf 6241624093)) (node (lf 127005338443943) (lf 14027432133) (lf 17248952545) (lf 127005338443943)) (node (lf 11215908654132681343016) (lf 122610379350219) (lf 139650191573046) (lf 11215908654132681343016))) (node (node (lf 1946329107) (lf 69823216672799) (lf 132506789404841) (lf 1946329107)) (node (lf 10805829783) (lf 118211393167559) (lf 62129856716849) (lf 10805829783)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 3211535) (lf 6789194545579406164104)) (node (lf 34088619008038) (lf 14832853149) (lf 1753174) (lf 34088619008038))) (node (node (lf 118209782145171) (lf 140200551833775) (lf 1941613) (lf 118209782145171)) (node (lf 106113677910169) (lf 128106595147973) (lf 1040443) (lf 106113677910169)) (node (lf 1053937981860438178) (lf 1080987069898670280) (lf 3309887) (lf 1053937981860438178)) (node (lf 4362543159) (lf 69825364418591) (lf 4362543159) (lf 4362543159)))) (node (node (node (lf 13020446866) (lf 104466222637226) (lf 53332689952801) (lf 13020446866)) (node (lf 120407060603027) (lf 9445602264933327044768) (lf 69826572574799) (lf 120407060603027)) (node (lf 11275640994) (lf 1053955576194228418) (lf 140754603065566) (lf 11275640994)) (node (lf 12819243183) (lf 5973286937) (lf 100065759117336) (lf 12819243183))) (node (node (lf 148439304618014) (lf 12953559197) (lf 61029808136231) (lf 148439304618014)) (node (lf 14832345243) (lf 13691846853) (lf 131407411994799) (lf 14832345243)) (node (lf 127005875364007) (lf 1695823) (lf 1157564758318907584) (lf 127005875364007)) (node (lf 106114751783081) (lf 122060556427466) (lf 117660227125306) (lf 106114751783081))) (node (node (lf 10470203538) (lf 106115691405487) (lf 131957033582760) (lf 10470203538)) (node (lf 14966579355) (lf 127007486173379) (lf 62129789599792) (lf 14966579355)) (node (lf 8560118009301034107016) (lf 53331750395977) (lf 3227925) (lf 8560118009301034107016)) (node (lf 101717107859607) (lf 1826911) (lf 1917034) (lf 101717107859607))) (node (node (lf 963870386419851410) (lf 1581121) (lf 7584194605) (lf 963870386419851410)) (node (lf 123708011454621) (lf 128107668971721) (lf 2105581) (lf 123708011454621)) (node (lf 4094042157) (lf 48384350666774) (lf 3227973) (lf 4094042157)) (node (lf 4362543129) (lf 123710025195679) (lf 4362543129) (lf 4362543129)))) (node (node (node (lf 110512261243017) (lf 104466155389082) (lf 436900847076180048) (lf 110512261243017)) (node (lf 120409073901723) (lf 13624713411) (lf 69826438291535) (lf 120409073901723)) (node (lf 56628540153895) (lf 7315529805) (lf 1153061708313116862) (lf 56628540153895)) (node (lf 12819226791) (lf 123159866687688) (lf 102265856147496) (lf 12819226791))) (node (node (lf 13825851550) (lf 35738356244511) (lf 131407277777063) (lf 13825851550)) (node (lf 14832607389) (lf 56630151028807) (lf 140203773452463) (lf 14832607389)) (node (lf 26940786663461) (lf 7449862223) (lf 3211529) (lf 26940786663461)) (node (lf 132504104607917) (lf 122060489179290) (lf 131953878499386) (lf 132504104607917))) (node (node (lf 47832446984211) (lf 140200686117047) (lf 131407546245323) (lf 47832446984211)) (node (lf 1318945) (lf 1035941177416278210) (lf 132507192074417) (lf 1318945)) (node (lf 102815948431523) (lf 12396644407632502292552) (lf 3162407) (lf 102815948431523)) (node (lf 101167352037526) (lf 53332690034719) (lf 126458870415456) (lf 101167352037526))) (node (node (lf 3246879172297385738248) (lf 292768064666533920) (lf 132507057873069) (lf 3246879172297385738248)) (node (lf 1008911880453079196) (lf 8560262138234951729288) (lf 1941725) (lf 1008911880453079196)) (node (lf 11879686315) (lf 122060287959190) (lf 3227975) (lf 11879686315)) (node (lf 3825541145) (lf 140202833862863) (lf 3825541145) (lf 3825541145)))) (node (node (node (lf 630813) (lf 4362575901) (lf 436899747296051232) (lf 630813)) (node (lf 1286173) (lf 4899512387) (lf 140203907735787) (lf 1286173)) (node (lf 10847144907794660253730) (lf 14027432139) (lf 17249067201) (lf 10847144907794660253730)) (node (lf 1450033) (lf 1794139) (lf 139649252048936) (lf 1450033))) (node (node (lf 10403094675) (lf 69823350956087) (lf 127558852591782) (lf 10403094675)) (node (lf 4228112407) (lf 12027664488512367419458) (lf 9372026984762097385646) (lf 4228112407)) (node (lf 128104984289447) (lf 13893198023) (lf 3244301) (lf 128104984289447)) (node (lf 4026990612) (lf 1567303803656044572) (lf 139650862661696) (lf 4026990612))) (node (node (lf 118207768879251) (lf 105015911309471) (lf 130857723322538) (lf 118207768879251)) (node (lf 53328528777241) (lf 396360752573235268) (lf 9445818464107209818288) (lf 53328528777241)) (node (lf 129204361715875) (lf 132506252353741) (lf 3244337) (lf 129204361715875)) (node (lf 3825655833) (lf 69825498701903) (lf 131957099724906) (lf 3825655833))) (node (node (lf 7969714099905612644488) (lf 141300197728441) (lf 16175177901) (lf 7969714099905612644488)) (node (lf 11476983971) (lf 120410282221763) (lf 2089087) (lf 11476983971)) (node (lf 8707709976289488486564) (lf 1777753) (lf 3318163) (lf 8707709976289488486564)) (node (lf 106115288604825) (lf 122610245099679) (lf 106115288604825) (lf 106115288604825))))) (node (node (node (node (lf 1335443) (lf 105016045559963) (lf 8265145767599913156766) (lf 1335443)) (node (lf 102815008792731) (lf 9445602264933595545776) (lf 69826572574823) (lf 102815008792731)) (node (lf 335909) (lf 129207314800843) (lf 141304358887647) (lf 335909)) (node (lf 7449600047) (lf 6510288969) (lf 3187075) (lf 7449600047))) (node (node (lf 1679533) (lf 12685107373) (lf 884772) (lf 1679533)) (node (lf 10805813403) (lf 112163609419970) (lf 140203907735727) (lf 10805813403)) (node (lf 127005875314855) (lf 14832738501) (lf 17248952513) (lf 127005875314855)) (node (lf 11216124826914795126824) (lf 122610379350171) (lf 105565599039546) (lf 11216124826914795126824))) (node (node (lf 1946361877) (lf 96114251527134608856825886) (lf 128108608430249) (lf 1946361877)) (node (lf 14966595743) (lf 127007486189767) (lf 62129722499121) (lf 14966595743)) (node (lf 8560118009301034123428) (lf 8781650092566125297862) (lf 3244303) (lf 8560118009301034123428)) (node (lf 34088619008022) (lf 15101305037) (lf 1785946) (lf 34088619008022))) (node (node (lf 118209782210711) (lf 140200551833759) (lf 7584194667) (lf 118209782210711)) (node (lf 123705863954585) (lf 128107132035269) (lf 876635) (lf 123705863954585)) (node (lf 1053944578930204834) (lf 1761367) (lf 3350935) (lf 1053944578930204834)) (node (lf 3825655849) (lf 123710025195735) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 1122313) (lf 104466222637210) (lf 53332555800657) (lf 1122313)) (node (lf 120409073885339) (lf 1597507) (lf 69826572574767) (lf 120409073885339)) (node (lf 11544076450) (lf 1679437) (lf 140754603065534) (lf 11544076450)) (node (lf 11745452199) (lf 123709622509769) (lf 1245208) (lf 11745452199))) (node (node (lf 1433759) (lf 864795044787617948) (lf 7382818886) (lf 1433759)) (node (lf 10805813397) (lf 1630279) (lf 140203773485263) (lf 10805813397)) (node (lf 1035923583082487970) (lf 5436465223) (lf 3195139) (lf 1035923583082487970)) (node (lf 132504104607919) (lf 122060556427418) (lf 123157785346106) (lf 132504104607919))) (node (node (lf 1237015) (lf 106115691405471) (lf 128108541313192) (lf 1237015)) (node (lf 12819095703) (lf 127008023044291) (lf 62129655382064) (lf 12819095703)) (node (lf 1400875) (lf 62127843418185) (lf 3227927) (lf 1400875)) (node (lf 105015642742935) (lf 53332690034775) (lf 1966192) (lf 105015642742935))) (node (node (lf 18143619768329) (lf 35738356162593) (lf 13429734148749316948012) (lf 18143619768329)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 2105565) (lf 123708011454617)) (node (lf 7315267629) (lf 423386749323493398) (lf 3293509) (lf 7315267629)) (node (lf 532537) (lf 123710025162959) (lf 532537) (lf 532537)))) (node (node (node (lf 13423018121) (lf 1548349) (lf 436900847076180000) (lf 13423018121)) (node (lf 120409073868947) (lf 13624729795) (lf 69826438291503) (lf 120409073868947)) (node (lf 56628540137507) (lf 6241755205) (lf 140203706269886) (lf 56628540137507)) (node (lf 16040452263) (lf 123159866687640) (lf 105564391079976) (lf 16040452263))) (node (node (lf 1204243) (lf 69823350956091) (lf 128108608413863) (lf 1204243)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 9372026984762366017742) (lf 8117414157133615939732)) (node (lf 252227970163589156) (lf 4058707078566841499718) (lf 3227913) (lf 252227970163589156)) (node (lf 132504104607913) (lf 1810525) (lf 139650460008506) (lf 132504104607913))) (node (node (lf 47832447049751) (lf 140200686117039) (lf 130307900137643) (lf 47832447049751)) (node (lf 53328528793625) (lf 1035945575865442498) (lf 141303419347177) (lf 53328528793625)) (node (lf 129204227498147) (lf 114912858317001) (lf 3227943) (lf 129204227498147)) (node (lf 104465886920854) (lf 53332690001999) (lf 128658296356966) (lf 104465886920854))) (node (node (lf 3246879176145877778440) (lf 292768064666468384) (lf 15906726093) (lf 3246879176145877778440)) (node (lf 1008911880453079192) (lf 8560262142083443769480) (lf 1941693) (lf 1008911880453079192)) (node (lf 12684992683) (lf 118761685827734) (lf 3342673) (lf 12684992683)) (node (lf 106115288719529) (lf 140202833862815) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 630829) (lf 11658630518499585654812) (lf 9445746397716005191888) (lf 630829)) (node (lf 4093911069) (lf 5167947843) (lf 132507192090831) (lf 4093911069)) (node (lf 100616656707747) (lf 13758980293) (lf 141304358904033) (lf 100616656707747)) (node (lf 62126769446959) (lf 6376104027) (lf 105565330604086) (lf 62126769446959))) (node (node (lf 10403111059) (lf 69823350956079) (lf 1071984270166769830) (lf 10403111059)) (node (lf 6375858207) (lf 113812943986883) (lf 1974385) (lf 6375858207)) (node (lf 128105521160359) (lf 14966972619) (lf 3260685) (lf 128105521160359)) (node (lf 3758391316) (lf 123709890977997) (lf 1638472) (lf 3758391316))) (node (node (lf 100615985504407) (lf 140200551866551) (lf 1071986469458493610) (lf 100615985504407)) (node (lf 53330676293661) (lf 396356904081195016) (lf 9445818464106941382832) (lf 53330676293661)) (node (lf 129205167055019) (lf 132506252353737) (lf 3309873) (lf 129205167055019)) (node (lf 466999) (lf 69825498701855) (lf 139653681234026) (lf 466999))) (node (node (lf 7969822186296669536392) (lf 141300197728433) (lf 1080994218401956012) (lf 7969822186296669536392)) (node (lf 93469629776035) (lf 129206375243971) (lf 8523735103) (lf 93469629776035)) (node (lf 1433647) (lf 53332287348809) (lf 3342701) (lf 1433647)) (node (lf 105565532897448) (lf 140202699612367) (lf 105565532897448) (lf 105565532897448))))) (node (node (node (node (lf 1597587) (lf 103916399583387) (lf 9371954918370892693662) (lf 1597587)) (node (lf 120407194837147) (lf 9445602264933595545760) (lf 62129856897103) (lf 120407194837147)) (node (lf 368677) (lf 129207314768067) (lf 141304358756543) (lf 368677)) (node (lf 11879702699) (lf 53332287234073) (lf 3219847) (lf 11879702699))) (node (node (lf 13691617436) (lf 12685107357) (lf 557092) (lf 13691617436)) (node (lf 10537361557) (lf 13423386818) (lf 140203773485287) (lf 10537361557)) (node (lf 127005338427555) (lf 15906480325) (lf 17248821441) (lf 127005338427555)) (node (lf 97318524526761) (lf 121510733373595) (lf 109963645616186) (lf 97318524526761))) (node (node (lf 1243008891927830546) (lf 96114251522628260181950494) (lf 132506789159081) (lf 1243008891927830546)) (node (lf 10671579287) (lf 127008023060679) (lf 62129789829200) (lf 10671579287)) (node (lf 8560081976655523119240) (lf 1712209) (lf 3260687) (lf 8560081976655523119240)) (node (lf 30790016876566) (lf 15101304989) (lf 1835104) (lf 30790016876566))) (node (node (lf 819742003801809042) (lf 7084410014100092207262) (lf 62129722712141) (lf 819742003801809042)) (node (lf 106113677893785) (lf 128107668906181) (lf 876603) (lf 106113677893785)) (node (lf 1417261) (lf 51682952798278) (lf 3178821) (lf 1417261)) (node (lf 3825655833) (lf 123710025195727) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 145138219417609) (lf 855787295844155546) (lf 53332555800609) (lf 145138219417609)) (node (lf 102815008776339) (lf 4765294659) (lf 69826438324327) (lf 102815008776339)) (node (lf 11544101029) (lf 5436448837) (lf 140754602934462) (lf 11544101029)) (node (lf 12819226795) (lf 119311441666201) (lf 126454038577176) (lf 12819226795))) (node (node (lf 1695903) (lf 1564735) (lf 7382818854) (lf 1695903)) (node (lf 12684894365) (lf 47833655337027) (lf 140203773485231) (lf 12684894365)) (node (lf 1035927981531652258) (lf 6376005711) (lf 3219847) (lf 1035927981531652258)) (node (lf 106114751766697) (lf 999920078253801626) (lf 126456320278586) (lf 106114751766697))) (node (node (lf 30238650343447) (lf 140200686117051) (lf 131957033337000) (lf 30238650343447)) (node (lf 14966579351) (lf 127008023109831) (lf 141303419363561) (lf 14966579351)) (node (lf 102816082665643) (lf 62128917192781) (lf 3277079) (lf 102816082665643)) (node (lf 104465954168998) (lf 53332690034767) (lf 2080894) (lf 104465954168998))) (node (node (lf 18143619751945) (lf 35738221944865) (lf 16175177963) (lf 18143619751945)) (node (lf 864779649745649816) (lf 7969930299079227113608) (lf 2105533) (lf 864779649745649816)) (node (lf 4094009381) (lf 122609976533143) (lf 3342661) (lf 4094009381)) (node (lf 466985) (lf 140202833862871) (lf 466985) (lf 466985)))) (node (node (node (lf 13423149193) (lf 4362575931) (lf 436900847076114464) (lf 13423149193)) (node (lf 837756402579759250) (lf 111063963566275) (lf 110621361574202983892762670) (lf 837756402579759250)) (node (lf 56628540203047) (lf 7315497029) (lf 17249067249) (lf 56628540203047)) (node (lf 16040583343) (lf 119311374549144) (lf 1376296) (lf 16040583343))) (node (node (lf 1543675923) (lf 35738356211759) (lf 130857454854342) (lf 1543675923)) (node (lf 1302559) (lf 56630687883331) (lf 9372026984762366017710) (lf 1302559)) (node (lf 128104447402149) (lf 14027448523) (lf 3178765) (lf 128104447402149)) (node (lf 1080961229026328744) (lf 53332555817037) (lf 1572928) (lf 1080961229026328744))) (node (node (lf 10256777031044749778962) (lf 140200686117023) (lf 131407411765419) (lf 10256777031044749778962)) (node (lf 53330676293663) (lf 1646665) (lf 141303419314353) (lf 53330676293663)) (node (lf 129205167038635) (lf 123709085573321) (lf 3309863) (lf 129205167038635)) (node (lf 1515577) (lf 69825498701911) (lf 131956831289446) (lf 1515577))) (node (node (lf 119309428007061) (lf 292768064398032928) (lf 15906726061) (lf 119309428007061)) (node (lf 2617548835) (lf 120410416455883) (lf 1810621) (lf 2617548835)) (node (lf 15906218155) (lf 999917878962077846) (lf 3195229) (lf 15906218155)) (node (lf 106115288719513) (lf 122610245099727) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 147339658756124) (lf 106115557187757) (lf 9445746397716005191840) (lf 147339658756124)) (node (lf 4093878293) (lf 5167980613) (lf 132507192090799) (lf 4093878293)) (node (lf 127004935774371) (lf 14832738507) (lf 141304358904001) (lf 127004935774371)) (node (lf 62126769446957) (lf 6241869899) (lf 1490998) (lf 62126769446957))) (node (node (lf 84672462880915) (lf 69823350956063) (lf 130857387475110) (lf 84672462880915)) (node (lf 3468267126628559306774) (lf 118210990497987) (lf 62129856946257) (lf 3468267126628559306774)) (node (lf 128105521225897) (lf 16040714443) (lf 3326221) (lf 128105521225897)) (node (lf 1499191) (lf 15101305051) (lf 126457259802696) (lf 1499191))) (node (node (lf 118208171548823) (lf 140200551866543) (lf 129758144315562) (lf 118208171548823)) (node (lf 53330676293657) (lf 396360752573235208) (lf 1040491) (lf 53330676293657)) (node (lf 129205167022243) (lf 1008921229322191048) (lf 3277117) (lf 129205167022243)) (node (lf 35737953558569) (lf 69825364451415) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 7969822190145161576584) (lf 141300197728417) (lf 1957999) (lf 7969822190145161576584)) (node (lf 1351717) (lf 129207314784459) (lf 8523604031) (lf 1351717)) (node (lf 3288719399) (lf 6510288983) (lf 3285391) (lf 3288719399)) (node (lf 105565532782744) (lf 140202699612319) (lf 105565532782744) (lf 105565532782744))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177e2e1837f0b8d 0x16760ee81ed0b39 0xaa2f0c29308b1 0x161c2a145e38a86) (w 0x1796001802b0a5a 0x143a2f3c115022e 0xc0414b45e989da 0x17b616383708bd7)) (q (w 0xc142f7c3fd0755 0x11dc23a80268be3 0x17d62c285368be7 0x10ba2fbc30708bd) (w 0x65401945f98902 0x7c29785388bf7 0xca29cc5430a5f 0x17f62578543895a))) (q (q (w 0x9a2ffc4af08b5 0x116c23081790642 0x180611385f282f3 0x9a301c25f0425) (w 0xad421646058782 0xffc1fe80328c0f 0x1426284820c8c13 0x182e1bd83710bbd)) (q (w 0x712306c1130385 0x2541d6460f80a2 0x184e055820c8c23 0x185613084030a29) (w 0x179e02a80530bcd 0x142a30bc4650845 0x186e25186198a2e 0xca30ec299084d)))) (q (q (q (w 0x83a30fc26104be 0xcfc1d54621829e 0x1896089842e8c47 0x189e183815f0015) (w 0xc04013814f0065 0x18a6046809305f6 0x56401382f70065 0x24c314800b02a6)) (q (w 0x15ca314c08d012a 0xb1c21d45738b06 0x18b62c185548c57 0xde2317c2b30859) (w 0x8a4013463187f2 0x18d61fd83788c67 0x18de1fb83050765 0x83231cc3070761))) (q (q (w 0x1004019463b8446 0x18fe06882688c7b 0x9a320c2c706ed 0xe341b9464388f6) (w 0x191e0c980328c8b 0x142a324c2c7086d 0x1936200864b8962 0x742327c1250871)) (q (w 0x121421746518492 0x195615a84308ca7 0x190a32bc4850859 0xf6c281447988f2) (w 0x196604a82128c87 0x106232dc3510831 0x158232ec2770986 0x70a2b0c5470afe))))) (q (q (q (q (w 0x44421f465f8222 0x198e0ca81488cc3 0x19960fd80ed00fd 0x144a129c2530a1d) (w 0x1812289c255094a 0xc9415446058786 0x19a61e380268ccf 0xaa2319c22b0c65)) (q (w 0x19b6149866b863a 0x7a15ac2b506cd 0x111421b45378a6e 0x7b410b81b88cdf) (w 0x19ce088842e8ce3 0x9da33ac0df0831 0x71233bc0d70472 0x71a33cc23900aa))) (q (q (w 0x17d42a9467b80a2 0x79c0e345f5803e 0x14e629c802a8cfb 0x6ea296c5870a59) (w 0x114038467f8436 0x8c40e2407181b2 0xb72340c05101b3 0x108a14dc29b055e)) (q (w 0x11fc21742af853e 0x1a0e1a884cc85bb 0x10b2342c30b0765 0x684264468788fe) (w 0x1a2e02883688d13 0x109a346c1050379 0xab41b3468f820a 0x1a4e030807e8d23)))) (q (q (q (w 0x104a34ac1050371 0x414212469786a2 0x1a6e23f850c8d33 0x1432343c2ad0d0d) (w 0xf2c345469d84ba 0x1a8623284248d3f 0x1a1600380950d09 0xaa129c51b04a5)) (q (w 0x179c0e146a38a8a 0xdf434b46a5838a 0x145c250850a8d2f 0x1aa601e820c8d4f) (w 0x752355c1dd0389 0x8640dc46ad84ba 0xa4c18541038206 0x1ac62c285408d5f))) (q (q (w 0x1742359c4e70b51 0x100c28746b589ce 0x143235bc0330c3e 0x74235cc4a504be) (w 0x8b235dc25100ba 0xd9a116c023004a 0xf1433446bd865a 0x8c010847c878b)) (q (w 0x4a609481d488fb 0x15642b8c5850ae1 0x146c2db46698576 0xa0c11081788d7f) (w 0x5e20c4c189031a 0x1b06109820b0152 0x2c11080890419 0x1b0e17c8303004e)))))) (q (q (q (q (q (w 0x4942e48673039d 0xda2339c1f5039e 0xd7426e46c587ae 0x1b142e344dd8a52) (w 0x6d4026844709ba 0x4942e484850b9a 0x19440e7867308fe 0x19542de44dd83ea)) (q (w 0x4942e4811109ba 0xda226ec1f5039e 0xb7428a45298796 0x194402685290cab) (w 0x73c09285c90222 0x137626e85cf03ea 0x143c1a180cf0065 0x100432a45298a1a))) (q (q (w 0x19ce18182968cab 0xc0c363c46f08b1 0x121424785cd0b96 0x19401981250b92) (w 0x1944031800b0242 0x10bc0fa81cf023a 0x48401986550b9e 0x4942e4865100ca)) (q (w 0xb740fa81cf0222 0x73c09285c90222 0xb7626e85c303ea 0xb242e383ed06e1) (w 0x1634019800b0712 0xdec030806500c6 0x1956110804a89bb 0xd5c17a813b0506)))) (q (q (q (w 0x2c0408033057a 0x16400986bb01da 0xe041c185bd0b1a 0xdec26e85c30bbe) (w 0x474090865105ba 0x171202cc1f5039e 0xa1215ec3f709c2 0x14942e642dd8446)) (q (w 0x1634009866486af 0x170c1bd85df0706 0x3b41c8807e89bb 0x29407846658026) (w 0x4440a146bb8182 0x1452365c19b0d93 0x3fc36546cd87f2 0x1b2e21284c9085e))) (q (q (w 0x1714367c4e50b95 0x143c20183f90bfa 0x170c28d86d18a1a 0xd0c36184588da7) (w 0x55c156803306e2 0x172c32b815f02ba 0x13ac10586cb08ca 0x170c1c7805f0446)) (q (w 0x1b4c2e784850026 0x181431383aa8dab 0x13842e585c502ae 0x1874179462789be) (w 0x3fc07c800b057e 0x6d4223814b0292 0x4c02d86d50b9a 0x83a30ec5c3071e))))) (q (q (q (q (w 0x19c1fd80c70c4e 0x16435484e10b8a 0x170c30e85cf0446 0xc9c27c461d8da6) (w 0xd5417782a30cce 0x39c01980270586 0xa1414381ab035e 0xa8e009838f0446)) (q (w 0xc9e30e85c300be 0xa1c35480c300cd 0x187419386278446 0x6d42e6432780b2) (w 0x1b4e01d820c8c3b 0x160c265855b0345 0xa84177856b068e 0x3fc2138299051e))) (q (q (w 0x44408b82ad0286 0x11a423586530cae 0x121416b81310d96 0x9ac2e6851b0b9e) (w 0x1fc14080590b3e 0x82a1a3c38f0026 0x52c07c812f031a 0x9fc1a384470292)) (q (w 0x1fc02c84290502 0x38c151838f0026 0x170c1c7801300fe 0x1aec14140f9864e) (w 0xd0c019412f841a 0xa8e0af820a84ff 0xcc1a3c3fb0b89 0xde415ec2bd09c2)))) (q (q (q (w 0x18f428a455b8356 0x149c097456b8c2a 0xab42ad812f8446 0x146c2e783570cae) (w 0xc9e07c83270b86 0xa14145822101e1 0x100c1f786b70356 0x156e286850f0686)) (q (w 0xf1431ec6bb0419 0x6bc264846309f2 0x88c14282870336 0x6d416e46cb890a) (w 0x173c36586d58b9a 0x170c07c83270ab6 0xac2b0824481f3 0xc9e2438489048b))) (q (q (w 0x4c35b81ab0cc5 0x1434287855b0802 0x17c19c80328ab7 0xbd4091837506e2) (w 0xb1c1c780130292 0x17240978561888a 0xdc2097c5c301f2 0x17c17a80330672)) (q (w 0x71a331c38f0026 0x31c10646d78222 0x198c354c6a900ce 0x172422282c700b2) (w 0x9f40d585c301f2 0x14142b546d9825e 0x15ac15e85ce8ad7 0x6ac36c856b86f2))))))) (q (q (q (q (q (q (w 0x3e42e482c7025e 0x48c019412f8b86 0x4341b8814507da 0x19c0788005071a) (w 0x1584110821f0186 0xb1c22282850516 0x6ac33186268187 0x111402c82c70186)) (q (w 0x170c09780f90b92 0x88406280f08187 0xaf2086c2850516 0xe3c1c6810d0356) (w 0x173c061837506f2 0xb1c222812f0ab6 0x30e2e180f90b92 0x3e60e3804d0ad5))) (q (q (w 0xd942e385df0d89 0x30c097c527021b 0x146c2e74145809a 0x156a0a2c1450ab7) (w 0xe432a4561825e 0x1440f380748ad7 0x189e00680130b1a 0xae415b85e7025d)) (q (w 0x146c2e786570ca6 0x111c2e684450b92 0x195602c859f0186 0x137c2e584a9086d) (w 0x38e0718033058a 0x38c2c680510cf9 0x44432985c90246 0x52428d85cf06ae)))) (q (q (q (w 0xa0c06984dd0c4e 0x1642cf80c306ca 0x5261118655028a 0x121432981c10a05) (w 0x146c2e783d7025e 0x4ba0e0c0590b3e 0x1a4421d412f80a2 0x173c1eb81c10b92)) (q (w 0x1b4c00541c18a36 0x181404986388cc7 0x12a427080330b8a 0x47c33182c1086e) (w 0x70408886530b92 0x146c2e784df0b96 0x4c33280790b8e 0x9f414081af0356))) (q (q (w 0xd9426e81b50b9a 0x30c0a281490caa 0x516028856080f3 0x167c06180790b1a) (w 0x3ec105407980b2 0x70606982828293 0xee01d80a70095 0x70c02a8327085d)) (q (w 0x17242e681c70ca6 0x50c22284470222 0x7740dc80ff0296 0x9ac1008285042a) (w 0x1e402c859f0186 0x15ac14340a78026 0x4341c880ed0102 0x30c02685290b9e))))) (q (q (q (q (w 0xda20a5c0790026 0x10b41a482b70bce 0x11fc1e584cb085e 0x43213ec50d0a1e) (w 0x195c15c82b70bce 0x171c13e85cf0ca6 0x132423285ca84fb 0xa06286847f094e)) (q (w 0x173c0718223050d 0x9f42e484450502 0x17340a5866509ba 0x29c0cd81b50356) (w 0x1642cf80c306ca 0x3403a40a780f2 0x189c07f86c8801b 0x76c1c181b9038e))) (q (q (w 0xa14145821501a6 0x29c2c6805100f2 0x38e02c859f0186 0x143428783f504fd) (w 0x167c13e86cb0b9e 0x52e2c6838300b2 0x76e23f86d70871 0x118c11183c509f1)) (q (w 0x4340ed827d8992 0x172422282810b9e 0x6bc2e681e70296 0x38c0cd81b50356) (w 0x30c053858d00a2 0x1e603c80590b3e 0x1afa053c5870ad1 0xd2433440c384d6)))) (q (q (q (w 0x131c083828f0346 0x38e21284230992 0x172c086c15d0415 0x1aa41bc414b88ca) (w 0xab4071814b057a 0x194c32b8485022e 0x149c2e380c30b9e 0xb5c13581310b86)) (q (w 0x1642cf827b03f6 0x173422285c900f2 0x13fc1b440c3888e 0x1440e2851b0b9e) (w 0x7ec2c680c30706 0x1e40eb80590b3e 0x121432485c88187 0x18a41d6414b88fe))) (q (q (w 0x55c15e86050756 0x11942e5820b02ba 0x195a0edc4e10b8a 0x48c21d40e381c6) (w 0x5f407185c9058e 0x170c0a582d70262 0x194c08b80e28503 0x3e4088843a81c7)) (q (w 0xa0407185c9058e 0x52c29385c703b6 0x9ac098851b0b9e 0x1642cf827b05ae) (w 0x170c061807903ae 0x7ec2c6814506ae 0x30e03c80590b3e 0x143a07cc6d10b85)))))) (q (q (q (q (q (w 0x15ec2b641458d3e 0xa0631e82888297 0x512001c52d0005 0x136207cc0f90706) (w 0x17340da844708de 0x11fc24784850b96 0x1724163866e857b 0x3e42e7847f057a)) (q (w 0x1e40fd858d0186 0xdc215ec0590b3e 0x1384160c5c507ca 0x195c247c2ad064f) (w 0x170c0ed80e289b3 0x163407c85cf0b8e 0xe3426c40e384d6 0x3e42e7822301c6))) (q (q (w 0x1e40fd858d0186 0x4c402c859f05ae 0x10b2071c5c3057a 0x88c140838d091e) (w 0x6d42c680f90b9e 0x7ec06180e30b9a 0xaf402c859f00f2 0x4e421d40e38b86)) (q (w 0xa041c68326857b 0x172422282c7057a 0x173c11185c301c6 0x7ec2c680c301f2) (w 0x38e03c80590b3e 0x1cc03a804501c1 0x16142a885310022 0xac2a385410afe)))) (q (q (q (w 0x90c34583d707c2 0x1441c181c50482 0x75c07c85cf01c6 0x30c098826b05ae) (w 0x7ec2c680590b3e 0x181c2e4404580f2 0x1e6047800a80e7 0xd9a047c20d02be)) (q (w 0x18a436040c387be 0xed42e283ab075a 0x106420d83cb07a2 0x38e03c820c81c3) (w 0xb34105808f0065 0x6ac09d843f059e 0xd4407080d30506 0x11fc02285bd070a))) (q (q (w 0x12142e484830b96 0x3e614a82d0811f 0x11640af86c3087e 0x4ec26684630416) (w 0x34c141819b035e 0x23c2e183d70832 0x121424185c90b96 0xe141a8822308fe)) (q (w 0x170a047c0450b7a 0x34c20c83d703b6 0x131c265819b0506 0x171c1c28351011e) (w 0x146c2e782230a4e 0xca047c0450b7a 0x34c0a4818901c6 0x38421c82cf059a))))) (q (q (q (q (w 0x120c2e485cb086e 0x131a0c4c47f090a 0xd440c481db83b6 0x88c29385c7070a) (w 0x173c04780450b7a 0x1b0c07c41898a36 0x82c22c815f086e 0x66c0d784cd08c6)) (q (w 0x88c20c80d30506 0x23c2e3835107ae 0x16f40c485c30702 0x12142e4847f008a) (w 0x146c2e784830b96 0x66c0e0408f8a4e 0xf5c11184cb0832 0xe042e785c706a2))) (q (q (w 0x6242e1808f0a4e 0x23e02285bd0a36 0xdb406a82b10489 0xf5412240f98832) (w 0x46a07cc0f907b2 0x1bc0e381bd0202 0x10fc15682df00da 0x17240eb8131027a)) (q (w 0x71c03682de80df 0x10e421b8111055a 0x15142c1855500de 0x172c07080d50056) (w 0x121424584830b92 0xd440eb847f091a 0xe2c2e3835103b6 0x1642cf827b0a4e)))) (q (q (q (w 0x16f404781fb0b1a 0x170a036c55b008a 0x16342ad806d025e 0x1642cf808f03f6) (w 0x6140c181c280db 0x23e21581c280df 0x1442036c06d06ad 0x132c20c847f0796)) (q (w 0x34c2e6838506a2 0xa14143819b036a 0x1b402285bd0446 0x4be1f7850e81ab) (w 0x3fc02886d70285 0x3b40dc858d002a 0x3b6142828b042a 0x6bc30e869b04f9))) (q (q (w 0x4bc2e180ed0336 0x1140ee80d50b8e 0x35603680590b3e 0x132c0cd82230501) (w 0x1ada076c40906a2 0x50e28786b90802 0x1d41e582d906d9 0x60e14480d30a1e)) (q (w 0x3fc0a3844300e5 0x3e40c182150372 0x7140e381810222 0x6d40a185c300a2) (w 0x9ac10080ed0b9a 0x75c036869b002a 0x16341c580590b3e 0x16f42e780d503f6)))))))) (q (q (q (q (q (q (q (w 0x5142e14015808a 0xe2c00a85c7025e 0x16f406a81fb0b1a 0x1b402c859f008a) (w 0x34c07040158b9e 0x18141e440518516 0x13e414380b1063e 0x133423184590446)) (q (w 0x172c028819b035e 0x54036847f0906 0x16f41c283510812 0x66c16e4051808a) (w 0x1b41a880510996 0xaa028c0450b7a 0x14436a40598d62 0x1b416e405180da))) (q (q (w 0x13e407585f280e7 0x6bc11183c5050e 0x1b424185cb00e6 0x2c602885c7002a) (w 0x1cc0cd81af04f9 0x1442e3806d0162 0xf12028c06d0daa 0x17cc22d84f902ae)) (q (w 0x88c144828101d6 0x4fc09c843880e7 0x120c2e485cb00e6 0x54036847f090a) (w 0x82a039c05103f6 0x13e41e280b182ae 0x118c26440d58be6 0xf1c14484f90336)))) (q (q (q (w 0x137c2e580d501d6 0x1cc11180ed0b8e 0x1440fd801500da 0x9a022c0450b7a) (w 0x172a039c47108e6 0x3ac06a80e189be 0x6d411182890502 0x1440fd80450b9a)) (q (w 0x83200ac01500da 0x29414340458196 0x1b622a83b080a3 0xf5c02683790b85) (w 0x140c0e282ad0796 0x35624281dd0cae 0x3ae18284a908b1 0x9242cf822f01a9))) (q (q (w 0x173400a824f0b9e 0xefc1d540d58b92 0xf2c2e585c5060a 0x8bc28184df09c2) (w 0x1214125824d0066 0x5412785cf0b9a 0x35606a85c70b92 0x1274237830508b1)) (q (w 0x137c27085cb0b8a 0x173c125824d0066 0x35606a8015049e 0x17cc10483c30761) (w 0x12a4182845908c2 0x137c27085cb0b8a 0x173c125824d0066 0x5606a8015049e))))) (q (q (q (q (w 0x9ca06ac2cf087d 0x1aba076c0df03d6 0x147c28940f9863a 0x4e62408606825f) (w 0x7a038c1eb00e1 0x14ec00f41438a7a 0x7e29f801e828b 0xaa0a3c5470055)) (q (w 0x16142a9402b8a92 0x6162c385768307 0x152a0c4c5830a69 0x160c2a641af8b06) (w 0x50e2bf8142836b 0xaa0a3c57f028d 0x159400f402b8af6 0x706124863a803f))) (q (q (w 0x76e11881df0c19 0x77e22c817708c1 0x11620f5c1e90d29 0xd8a120c4cf09aa) (w 0x77c0b042438672 0x77e018833d08c2 0x116a122c07308b1 0x10fa039c15f00e6)) (q (w 0x7942c44127824e 0x7cc2c541e583ce 0x14e20f2c1e50b22 0x1b020f3c34f0692) (w 0x100c01941f382be 0x85c0f5427b8802 0x7b40f7859483d7 0xa060da86a284fb)))) (q (q (q (w 0x132a141c1af0289 0x1840e8428b8342 0xedc1a58412857b 0xb76030837285b3) (w 0xc9e236801f0af9 0xce6234834f098d 0x9ca1a5c4e30b9d 0x116a1abc21701ae)) (q (w 0xa0402b436382aa 0xca140c1c500de 0x85c076436d859e 0xe2e163843e8707) (w 0xd9a1dbc4410c91 0xdc1b443318662 0xa0e1418046878f 0xf262e484850b99))) (q (q (w 0x10521e8c12b087d 0xec2188c4190622 0x119c26343e18196 0x6bc02343ef869a) (w 0x6be1f083aa808f 0xa9614882e30549 0xf8622c84f10755 0x1052215c03700ad)) (q (w 0x131a221c0dd0142 0xeca22ac34f062e 0x2e420d40838106 0x6240a240b98826) (w 0x11b61c685ec88cf 0x15d2241c44f086d 0x1a821a9c353003e 0x6040e3448f820a)))))) (q (q (q (q (q (w 0x31c03344d9838a 0x1004258851489bb 0x2cc18f80268a27 0x82a294c3ad0766) (w 0x8e402c452d84ba 0x84a26cc1c509b2 0xd9a298c20d02ea 0x13942ee45358796)) (q (w 0xadc15c85e48a77 0x14fe08384248a7b 0x99a2a0c0c501e5 0x129c28645458192) (w 0x4d60d081348a8f 0x106a2a4c3f30c35 0x12641db454b81b6 0x153611d81c2876f))) (q (q (w 0x106a2a8c15d08b5 0x1bc264455386a2 0x9b420d406f833a 0xe3c1b945558996) (w 0x158628c850a8ab7 0x27613b809d04e1 0xd5a2b2c48b0c85 0x146c28742338466)) (q (w 0x15a6111820a86af 0x95c29083f50a1d 0xecc22b82128ad7 0x146c285456d8126) (w 0x15de02a83688aeb 0x157a2bdc2b90859 0x143210ec21d0286 0x76433c455f8322)))) (q (q (q (w 0x15fe0ae86028afb 0x7122c1c18d08b5 0x119c007458583b2 0x161e0ae821288cf) (w 0x162610d80dd04e5 0x9e405085530349 0x6600c821b0376 0x6e42a9c16904e1)) (q (w 0x131413c458b8432 0x16560bf82708b23 0x6e22f2c5f50231 0x6042ca45e781ee) (w 0x16560c9812c8303 0x19422f6c25d0a29 0x143a2fac1f700c2 0x1452267c515099e))) (q (q (w 0x1162301c4ad07fa 0x189e1d5861d8686 0x18a6182849d08b1 0x143a31cc3cd06d1) (w 0xf7c1b4463b8a2e 0x4b40ca858287bf 0x160e03281d4832b 0x143231ec0c700d1)) (q (w 0x12ac2a846438a2e 0x192608081bc8aa3 0xf8e1f1823f0a05 0x6e2329c4a7087d) (w 0x2a404b465583ba 0x19960cf85388cc7 0x1432334c1d90385 0x146c259867984aa))))) (q (q (q (q (w 0x1a2e12b850e8cfb 0x262348c1230871 0x57c22f4695814a 0x74c2ca81d08d37) (w 0x1fc01c806a8b2b 0x2541d840398102 0x1aa604a82108d3f 0x10fc21b813d089d)) (q (w 0x1abe18383aa827b 0x131a307c23b0c1d 0xcc2197c32f0666 0x78430743318666) (w 0x183e07d82128667 0xda2332c19d0cc9 0x3dc21240bb8176 0x1ac614a82d281ef))) (q (q (w 0x69235bc46b0a6d 0x86c193416b82d6 0xc4c20d41a5862e 0x1a42ca43278632) (w 0x52e0a5855c80d3 0x8720e9c12503a5 0x1194263421d862e 0x99a2cac351062f)) (q (w 0x4740e746bf8a36 0x1b0e0af845a823b 0x25a362c37f0c71 0x9740e746c9800e) (w 0x1b460ec81b88d97 0x137231ec03d0c79 0xcec35844dd807a 0x77e1a181de8d63)))) (q (q (q (w 0x12da081c1e90205 0xdca0f4c4b50062 0xc8c15444b580ca 0x12e2179c2f305ea) (w 0x12bc28642f5832e 0x1b4e256850a896f 0x57436046d58802 0x2b4009807c8daf)) (q (w 0x73a07ac0f301ea 0xc6c1b046d98242 0x63c230431b866e 0xf404b43378a2a) (w 0xeac05580968db7 0x4142c946dd8766 0xc2e18f830a8b27 0x142a0d4c1a909b5))) (q (q (w 0x4c1ca46df8946 0x14dc03780588dc3 0xd3414f82da80df 0x1b8e1a484c6869b) (w 0xeb2372c08d0421 0x1b6a373c0d10192 0x12cc28a46db818e 0x1bae03181d48dd3)) (q (w 0x58a315c4450c55 0xc22181c0090606 0x582184c33b052a 0x78c35246ed831e) (w 0x582377c2310d4b 0x58622f84590322 0xad2378c23b0a05 0x344022437d86fa))))))) (q (q (q (q (q (q (w 0xeac05586da808b 0xcfc379c3b30c62 0xde41c780668deb 0x17cc22d46f786e2) (w 0x1a4e0fc86928df3 0x6e2162c2c50879 0x1bee083842502e2 0x8340ab808d004d)) (q (w 0x127401946fd8416 0x1bfe22c845f0322 0x1c0624e849f0065 0x73a0b7c16f0aa5) (w 0x89401345538492 0x87c0134703844e 0x56c019421f8442 0x2c611280b082b7))) (q (q (w 0xeac04682ff004d 0x13540bd4221875a 0x12cc01944d589ae 0x98c0e744d78962) (w 0x12a401947058256 0x62c26d47078956 0x1c2e166843e8e13 0x946032825103a9)) (q (w 0xb3c12c825b0065 0x160e13285828e1b 0x1bac26b870b0015 0x49431545838b06) (w 0x111425882c48c57 0x1bae1328032858b 0x4840ea470b84c6 0x1c3e25286428243)))) (q (q (q (w 0x49a0e6c1cd087d 0x4ac0ea858306de 0x1140ba816286df 0xbc22c1c0cb0426) (w 0x113c21e42f18cda 0x91e2b182468e23 0x119e06e80df08cd 0x14520d0c1a10d05)) (q (w 0xdfc1b34563894e 0x89c0134713879a 0xeac17b82a88e2b 0x165a17bc00907fa) (w 0x3842e74717891e 0xbdc336869b0e33 0x1a6e26f85d485ef 0x109a347c68f0b35))) (q (q (w 0xa6407e871b81fe 0x166608285988e3b 0xaa401180970761 0xbc33680050012) (w 0xe0c2c742f785ee 0x163e2e985af0b72 0x1f403f80ad0095 0x34406483ae80fb)) (q (w 0x65c0c7845a80ff 0x81610283b0815b 0x3f238fc2610065 0x64c38e415982b2) (w 0xbdc3738033031e 0xb8c14882a685ef 0xb9419182aa85c7 0x2a436482a88e3b))))) (q (q (q (q (w 0x95428384f9045a 0x139c2ee422d805a 0x137c2d845dd8b6a 0x17762ee85b189c6) (w 0x19b41d883ab045a 0x1b2629284da845b 0x19b403f85ef0065 0x13e2116c22d0bba)) (q (w 0x2540054205840a 0x19b4391c3b10e43 0x1a3e070868e8e4b 0xeac10285070e31) (w 0xd7a102c22d0cda 0xca116c2e50646 0xc413342e587ee 0x1ec0e480808647))) (q (q (w 0x7261c085bc8103 0xe06019833d0d3d 0xeaa393c19708b1 0x1fc393803303be) (w 0x1fe10282f70cda 0x19b422f82090761 0x25a03fc07f040a 0x5ea102c0ab0192)) (q (w 0x62c27b82f78e36 0x18141fe8033031e 0x6cc364471b81a2 0xecc38d85dc8d93) (w 0x19b43338007040a 0xeca38dc07f0532 0x32601780c901f2 0x1c22102c2050765)))) (q (q (q (w 0x1c1024709832e 0x1ca603f866d0cce 0x199c00481df0065 0x1ca41d1872701a2) (w 0x16a20efc71b00fe 0xc1c102471b8696 0xc1425d4205800e 0x2b40ab845b08be)) (q (w 0x1cae333807e8e53 0xdc2396c3f906e1 0xdda172c25b05ca 0xb9413480cd01a2) (w 0x32606880c885cb 0xcc1fe84a30689 0xca1bbc25f04c2 0x5ec38484d3068a))) (q (q (w 0x62c17b44d389aa 0x7fc034418b831e 0x96c079804b0102 0xb941348009000e) (w 0x12e11283770316 0x42c1d9820909a5 0x92c36480330686 0x2414c80c90096)) (q (w 0x1c7439582910526 0x111c22082e905ce 0xf0c1df83250556 0x77c03f8605044a) (w 0x1a60ab845e8097 0x77c03f86050096 0x172a025c72b0526 0xa6403fc5cd0c2e)))))) (q (q (q (q (q (w 0x9fa025c04b0103 0x178410483b301a2 0x12c149845f015a 0x1822025c1df0e56) (w 0x177402584cf0e1e 0x9c1b1800a8193 0x116a085c0870122 0x126c321415b82b6)) (q (w 0x19b40d786fe8317 0xa9a064c6670192 0xcfc07c41df888e 0x10fa134c5150756) (w 0x116a13fc4b30246 0x42a0a8c4af02a2 0x16ca085c02d0976 0x544013429189c6))) (q (q (w 0x11640c8845e82a3 0x326064808085cb 0x582173c2310b6d 0x941d88097000a) (w 0x199c154866d0046 0xbfc15440c98192 0x32401781af01f2 0x49c00540c98cce)) (q (w 0xb9c2cf41618066 0xa240fd86ba85cf 0x22c00541fb850a 0x171c1be85bc85d3) (w 0x14217bc5c90b86 0x22c0a840518152 0x5b426341518066 0xff407c416d8996)))) (q (q (q (w 0xeaa07cc3ad0762 0xeb21b1c30507ce 0x42e1b183eb0216 0x189a1b1c3050c39) (w 0x8c42d04377860a 0xb9425d42318b72 0x564019437d88b2 0x4de09b819882b3)) (q (w 0x2c0ac843302c1 0xeac087871907fa 0x94222869f035e 0xaa4153866d05c6) (w 0x19ac1d540258192 0x56639280c8821f 0x57c01980930425 0x94075855102b2))) (q (q (w 0x9a2012c0c90096 0x1c3c01940eb8096 0x24c02580eb07fa 0x3ae04080c901f2) (w 0x77c07582990d1d 0x81c22f40eb8102 0xea410640f98762 0xaa418e824082b3)) (q (w 0x1c0a0b0c0eb09f2 0x3ac07cc0f9063a 0x43a0b0c1610192 0x56602580c902b2) (w 0xdf422c850509f1 0x3ac087837702b2 0x32407c802502c2 0xb94019402581d6))))) (q (q (q (q (w 0x5ea064c1af06ee 0x113a075c14f026e 0x111c34740f984fe 0x1c62087c2990556) (w 0x4de01282930192 0x1fa0acc1050b2d 0x4dc1fe80330e1e 0x3240d7804b0532)) (q (w 0x163209bc0250526 0x171a0b0c59f0cf6 0xeaa0d7c5bd070a 0x960128293026e) (w 0xa1209bc1ad0511 0xca0c3c20b030e 0x920d6c3f707f6 0x55c30241df8cce))) (q (q (w 0xb9401983ff0e36 0x941d185f706c6 0x14c42ee41df83be 0xcc25281a8840f) (w 0xff41ff8517045a 0x6a601283bf0c0a 0x77c1d2804b040d 0x6a60d480250c0a)) (q (w 0x202103c2250c41 0x83a040c1a903be 0xc9415541a9843e 0x165c089859e83bf) (w 0x171c1a885bc8227 0x1814034810e841f 0x43e3368025064a 0xd1401981a701d5)))) (q (q (q (w 0x24c087844b03d2 0xa94025822500d2 0x2041d986050e3a 0x1c6c3368025064a) (w 0x94040804b0bd2 0x1a4220807e81d7 0xc9414c866d0556 0x1c6c012860501d6)) (q (w 0xcc04983b2804b 0x158c267807e821f 0x2040258299004a 0xc04019402581d6) (w 0x1fe12581368097 0x206056849f0dad 0x107a075c0ad0219 0x832086c42105d6))) (q (q (w 0xdf209bc5310a52 0xc1c14b84590682 0x8b61fe86de83d3 0x167a045c08b0759) (w 0x138c2d441dd83ba 0x9a62b782a08483 0x9fe06080a501dd 0x106a149c22309f1)) (q (w 0xbfc19442a581ba 0xbfc31980ee854f 0xe441d683ab0182 0x13e4086841d015e) (w 0x11bc1df852306ba 0x3be3028220815f 0x11c417f83bd0651 0x8860ab8026821b))))))))) (q (q (q (q (q (q (q (q (w 0x432154c3190845 0x1812086c471004a 0xc3c21142ab8162 0x37c1c483270836) (w 0x1bf4058871485c7 0xd641e0832885cb 0x10b2175c46f05fe 0x6942134301865a)) (q (w 0x1a640f881b90206 0x924306859e8207 0x16dc31986fd045e 0x16a40ac810303de) (w 0xbac22884bd09c6 0x11342cb846f004a 0x15ea081c5c901c2 0x20408741a58926))) (q (q (w 0xb82040c3070c52 0x5540bd410f801e 0x1a1c12241558212 0x56a14bc307052e) (w 0xb863148033093e 0x2a086c35b0219 0x6c40ab81550d52 0x11bc04080ef044a)) (q (w 0xc661e580818482 0x9c610b81ed04e1 0x40a18cc3190205 0x1a412040818102) (w 0xc7623786050746 0x434192c70309f1 0x1aa21a2c46f0a46 0x2c1c0815d0e06)))) (q (q (q (w 0x1c8a1acc459060e 0x8e01182ff052e 0x8c1ac849f0359 0xd1417b83fb05c2) (w 0x90418e846f004a 0x40c04085c9088e 0xe5a011c0e10632 0x108420e803301ca)) (q (w 0xb4c268849f06f2 0x1abc057862908b6 0x841d686db02ea 0x20623d84f9044a) (w 0x9c27c80a90759 0x13e2054c10d08de 0x82a057c47b0452 0x63c10640e5829e))) (q (q (w 0x436372808d0207 0x173a040c0810151 0x7ec10640238046 0x3f2054c2230496) (w 0xd84177414f82be 0xf0439482e4835b 0x8c120860508ee 0x8a6075803283f7)) (q (w 0x1b6046806d0dc9 0x90214bc35506f9 0x1c0c12042ef802a 0x42c1bb822885ef) (w 0x42e17b824103d2 0x42c29582f709f1 0xbfc14b82a68217 0x940fd82ef0216))))) (q (q (q (q (w 0x42e01184490896 0x3820f4c3890b8d 0x11dc070410b8216 0xcb41a941fb8c0a) (w 0x131c32b8107061e 0x8a624284250846 0xa44036c60100d9 0x8c08581fb0be6)) (q (w 0x7c14782688523 0x108c22a8657020e 0xa442428229084a 0x42c23185f30136) (w 0x384011844905ae 0x138c03685ae803f 0x7c08581fb0be6 0x7e2e7801f0d36))) (q (q (w 0x60c02c857d0231 0x12fc05c85e28047 0x5fc264406d8912 0x2a05cc489085e) (w 0xfe4285410b80b6 0x984116803282ff 0x7ee39380328307 0xe8c27c817502f1)) (q (w 0x142c28683ff03f6 0x126c0108517045a 0x18141924179803e 0x9400f851705d6) (w 0x1bb20fdc179089a 0x62c22d86e705c2 0x126c0bc81fb0c0a 0x97c0c14179803e)))) (q (q (q (w 0x7ee00f818b0a2e 0x322114c517003d 0xefc04040c9860e 0x136a040c01f07d2) (w 0x18141e081b106be 0x116c0ba86ec8363 0xffc17081b109f2 0x204116850b0a1a)) (q (w 0x111c00f849b0452 0x25a040c1fb02f2 0x7cc005417585d2 0x11bc040417984be) (w 0x6c6131850c8103 0x16a40fdc4e70b95 0x170c30385bc84d3 0x20413442918b92))) (q (q (w 0xa5e25280328103 0x16bc2d582b50b4d 0x142a153c5cb09ce 0x133c130822d052e) (w 0x8b600f82290102 0xa5c35c81830a19 0x8b41ff83fd0102 0x16aa040c01f0452)) (q (w 0x95c019418389ce 0x8b612f870e8453 0x44e08981c30b3d 0x55214bc31f0765) (w 0x3f608480fd0276 0x1bd2084c2c30e59 0xc54154413b8682 0x5440ad817482ab)))))) (q (q (q (q (q (w 0x1abc2f886e705fe 0x13b427583e1075a 0x54600f850b0a2a 0x53422b80830405) (w 0x19c40cd80ff02f6 0x16a42db8271042e 0x13cc27b850f045e 0x20e00f860509da)) (q (w 0x24401380fd0015 0x13bc2874091810e 0x115c01986e70122 0x1abc1d582ff08a6) (w 0x12bc2568083075a 0x143a041c01f02a2 0x20c28d80918452 0x7c0a884ad095e))) (q (q (w 0x145200fc0810896 0xbc191408184c6 0x7e00f82688107 0xeac19f82f50a1d) (w 0x3f62b083bf0a32 0xbd20a6c25706ad 0x546285850f0276 0x5d62d784e70ba9)) (q (w 0x14520bdc1e10d01 0x5ec2cf40838106 0x7862e185b70b1a 0x175c2ea85950b7d) (w 0x45c21742038ba6 0x140a154c49104e3 0x178a15ac23d092a 0x60421742e1890e)))) (q (q (q (w 0x30434a41818912 0xba601883028183 0x2ba175c3e90ac1 0x4ac1b640af8a4a) (w 0x81610286ae85df 0x16220bcc4af02f1 0xfe437942f583da 0xc0e016858285ef)) (q (w 0x61a18cc4b306dd 0x6ac05441878496 0x6606e80188153 0x118405683210611) (w 0x191c21f8033031e 0x151c326850b0806 0xc0a0d5c4a702fe 0x98c18c430381a2))) (q (q (w 0xc66235853e8613 0x12da18ec4af03f5 0x12bc36b431f84aa 0xadc150432184be) (w 0xc8e303842d0672 0xc8c15c80230acd 0x1172011c42d085e 0xc1c23042098412)) (q (w 0x5e6257815d02f2 0x5e60bc80950afd 0x321a0c23b0d49 0xa94297400d81be) (w 0x140c13684ca854b 0xd5606b8418868b 0x10521a2c3450831 0x98428740db81b6))))) (q (q (q (q (w 0xd6e15b842c86b3 0xd761a886650995 0xd7e11b819d04ed 0x79a1b0c53102c5) (w 0x1a642cd43638432 0xdbe26e83b286db 0xeb21bbc2590db1 0x16da185c3b30616)) (q (w 0x1ac41b7437d8b0a 0x8421b7c37106e6 0x93c28741038206 0x39607280268703) (w 0x10da17dc2fb0651 0x10da1c4c33f0676 0xeaa1c8c43b0bf6 0x12e018802f0096))) (q (q (w 0x4da165c2cb0bd5 0xa5c34241378126 0x1c0c0a98210852f 0x54e1d783c10c0a) (w 0x25604a82970c21 0xa5e0ab847308b5 0x84a0b0c1610b85 0x5cc0b1436186c2)) (q (w 0xec079807a872f 0x97c374403b811a 0xb44259812681e7 0xd82093c0090066) (w 0xe8e0498261005a 0xe421dec3070db9 0xe421c4c389052a 0xff432543fb85a2)))) (q (q (q (w 0x107631e81d48807 0xfea041c4b10105 0xca1fdc3fd07fe 0x12cc34842cb8596) (w 0x25c01081648843 0xa5421a83b10332 0x3e41c84433800e 0xe4606b866481f3)) (q (w 0x10d62e886070b81 0xeb416980c70c61 0x434072443b8d5e 0x436222869081cb) (w 0xc3e18a830f0825 0x14f2090c2630241 0x98428a43158202 0x97c275850c8883))) (q (q (w 0x39638180e4888f 0xfc02683690b85 0x16742ef81bb0082 0x1634107867486d3) (w 0xddc0fc85cd0b6e 0x1c442ef85c706d2 0x16f409c85c886d3 0x112209cc5c30b9a)) (q (w 0x634081821506d2 0xea4168800b0426 0x94072832905f6 0xfe41fe83cb088e) (w 0x1122072c25f0486 0xff41fc80e5024e 0x9f40b040e587fe 0xec4035803b02c3))))))) (q (q (q (q (q (q (w 0x10e41c481110256 0x108400b83930016 0xfe41ff812701ca 0x63421e403b87fa) (w 0xec003865905a2 0x39412f83fd07f2 0xfe409c85ca8077 0x18141d2820681cb)) (q (w 0x63401d80e4831b 0x4e421a403b84be 0xec23f84b30406 0x7842d4403b87f2) (w 0x4fc0a087050072 0x59201cc44f0726 0x150401c819902ee 0x113c09184b308fa))) (q (q (w 0x9c052803881cb 0xa5417d81a70762 0x9421f82d10866 0x90c227812301ca) (w 0xffc09384b30076 0x582012c3fd07f2 0x1c03581fd00fa 0x10e41fd81110256)) (q (w 0x5c1ff84b30726 0x13e200bc3f90842 0xec404b866308fa 0x3e41688295000e) (w 0x141c1fe83f907fe 0x5e01d8017004a 0x104c012c20f0b99 0x5c1da85df0b8e)))) (q (q (q (w 0xec15383f90796 0x5e1fc85df0796 0x172c247810d0b2d 0x5e2e680170966) (w 0xe62ed84e70b65 0x185c24081010045 0x172423286990d42 0x8e2e385c30b6e)) (q (w 0x5f401dc5cd0b96 0x16b200bc3f9002e 0x67c2f2406b89ce 0x16a40f5859680fb) (w 0x8b400b40978b6e 0x29633e801784d2 0x5a4099814b0345 0x185c26485f90646))) (q (q (w 0x39624084650d42 0x171c2e585cd0b92 0x82a086c26b01f3 0x146c12a82230abe) (w 0x2940be810c8247 0x5c12a870f002e 0x5c0918182814b 0x5e1fc80a50ba2)) (q (w 0xfe4052c5350b85 0x19a2091c3f90bbe 0xf44088859f05ce 0x49e2db84af0ca6) (w 0x16a409382ad0245 0xd9a091c01702f2 0x45402980550a7a 0xb9c0f181c3038a))))) (q (q (q (q (w 0xc5208ac5b70b3e 0x19c40dd8233078e 0x16dc05281ed042e 0xfe42e181790b52) (w 0x171c2e483cb02fa 0x5c1fc81230bbe 0x170c08a85a8814b 0x48e28d831e822b)) (q (w 0x5e3048017014a 0x118c232845b0b95 0xab432981fa814b 0x139c24b412786ce) (w 0x160407b811b0d12 0x1a8c01581c30c5a 0x29409383d907aa 0x17342db859f03c6))) (q (q (w 0x5f427d85c70b52 0x12cc07984290bbe 0x64c117867d0d4e 0x5c3748263031e) (w 0x13c404540a586ca 0xd9401d408b8df2 0x129428b85108077 0xee135803a824f)) (q (w 0x97c093817902fa 0x3e4095c0a5002e 0x5c0bc825f024e 0x20207cc0a502fa) (w 0xd940be8115063a 0x5c2e4826b0b52 0x3e405283650bbe 0x48c387810c81f3)))) (q (q (q (w 0x5f407c85b704aa 0xc6c17840f9814a 0x16f40098337021b 0x3c146829b05aa) (w 0x76c0bd86ef0226 0x167c0f082e703c6 0xc401d84af0102 0x6242e483650bbe)) (q (w 0xf540be83d90d46 0x7c13585c701f2 0x29409585a9002e 0x2061ad86ee801f) (w 0x3c07cc4a50c31 0x3942e6400f802e 0x954091870f0b96 0x171c2e4800f0b6e))) (q (q (w 0x1452007c0a502fa 0xfbc1ae40a5802e 0x45612f83568227 0x62091c3d90aed) (w 0xacc02c81130ab2 0x18940e285bd0472 0x5f4016859f0dee 0xab41b8837b03da)) (q (w 0x9e200cc481085a 0x4c42f3830d00fa 0x85438180df00e2 0x1b2c296858d03fe) (w 0xdec00c81bf00c2 0xab43188371009a 0x17ec0c8842d085e 0x1b340f68481012a)))))) (q (q (q (q (q (w 0x17242e585b70b9a 0xb401885c70b86 0x97c0bc800f02fa 0x5c07980f9022a) (w 0x6615f86f6801f 0x9a203ec6b50b55 0xef40054095801e 0x22c05640f3805a)) (q (w 0x12bc28a850b031e 0x43437082ec8117 0x3ca086c66d0636 0x13ac0ad408b8116) (w 0x22c016803101e7 0x3c04a84af0a16 0x1c00c400f802e 0x172c1078316800f))) (q (q (w 0x4dc25880328033 0xb600b8515001e 0x1a0c14f857d0cc9 0xcac232861705ea) (w 0x16dc2e6859f0b7a 0x171c2e180330b96 0x12c0ef82ca8063 0x22e27683aa8097)) (q (w 0x2c08f843f0676 0xc2025c50b0096 0xb4130822f001e 0xb12018c0170d4e) (w 0x1a840ac86690222 0x172c2db85cd0b3e 0x5bc21240958066 0x98404a80308227)))) (q (q (q (w 0x5c353802d045e 0xdac2e1402d801e 0x64222810d055a 0x1740ff85cd0bbe) (w 0x4a40a986cb009a 0x24c109836101f6 0x97423f84b10066 0x1a9c007802d0bda)) (q (w 0x8a2016c269002e 0xb428d850f0c96 0x9c2016c00f002e 0x16dc2cf803b0902) (w 0x170c01684bd0b92 0x45c11b81c28063 0xc601885ca8077 0x1acc31d861b0c3d))) (q (q (w 0xca04ac0170b9a 0xc404a410d8c36 0x119405c40318b96 0x172c01685c90046) (w 0x25637585148047 0x186c37540b98972 0x18ea08ac5cd0c76 0x5c00780b90dd6)) (q (w 0x2e430d85cc8173 0x8c0188017005a 0xc628d83808047 0x1ac2cf82a901c9) (w 0xc413581750b96 0xb400b802304a6 0x5c011803100fa 0x143c12b810c805b))))) (q (q (q (q (w 0x146c018802d0072 0x8e00780170046 0x17bc1d984f10411 0x14542858033060a) (w 0xb600b800f0882 0x12b430f856d0065 0xb60078017005a 0x3bc278815708b9)) (q (w 0x8a018c3050bde 0x24c1d7402d805a 0xb94019860505fe 0x142a01cc6030162) (w 0xe2018c4ad0062 0x132a01cc03304c2 0x13b4373406b8816 0x99c05cc50b00fb))) (q (q (w 0x5c2ba800f005a 0x5342db40a5814a 0x172421682b90102 0x11fc2d4859f0066) (w 0x5c016800f094e 0x158a040c023014a 0x3c04a40a58dd6 0x13b43574095802e)) (q (w 0x3417940e58a1e 0x1740eb83950b1a 0x3940ea81cf009a 0xa44088842d055a) (w 0x17242db8265085e 0x7c12985c70066 0x294016809508fe 0x8c00b800f0102)))) (q (q (q (w 0x1632006c5c30bbe 0x7e2e385b70706 0x5c18283e10a15 0x36011800d095a) (w 0xc2a011c48904e1 0xcc04983a30012 0x26134800f002e 0xcc2b1807d0355)) (q (w 0x5c007800d0012 0x17621685c8805b 0x3c01984ed0875 0x2400680170a1e) (w 0x10b42d7407d805a 0x10b4118858e8103 0x17c2ad40818102 0xab403e8081012b))) (q (q (w 0xd5c00780390066 0x5c00686cd08fe 0x7a03ec02d0012 0x18d402f85a905ce) (w 0x3c01c803300fa 0x2400b800d06ae 0x18c4156805c803f 0x3c019801f00ca)) (q (w 0x34366847f005a 0x3c01980b9003f 0x11fc040405d802e 0xab4132825700ba) (w 0x33431882d3012a 0xe400f8205005a 0x3400780330012 0x7a42c64009802e)))))))) (q (q (q (q (q (q (q (w 0xe3c0258482803f 0x12c430d802f00b6 0xb616783710c62 0x184201cc37d0b3d) (w 0x20c016806709da 0x100c28d802f001e 0x5c00482cf0c62 0x12c431881cd001a)) (q (w 0x240068513059e 0x17342408018805b 0x22a00cc5cb0b92 0x62025c50f067e) (w 0x5c004861b005a 0x641c781088033 0xdba00cc009001a 0xcfc0bf405b8732))) (q (q (w 0x137430883b309da 0x16c16186310dee 0xbc00680170032 0x1b3200cc02d0012) (w 0x6409d81510d7e 0x5c30d802f001e 0x660168009001a 0x2412e804b0bd9)) (q (w 0x6613480170032 0xb7c1a6813108cd 0x942de80970836 0x6bc2e381150b6e) (w 0x151415682c302ce 0x15d417b83b50c0a 0x18dc2f886030062 0x3c00c84ad060a)))) (q (q (q (w 0x2400680170c36 0x3625281b08013 0x3f2007c5190011 0xfa417580f90966) (w 0x65c28740178012 0x6600483e905d6 0x143c016c3bf0dcd 0xbaa017c00907d2)) (q (w 0x241f483bf0c46 0x3c01780170066 0xcbc35e84c6802f 0xcc0168008805f) (w 0x241f480190a1e 0xfa400786d3001e 0x101c004c0170012 0x5e067800f880a))) (q (q (w 0x36a00cc28f0575 0x11a435b402d8772 0x12e1c686408063 0x19dc1af836304f1) (w 0x840ab86f880b7 0x27c0b8821c80bb 0x6e42128427037a 0x37c1c3841a80cf)) (q (w 0x2061bf841480fb 0x18434980c501e9 0xa0a041c01305ba 0x432481b9013e) (w 0x5cc0db40018202 0xdcc16383988117 0x934019409786f2 0x2e627485a8814b))))) (q (q (q (q (w 0x1f2062c15f0421 0x13942ed407d86a2 0x33e12c8586819b 0x117a06ac4a901a9) (w 0x14ba06dc45b067e 0x131a072c003053a 0xca077c4870602 0xd0c00740f587ea)) (q (w 0x3d61f980f481f3 0x3f625e8025098d 0x13e2084c0d1001d 0x344285410d8a4e) (w 0x3d431d40d18a1a 0xfc00541158e1e 0x45400686ea807f 0x100436f41158a92))) (q (q (w 0x47e06e8418822f 0x322093c4e90b65 0x58c06084750556 0x194408e803d0016) (w 0x1440458173004e 0x88c0c38285050e 0xf612485690382 0xdc2028c15d0331)) (q (w 0x1404c408b84f6 0xd601a800a800b 0x2a024c0490015 0x224005406380c6) (w 0x22624c82448017 0x39204cc3850cb5 0x30621284230202 0x20e0fc838f0105)))) (q (q (q (w 0x99a017c331005d 0x11bc0c580ad01a2 0xc2064c1150936 0xd74266848d00b2) (w 0xd52068c3510cca 0xcf408440e587ba 0x12fc152806c8203 0x1840e9406d890e)) (q (w 0xfc4019410983f2 0x3d4285411587da 0x4ae28e86b9023b 0x143a099c3f10969) (w 0x97c07a41378e3e 0xb8209cc50d0a16 0x3d409b413b8912 0x4fe222864e826f))) (q (q (w 0x5061a483cf0825 0x15ac380831f0239 0x142c12a80f4823b 0x15ac2a1414b8a1a) (w 0x148418f85210296 0x53603287068297 0x4da005c00b004d 0x147409586b90946)) (q (w 0x23e04785028257 0x1e404282fd004d 0x170a09bc15f02ae 0x3413d41518392) (w 0x142c056827a801b 0x4bc01941538a1a 0x58627485b4825f 0x45e28f8117025d)))))) (q (q (q (q (q (w 0xfa03dc10b00f5 0x18cc086412f8396 0x1a8c3168118821b 0x143408084588233) (w 0x59624585e28203 0x19ca0b3c1ef0d19 0x9740f941698592 0x5c604e835282df)) (q (w 0x7120b9c30904f5 0xf340404175806e 0x9e4051805a8103 0x13c26c405b8822) (w 0x51401b8046809f 0x6ec2c586ab01da 0x183c0ea403783c6 0xac12340478606))) (q (q (w 0x5de0ae8032828b 0x3e400b80cb008d 0x1c2a00bc25d0946 0xeea023c63b0c36) (w 0x70a0a1c1430af2 0x14c29e417981ee 0x29612580a480a7 0xcc17c82e90015)) (q (w 0x2e0ae8157026e 0x14b42f6815d04f5 0x147c3458116826f 0x9ec2528678822f) (w 0x42a08bc51f022e 0x32c2844007800e 0xe04065c50d01f2 0x5ee111851b049e)))) (q (q (q (w 0x88c12780cb0c75 0x197c06a40cb8a4a 0x5f618782a081ab 0x1dc097807905dd) (w 0x1c3415e81d50252 0x18416e8379059a 0x1e624386e280ef 0x14da094c3210065)) (q (w 0x4be209811f02aa 0x59c0dc809f0061 0x19fa04fc1050d32 0xc4420a85370142) (w 0x6ec27f84428143 0x14e2082c21b0b12 0x76413c835f0432 0x3741c841678cca))) (q (q (w 0x2600485c482ff 0x47201fc049007d 0x4ac064411d8a3a 0x402064c11d0a3a) (w 0x32424d861902a6 0x6ba064c46f0a2e 0xfa041c01f0106 0xecc2e2403f8216)) (q (w 0x42e0f685b68203 0x2a08ec3ab0b89 0x4ac065400b82be 0x20e04185de8197) (w 0x14a059c0b30c25 0xbfc2e2405380aa 0x4ae18385c480ab 0x17120a9c3f70b89))))) (q (q (q (q (w 0xefc2e2415f860a 0x62e1f285c48307 0x17120c6c3e70b89 0xf042e2418f87d6) (w 0x24e04985c48323 0x1712046c08d0b89 0xe9c2e24087810e 0x6661e185c48327)) (q (w 0x17120d1c7210b89 0xec42e241a7875a 0x161cd80048357 0x132a065c1170195) (w 0x5fa08bc4c90626 0x6c61a8841905b2 0xf4c1e783b90a71 0x115423380990836))) (q (q (w 0xa2c1c282df05b6 0xd44265819d02da 0xc9c1dc866482db 0x115408741b78836) (w 0x6240db817f01be 0xacc0d883d30d46 0x131c265819d02da 0x43e1a883850516)) (q (w 0x3628b800d008d 0x1640b6c0310d05 0x11ac25f812e82ff 0x164053817d0846) (w 0x29e24484870276 0x6c408f80d702fd 0x4be1a883850132 0x198204ec09d02d9)))) (q (q (q (w 0x13402f81c709ae 0xb3c0e6837880bf 0x5b638584b102e6 0x5f606e80d70a71) (w 0xca032c065012d 0xa4a04bc34702a6 0x24c10641538a4a 0x6260c8802682ff)) (q (w 0x61c1428149072d 0x61e124820b0aa6 0x145c02380170d39 0xdcc04a8006802f) (w 0x6640c4400785ba 0x25606381d4808f 0x472063c1a3034d 0x2340d541898306))) (q (q (w 0x6de02a811c8363 0x6aa0dec15f08b1 0x31405a80490256 0x39c0cc8049811a) (w 0x149c0c184f8816b 0x70e02a802681cf 0x11620e4c459052e 0x12a40de41c38386)) (q (w 0x5962468164837b 0x294019821f01c5 0x11640af812b00aa 0x17fa071c5510d86) (w 0x5fc01941cb82ba 0x38c2a884a9014a 0x64c0d440e38446 0x36c0ab8069014a))))))) (q (q (q (q (q (q (w 0x36e095845880d3 0x23406d80730345 0x4760af811c80e7 0xde0f68589006d) (w 0x2ea0bfc3d30bc5 0x121c31740bb817a 0x64e27085ce817b 0x1c020d4c4e102c1)) (q (w 0x6ac039c0730126 0xbf422c41ab80aa 0x10541888142839b 0x3741dc80808287) (w 0x73e23482ae8103 0x15520e9c21b0061 0x162406e821b0b22 0x1b6018846900da))) (q (q (w 0x29c05d80d70cb9 0x13a053c367056e 0x106405081e7065a 0x5f2016c0df005a) (w 0x10542098141069e 0x10b4261805a809f 0x13c06f802d0832 0x16e1dc854a805b)) (q (w 0x1064050c52f02fd 0xee4050405b80b6 0x2860be841b0832 0xbc211830f00dd) (w 0x8c0298638805f 0x73c05e80a08047 0xe14087848906a2 0x1be0c5818880a7)))) (q (q (q (w 0x9c063808d0189 0x62402a812b0e06 0x3a402440bb8306 0x5742a886f90c02) (w 0x63419980330b1a 0x60c02e80bb031e 0x11fc2e184e10482 0x2ea05ec4850b92)) (q (w 0x43e27080e98316 0x2f4120847f00ba 0x57412c86c0817b 0x2ec0c7818d0066) (w 0x17cc0e1418980ba 0xc4089852e8387 0x167c27081888227 0x1c6405e824108fe))) (q (q (w 0x24c0d340bd8b9a 0x12ac25481cf8066 0x75c02e80ba83af 0x17241e580bb8306) (w 0x181c120850309c2 0xca0ecc5bd0b86 0x1c0c10585f3015a 0x154005808d0126)) (q (w 0x60c03781a7023a 0x90428184e10796 0x2b638c80bd03b2 0xab4026813d03a1) (w 0x17240c480c307be 0x2f62e185a90b3e 0x12a4061c18f0065 0x2f42e480bb0956))))) (q (q (q (q (w 0x170c120860709c2 0x30c0eb40bd8b7a 0x2f2061c4ab0952 0x8d4117815109fa) (w 0x2c408740bd8476 0x1c642d4822f017a 0x2b62db80ad046a 0x89c04681030065)) (q (w 0x2ec0e1818f031a 0x173a05dc0c300ba 0x60c05d40ad815a 0x90405ec4e10177) (w 0x82c0cb815a8187 0x55c04980330346 0x69c08e812b044a 0x60c03780e90316))) (q (q (w 0x4f60c68032821f 0x5462cb81590269 0x1c6424280bd0b91 0x74c2f340bd8b9a) (w 0x16404f811901ee 0x132c08b8170813f 0xd0404f823d033a 0x172421781a506b6)) (q (w 0xc6427083e30176 0xb5c20485c30216 0x2f42e68719015a 0x2ee2e782410b6e) (w 0x2f613b816b04e5 0x13840748477021d 0x3de05d871901d3 0x454236410f8482)))) (q (q (q (w 0x173a08bc2c707a2 0x53402540f781ee 0x62c322404b822e 0x168c06c804d09d2) (w 0x2ec07b810f0b6a 0x12ac08a40d9815a 0x107a025c1170096 0x4ac13f806301e6)) (q (w 0x4cc08e82dd06e6 0x60c0c5806f034e 0x16d41c6847f09d2 0x1c6405d80d901ee) (w 0xb02037c10f015a 0x1bc21682ad02c2 0x43c06c804b0bb2 0x1c6405d838d01ee))) (q (q (w 0x3a42d2404b815a 0x16ec38c80bb09c6 0x3a4120404b8096 0x12e085804a80df) (w 0x69a03dc01300f5 0x2b60c18093031e 0x148c0c181ab0649 0x12c38c84e108de)) (q (w 0x69a025c71b0b9e 0x13d40468103027a 0x2b6056818308f2 0xba05dc04b0b8d) (w 0x26c0898031003a 0x48c0e1816500b2 0x122c11d84e103c6 0x138c2d4805d091a)))))) (q (q (q (q (w 0x12200ec47f07ae 0x37c0e1858d044e 0x26409783b501a6 0xf5c246848b0d2e) (w 0x1062017c47f00ba 0x109423484bf02fa 0x16f409f81590632 0x16a400e859f005e)) (q (w 0x177c2e183d709c6 0x76246848b08fe 0xac2ab811b0a99 0xd441c281a101ca) (w 0xbe0f1848d0916 0xe2c337811102a1 0x5e40174031858e 0x39402c809d0982))) (q (q (w 0xc40d785bd004a 0x11fc214823b03c6 0x2ec00e848d0916 0xbe02585cf0e32) (w 0xeec28080a301d9 0x1f41a6809900b6 0x10fc2c682ad01be 0x5940928109030a)) (q (w 0x1a0c0728597033e 0x11fc1a883850342 0x542018c48d0916 0xe2c2cb811103e2) (w 0x28c13a40498c56 0x5f408f841b0a02 0x11ac23484c101a2 0x16f4012803101ca)))) (q (q (q (w 0x122c23f8049035e 0x18ac2cb4025891a 0xbc012859e8063 0x1c6402585cf003a) (w 0x1aa00ec5cd0176 0xce42c481670cca 0x78c378856507ba 0x41429740258476)) (q (w 0xd2408585e30632 0x140c1a2823d0672 0x177c2e183d707c6 0x1a2401880fc805f) (w 0xcc03b80648063 0x118c2a881bd012e 0x167c01784e10062 0x173c00e8241004a))) (w 0x173405d87190096 0x173c1e4801d8b6e 0x63 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,342304360958812184),(1,216058464321554),(2,734173611150237787),(3,8191327264457543139481),(4,2089050),(5,1058457525413044379),(6,140203907539127),(7,1008928926440472734),(10,12953542825),(11,77077913385041610361233591),(12,12027664488512367419461),(14,139654084747456),(15,15033630809),(17,2292167330180540375683441969520674),(18,4685981961959768596535),(21,222656339492894),(22,1260132316170947854870249125021099235626811417),(23,554661822215321489402588045377),(24,139654084427887),(26,13020446739),(27,3579010659609622315063),(28,105565330587670),(29,463906499505610799),(30,9445813935765282291895),(31,7932973739093796274329),(34,122608164495519),(35,14832468058),(37,17047494848),(39,2292152473993411493408666953302060),(40,71939757092571824734462118),(41,34155954870291654886563884),(42,129206375243866),(44,213860246470686),(46,130857655820461),(47,631419243434618433577492611127),(49,968380584794800279),(51,35188264861732),(52,4787230565080937023368633322389594),(54,64469849977755694457743254940495052844),(55,129207717519487),(56,396352503282868246),(57,8892393622245230207066),(60,508966138433773647),(61,4381532849361334058623936442343572),(63,77380144655277889911382176),(64,436899197473005597),(65,1008911881929564249),(67,87421711769690),(68,1085496718316355740),(69,1148536666665304238),(70,102814874558554),(71,38387195225421062261375031),(72,9445881505703886594222),(73,102815008776282),(74,855784545655709851),(75,122609976328282),(79,279798025330307388247384580126),(80,1967619063240681832229107126353964),(82,113262651236539),(83,18777597042972910052481574716251316280),(84,9445741878171244290217),(86,1085497817425207386),(87,132505916678317),(88,129205368479917),(89,121508787085469),(90,71031513192351460721107034),(92,1523803),(94,752701396206816400304110895136),(96,1769974030137524242),(97,129208120254591),(98,1058449279075770522),(99,8191345267310241005658),(100,17114734827),(101,140203907358907),(102,131957099724891),(103,1058448729051619482),(106,71032915266509241326174263),(109,1071986469458436186),(112,1917055),(113,8707921675709886980186),(115,1062973220071112794),(117,1062978717293699247),(119,62129655570511),(122,140202833862830),(124,1076483471210889374),(128,122059347935322),(133,1572921),(134,1062973221883183297),(142,1058467972988395610),(144,1148518522038853782),(147,131953878499419),(148,1148547111421698206),(149,129206240960602),(151,279803768798019353194028081198),(154,4169256925423215099940),(155,77077802709075818184138935),(156,1153061708313141435),(157,1765473183786131486),(160,4169401060405856108623),(161,29319919518912962810347548),(162,38084041293694983679098910),(163,220457316237342),(164,855787295844130979),(165,140203504967873),(167,1058448727910678691),(168,756666864167747622),(169,1085497267333898427),(170,761933),(172,1376293),(175,129206509461594),(179,279798025736176290814457266204),(180,1058464123825193155),(182,1148544913002455223),(183,9408911463508352622755),(185,1148544913539522743),(186,279253966913708051),(187,1058459174680486046),(189,1148541064644665531),(190,29319329160039565072105505),(191,14462684255185053270062),(192,4169428067158132719663),(193,15101304922),(195,77379886400860857977733303),(199,123710024704090),(200,14832738394),(201,2080859),(202,8707921675158453280930),(204,14832345178),(211,122060555894874),(212,17047175259),(213,72846488553451071154380890),(214,4868332967303595988703677077029000),(215,15034024025),(216,990902981246558298),(218,3252503),(219,1058467972988379226),(224,106115422937242),(225,1071985915474444378),(228,72846562344939210748952666),(229,1148547663123669167),(230,1071986469458518211),(231,8191345273907310870618),(238,1491001),(242,100066833662009),(243,34155733437280435375947804),(244,15033114649),(272,1058458075168858268),(288,1523839),(296,968380035039019167),(308,1917114),(317,140202699579566),(320,2251560415268433633447654149259282),(337,1058450378654703779),(346,572013783833649199),(369,436899746557730841),(396,925741),(399,1153061708111552687),(400,140203504656559),(412,62129789739085),(418,314470926191611300161472036929),(421,2080827),(428,1153061707239088287),(438,139649252049004),(475,1085496718316462281),(482,15101305004),(484,131956831412335),(526,7896062248093343768728),(533,10256777031044749778965),(572,16175177884),(663,216059135492124),(667,213310356422684),(668,2878034374362090684444),(669,139653681234011),(672,1008928924963709084),(680,1062978720179380399),(689,1148547113099706558),(692,106115624296618),(696,3187015),(697,3252551),(706,35738289102870),(708,436884902144049181),(709,35738289111085),(713,102265856147493),(716,128654135607333),(728,15704998015),(751,15034138713),(753,215509513912350),(758,1148548761762881719),(761,15906726044),(762,968380035307593881),(766,140203773485214),(768,130307900022971),(773,123160202100825),(774,463904850238169129),(778,1148548761293119647),(783,140201558532283),(786,60480052191273),(798,117658147291287),(799,9371950397727291392174),(809,1148547113099509926),(810,4026982436),(811,69826572509254),(818,34155032438498081972142108),(820,35738289102886),(824,4362559524),(827,3578961115065449054239),(846,1153061708312830135),(849,217708537167902),(854,1148520721598955670),(857,1523819),(861,123156108107928),(865,1071986469458370723),(866,53332421566486),(867,132507124981962),(869,1148520721666203814),(871,1917019),(872,35738154885156),(874,1153061708111732943),(893,458797),(896,132507192090782),(897,13691756731),(905,53332421566534),(907,11275214955),(908,2081002),(909,2080954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2172568,get4 s2172568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2172568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x9da024c0190845 0x1c43328539047a 0x134030858d01be 0xf6c1ee83790c16) (w 0x7c1a2405b8796 0x27c0ea834900c2 0xad4281822f047e 0x167c08882ad00b6)) (q (w 0xce418c842f0cae 0x42c2e4802f004a 0x742e380310b9a 0x762db804b0b9e) (w 0x2f2012c191036d 0xae015817d0aba 0x8440cc81910441 0xf6c1ee802a805f))) (q (q (w 0x18fc0cc80c68057 0x1b0c0e48703041a 0x15406d80730aa2 0x74237849908b2) (w 0xd2018c2410e32 0x15c08080c50256 0x554171854f0e06 0xf740158147061a)) (q (w 0xae1e583db07ae 0xa0406d86c30069 0x37c1b3847f0926 0x50c047850301ae) (w 0x162c01d85890056 0x167c2e480390c1a 0x1cc018810b097a 0x171c38c801d08de)))) (q (q (q (w 0x8ec2cf40318096 0x173c12085b70062 0x1b0c01f81c88063 0xac281847f01b6) (w 0xec0e2860d0df6 0x12f42e3859f0b92 0x177c1db85cf003e 0x11bc0398031035e)) (q (w 0x12c00e87190216 0x9042cf85cf0476 0x9a015c5cf0b6e 0xc601281a70332) (w 0x9c0af81990361 0x84412d81570066 0xe60678703041a 0x1cc01c81910355))) (q (q (w 0xac120803988de 0x13842e7801d0e32 0x114007401d8b9e 0xae1e7817e801f) (w 0x7401fc6cf0011 0x3d41ac85fc8097 0x2e428c83210272 0x15600e80090096)) (q (w 0x15e08382190da1 0x8dc2de82b1025d 0x4440a88669088a 0x1c4c1568653086e) (w 0x17342538009079a 0x354094405b8192 0x9ea032c4a70c2a 0x19411785630642))))) (q (q (q (q (w 0x13a42d4805b0b86 0x242e385b70b3e 0x8c389405b8216 0x9b413780368047) (w 0x4ec2658419006f 0x10b2032c52f03ce 0x28426184c50092 0x8c03280290cee)) (q (w 0x14dc01685710002 0x14c01d8155073a 0x5d40dd402380ae 0x1334060826d04de) (w 0x1640f3806d0836 0x50402783d30056 0x8e01d80570046 0x10b421185730031))) (q (q (w 0x8e426184c50d46 0x86c20d82790282 0x3741dc80810b12 0x15c02980230076) (w 0x16dc2cf85c90b9a 0x42c004805b0b8e 0x17c1ba40198192 0x72c0454023858e)) (q (w 0x1e419a8463055a 0xca014c1670276 0xdd4161861f00a2 0x19a40cd804d0222) (w 0x8e433b80bf0bfa 0xee42978029016e 0xe7c1ce840f081a 0xdec00481550742)))) (q (q (q (w 0xdc26540298632 0x14bc015813b082e 0x5a40d6402b83ce 0x4440a78035057e) (w 0x4c2b982bb0862 0x1a8c14c829d0182 0x108c09d80ff02b2 0x11a419c842501de)) (q (w 0xb5c1b2802b061a 0xec2e683190b8e 0x10b415683748027 0x105c2c284c3009a) (w 0xf4c06b82390cee 0x150403d402b8012 0x71c088814f000e 0xc0da828d0856))) (q (q (w 0x1041b285e30d46 0xf3c1a484168007 0x3fc0ac80430006 0x86c00086550376) (w 0x4c00d809b01ba 0x2405c80290056 0x173418c85c703d2 0x6bc01185c90076)) (q (w 0x42c1bd801f0bbe 0x642cf85b70192 0x602a801d0096 0xe088812502a1) (w 0x170c0b681730ac5 0xc32982ad0e26 0xe2e38009007e 0x324250869d04d1)))))) (q (q (q (q (q (w 0x7400185cd0a2e 0x402a810b0b6e 0x44435680b88007 0x1b14053804d085e) (w 0x1e2e48009079a 0x37c03a81310021 0x134030858d03fe 0x10bc08886cb03aa)) (q (w 0x9742db85330276 0x1c0c23f81368023 0x482009c30d0672 0x6e40e6815900c6) (w 0x9ec10a86010e06 0x17f42f6816f026e 0x4c2978011016e 0x1c2e186cf0172))) (q (q (w 0x242e4831900a6 0xc2e385b70b9a 0x7402a810b0002 0xf4c2748144800f) (w 0x86c20a81410302 0x1c06e83b90b12 0x7400484fb0b9a 0x171c0858001037e)) (q (w 0xc2e480550b6e 0x172c00b86b28007 0x7400180c9001a 0x1ab2001c0550002) (w 0x19c409a85a90222 0x1840ac85970b9a 0x177c2db8083001a 0x42c0008003003e)))) (q (q (q (w 0x1c62000c055003a 0x17ca001c5cf0186 0x940d3810d010e 0x2142f94007831e) (w 0x88c12684f9041a 0x1c00040118002 0x16a400a8596800f 0x17241e484e30c4a)) (q (w 0x5e00080138b3e 0x7d40ae812d0839 0xf42b482a303ee 0x411182490382) (w 0x5c00085270482 0xe2e787190006 0x5e2e580150e2d 0xe38c806f0005))) (q (q (w 0x173a00cc01102ed 0x5400040038006 0x6200dc241002b 0x2940588569078a) (w 0x1a200cc0010a4e 0x6442f9802702ae 0xca00ec0010332 0x2a400881b102be)) (q (w 0x7400084eb0be6 0xc40af800e8023 0x88c010808d0362 0x4740e7400f8002) (w 0x3c02e81c2803f 0x7c04b804501f2 0x138400e801101d6 0x90400180010446))))) (q (q (q (q (w 0xc00a85b08007 0x9ac0ac80668007 0xc0f282010002 0xd2c2c98066801f) (w 0x3c0f2800104d6 0x88c05a40038006 0x38c000400f8002 0x138400780130be6)) (q (w 0x19a001c0030002 0x413584df0b32 0x5410081dd001f 0x92001c2410006) (w 0x17cc01384590686 0x1384049808d0066 0x2c42b4815d0016 0x438d82490382))) (q (q (w 0x15a2001c0e10006 0x173a008c0010492 0x9ec04840038006 0x2e2009c6d5063e) (w 0x146c004801302f6 0x56001803f0002 0x2e200ec14b0001 0x740008009002e)) (q (w 0x49a00ac003002a 0x24009801d02f6 0x33400180010a36 0xe0018009002a) (w 0x4e0008223030d 0x1c11587010385 0x11bc0c180e7015e 0x2b407340078002)))) (q (q (q (w 0x173a00ac0010446 0x242e740178192 0x5c29d401d8036 0x76001801b003a) (w 0x7400fc0cb04d1 0xc00d80170002 0x32c0648268802f 0x5600a82688037)) (q (w 0x11a00ec01f0a75 0x3c40a982890366 0x23404981f708f2 0x88c12481c10026) (w 0x1c6a00fc0010a4a 0x8600180c90072 0x22438081950129 0xa8c00580ab0d8e))) (q (q (w 0x9240e0801102a6 0x11bc01081a90446 0x400180170192 0x58a010c2690017) (w 0x1fc14480fb0366 0x7dc31e86bb03aa 0x9240e080110026 0x149400580210446)) (q (w 0xdb2009c0010006 0x2cc0a9846309c2 0x58c0a48251000a 0x1aec03f82890366) (w 0x70400885f5003e 0x2c01082230492 0x149400b8013001a 0x64a002c0010006))))))) (q (q (w 0x2e00180010036 0xd2c0ee8017001d 0x173c002800b0012 0x54a002c00b0012) (w 0x41118073005e 0x24002871b08de 0x2002c0030016 0x1400a84e1003a)) (q (w 0xf1424e805c8013 0x423781530032 0x2400280070172 0x6) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  intro h26 h42 h50 h52 h58 h59 h61 h64 h114 h122 h123 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u90 := (R u26 Z1269 26)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u60 := (R (R (R Z4120 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2172568 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1428,Z2425,(R u1 Z15 1)⟩,⟨Z579,Z1633,Z2807,Z579⟩,⟨(R u50 (R u26 Z854 26) 50),Z1889,Z3231,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u7 Z1127 7),(R u60 Z2231 60),Z3824,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1510,Z2485,(R u70 Z277 70)⟩,⟨(R u6 Z651 6),(R (R Z1715 u2 2) u42 42),Z2837,(R u6 Z651 6)⟩,⟨Z929,(R u70 Z1941 70),Z3300,Z929⟩,⟨Z1181,(R u61 Z2286 61),Z4071,Z1181⟩⟩,⟨⟨Z421,Z1552,Z2679,Z421⟩,⟨(R u71 Z714 71),Z1775,Z2863,(R u71 Z714 71)⟩,⟨Z996,(R u71 Z2003 71),Z3382,Z996⟩,⟨Z1339,(R u126 Z2363 126),Z4108,Z1339⟩⟩,⟨⟨Z510,Z1576,(R (R Z2752 u113 113) u125 125),Z510⟩,⟨(R Z763 u8 8),(R (R Z1825 u52 52) u164 164),(R u61 (R u57 Z3117 57) 61),(R Z763 u8 8)⟩,⟨(R Z1051 u69 69),(R Z2061 u72 72),Z3610,(R Z1051 u69 69)⟩,⟨Z1381,Z2399,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1468,Z2435,(R u65 Z33 65)⟩,⟨Z612,Z1637,Z2813,Z612⟩,⟨Z872,(R Z1900 u69 69),Z3257,Z872⟩,⟨(R u71 Z1142 71),(R u60 Z2242 60),Z4015,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 Z296 7),(R u126 Z1522 126),Z2594,(R u7 Z296 7)⟩,⟨(R u70 Z667 70),(R (R (R Z1744 u66 66) u106 106) u114 114),Z2844,(R u70 Z667 70)⟩,⟨Z939,Z1952,Z3310,Z939⟩,⟨Z1193,Z2317,(R (R Z4079 u42 42) u106 106),Z1193⟩⟩,⟨⟨Z448,Z1561,(R (R Z2694 u114 114) u124 124),Z448⟩,⟨(R u71 Z726 71),Z1783,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u71 Z726 71)⟩,⟨Z1002,Z2019,Z3388,Z1002⟩,⟨Z1354,(R Z2377 u106 106),(R (R Z4117 u42 42) u106 106),Z1354⟩⟩,⟨⟨(R Z522 u67 67),Z1585,(R u50 Z2765 50),(R Z522 u67 67)⟩,⟨Z778,Z1841,(R u61 (R u57 Z3124 57) 61),Z778⟩,⟨(R u6 Z1069 6),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3633,(R u6 Z1069 6)⟩,⟨(R u26 Z1386 26),Z2411,(R u26 Z1386 26),(R u26 Z1386 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z1479 u89 89) u125 125),Z2450,(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z619,(R u65 Z1670 65),Z2819,Z619⟩,⟨Z898,(R u6 Z1920 6),(R Z3261 u125 125),Z898⟩,⟨(R u71 Z1152 71),Z2267,Z4033,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1535,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R u71 Z313 71)⟩,⟨(R u70 Z674 70),Z1751,Z2849,(R u70 Z674 70)⟩,⟨Z951,(R u7 Z1977 7),Z3351,Z951⟩,⟨Z1202,(R (R Z2327 u105 105) u125 125),Z4085,Z1202⟩⟩,⟨⟨Z484,Z1566,Z2700,Z484⟩,⟨(R u71 Z732 71),(R Z1794 u67 67),Z2891,(R u71 Z732 71)⟩,⟨Z1034,Z2028,Z3472,Z1034⟩,⟨(R (R Z1371 u89 89) u123 123),Z2385,Z4127,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R Z550 u140 140),(R (R Z1609 u64 64) u160 160),Z2782,(R Z550 u140 140)⟩,⟨(R Z787 u72 72),Z1848,(R u126 Z3198 126),(R Z787 u72 72)⟩,⟨(R u6 Z1077 6),(R (R Z2217 u105 105) u123 123),Z3642,(R u6 Z1077 6)⟩,⟨(R u60 Z1393 60),Z2415,(R u60 Z1393 60),(R u60 Z1393 60)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u26 Z1492 26),(R (R Z2460 u64 64) u176 176),(R u6 Z261 6)⟩,⟨(R Z628 u69 69),Z1693,Z2833,(R Z628 u69 69)⟩,⟨(R Z919 u3 3),(R u6 Z1925 6),(R u126 Z3293 126),(R Z919 u3 3)⟩,⟨Z1158,(R (R Z2275 u106 106) u124 124),Z4043,Z1158⟩⟩,⟨⟨(R u65 Z396 65),Z1540,(R (R Z2642 u113 113) u123 123),(R u65 Z396 65)⟩,⟨(R u7 Z695 7),Z1763,Z2855,(R u7 Z695 7)⟩,⟨Z982,(R u71 Z1993 71),Z3373,Z982⟩,⟨(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),Z2333,Z4096,(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154)⟩⟩,⟨⟨Z503,Z1571,(R (R Z2747 u113 113) u125 125),Z503⟩,⟨Z751,Z1806,Z2907,Z751⟩,⟨Z1041,Z2049,Z3545,Z1041⟩,⟨(R u26 Z1376 26),Z2389,Z4157,(R u26 Z1376 26)⟩⟩,⟨⟨Z574,(R (R Z1613 u64 64) u160 160),(R u126 Z2793 126),Z574⟩,⟨(R u65 Z821 65),Z1881,(R u126 (R Z3208 u125 125) 126),(R u65 Z821 65)⟩,⟨(R u70 Z1103 70),(R (R Z2222 u105 105) u123 123),Z3746,(R u70 Z1103 70)⟩,⟨Z1409,Z2420,Z1409,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1449 u25 25) u157 157),Z2427,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z580,Z1634,Z2808,Z580⟩,⟨(R u26 Z856 26),Z1890,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u26 Z856 26)⟩,⟨(R u7 Z1129 7),(R u60 Z2233 60),Z3854,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 Z278 70),(R u126 Z1511 126),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R u70 Z278 70)⟩,⟨(R u6 Z653 6),Z1720,Z2840,(R u6 Z653 6)⟩,⟨Z931,(R u70 Z1944 70),(R u126 Z3304 126),Z931⟩,⟨(R Z1184 u8 8),Z2304,Z4076,(R Z1184 u8 8)⟩⟩,⟨⟨(R u26 Z427 26),Z1553,Z2680,(R u26 Z427 26)⟩,⟨(R u71 Z717 71),Z1777,Z2869,(R u71 Z717 71)⟩,⟨Z998,(R u71 Z2004 71),Z3384,Z998⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),(R u126 Z2365 126),(R (R Z4113 u42 42) u106 106),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z516,Z1578,Z2753,Z516⟩,⟨Z771,Z1828,(R u61 (R u57 Z3118 57) 61),Z771⟩,⟨(R Z1053 u69 69),(R Z2062 u72 72),Z3611,(R Z1053 u69 69)⟩,⟨(R u60 Z1382 60),Z2401,(R u60 Z1382 60),(R u60 Z1382 60)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1476 u89 89) u125 125),Z2444,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z613,Z1638,Z2814,Z613⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R Z1901 u69 69),(R (R Z3258 u123 123) u125 125),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1144 71),(R u60 Z2243 60),Z4017,(R u71 Z1144 71)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u126 Z1523 126),Z2613,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z668 70),(R (R (R Z1745 u66 66) u106 106) u114 114),Z2845,(R u70 Z668 70)⟩,⟨Z942,Z1958,(R Z3315 u124 124),Z942⟩,⟨Z1194,(R (R Z2323 u105 105) u125 125),Z4080,Z1194⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z1562,(R (R Z2695 u114 114) u124 124),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨(R u71 Z727 71),Z1784,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u71 Z727 71)⟩,⟨Z1003,Z2022,Z3415,Z1003⟩,⟨Z1356,Z2382,(R (R Z4118 u42 42) u106 106),Z1356⟩⟩,⟨⟨(R Z526 u67 67),Z1587,(R u50 Z2766 50),(R Z526 u67 67)⟩,⟨Z781,Z1842,(R u126 (R u122 Z3195 122) 126),Z781⟩,⟨(R u6 Z1071 6),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3635,(R u6 Z1071 6)⟩,⟨(R u26 Z1387 26),Z2412,(R u26 Z1387 26),(R u26 Z1387 26)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1480 u89 89) u125 125),(R (R Z2456 u64 64) u176 176),Z187⟩,⟨Z622,(R u65 Z1673 65),Z2823,Z622⟩,⟨Z907,(R u6 Z1921 6),(R Z3262 u123 123),Z907⟩,⟨(R u71 Z1153 71),(R (R Z2270 u106 106) u124 124),Z4034,(R u71 Z1153 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1537,Z2627,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z679 70),Z1752,Z2850,(R u70 Z679 70)⟩,⟨Z952,(R u7 Z1978 7),Z3352,Z952⟩,⟨Z1204,(R (R Z2328 u105 105) u125 125),Z4086,Z1204⟩⟩,⟨⟨Z490,Z1567,Z2729,Z490⟩,⟨Z739,(R Z1795 u67 67),Z2892,Z739⟩,⟨Z1035,(R Z2033 u8 8),Z3498,Z1035⟩,⟨(R (R Z1372 u89 89) u123 123),Z2386,Z4141,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R Z551 u140 140),(R (R Z1610 u64 64) u160 160),Z2783,(R Z551 u140 140)⟩,⟨(R Z789 u72 72),Z1849,(R u126 (R u122 Z3201 122) 126),(R Z789 u72 72)⟩,⟨(R u70 Z1086 70),(R (R Z2219 u105 105) u123 123),Z3645,(R u70 Z1086 70)⟩,⟨(R u60 Z1395 60),Z2416,(R u60 Z1395 60),(R u60 Z1395 60)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u26 Z1493 26),(R (R Z2461 u64 64) u176 176),(R u6 Z262 6)⟩,⟨Z633,(R u50 Z1696 50),Z2834,Z633⟩,⟨(R Z921 u3 3),(R u70 Z1935 70),(R u126 Z3294 126),(R Z921 u3 3)⟩,⟨Z1163,Z2276,Z4047,Z1163⟩⟩,⟨⟨(R u65 Z399 65),Z1541,(R (R Z2644 u113 113) u123 123),(R u65 Z399 65)⟩,⟨(R u7 Z703 7),(R Z1768 u3 3),Z2857,(R u7 Z703 7)⟩,⟨Z984,(R u71 Z1997 71),Z3375,Z984⟩,⟨(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R (R Z2354 u42 42) u62 62),Z4101,(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154)⟩⟩,⟨⟨Z504,Z1572,(R (R Z2748 u113 113) u125 125),Z504⟩,⟨Z752,(R (R Z1820 u52 52) u164 164),Z2909,Z752⟩,⟨Z1043,Z2051,Z3547,Z1043⟩,⟨(R u26 Z1378 26),Z2390,Z4158,(R u26 Z1378 26)⟩⟩,⟨⟨Z575,Z1626,(R u126 Z2794 126),Z575⟩,⟨(R u65 Z830 65),Z1883,Z3211,(R u65 Z830 65)⟩,⟨Z1105,Z2223,Z3756,Z1105⟩,⟨Z1418,Z2421,Z1418,Z1418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1457,Z2430,(R u65 Z31 65)⟩,⟨Z609,Z1635,Z2811,Z609⟩,⟨(R u50 (R u26 Z860 26) 50),Z1892,Z3245,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u7 Z1130 7),(R u60 Z2240 60),Z3866,(R u7 Z1130 7)⟩⟩,⟨⟨(R u70 Z279 70),(R u126 Z1516 126),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R u70 Z279 70)⟩,⟨(R u70 Z661 70),(R (R Z1742 u66 66) u114 114),Z2841,(R u70 Z661 70)⟩,⟨Z933,(R u70 Z1949 70),(R u126 Z3305 126),Z933⟩,⟨(R Z1186 u8 8),Z2306,Z4077,(R Z1186 u8 8)⟩⟩,⟨⟨(R u26 Z433 26),Z1558,Z2683,(R u26 Z433 26)⟩,⟨(R u71 Z721 71),Z1778,Z2875,(R u71 Z721 71)⟩,⟨Z999,Z2005,Z3385,Z999⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),(R u126 Z2369 126),(R (R Z4114 u42 42) u106 106),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z519,Z1579,(R u50 Z2754 50),Z519⟩,⟨Z772,Z1837,(R u61 (R u57 Z3122 57) 61),Z772⟩,⟨(R Z1055 u69 69),Z2170,Z3613,(R Z1055 u69 69)⟩,⟨(R u60 Z1384 60),Z2409,(R u60 Z1384 60),(R u60 Z1384 60)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1477 u89 89) u125 125),Z2446,Z141⟩,⟨Z616,Z1640,Z2815,Z616⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1905,(R (R Z3259 u123 123) u125 125),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1148 71),Z2254,(R (R Z4021 u42 42) u106 106),(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1528 u90 90),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),(R u71 Z311 71)⟩,⟨(R u70 Z670 70),Z1746,Z2846,(R u70 Z670 70)⟩,⟨(R Z947 u67 67),(R u7 Z1965 7),Z3319,(R Z947 u67 67)⟩,⟨Z1198,(R (R Z2325 u105 105) u125 125),Z4082,Z1198⟩⟩,⟨⟨Z474,Z1563,(R (R Z2697 u114 114) u124 124),Z474⟩,⟨(R u71 Z729 71),Z1786,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u71 Z729 71)⟩,⟨Z1004,Z2023,Z3425,Z1004⟩,⟨Z1365,Z2383,(R (R Z4119 u42 42) u106 106),Z1365⟩⟩,⟨⟨Z532,Z1595,(R Z2777 u62 62),Z532⟩,⟨Z784,Z1846,(R u126 (R u122 Z3196 122) 126),Z784⟩,⟨(R u6 Z1073 6),(R (R Z2195 u59 59) u171 171),Z3639,(R u6 Z1073 6)⟩,⟨(R u60 (R u26 Z1388 26) 60),Z2413,(R u60 (R u26 Z1388 26) 60),(R u60 (R u26 Z1388 26) 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1481,(R (R Z2458 u64 64) u176 176),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z625,(R u65 Z1679 65),Z2824,Z625⟩,⟨Z913,(R u6 Z1923 6),(R (R Z3263 u123 123) u125 125),Z913⟩,⟨(R u71 Z1155 71),(R (R Z2272 u106 106) u124 124),Z4035,(R u71 Z1155 71)⟩⟩,⟨⟨Z368,Z1538,Z2630,Z368⟩,⟨Z682,Z1754,Z2853,Z682⟩,⟨(R (R Z973 u52 52) u148 148),(R Z1979 u167 167),Z3353,(R (R Z973 u52 52) u148 148)⟩,⟨Z1207,Z2329,Z4089,Z1207⟩⟩,⟨⟨Z493,Z1569,Z2736,Z493⟩,⟨Z746,(R Z1798 u67 67),Z2896,Z746⟩,⟨Z1037,Z2038,Z3501,Z1037⟩,⟨(R (R Z1374 u89 89) u123 123),Z2387,Z4153,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R Z552 u140 140),(R (R Z1611 u64 64) u160 160),(R u126 Z2787 126),(R Z552 u140 140)⟩,⟨(R Z790 u72 72),Z1850,(R u126 (R u122 Z3202 122) 126),(R Z790 u72 72)⟩,⟨(R u70 Z1091 70),(R (R Z2220 u105 105) u123 123),Z3696,(R u70 Z1091 70)⟩,⟨Z1406,Z2418,Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z1505 u62 62),Z2482,(R u6 Z263 6)⟩,⟨(R u6 Z647 6),(R u50 Z1699 50),Z2835,(R u6 Z647 6)⟩,⟨Z926,(R u70 Z1938 70),Z3298,Z926⟩,⟨Z1172,(R u61 Z2279 61),Z4064,Z1172⟩⟩,⟨⟨(R u65 Z405 65),Z1543,(R Z2645 u123 123),(R u65 Z405 65)⟩,⟨(R u7 Z706 7),Z1773,Z2859,(R u7 Z706 7)⟩,⟨Z986,(R u71 Z1999 71),Z3376,Z986⟩,⟨(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),Z2357,(R (R Z4102 u42 42) u106 106),(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154)⟩⟩,⟨⟨Z506,Z1573,(R Z2750 u125 125),Z506⟩,⟨Z755,(R (R Z1823 u52 52) u164 164),Z2910,Z755⟩,⟨Z1045,Z2054,Z3550,Z1045⟩,⟨(R u60 (R u26 Z1379 26) 60),Z2392,Z4161,(R u60 (R u26 Z1379 26) 60)⟩⟩,⟨⟨Z577,Z1628,(R Z2802 u114 114),Z577⟩,⟨(R (R Z840 u89 89) u113 113),Z1884,(R u61 Z3226 61),(R (R Z840 u89 89) u113 113)⟩,⟨Z1110,Z2228,Z3817,Z1110⟩,⟨(R (R Z1423 u90 90) u124 124),Z2422,(R (R Z1423 u90 90) u124 124),(R (R Z1423 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1462,Z2433,(R u65 Z32 65)⟩,⟨Z610,Z1636,Z2812,Z610⟩,⟨(R u50 (R u26 Z863 26) 50),Z1895,Z3247,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u71 Z1139 71),Z2241,Z3868,(R u71 Z1139 71)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u126 Z1517 126),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z664 70),(R (R (R Z1743 u66 66) u106 106) u114 114),Z2843,(R u70 Z664 70)⟩,⟨Z937,(R u70 Z1950 70),(R u126 Z3306 126),Z937⟩,⟨Z1190,Z2311,Z4078,Z1190⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1560,Z2692,(R (R Z443 u2 2) u42 42)⟩,⟨(R u71 Z723 71),Z1780,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 Z723 71)⟩,⟨Z1000,Z2011,Z3386,Z1000⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),(R u126 Z2371 126),(R (R Z4115 u42 42) u106 106),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R Z521 u67 67),Z1581,Z2756,(R Z521 u67 67)⟩,⟨Z777,Z1839,(R u61 (R u57 Z3123 57) 61),Z777⟩,⟨Z1057,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3632,Z1057⟩,⟨(R u60 Z1385 60),Z2410,(R u60 Z1385 60),(R u60 Z1385 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z1478 u125 125),Z2448,(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z618,(R u1 Z1644 1),Z2817,Z618⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u6 Z1918 6),(R (R Z3260 u123 123) u125 125),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1150 71),Z2258,Z4026,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1534,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R u71 Z312 71)⟩,⟨(R u70 Z673 70),Z1748,Z2847,(R u70 Z673 70)⟩,⟨(R Z950 u67 67),(R u7 Z1967 7),Z3320,(R Z950 u67 67)⟩,⟨Z1200,(R Z2326 u125 125),Z4084,Z1200⟩⟩,⟨⟨Z480,Z1564,(R (R Z2699 u114 114) u124 124),Z480⟩,⟨(R u71 Z730 71),Z1789,Z2890,(R u71 Z730 71)⟩,⟨Z1032,Z2025,Z3427,Z1032⟩,⟨(R (R Z1370 u89 89) u123 123),Z2384,(R (R Z4122 u42 42) u106 106),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z538,Z1601,(R u126 Z2781 126),Z538⟩,⟨(R Z786 u72 72),Z1847,(R u126 (R u122 Z3197 122) 126),(R Z786 u72 72)⟩,⟨(R u6 Z1074 6),Z2214,Z3641,(R u6 Z1074 6)⟩,⟨(R u60 (R u26 Z1390 26) 60),Z2414,(R u60 (R u26 Z1390 26) 60),(R u60 (R u26 Z1390 26) 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u26 Z1482 26),(R (R Z2459 u64 64) u176 176),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z627 u69 69),(R (R Z1687 u105 105) u113 113),Z2832,(R Z627 u69 69)⟩,⟨Z916,(R u6 Z1924 6),(R u126 Z3292 126),Z916⟩,⟨(R u71 Z1156 71),(R (R Z2273 u106 106) u124 124),(R (R Z4037 u42 42) u106 106),(R u71 Z1156 71)⟩⟩,⟨⟨(R u1 Z370 1),Z1539,(R (R Z2641 u113 113) u123 123),(R u1 Z370 1)⟩,⟨Z686,Z1760,Z2854,Z686⟩,⟨Z981,(R u71 Z1988 71),Z3372,Z981⟩,⟨(R Z1212 u72 72),Z2331,(R (R Z4091 u42 42) u106 106),(R Z1212 u72 72)⟩⟩,⟨⟨(R Z496 u3 3),Z1570,Z2742,(R Z496 u3 3)⟩,⟨Z749,Z1799,Z2903,Z749⟩,⟨Z1039,Z2042,Z3505,Z1039⟩,⟨Z1375,Z2388,Z4154,Z1375⟩⟩,⟨⟨Z569,(R (R Z1612 u64 64) u160 160),(R u126 Z2788 126),Z569⟩,⟨(R u1 Z795 1),Z1880,(R u126 (R u122 Z3203 122) 126),(R u1 Z795 1)⟩,⟨(R u70 Z1093 70),(R Z2221 u123 123),Z3743,(R u70 Z1093 70)⟩,⟨Z1407,Z2419,Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1509,Z2484,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z650 6),(R u50 Z1705 50),Z2836,(R u6 Z650 6)⟩,⟨Z928,(R u70 Z1940 70),Z3299,Z928⟩,⟨Z1178,(R u61 Z2284 61),(R (R Z4066 u42 42) u106 106),Z1178⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1544,(R (R Z2646 u113 113) u123 123),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z709 u143 143),Z1774,Z2862,(R Z709 u143 143)⟩,⟨Z995,(R u71 Z2000 71),Z3380,Z995⟩,⟨Z1322,(R u126 Z2358 126),Z4107,Z1322⟩⟩,⟨⟨Z507,Z1575,(R (R Z2751 u113 113) u125 125),Z507⟩,⟨Z758,(R (R Z1824 u52 52) u164 164),(R u61 (R u57 Z3116 57) 61),Z758⟩,⟨Z1048,(R Z2059 u72 72),Z3602,Z1048⟩,⟨Z1380,Z2394,Z1380,Z1380⟩⟩,⟨⟨Z578,Z1629,Z2806,Z578⟩,⟨Z845,Z1886,(R u61 Z3227 61),Z845⟩,⟨(R u7 Z1116 7),(R u60 Z2229 60),Z3823,(R u7 Z1116 7)⟩,⟨(R (R Z1427 u90 90) u124 124),Z2424,(R (R Z1427 u90 90) u124 124),(R (R Z1427 u90 90) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
