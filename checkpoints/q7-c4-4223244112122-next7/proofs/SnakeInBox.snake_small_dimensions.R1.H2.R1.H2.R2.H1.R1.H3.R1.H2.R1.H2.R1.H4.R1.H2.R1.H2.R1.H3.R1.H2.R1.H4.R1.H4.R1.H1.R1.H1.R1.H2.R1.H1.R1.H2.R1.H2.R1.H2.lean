import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (lf 286739) (lf 62125695672361) (lf 53331750412365) (lf 3219847)) (node (lf 10256777044239291965458) (lf 66524279136281) (lf 136903762043033) (lf 3408183)) (node (lf 14966579351) (lf 12819292319) (lf 123710025179297) (lf 3424615)) (node (lf 1035923583082487970) (lf 127007486173379) (lf 7449927759) (lf 105565330604086))) (node (node (lf 630829) (lf 434227) (lf 132506252353741) (lf 3195149)) (node (lf 13745439023113) (lf 106115288719513) (lf 6241804315) (lf 3178821)) (node (lf 123708011454617) (lf 9445602264933595545776) (lf 61029808136231) (lf 3506545)) (node (lf 101716168335497) (lf 119311039013063) (lf 13577312605488510795824) (lf 126457259802696))) (node (node (lf 82814444134824463330082835) (lf 11363464596172608667668) (lf 1531274456545771588) (lf 3227927)) (node (lf 253979) (lf 4228358195) (lf 123709890928797) (lf 3391829)) (node (lf 29140078370853) (lf 5167947843) (lf 132506789404873) (lf 3187075)) (node (lf 7315267629) (lf 6241787981) (lf 25233924152) (lf 131956831289446))) (node (node (lf 117110136283283) (lf 105015642742935) (lf 119311441649815) (lf 3211559)) (node (lf 12684861589) (lf 105565801316508) (lf 15101321423) (lf 3318163)) (node (lf 56628540137507) (lf 56629748359235) (lf 925805) (lf 100066832859176)) (node (lf 7449485359) (lf 6376005711) (lf 1958079) (lf 7449485359)))) (node (node (node (lf 1597603) (lf 11216124826914795126824) (lf 53331750395977) (lf 3350935)) (node (lf 100615985504407) (lf 31339638497305) (lf 136903762026697) (lf 3522871)) (node (lf 35736342749209) (lf 11806208975238779568160) (lf 9445746397716005191888) (lf 3391851)) (node (lf 31338833174537) (lf 1035941177416278210) (lf 132507192058063) (lf 123157516910646))) (node (node (lf 1679533) (lf 3691405347) (lf 1080987069898670284) (lf 3326221)) (node (lf 10330428896601853558792) (lf 136901614297241) (lf 1558297154291384346) (lf 3211591)) (node (lf 1008911880453079192) (lf 9445602263833815416992) (lf 1612349146650951718) (lf 3424627)) (node (lf 8560081976655523119240) (lf 128107668906181) (lf 132507192107241) (lf 123159530176596))) (node (node (lf 1220629) (lf 101167217803412) (lf 121510599237781) (lf 3490073)) (node (lf 4093911069) (lf 1414164371881738266) (lf 121510263619740) (lf 3539285)) (node (lf 10773132750418941878306) (lf 5704851525) (lf 128108608430249) (lf 92369177608216)) (node (lf 90673421238059478307651620) (lf 7315628109) (lf 141303956185273) (lf 90673421238059478307651620))) (node (node (lf 810733705035423890) (lf 855785096552431766) (lf 118761685827734) (lf 3457321)) (node (lf 2214846487) (lf 4362592303) (lf 1008928926440472734) (lf 3473761)) (node (lf 10847144912193109418018) (lf 56630687883331) (lf 892973) (lf 117659019165736)) (node (lf 11879702695) (lf 7449731143) (lf 17249018081) (lf 11879702695)))) (node (node (node (lf 145138219417609) (lf 132504104607919) (lf 12396644407632502292552) (lf 3514795)) (node (lf 118208171532435) (lf 66524816023593) (lf 123709622395033) (lf 3522875)) (node (lf 53328528777241) (lf 141300197744825) (lf 9445746397715736690848) (lf 3244399)) (node (lf 10920724715757726105608) (lf 40136939708425) (lf 16040911055) (lf 109964048269376))) (node (node (lf 1433759) (lf 1482805) (lf 5704933395) (lf 3260687)) (node (lf 101715094462613) (lf 101716973658265) (lf 6510321749) (lf 3408201)) (node (lf 10699336765825203077155) (lf 5033746499) (lf 128108608413863) (lf 3252619)) (node (lf 1400875) (lf 8560262142083443769480) (lf 9445818464107210014928) (lf 123159664394326))) (node (node (lf 29139004497941) (lf 31339772698647) (lf 118761551593620) (lf 3440927)) (node (lf 6241624093) (lf 4362575917) (lf 6510338079) (lf 3473751)) (node (lf 98967590576290) (lf 117111478853827) (lf 136904835670185) (lf 109961363914776)) (node (lf 12684992677) (lf 14832771277) (lf 140754200232120) (lf 12684992677))) (node (node (lf 47830433718291) (lf 31339772813353) (lf 119311441764553) (lf 3244337)) (node (lf 4228112407) (lf 4228309039) (lf 1585320401457348688) (lf 3375461)) (node (lf 100617059377319) (lf 12027736550504854511682) (lf 16108069036) (lf 100067638165556)) (node (lf 12819226791) (lf 14966989007) (lf 17248821441) (lf 12819226791)))) (node (node (node (lf 11275534473) (lf 132504104607913) (lf 123709085573321) (lf 3211529)) (node (lf 963857191877664914) (lf 101717107974313) (lf 9150593986187843141784) (lf 3473729)) (node (lf 106113677910169) (lf 106115557105825) (lf 23891640356) (lf 3408241)) (node (lf 101716168335525) (lf 1477220814650114056) (lf 62129856946257) (lf 1572928))) (node (node (lf 1543675923) (lf 31339638464533) (lf 680003) (lf 3195157)) (node (lf 7969822186296669536392) (lf 136902151184553) (lf 6241820701) (lf 3178833)) (node (lf 1351717) (lf 111063963566275) (lf 1071984270166769830) (lf 3449251)) (node (lf 352291) (lf 614467) (lf 9445818463007429755056) (lf 1753174))) (node (node (lf 10182981046451145187346) (lf 11437233557518980268054) (lf 1540282755446358038) (lf 3359011)) (node (lf 14832345243) (lf 35738221977629) (lf 6376054815) (lf 3391835)) (node (lf 30239724216359) (lf 116561924366530) (lf 7449976875) (lf 126454038577176)) (node (lf 1433647) (lf 15906611405) (lf 2105567) (lf 1433647))) (node (node (lf 47830836371475) (lf 35737953558553) (lf 136904298930391) (lf 3473717)) (node (lf 10805829783) (lf 12953575607) (lf 1585320401457250336) (lf 3506533)) (node (lf 127005338427555) (lf 118211393167559) (lf 7584211023) (lf 117659824472116)) (node (lf 35737416622121) (lf 14966972615) (lf 141303419248833) (lf 35737416622121))))) (node (node (node (node (lf 141841429446674) (lf 62126769446957) (lf 53331750412361) (lf 3227907)) (node (lf 87421443301523) (lf 35737953542185) (lf 123709622493385) (lf 3424567)) (node (lf 14966841503) (lf 864796144030826654) (lf 141302345490641) (lf 3457383)) (node (lf 1035927981531652258) (lf 127008023044291) (lf 7449927727) (lf 109963377180726))) (node (node (lf 147339658756124) (lf 3557187619) (lf 132506252353737) (lf 3244301)) (node (lf 31337759301653) (lf 136902151184567) (lf 6241738779) (lf 3195205)) (node (lf 864779649745649816) (lf 9445602264933595545760) (lf 196819964190790) (lf 3539313)) (node (lf 128105521160359) (lf 128107132035271) (lf 13577312605488510795824) (lf 131954818023496))) (node (node (lf 10134659219) (lf 103915996881045) (lf 1531274456545771540) (lf 3277079)) (node (lf 221203) (lf 4094058539) (lf 123160135106764) (lf 3424597)) (node (lf 3020234789) (lf 5704818755) (lf 132506789404841) (lf 3219847)) (node (lf 4094009381) (lf 7315529805) (lf 25233924152) (lf 1884262))) (node (node (lf 99516339658901) (lf 104465954168998) (lf 122609976533143) (lf 3227943)) (node (lf 14832345237) (lf 105565801250972) (lf 15101321375) (lf 3375457)) (node (lf 56628540203047) (lf 47834058006599) (lf 7584194637) (lf 105564391079976)) (node (lf 4228243495) (lf 7449747535) (lf 1827007) (lf 4228243495)))) (node (node (node (lf 13020446866) (lf 11216124835161333678124) (lf 62127843418185) (lf 3416479)) (node (lf 118208171548823) (lf 66524279119913) (lf 119311307448473) (lf 3359035)) (node (lf 53328528793625) (lf 11806208975238511067168) (lf 8302034753247350751392) (lf 3441003)) (node (lf 31339370061861) (lf 1035945575865442498) (lf 132507192058031) (lf 126456051843126))) (node (node (lf 13691617436) (lf 3691405331) (lf 5839167571) (lf 3162383)) (node (lf 10330428900450345598984) (lf 106115288703145) (lf 1558297154291318810) (lf 3227975)) (node (lf 2617548835) (lf 1597507) (lf 1612349146650951718) (lf 3473779)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 132507192074449) (lf 126458065109076))) (node (node (lf 29138736029715) (lf 103366241058964) (lf 120960776315076) (lf 3522841)) (node (lf 6241394717) (lf 1414163271698956314) (lf 1826911) (lf 3359063)) (node (lf 99517145063587) (lf 5704884293) (lf 136905372803273) (lf 98966247473176)) (node (lf 11879686309) (lf 14027432139) (lf 136904835801273) (lf 11879686309))) (node (node (lf 954848893111279762) (lf 104465886920854) (lf 999917878962077846) (lf 3522857)) (node (lf 4228128799) (lf 4362592287) (lf 1843297) (lf 3490145)) (node (lf 96218610196643) (lf 56630687948871) (lf 7584194637) (lf 123156577386536)) (node (lf 12819243183) (lf 7449862223) (lf 17249018049) (lf 12819243183)))) (node (node (node (lf 145140366901257) (lf 106114751766697) (lf 12396716465226540220488) (lf 3547567)) (node (lf 118209782145171) (lf 66524816023577) (lf 136904298930329) (lf 3350935)) (node (lf 53330676293661) (lf 106115691323553) (lf 9445746396616225063072) (lf 3285391)) (node (lf 10920724719606218145800) (lf 44535120453641) (lf 16040911023) (lf 116561118134336))) (node (node (lf 1695903) (lf 31339638579237) (lf 712787) (lf 3293455)) (node (lf 101715631349911) (lf 136901614280873) (lf 6510321741) (lf 3424585)) (node (lf 11208532131) (lf 11880072519325024026691) (lf 131407143297191) (lf 3375481)) (node (lf 25841543503907) (lf 8560262142083443753096) (lf 9445818464107210014896) (lf 126458199326806))) (node (node (lf 46731190542357) (lf 93694038668630720082395158) (lf 120960574849172) (lf 3522847)) (node (lf 85837127663781805736280084) (lf 4362575901) (lf 53332690001999) (lf 3490135)) (node (lf 1368103) (lf 117111747322053) (lf 1080992019110232232) (lf 116558433779736)) (node (lf 15906218149) (lf 15906513101) (lf 136904768684216) (lf 15906218149))) (node (node (lf 30238650343447) (lf 31339772813337) (lf 136903762043093) (lf 3309873)) (node (lf 6375596055) (lf 4228309023) (lf 12986944728738600452128) (lf 3391845)) (node (lf 127005338443943) (lf 113812943986883) (lf 15906472108) (lf 105565196386356)) (node (lf 16040452263) (lf 16040730831) (lf 141303956250849) (lf 16040452263)))) (node (node (node (lf 13423018121) (lf 864788446912544936) (lf 132505178595529) (lf 3227913)) (node (lf 963870386419851410) (lf 101717107974297) (lf 6376104019) (lf 3522881)) (node (lf 123705863954585) (lf 141300197728417) (lf 23891312676) (lf 3441009)) (node (lf 128104447402149) (lf 1477224663142154248) (lf 62129856716849) (lf 116561655005256))) (node (node (lf 5570207763) (lf 11363464596172608782372) (lf 679955) (lf 3227925)) (node (lf 7969822190145161576584) (lf 136902151184537) (lf 53332555767885) (lf 3211601)) (node (lf 29139809902627) (lf 1613893) (lf 127558852591782) (lf 3473785)) (node (lf 3020251173) (lf 13826097355) (lf 679987) (lf 131956428636256))) (node (node (lf 10182981059645553156114) (lf 11437260579116744491030) (lf 1540278906820018198) (lf 3522851)) (node (lf 10805813397) (lf 106115557138605) (lf 123710025162959) (lf 3440987)) (node (lf 56628003282983) (lf 116561924391109) (lf 199018987487306) (lf 131951596797976)) (node (lf 3288719403) (lf 8707854109071898132676) (lf 2105535) (lf 3288719403))) (node (node (lf 47832447049751) (lf 66524816023607) (lf 123709622509721) (lf 3506485)) (node (lf 12819112095) (lf 12953575599) (lf 1585320401323032608) (lf 3539301)) (node (lf 127005875298467) (lf 127007486189767) (lf 7584210991) (lf 123157382692916)) (node (lf 62125695688745) (lf 16040714439) (lf 3162371) (lf 62125695688745))))) (node (node (node (node (lf 1335443) (lf 62126769446953) (lf 62127843434569) (lf 3260675)) (node (lf 100615582834835) (lf 35737953542169) (lf 136904298930389) (lf 3473719)) (node (lf 8191210140627843104918) (lf 1581121) (lf 123710025113761) (lf 3506535)) (node (lf 1384489) (lf 127008023109831) (lf 13503521126143398363182) (lf 116560447045686))) (node (node (lf 1417373) (lf 3557187603) (lf 1008921229322191048) (lf 3260685)) (node (lf 18143619768329) (lf 101717107875993) (lf 6376022043) (lf 3227973)) (node (lf 1008894837821505688) (lf 9445602264933595480224) (lf 196819964190758) (lf 3359091)) (node (lf 6789194545579406164104) (lf 128106595147913) (lf 1657386792661942320) (lf 1638472))) (node (node (lf 10403094675) (lf 103366442524836) (lf 1531270608053633044) (lf 3326231)) (node (lf 1286173) (lf 4228276267) (lf 123160135106716) (lf 3473749)) (node (lf 3557105701) (lf 46734412161093) (lf 136904835915977) (lf 3416479)) (node (lf 7315234853) (lf 6241755205) (lf 25233924152) (lf 1966192))) (node (node (lf 117110136316053) (lf 104465954168982) (lf 122060287959238) (lf 3309863)) (node (lf 14832607389) (lf 1564735) (lf 14967038159) (lf 3408225)) (node (lf 10846928735012546469922) (lf 56630151028807) (lf 7584194605) (lf 109962437656616)) (node (lf 7449468967) (lf 5302214727) (lf 140753462083774) (lf 7449468967)))) (node (node (node (lf 1122313) (lf 106114751783081) (lf 62128917192781) (lf 3449251)) (node (lf 118209782161559) (lf 66524279119897) (lf 136903762026649) (lf 3391803)) (node (lf 53330676293663) (lf 11806208974138999439392) (lf 9445746397716005191840) (lf 3457387)) (node (lf 31338833158153) (lf 1646665) (lf 16175194319) (lf 131953610063926))) (node (node (lf 385055) (lf 417827) (lf 696403) (lf 3211535)) (node (lf 10330428900450345582600) (lf 106115288703129) (lf 1558297153620230170) (lf 3342663)) (node (lf 2885984291) (lf 4765294659) (lf 131407277777095) (lf 3506547)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 132507192074417) (lf 136353669906516))) (node (node (lf 46730922074131) (lf 846777897163456660) (lf 990910679573102740) (lf 3440925)) (node (lf 4093878293) (lf 1548349) (lf 6510338135) (lf 3408215)) (node (lf 99517413531813) (lf 11953868503918762827842) (lf 136905372803241) (lf 100065759117336)) (node (lf 12685025453) (lf 15906480331) (lf 140754200363224) (lf 12685025453))) (node (node (lf 954862087519248530) (lf 1515577) (lf 122060220711062) (lf 3457325)) (node (lf 6375612447) (lf 35738356211759) (lf 53332690051153) (lf 3514795)) (node (lf 100616656707747) (lf 12027664488512367419458) (lf 7584194605) (lf 131952670539816)) (node (lf 16040468655) (lf 14027448523) (lf 17248952545) (lf 16040468655)))) (node (node (node (lf 145140367032329) (lf 132503030833321) (lf 12396716473473078771788) (lf 3383707)) (node (lf 118209782210711) (lf 66524279021593) (lf 136903761928345) (lf 3375425)) (node (lf 53330676293657) (lf 106115557171377) (lf 7315431461) (lf 3309935)) (node (lf 10920724719606218129416) (lf 44535120437257) (lf 1080995317645164718) (lf 117660629778496))) (node (node (lf 1695919) (lf 31339638579221) (lf 5839151171) (lf 3326223)) (node (lf 119307817394327) (lf 136901614280857) (lf 6510321693) (lf 3457353)) (node (lf 11476983971) (lf 13356277955) (lf 130857454854342) (lf 3408249)) (node (lf 368683) (lf 630859) (lf 9445818464107209818288) (lf 131955757547606))) (node (node (lf 46732801155093) (lf 11437260579666835947558) (lf 1761367) (lf 3178785)) (node (lf 10537361557) (lf 4094074925) (lf 53332690001951) (lf 3539287)) (node (lf 30239321546787) (lf 112163609419970) (lf 1117020816129196200) (lf 117657945423896)) (node (lf 15906349229) (lf 14832738501) (lf 1153058409375531192) (lf 15906349229))) (node (node (lf 47830836387863) (lf 66524279136309) (lf 119311441764505) (lf 3375413)) (node (lf 6375858207) (lf 106115691372719) (lf 1585320401457348640) (lf 3424613)) (node (lf 127005875314855) (lf 118210990497987) (lf 1957999) (lf 109963242962996)) (node (lf 16040583343) (lf 14966972619) (lf 141303956250817) (lf 16040583343)))) (node (node (node (lf 13423149193) (lf 1080961229026328744) (lf 132506252353743) (lf 3326217)) (node (lf 1253401) (lf 136901614297269) (lf 6376104011) (lf 3547567)) (node (lf 123708011454623) (lf 141300197630113) (lf 195720318058532) (lf 3457393)) (node (lf 101716705222823) (lf 1477224663142137864) (lf 1657386792662171728) (lf 117661166649416))) (node (node (lf 1812127763) (lf 11363464596172608782356) (lf 1744981) (lf 3277077)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 53332555767837) (lf 3342673)) (node (lf 2751766563) (lf 46734143692867) (lf 130857387475110) (lf 3506553)) (node (lf 3288703013) (lf 5167996997) (lf 24830951474) (lf 136354475212896))) (node (node (lf 99516071190675) (lf 105015777091735) (lf 122610110881991) (lf 3178789)) (node (lf 12684894365) (lf 106115557138589) (lf 15101321431) (lf 3473755)) (node (lf 56628540153895) (lf 1630279) (lf 199018987487274) (lf 1245208)) (node (lf 3288719399) (lf 1695823) (lf 17248936159) (lf 3288719399))) (node (node (lf 10256632915856673923090) (lf 31339772715033) (lf 136903762043081) (lf 3522869)) (node (lf 14966595743) (lf 12953575583) (lf 123710025212065) (lf 3359079)) (node (lf 127005875364007) (lf 127008023060679) (lf 62129856897103) (lf 131953475846196)) (node (lf 62126769446959) (lf 16040845519) (lf 3187075) (lf 62126769446959))))) (node (node (node (node (lf 1597587) (lf 11215908654132681343016) (lf 62128917192783) (lf 3326211)) (node (lf 118207768879251) (lf 66524816023605) (lf 123709622493337) (lf 3506487)) (node (lf 1318945) (lf 11806208975238779568176) (lf 141302345474209) (lf 3539303)) (node (lf 31338833174565) (lf 963883583378350274) (lf 16175194343) (lf 117659958689846))) (node (node (lf 1679517) (lf 450611) (lf 1080978823360118984) (lf 3293453)) (node (lf 10330428900450345598996) (lf 136901614297257) (lf 1558297154291384394) (lf 3342661)) (node (lf 1008911880453079196) (lf 9445602264933327044768) (lf 196819494158374) (lf 3391859)) (node (lf 8560118009301034123428) (lf 128107132035269) (lf 1657386792527724592) (lf 117661971955796))) (node (node (lf 84672462880915) (lf 103366442524820) (lf 1531274456545656852) (lf 3408153)) (node (lf 2214830101) (lf 1414164371881738282) (lf 123160135041180) (lf 3490133)) (node (lf 3557138469) (lf 5167980613) (lf 136904835915945) (lf 3383707)) (node (lf 7315365933) (lf 7315497029) (lf 25233924152) (lf 2031736))) (node (node (lf 117110136348821) (lf 101167352037526) (lf 122060287959190) (lf 3424553)) (node (lf 1302559) (lf 4362592311) (lf 14967038111) (lf 3440993)) (node (lf 10847144907794660253730) (lf 56630687899719) (lf 893005) (lf 116559507521576)) (node (lf 7449600047) (lf 6375989319) (lf 17249018097) (lf 7449600047)))) (node (node (node (lf 40134926082057) (lf 132503030849705) (lf 62128917192777) (lf 3482023)) (node (lf 100615985488019) (lf 35737953443865) (lf 136904298930377) (lf 3440955)) (node (lf 35736342732825) (lf 106115691389089) (lf 9445746397716005126304) (lf 3211631)) (node (lf 10920724719606218145828) (lf 44535120453701) (lf 16175194287) (lf 1490998))) (node (node (lf 148439304618014) (lf 417811) (lf 5704933443) (lf 3244303)) (node (lf 88520954929301) (lf 136902151184565) (lf 1810525) (lf 3375433)) (node (lf 3422871587) (lf 5033730115) (lf 131407277777063) (lf 3539315)) (node (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 132507191877809) (lf 1736788))) (node (node (lf 46732801122323) (lf 1499191) (lf 120960776315028) (lf 3490077)) (node (lf 6241361941) (lf 4362575925) (lf 6510338127) (lf 3424599)) (node (lf 94569275629730) (lf 112713432342723) (lf 132506789159081) (lf 105563317338136)) (node (lf 15906250925) (lf 14027432133) (lf 140754200363192) (lf 15906250925))) (node (node (lf 1237015) (lf 35737953558581) (lf 123709622509781) (lf 3178801)) (node (lf 2080595991) (lf 35738356211743) (lf 53332555735073) (lf 3539297)) (node (lf 127004935774371) (lf 12027736546106405347394) (lf 16108069068) (lf 1376296)) (node (lf 12819226795) (lf 14027448519) (lf 17248952513) (lf 12819226795)))) (node (node (node (lf 110512261243017) (lf 132504104607917) (lf 114912858317001) (lf 3178761)) (node (lf 819742003801809042) (lf 106115288719541) (lf 8265118743802991411352) (lf 3440961)) (node (lf 10625756950164884652056) (lf 141300197728441) (lf 23891640388) (lf 3375473)) (node (lf 97318121824421) (lf 1477224663142154308) (lf 1974385) (lf 126456722931776))) (node (node (lf 13825851550) (lf 29140480991253) (lf 5839151123) (lf 3473683)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 6241820749) (lf 3490121)) (node (lf 93469629776035) (lf 13624729795) (lf 130857454854310) (lf 3424633)) (node (lf 385067) (lf 647243) (lf 9445818464106941382832) (lf 136353804124246))) (node (node (lf 46732801187861) (lf 11437260579666835947542) (lf 1540282755446358086) (lf 3277089)) (node (lf 12684861595) (lf 4094074909) (lf 6376054863) (lf 3359067)) (node (lf 56627600613411) (lf 116561655931074) (lf 1117024664621220008) (lf 123155503644696)) (node (lf 8707709976289488486564) (lf 15906480325) (lf 2105583) (lf 8707709976289488486564))) (node (node (lf 47832447000599) (lf 35737953558569) (lf 123709622509769) (lf 3391797)) (node (lf 86441664369572614550798358) (lf 106115691372703) (lf 12986944728738600452128) (lf 3457381)) (node (lf 100617059360931) (lf 127007083520195) (lf 7584211047) (lf 116560312827956)) (node (lf 1450033) (lf 16040714443) (lf 141303956119745) (lf 1450033)))) (node (node (node (lf 368669) (lf 3691421747) (lf 123709085556937) (lf 3178765)) (node (lf 18143619768341) (lf 106115288719529) (lf 6241804363) (lf 3490115)) (node (lf 106113677893785) (lf 7121298999747529801888) (lf 1892455) (lf 3482023)) (node (lf 128104984289447) (lf 128106595147973) (lf 1657386792662171696) (lf 123158724870216))) (node (node (lf 3422740499) (lf 11363446580124630417428) (lf 46734814781461) (lf 3211543)) (node (lf 237595) (lf 7084382990303170461848) (lf 123709890928845) (lf 3375445)) (node (lf 3557072931) (lf 4899512387) (lf 136905372803303) (lf 3539321)) (node (lf 4094042157) (lf 5436448837) (lf 3080313) (lf 1835104))) (node (node (lf 117108257235091) (lf 101717107859607) (lf 122610110881943) (lf 3227941)) (node (lf 14832378013) (lf 105565801316524) (lf 123710025162911) (lf 3490139)) (node (lf 56628003266595) (lf 47833655337027) (lf 1941613) (lf 98967321215016)) (node (lf 4228259887) (lf 5436465223) (lf 1958111) (lf 4228259887))) (node (node (lf 10256777031044749778962) (lf 66524279136297) (lf 119311441666201) (lf 3359031)) (node (lf 12819095703) (lf 12819292335) (lf 123710025179345) (lf 3408231)) (node (lf 819750800968704162) (lf 118211393151171) (lf 62129856897071) (lf 1474612)) (node (lf 35737416605737) (lf 1712209) (lf 3195139) (lf 35737416605737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cca3e4c14b0491 0x16f42e087250e8e 0x1f36316802e8f97 0xbc2ff87430c59) (w 0x5840b187cf8006 0x1f4e1be84648fa3 0x1b2c30a87330b7d 0x1f5e3a3867e8fab)) (q (w 0x1d0430f47d98e66 0x1f6e00180230bf6 0x14922fdc5fb0005 0x180431047dd8aee) (w 0x188631686018046 0x1afa316c47f08d1 0x1b0422147df8c2a 0x19dc11e47e18c16))) (q (q (w 0x1f7c36547e38c16 0x1f960ae82548fbf 0x1bda3f3c07704ad 0x1fae28b87e98c1e) (w 0x1c0a3f6c0490885 0x1fc634287ef8e3e 0x1bcc3f9c7450e69 0x1fde0fa80368feb)) (q (w 0xda3fcc5610ab9 0x1fda3fdc59307f6 0x11cc23347f787f6 0x1ffe21685bc8ffb) (w 0x113a400c2db0055 0x124c2e8480380c2 0xd2428d48058bd2 0x20263a386fc900f)))) (q (q (q (w 0x57411f85270cea 0x1732405c21f04e2 0x99a406c53f0be6 0x1fcc33b480f853a) (w 0x115a408c5c50fe7 0x204e21984d706d6 0x173a355c7310d55 0x148a40ac2af0bea)) (q (w 0x205e1b5845707d6 0x2066307873b0b8d 0x19a235bc6110d6d 0xa8c2e848199032) (w 0x207639985c69037 0x173a345c6150d15 0x1cc4331481f8546 0x1ad438f873a8cc7))) (q (q (w 0x208e1b285229043 0x209639b87390e35 0x11e4413c5e90b99 0x20ae3f486789053) (w 0x173a416c2b30ba5 0x1d14360482f8bd6 0x19ee376867a9063 0x20ce37b871f0d89)) (q (w 0x20de28d8835888a 0x99a41cc6110d8d 0x1cd42e1483b8532 0x20fe360860b107b) (w 0x8ea33ec6130cf9 0x86419448419022 0x211626e84669087 0x20640c8484788de))))) (q (q (q (q (w 0x212614b82649033 0x1bfa422c4791089 0xbe4132484b8c16 0x213e0ba8266909b) (w 0x1742426c2a31099 0x11cc2e9485188e6 0x215615c85ce90a7 0x21662f588578a8e)) (q (w 0x16f433a87470e49 0x19a6307866890b7 0x149242ec29d04c9 0xc9a42fc73b0fde) (w 0x154441648618432 0x218e3068736905b 0x19fe33f87470d29 0x192234ac3530895))) (q (q (w 0x219639e86498dda 0x1ac4433c7450de5 0x19de3a2867690d3 0x1846308873d0b85) (w 0x1742435c2af0ba1 0x14fc2e6486d853a 0x183630686e690df 0x20ea438c1f1006d)) (q (w 0xbe4424487382ea 0x21de1be853490eb 0x149a43cc1750a6d 0x20d4403487b86ce) (w 0x199e39c866690fb 0x149a335c6130cd5 0x21fe40e86150dfa 0xe22440c29d0ba5)))) (q (q (q (w 0x16ec2224883866a 0x1b043a286e4910b 0x222620784f8910f 0x166e185859b09f1) (w 0x182601786090c69 0x218231ac2ab1085 0xd9c29148438556 0x223610281949117)) (q (w 0x1b3a447c7470d95 0x54c13346cf8e72 0x183c37b851a9123 0x173a37bc6c50c1f) (w 0xad42e84893856a 0x225e4188734912b 0x13d244cc35d0a79 0x162429a489b899a))) (q (q (w 0x227e1bc846a913b 0x16fa35ac71f0d69 0x1114360860b0e6a 0x11fc1bc84689143) (w 0x22960b581aa9147 0x14da453c7f50b7d 0x161c29a48a98a82 0x22b61bd85349157)) (q (w 0x22be15b81210175 0x22c62c6841b0b6d 0xe8623383a108d9 0x16da459c00f0159) (w 0xf541ac48b58b16 0x15ce1ec8572916f 0x98a44ec3851139 0x97c12448b9853e)))))) (q (q (q (q (q (w 0x9416f48bb8266 0x20ac28c42df85c2 0x18b6046862c85c3 0x20ae1dc83b50fb5) (w 0x12a425380bf0186 0x110245ec1b50372 0xd2445fc5171066 0x230e02a823c9183)) (q (w 0x110a462c2f9064d 0x115a463c73d1072 0x17f42fd48c986ce 0x15441a85168bf7) (w 0x232e1a485168bfb 0x10ac466c0550885 0x234614685c2919f 0x232a30fc61f0045))) (q (q (w 0xb3c11d48d38ac2 0x8f246ac2870442 0xbbc185405180a2 0x87c12b48d7821a) (w 0x70c0de830c91b3 0x237603b845a91b7 0x116246fc1bd0b4d 0x188401748e1899a)) (q (w 0x17fe3a185fe8c43 0x16f2471c5610a2d 0x12412448e5844e 0x159c1a5851691cf) (w 0x10bc21887da91d3 0x23b60ae852691d7 0x1dc477c2e704ad 0xcfc1af839891e3)))) (q (q (q (w 0x23d61a3851691e7 0x169a47bc2950b8d 0x103c2ce48f9881e 0x23f614e824491f7) (w 0x146247fc22704ad 0x184c34d49018de2 0x232c1a488348c27 0x240e14985c48d37)) (q (w 0x1cd430586f30a31 0x5ec29e46f38b86 0x241e21587ca920b 0x13e2484c8a70a31) (w 0x10ac221490b8216 0x243e15985ce921b 0x148a453c8a7100d 0x133427849118aea))) (q (q (w 0x110248ac40f1227 0xd2422049178856 0x246e102859e9233 0x1164308c6110da5) (w 0x247e03b8458923b 0x248639d87e91195 0x1cca41fc83f1219 0x45427a4923911e)) (q (w 0x249e0a2823e924b 0x1b2c30a86e309e9 0x1dc08a84590d97 0x13d430687369253) (w 0xa4c306c1150b86 0x115c3ef84408e6f 0x24ae21583670692 0x24b636687450e4d))))) (q (q (q (q (w 0x1c942de492f91ca 0x1bb434346158c2a 0xb3c16447258da6 0x24ce0b085249263) (w 0x171249ac08d0175 0x1ce438048c7918e 0x1a0e39c86828e03 0x13c2425c84b0e4d)) (q (w 0x5742924937881e 0x24ee23e85d29273 0xdf42a2847d0761 0x182c3608918927b) (w 0x1b0624088948c17 0x114249fc1450a31 0x24424a0c0490676 0x87c11d491186ba))) (q (q (w 0x25162bb85229287 0x2f24a3c1450475 0x1d1c38b494980ca 0x253644786e29297) (w 0x1baa4a7c2a3064d 0x15d42da46eb8dda 0x1c7c381852292a3 0xd9c381c4570da2)) (q (w 0x25561b3845a92a7 0x1cd2317c62f005d 0x1462305c5bf0c16 0x19ec11e49578ac2) (w 0x225c220467b8d8e 0x1c7c38e46c78b7e 0x1b4234cc69912b3 0x45427d495b8fde)))) (q (q (q (w 0x1a74344495d881e 0x257e23887d28d13 0x21aa359c7390d65 0x17d443749618bea) (w 0x25962f585d092c7 0x145a37ac7390de9 0x1ce436148339066 0x259e10285a68d87)) (q (w 0x11024b4c56d0a31 0x88411d46f78dee 0x15b410185a692d7 0x18c4389864292db) (w 0x115a318c02f00fa 0x1caa321c5bd125a 0x1d0431547eb8fd6 0x16f442585228c57))) (q (q (w 0x24b448f474186ce 0x3fc236484b91ca 0xd243f587fe91cb 0x1ffe239844e8fd7) (w 0x16da48cc42d1231 0xe62496c20f0b1e 0xe3c278486990d2 0x1c9e39385bc871f)) (q (w 0x22fe1a4842d117d 0x9524b7c54d121d 0x9dc113897185ce 0xf4e1e9842492e7) (w 0x25d617b808904c9 0x92412280e100d5 0x25e62f385cc92ef 0x36c09380fd08cd))))))) (q (q (q (q (q (q (w 0x2ec1d2846892f7 0xe96154808d12f6 0x13e44bdc3df08ad 0x5d413144d389a6) (w 0x15bc014857092fb 0x17e421185b68adf 0x24ee2a8893a8ae3 0x173a37ec94b0df9)) (q (w 0x15442e9494b8a9a 0x26060a9825892ff 0x1dc3a949838a76 0x261e00b80b6930b) (w 0x26262a884950ba9 0x952351c7430d45 0x1a924c5c1df03ba 0x17fc00146a58e62))) (q (q (w 0x1c7438f86e88bff 0x263621984568e3b 0x189e01186e10c4d 0x263e0f381e504a9) (w 0x17924c8c4cb0bc9 0x18ac017499389c2 0x1c263a287088c57 0x1c324cac0170179)) (q (w 0x9cc3f3470d8e3e 0x266600b83b0932f 0x2ea4cdc3ef0a69 0xa844ba499d802e) (w 0x262615e898892eb 0xa4cfc5771115 0x181400146038c06 0xe30380028c0b)))) (q (q (q (w 0x8a303c6250045 0x18a401146238c46 0xbe319802e8047 0x34a020c6370081) (w 0x193c06946258c9a 0x18a632880f681a7 0x4c207bc65301ed 0x196c09846338cb2)) (q (w 0x72633681c88263 0x16f2199c69f0665 0x1ca42de46378e56 0x193e39685bc8c9b) (w 0x7222dec72f0b79 0x1bb436941c98e3e 0x194e37686de8ca3 0xcca069c6ed01a5))) (q (q (w 0x1a7432543338dda 0x196634e86908c97 0x4c207bc69d01ed 0x1d1c36b41318d3a) (w 0x18ce3a386328cb7 0x1b62336c7450d19 0x1d14393468d8e8a 0x193639c864c8d23)) (q (w 0x186a31cc7430c71 0x1cc431d461b8e62 0x190639886408c77 0x180a32fc7310cbd) (w 0x1c4c30246038e62 0x181e38986068c0b 0x1872017c6e1005d 0x1a4c322461d8d26))))) (q (q (q (q (w 0xe34980028c8b 0x1462011c6930045 0xa3c18646938286 0xa0c4a3469d822a) (w 0x15142e9469f8442 0x53a36bc4890da7 0x1b66124824703a2 0x99236fc00500c2)) (q (w 0x38c22546e18126 0x9dc3a646ed88a2 0x9e43a44713851e 0x262389c7130ec2) (w 0x3c1cd471f8202 0x15dc2ad4727881e 0xfe41fa83388e53 0x1cae2a0853487eb))) (q (q (w 0x4920bcc1790a79 0xb74123472d81fa 0x101c310472f80ce 0xfe41d84731881a) (w 0x139c01b473987e2 0x89c12a474389ca 0x1a7e167869e8e8b 0x1d1e3b1828b0ee5)) (q (w 0x1d1c14882870ebd 0x251e21984588e8f 0x1cd24d0c4cd0ef1 0xd2c22049a38d22) (w 0x1ab24d3c4bb134b 0xf961f2836f0006 0x7224d4c5690d25 0xaec2e841c98ad2)))) (q (q (q (w 0xaa424a85d09357 0x26be2a285cc935b 0x18ec31149b18912 0x26d624689aa9367) (w 0x9924dbc0c30fb5 0xaa42e849b980de 0x7224dec48d1377 0x50c16881ff036a)) (q (w 0x7fe29f85ce8393 0x181602c86050c79 0x170204fc09f09e9 0x12c422149bf8516) (w 0xb1a4e1c0551383 0xb1e34786db117a 0x169236dc8870881 0x3043e748bd840a))) (q (q (w 0x1a724e2c43b0872 0x4ac0b4469d840a 0x8ea0b4c1950326 0x9920a0c2d50282) (w 0x81418342d5811a 0x12cc20484f0938f 0x56c0ab87ce8813 0x272e21c86909393)) (q (w 0x11d44e6c08d08cd 0x146c4a0823e939f 0x5144a0c8670cee 0x274e23985cc93a3) (w 0xdc23a3c7470b81 0x10ec3014371865a 0x26ae24089aa93ab 0x275e21784310bf5)))))) (q (q (q (q (q (w 0x10fe11f843f0a35 0x18020a0c2210281 0x269225dc4bd0976 0xcec28e49a5896e) (w 0x514408896a8a3b 0x15ac206859c9023 0x2766007839c92d7 0x11624edc00f0325)) (q (w 0x12544d749dd8856 0x278623e89ae93bf 0x278e0f081e5031d 0x26ea4f2c385006d) (w 0x185448049e78902 0x19e43f488069203 0x10bc21885fe93d3 0x10c62a08876885f))) (q (q (w 0x115a4f5c0530159 0x152c2ea43e987d2 0x27b63f786368bab 0x1162408c28b1021) (w 0x113a4f7c437007a 0x26cc02c49f18092 0x27ce24685d09367 0x27d620183630735)) (q (w 0x249a4fbc0df0179 0x142493c7350cee 0x26fa028c22105ae 0x1f643a24927924e) (w 0xe723ecc15d0b82 0xdc6007839b06e2 0x14f24dfc17704c5 0x54c44c49f982fa)))) (q (q (q (w 0x27f605f84a893f7 0x103c49b80cb09f1 0x27f625a89fc926f 0x27fe25e80571219) (w 0x280619a839f06a9 0x13e4204810b0c41 0x196e32d86e29407 0x1b4a371c47d0fa5)) (q (w 0x1aa41b646d3892a 0x281e2a28876940b 0x1aba504c42b08ad 0x10d422b46af911e) (w 0x283623a844e9417 0x282a507c4710895 0x10b4220435f86be 0x10341e3859c9423))) (q (q (w 0x13c407684fa9427 0x285630d862281db 0x1d1250bc6930c01 0x4541854a1982ba) (w 0x64a50ec28f1437 0x169a50fc1e103ca 0x61c1834a218402 0x1f4e23b87d29447)) (q (w 0x82a512c47b1399 0x289e0ca819103ba 0x18da514c9590b39 0x136c01b4a2b8fd2) (w 0x5144ab4a2d89be 0x28be25f835492af 0x28c633c87e912ad 0xc1a461c2851185))))) (q (q (q (q (w 0x20e43274a3383fa 0x28de0e6821c946b 0x28e6055864b0da9 0x8f248ec42b1239) (w 0x1fce02a88d10fe6 0x12a251dc2170b69 0xa8405e4a3d885a 0x10842894a3f8242)) (q (w 0x11a41fc88828a27 0x290e39788009483 0x291612b81e304b1 0x18041f380f50f99) (w 0x291e239846487cf 0x1a42524c29d04c5 0x28ac28b4a4b8446 0xef61de834c949b))) (q (q (w 0x95c52282ef0c55 0x104450b86ba85df 0x28ae5158956942f 0x246c527c8670e31) (w 0x294e41285c094a3 0x1f8c3404a558b3a 0x295e34886808fc7 0x270a52cc3350715)) (q (w 0xdac3e749c3885a 0x256c2934a5b86d2 0x91a52ec45b12b7 0x51c28c4a5f80ca) (w 0x298e237844e94c3 0x10ac48f87df1199 0xd2c1a187da8fbf 0x221e44384f494cb)))) (q (q (q (w 0x49a533c115119e 0x29a605e80b901f2 0x201a535c2bd0ba1 0x27a411f4a6d828a) (w 0xffc4a849e9828a 0xe74292855f03ee 0x1ad43f785170326 0x1a0434288670cd2)) (q (w 0x5220c9c15d0e8a 0x17dc43549518cba 0x6ba537c47910d7 0x5143794a718432) (w 0x29d608884fa94e7 0x9a253bc4330f95 0x13ea53cc17105ea 0x11fc2334a7b881e))) (q (q (w 0xefc1e0891694fb 0xc2c064830694ff 0x2a0e4c585a49503 0x237242fc85f0b81) (w 0x248c48f4a8586ce 0x1ee03d8458950f 0x962544c2bb1009 0x248c22d4a8b8d12)) (q (w 0x2a3603982569247 0x1752547c17f0a79 0x1544f445d58bea 0x15433d88ce93d3) (w 0x233e2a682be8cf7 0x174a548c4cd123d 0x3e404d4a938a8e 0x285650a8010952b)))))))) (q (q (q (q (q (q (q (w 0x114254bc5430a6d 0x6f41834a9988ea 0x81420785a49537 0x13ec1f08412953b) (w 0x2a86392845a953f 0x78e0f181dd060d 0x1442551c1f10301 0xbe44be4aa58246)) (q (w 0x238621988e0954f 0xeb2554c3610731 0x3e419343ad87fe 0x1ccc44788e09557) (w 0x2abe04a826a955b 0x2772554c00f1551 0xbac07b4ab189b2 0x1d455840f78182))) (q (q (w 0x10cc26684569563 0x173255ac3671567 0x20d45364ab7891e 0x150c43c48358692) (w 0x20d602a883494db 0x2ada55cc48f135d 0x1dc0534ab78a96 0x4fc111823e9577)) (q (w 0x2afe09e87da957b 0x278c2924ac18286 0x1a4c55f49e382b6 0xacc0a746938a32) (w 0x210255fc2470496 0x16fa420c275043e 0x28a439d49a39346 0x282e1968a0a9587)))) (q (q (q (w 0x1eca562c2030c41 0x1fd44714a199432 0x25c43c74ac78b82 0x85c19049718f32) (w 0x2b2e0b985369593 0x120c2844acd8a86 0x10b43e54acf8846 0x275621c89d495a3)) (q (w 0x2b4e1ec80e50055 0x6256ac4730895 0x1aa56bc2b3056a 0x2a8c1324ad9800e) (w 0x15842ad4aa384ce 0x2b7615385ce95b7 0xb8434f4adf8a9a 0x8642d942e1828a))) (q (q (w 0xec452c83b295c3 0x2b8e032844e94b3 0x2f405d80430135 0x1a4434087e695cb) (w 0x2ba635d841295cf 0x146a575c1090611 0x9923fac5bf0fea 0xc1a0d1c26b0346)) (q (w 0x1544424aed8382 0x25da3f9c28d0fe6 0x2422442c2490086 0xfac2ce4aef8ac2) (w 0xa3c4464af187c2 0xfac1f4488d801e 0xfae14f897c87d3 0x1b1a579c06f10b9))))) (q (q (q (q (w 0x226422d4af58856 0x2b160fe8ac49133 0x187a57bc0f108b1 0x4cc0a74af98ada) (w 0x6fe0df820895f7 0x2bf61e483c309f5 0x6544ec851511f1 0x1ba433386b312b2)) (q (w 0x81420784f90dce 0x2bfe007828f022a 0x145a4cbc21f132d 0x2c0e39a8b0190ce) (w 0x22a2582c2ad14bd 0x1a4436648a98b0e 0x4ae0958518960f 0x29a1f5c2f907d5))) (q (q (w 0x4cc4bb49f193e2 0x77c1044b09800a 0x2652585c309061a 0x2c36158848b00ca) (w 0x16fa47fc2e711fd 0x5b41314aad955a 0x26d62f589b4961f 0x922545ca8b0e0d)) (q (w 0x2a8a588c0650562 0x2a8e4bb8885000a 0x2c4e046829b04cd 0x2c56007828f0329) (w 0x98a4a1c26f1285 0x96258bc29705f2 0x192c3644b19844e 0x22b645680369637)))) (q (q (q (w 0x2c761d783ef0765 0x29e2197c32f0779 0x162c56643bd853e 0xcc619883e494f3) (w 0x13121f2c28b14e5 0x2982261c4c3004e 0xa4430644c58ad2 0x27a614489e88c1b)) (q (w 0xda539c09508cd 0x5c0d74acd83e6 0x2c8607f87f6963f 0xebc1d883cf06b1) (w 0x1a7a591c38b06b3 0x1f8c3f3485b90b6 0xbf416787988fc7 0x2c9e48f875c964b))) (q (q (w 0x4a406d80170171 0x5c41314127824e 0x45444388cc8253 0x27b64f68944919b) (w 0x23ba594c08b08cd 0x89c3b848ef84de 0x2cb60be85369657 0x6aa597c47908c9)) (q (w 0x5c445c4b3182de 0x2cce21385089173 0xda048c0910015 0x16e259ac2fd05f6) (w 0x4842884b378a9e 0x2cee1bc84649673 0x26259ec0db0245 0x2d061c38b3f800e)))))) (q (q (q (q (q (w 0x9aa5a1c031006a 0x130401540938126 0x10c04b4b45897e 0x14da5a4c467168f) (w 0x2c86133853b1642 0x1194236847f012d 0x2d3607282e29697 0x9245218b4f83a2)) (q (w 0x1fc412b4a4394be 0xf442134b51928a 0x2412213c50d0a22 0x92a286c3f907fa) (w 0x7440a8490583a6 0x290e0328a4282a3 0x24d25a9c0dd14bd 0xdec29c4935854a))) (q (q (w 0x14640e3823a96ab 0x12c43de4b57828e 0x2a6e0e18a9a8f7b 0x190a0e3c1c715d9) (w 0xed43104aed86ce 0x2d6e0a5824496b3 0x98a5aec2051439 0x2d8617f8b5f82fa)) (q (w 0x12c41a486db1225 0x122415385d28db7 0x12542a94b638aa2 0x231a5b2c893112a) (w 0x2002463c42d0962 0x248c2df480185ba 0x7a410e49238856 0x2da63a1846c96cf)))) (q (q (q (w 0x2dae2c88593006d 0x2db62438b45089d 0x8725b7c3ef070d 0x3c40c4b718396) (w 0x21940544819852a 0x2a614a800f0b8e 0x25dc0358025029d 0x4a614c812890cb)) (q (w 0x1cc24bbc2dd0249 0x1634566473185a6 0x20601c808096e7 0x5f45bac9e508d9) (w 0xdc2c8899296ef 0xa644be499382fa 0x161c2f785e496f3 0x254299846c96f7))) (q (q (w 0x197c311453389ce 0x16c40e7821a96fb 0x41c05541cf8b6e 0xbdc17a803696ff) (w 0x27ae08789ea9703 0x14f25c1c1eb0b69 0x1aac3114b858706 0x2e1e1808aae8d57)) (q (w 0x24c5b58b850015 0x2545b54093970e 0x2e261c1800a970b 0x9a254bc587152d) (w 0x16445aa4b8b8112 0xdc1bf8b6896ab 0x2da610681a486ff 0xbfc2f089e50a79))))) (q (q (q (q (w 0x9a25c6cb870126 0x273c152874302e2 0x1bb40344269811a 0x11c459d406988a2) (w 0x24c2318178939f 0xd32049c17d04d6 0x1c9c3df4179801e 0x1c9e3b7875d0f8a)) (q (w 0x178c2ef8093006d 0x2dda049c4e709ca 0x17945c2826b0a66 0x255c2b08a508a67) (w 0x2cee3a1895e94a3 0x271a5c7c1f102fd 0x2fc4db49c78522 0x294e52988f8936f))) (q (q (w 0x81a5c8c0651531 0x18640084b938cde 0x44c08a8a14972b 0xe140458036942b) (w 0x9325cbc46508ce 0x11d4571424d829a 0xa441028a529733 0x30e061833094a7)) (q (w 0x2002198c22f0c29 0x52c5984b9b87aa 0x2e761e583389663 0x144a5cfc2f5064d) (w 0x160c29245138bf2 0x1f325d1c15b1743 0x2ce25d2c2f105e6 0xa0c0c84ba78bf2)))) (q (q (q (w 0x14fc4554191828a 0x1f041b387a29157 0x2d6e1598b5a8f83 0xea61d4839f08c9) (w 0x2ea640082970489 0x914125829b1679 0x238e47187c4967b 0x2eae18082ff006d)) (q (w 0xd5a5d6c5610f89 0xb8a1abc39f066a 0xd6a171c0270052 0x1e921d3c3a7079e) (w 0x1ebc5d7c7c511a6 0x2ece14b86d89763 0x2a3a5dac15d0fb9 0xac41234a8f8a8e))) (q (q (w 0x2ee601a8302976f 0x1e92498c2211261 0x28643b447278e4e 0x20041234a198f0e) (w 0x7d60fa8b829777 0x1f0c3e387d90edd 0xa6c12447d98f1e 0x2ce62f88b389707)) (q (w 0xc4618783110a21 0x1ee43e1899f0f89 0xa641244bbd8f4a 0x1ebc21587b8977f) (w 0x1e3c4cb875c9783 0x75a4cbc7b90efe 0x1f620f5c1ef03d6 0x1e3c3cc827f05ce))))))) (q (q (q (q (q (q (w 0x16d20f7c7c70ede 0x5143bf47d98422 0x1b7c54a80b89787 0x5dc01b46df817a) (w 0x2caa0bbc2630016 0xb9c3c74a958442 0x1f0c46487a49657 0x10c0054bc58f72)) (q (w 0x2f260a68244978f 0x2f2e2c981730a79 0x1b1a5e6c2270d21 0x5225e7c8a1019e) (w 0x1544504b7d96fa 0x1e0c464878a97a3 0x1e541738a1897a7 0x7042ce4a198f0e))) (q (q (w 0x1f0446e41c18b4a 0x1d623adc75b0f1a 0x9123e0c7b3123e 0x14141924bd58532) (w 0x2f6602480a697af 0xc5612483150495 0xe225edc82113b1 0x5744b94bdd87f2)) (q (w 0x2f7e2bb891a92e7 0x1dba5f0c21f1455 0xff429e4bc39786 0x17bc3ec4be387f2) (w 0x86c2da47d98b1e 0xfc41fe85b497cb 0x2fa614c824697cf 0x1ebc3b789e90eb9)))) (q (q (q (w 0x246c3b749e98f4a 0x27a64f4877e97d7 0x25ca57fcaff0eb9 0x5743c24bed8fe2) (w 0x25d401b4bef8ece 0x2fce07c842697e3 0x4ec11181570c65 0x55e33181688277)) (q (w 0x82e315866f0415 0x112c22980650931 0x2e9e23d8ba68cdf 0x25125fac9450f89) (w 0x16342f24bf786ba 0x2fee2c685b497f3 0x2ff63d283670f71 0x28a25ffc7ef0fb9))) (q (q (w 0xefc20a4a29881e 0x182435e83990736 0x3006042800a882b 0x23bc077803d0fa1) (w 0x114a01ec2271262 0xdd400540ef80c2 0x300e037826691df 0x98a602c06f0155)) (q (w 0x44c27d4c07852e 0x302e1e485169813 0xdd45c086e102ed 0x145a0bbc29706f2) (w 0x45457e84fb077e 0x1cf4375873510ce 0x2e0609e81948dc3 0x242a606c3df0a45))))) (q (q (q (q (w 0x180435e87cd0826 0x47431a490b8046 0x441ce46358bf2 0x110402b88ea981f) (w 0x8dc22248eb888e 0xaac0a681a49823 0x304e002806a834b 0x219c33b843f0d21)) (q (w 0x30561108614887f 0xcc64eb83310bf5 0x22e260bc48b15c5 0xec02c48b985ea) (w 0x36c06e82468077 0x36e13a88d880b3 0x2c120b5c16b16d1 0x23665c88c171736))) (q (q (w 0x146a5b4cbc90055 0x15ac4754b9b846e 0x166407687cc9793 0x145422240ed8afe) (w 0x187c55e823f13ae 0x7742cf4c198ad6 0x1fbc4ac857f0a4a 0x3076043800a9837)) (q (w 0x179260fc2b7064d 0xcc01a858d0606 0x2fbc3a287849843 0x25cc3f888ec97df) (w 0x1792611c3670fe3 0x309e2c78c2585f6 0xc7a577caef0f89 0xaac5dd4c298426)))) (q (q (q (w 0xdc04481a29777 0xcc01885948347 0xfdc19c800a8b2b 0x5345ea43f787f6) (w 0x302e1e28c0a9857 0x35e0e880d70055 0x27b25dcc0331771 0x308c3c74c2d8442)) (q (w 0x308e3d2876f0f32 0x3fc617c007012d 0x4e443e4c318712 0xd2412382450092) (w 0x26ee24989ba90fb 0x19415a848d0dbd 0x30ce09c88e68dbf 0x1bf648d86fd1271))) (q (q (w 0x92a48dcbed1271 0x1b62125c1cb039a 0xabc4b24bed978e 0x202e02a880a986b) (w 0xf261bc3491499 0xa243a6403d85ce 0x28d4220427184e2 0x30e614e8aa2946b)) (q (w 0x16e261dc3491469 0x91a2dcc3d907a2 0x174a3f6c5bb0fda 0x3540354c3d857a) (w 0xb8c06b4045808a 0x11602282470492 0x1ae1138a5712e5 0x173206ac42b1069)))))) (q (q (q (q (q (w 0x9e447840d788f2 0xa742e748f1844e 0x19fe33f88f0987f 0x31063a782e70e99) (w 0x1f8e02a82730fc5 0x230a4c2c9850f4d 0x230e1678c150cea 0x1e4c3a988f10f09)) (q (w 0x1f043c54c438f4e 0xeb61ae83ac8f83 0x58e2c181630a49 0x1492622c57d0f99) (w 0x13d2623c57f02be 0xadc58f4c49821a 0x1f3462385fa963f 0x2b4a625c6010c3e))) (q (q (w 0x17bc61341d583aa 0x27960be89e495a7 0x692613c4dd1449 0x12c448941a58426) (w 0xe9624a83a49227 0x3062215c42b0db5 0x87c3f146db8ada 0x68e09481a28fc7)) (q (w 0x110a530c56d14c1 0x108c4cc4c1980ae 0x12544bc49998922 0x154456e4c4d8a96) (w 0x8f409f860495bb 0x1752137c26f1286 0x16ca2eac2bb092a 0x18162db83d387a6)))) (q (q (q (w 0x23c24a1cc230f71 0x23b2392c91f0e4a 0x7a40c14c238dfe 0x174a627c1af0356) (w 0x30f2628c4950a96 0x180261ec4950aa2 0x44427a4c099812 0x167c34c830c8223)) (q (w 0xbb40fe830a8d33 0x1e645f587c485db 0x1dbc2bb86fc97d7 0x25ba37ec7990f1e) (w 0xaec24b496f8bce 0x37409244978b9a 0x314e19380dd8642 0x30e21adc3d706b5))) (q (q (w 0x30142364c398272 0x1f14528876e980b 0x25fa528c77f0f32 0x234c3cf497f854e) (w 0xf3c214479f8f76 0x20d23ddc3b1075e 0x1dfc3b787a50b76 0x27a63d7875d13d2)) (q (w 0x1e643b789730f1d 0x315e0b881ac98ab 0x60c0d6420f841e 0xae42fa894a98b3) (w 0x84417a8c529297 0x29ac2a985cc98a7 0x3543ae4a6b8926 0x1ebc3d2877f0ede))))) (q (q (q (q (w 0xfbc28840d58f72 0x201615a880498b7 0x14ee29d8acd0a69 0x1dfa4bec2a712f9) (w 0x1f143c7876f17c2 0x21c43fb853697c3 0xe1459747f78a76 0x13fc28185cc98bb)) (q (w 0x7b40f4853698bf 0xfe41fe853483db 0x318e2fa881e98c3 0x1efa632c2b50da5) (w 0x1e643b787a515fe 0x219643286d895ff 0x9f403b8a8b11d9 0x1f0a545c36702ba))) (q (q (w 0x12244164c679286 0x7fe2f381fe98d3 0x1d74173867f16b9 0x1efc3c787b90ede) (w 0x31ae0b985388cff 0x16fa518ca310d3d 0x1f12561c5611586 0xf943b74c6d95b6)) (q (w 0x2c0c2df43e58efe 0x8540a681ae9607 0xd741c98c0498df 0x301614d82648727) (w 0x21ee3d2887b0f71 0xc5e18b831b15c9 0x13c218dc3770671 0x26721e2c3c5077e)))) (q (q (q (w 0x148c3e1499d856e 0x24160ea890498e3 0x83e1528017041d 0x2d52639c17d1151) (w 0x9b442f4b5582ea 0x6a40d7815318eb 0x6be3cf87a88353 0x1e7e3bd89570ed5)) (q (w 0x28223d4c54918d5 0x1a0c367825513f6 0x282652788f893f7 0xc1a527c57f0a49) (w 0x31ae562860105a2 0x2b0a03dc4d500f5 0x22460244d58af2 0x30165408c6a9587))) (q (q (w 0x31ae10185650b3d 0x268a63bc1530a49 0x22c53e4c79844e 0x301660287cc94fb) (w 0x116a54bc16f152d 0x2a846214c7b8ca2 0x26163d38785130a 0x307a550c547121d)) (q (w 0x30dc3d24c1f8232 0x30de3d78545175a 0x95a006c00d0739 0x14aa621c0eb01d2) (w 0x2a42295c35d02a6 0x285427d4a918866 0x20c435a86e5073a 0x2d4c05e4c7d8d8a))))))))) (q (q (q (q (q (q (q (q (w 0x2f603382b5091a 0x2d4e1f983fd0a21 0x2acc278833b0759 0x20c444786eb122e) (w 0xeb639a87330e7a 0xa34112804b047d 0x7e41748a1c8097 0xe2c003809a83f3)) (q (w 0x52c0b681aa847f 0x31fe005809b143b 0x60c01a8031047d 0x2004126802a847f) (w 0xebc08f83cf049b 0xadc00b89950762 0x6b4438831e9903 0x320e01a8031041a))) (q (q (w 0x6b418f82610305 0x23843df431f9906 0x223c642c7b91907 0x16fc3e34c878e66) (w 0x322e0378c871913 0x323623f8491092a 0xeb625884cd0759 0x1ebc3dc87bf0b7e)) (q (w 0x8340d64c8f8f8e 0x30a4015417382e6 0xebc1e78c299002 0x26541bb80630762) (w 0x20c07f81190016 0xadc00b8b31191a 0x21dc04d40838a92 0xec402e83f310f2)))) (q (q (q (w 0x20c01b837b1902 0xadc00b854902e6 0x84c18f4083991a 0x2f1c1a788010056) (w 0x31fc1bc8358863f 0x240a588a5006e 0x26c1068c5686b3 0xebc1b98375006e)) (q (w 0x2bc1ac8bc7063e 0x5c032805d00c6 0x26e0418c8d056e 0x5c411f808711dd) (w 0x83458f81ad0296 0x320404182b7002e 0xc4c2f2420d991a 0x2140c181ad063a))) (q (q (w 0xdcc1fd8c7f000a 0x83401b83790e72 0x5c04d89951902 0x26e0418c8d056e) (w 0x107c586882d191d 0x224627814d0056 0x18c019808b14b2 0x4644ca80170106)) (q (w 0x83604d8c8d056e 0x2c3410680091645 0x26c019808b0232 0x26e0418c8d002e) (w 0x107c1d588b70a15 0x23844a68912841b 0x270211fc7ad0f6e 0x23843d34313885a))))) (q (q (q (q (w 0x1ccc418888f0626 0x1efc11f85bf0e6a 0x241068c8a847f 0x3fc61481010aa2) (w 0xd3c5ce83aa841b 0x3fc614820d178e 0x30a42b783da841b 0x2ce4261431f81fe)) (q (w 0xe8c1c58337063e 0x2654031820d073e 0x5c01981190202 0x153c0418c8d056e) (w 0x2ab43dc420d8136 0x133436588e0863f 0x1efc18f87b70f7a 0x1e9c55687ac863f))) (q (q (w 0x41c09087bf063e 0x5c1068ae5063f 0x1544646806f056e 0xf545dd420d8136) (w 0xcde0328451182e 0xcda106cc8d041a 0xc7c4ca4337991a 0x1544646806f056e)) (q (w 0xeaa18fc3370136 0x68c614834f06e6 0xbe41ff8b0f0016 0x1bc15b8017047e) (w 0x21404d8551191a 0x18c024820d066e 0x68a042c31f015e 0x21459c82f909c2)))) (q (q (q (w 0x68e646809b041a 0x107c01b82f51851 0x2bc04281a30832 0x834044831f00c6) (w 0x13945a54085856e 0x2f1c0a5816b006e 0x26540318c29069e 0x21c64682b7002e)) (q (w 0x26c1ab808d0116 0x2a0d1c08511b2 0x694015420d8f92 0x834004834f0306) (w 0x52c0b5420d806a 0xdc126834f0016 0x68c057811f041a 0x21c04182b7002e))) (q (q (w 0x68e042808b011a 0xeac20b88010489 0x52c0b5803706f2 0x2bc614420d8016) (w 0x932057c2b700c6 0xadc0578995023e 0xdd41d58b9d191a 0xadc00b81a3041a)) (q (w 0x2140458087191a 0xf2c1f683ba815f 0x26520d1c3a70672 0x47e15b8063023e) (w 0x5340d281eb0305 0xeac1a788010056 0x5c00483750346 0x23446c80830136)))))) (q (q (q (q (q (w 0x20e646811f010a 0x5ac01b84e508c9 0x2c106814b06ae 0xadc00b856f0106) (w 0x236404580870a9e 0x2bc646809b010a 0x21623484e88107 0x21e0a5816b006d)) (q (w 0x267408c88af0109 0x21c47780170106 0x2e402e88af09d2 0x267408c8017056e) (w 0xc4c3d740858106 0x322404dc7351062 0x1ce42a880af8f7e 0x19402488af010a))) (q (q (w 0x20c00b82b70172 0xc4c2668886810b 0x5ae3d687b70f7a 0x1efc0b5809b0b7d) (w 0x19402488af0137 0x41c00b82b70172 0x31620b5c083133a 0x262418b831d16b6)) (q (w 0x5c0b5855112fe 0x20c4ce8119056e 0x84c58f416b806a 0xec420b802b029a) (w 0x47c00b854906f6 0x214041889f02d6 0x5ae477846a823f 0x41c024882f0135)))) (q (q (q (w 0x47c08c808702d6 0x1744578065010a 0x267400b82b70172 0x154404d41838106) (w 0x19402488af0306 0x47c043816b020e 0x174042899d0232 0x20c00b82b70172)) (q (w 0x16fc44b8312810b 0x124424a80ae810f 0x226a04dc0850916 0x2be3d787b90962) (w 0x1f1c2df873d0dd6 0x11fc4c381070f7e 0x21424a84910916 0x26c02482b70106))) (q (q (w 0x21608084e88107 0x2b4204dcc330889 0x1eba08fc275043e 0x4420b5c7bf0962) (w 0xd943e74111896a 0x15ac57c418386c2 0x1ff45ee84688347 0x11440348043000e)) (q (w 0x4044418a4680d3 0x29043fe41a58066 0x6945a341eb88e6 0x83626e8508834b) (w 0x35a109cb1b0159 0x7b445a40d78be6 0x9362c481ce847f 0x111417ac3490f49))))) (q (q (q (q (w 0x2dbc01a824c862f 0x2054455824d870e 0x1734247890f01ae 0xe6206bc53f0be6) (w 0xbd400788dd0d5e 0x1dbc3c787af0f72 0x179218ec7a50eba 0x5fc0f8823f18be)) (q (w 0x17cc29f85870a6e 0x30fc48780d70012 0x28e2004c53f0be6 0x454548800f00ee) (w 0x1e643c787a50f72 0x35e3ae876f0f7e 0xc7e5f680070e3d 0xcde36c804310c9))) (q (q (w 0xd3e524885d0266 0x86e21280290435 0x2b8c1abc3d5098d 0xd6624680bd1722) (w 0xdce1db85810ab5 0x14441bac0df0245 0x14c22143878a12 0xe7e2b28a208717)) (q (w 0xe9e23181010a75 0x8fc0f6858b07a5 0x181410d81ce83db 0x25c4113878e8437) (w 0xeee17a8a10875f 0xf2e1e783d50a1d 0x262072c0e50991 0x28aa1e9c1011006)))) (q (q (q (w 0x2a2a1edc21f0866 0x87c58343ed843e 0x10962668928883f 0x132c3248b7f084d) (w 0x1dc47887250d0e 0x2ffc3424463801e 0x142e110885a8987 0x159610c854f0ae1)) (q (w 0xec6211854f0761 0x25522b8cc151039 0x3c20a46af8c22 0x1ce639c87ba8d97) (w 0x11cc1be854512be 0x814147818e8f5b 0x1eee21984a88f6f 0x1d423dec29d048d))) (q (q (w 0xf5c22547c98692 0xafc18785e49007 0x1744213852d0a8e 0x11e462e8b2f0b9a) (w 0xc3e26e82310bd2 0x49a15bc2b710c1 0x2734046893501fa 0x2d5401b40fd802e)) (q (w 0x26ca093c2ff0602 0x455e823b019a 0xf545214815827e 0x5fa40ecae31722) (w 0x3e401b417f8266 0x308442dc4670a22 0x2186211847709ba 0x834288803106e9))))))) (q (q (q (q (q (q (w 0x1422430c4dd10c2 0x164091437586ea 0x2186211886080b3 0xec624880170761) (w 0x137423289110bc9 0x1792432c5ed08de 0x10c2443c5ed09ba 0x2a343e648978b0e)) (q (w 0x167c202898b174a 0xaa202c2270b3a 0x112c227835300ce 0x130404a8aa4913f) (w 0x836106884709ba 0xda452c29b05a9 0x1394273837d0f52 0x207e2f5881e915f))) (q (q (w 0x1da43ce88350f4d 0xdec39547558eaa 0xdf45e58b3a86f7 0x162c2c480368f4f) (w 0x22d6248899c8b17 0x22d236dc0d10db5 0xf5c22948b58242 0xaac1238bbb03aa)) (q (w 0x1cbc4008b6891df 0x18d424c49118556 0xdc2b782ab03fe 0x6c1c08b8902e6) (w 0xf3418d83390896 0x297c48883d707b2 0x9140a5824700c2 0x150c2b741738556)))) (q (q (q (w 0x1840a5800b02e6 0x5ce1558247048a 0x6c2b7854314e1 0xc6c47780650486) (w 0xf5c1e682ab0016 0x69a00dc1731222 0x52c2b785430432 0x3bc155801b02de)) (q (w 0x6e48883d707b2 0x168a077c10311c9 0x318429d41038e3a 0x53e0e9814e82e7) (w 0x19e03384c1089d 0x69e23483a708c9 0x30ea0e9c9190f45 0x274c3d74243844e))) (q (q (w 0x91e219842d0f72 0xc6e1138a570e89 0xce62ff83410c01 0xd062be8c0d0b39) (w 0xe9e07d80f904d5 0x12c12080d114c9 0x1541468abd0a2a 0x1fcc2dd86da8097)) (q (w 0xa342b6804b1142 0x1cd433b883100aa 0xe402d404b91a2 0x2e2a068c0ab015a) (w 0x31ec3274241854a 0xfe40808036879b 0xfe6271803687af 0x257408a849d09f1))))) (q (q (q (q (w 0xff61fe84e88933 0x12a21fcc4e107f1 0xd743f8449d895e 0x14ee39c84648983) (w 0x3012031c06313ed 0x1a5c47c88d70ac6 0xb9c342868312b2 0xbac16887308ac7)) (q (w 0x1f243a9456f85d2 0x1a4409785268b47 0x201c11c84448c6b 0x8e630a86f10d7e) (w 0x132235fc211173d 0x98a012c029004a 0xc8c17c81cd16ce 0x1c764dc88e08db7))) (q (q (w 0x1cc610882fb064d 0x1f641e9814f1109 0x1374282850109fa 0x21d456986bf137e) (w 0x12fc287414f85f2 0xc9c5d48aa30b5e 0x2b340c0811d0266 0xfe42f28b7b0b1a)) (q (w 0x53e17c8263029e 0xca21e9c03118a5 0x2cca194c1210bf2 0x9e213802701be) (w 0x13f63ba88d30eed 0x2e145b5808b057d 0xdf42ee85d308d6 0x11ae23e89e10a8a)))) (q (q (q (w 0x14060f981e90b65 0xc92047c08f0015 0x11c005432585fa 0x16be3aa8778808f) (w 0x1e422d9c4331095 0x142e3ba87650a16 0x5140c883910a35 0x1a04433815d11da)) (q (w 0x64634287ef0cd2 0x22521c8c42d0ecd 0xb9c18d47558926 0x1f2600281808eef) (w 0x1c7a0f9c09903e6 0x1c7e13282630f92 0x23223e4ca8b0ef1 0x193a3f9c36712b6))) (q (q (w 0xedc5ac48958442 0x74c469875091a3 0x1df20e9c4b11386 0x25743d244fd89fa) (w 0x1f143cc875d0f7e 0x110402a85a28efb 0x233c2e845a38886 0x9c09148cf8b9a)) (q (w 0x20d43b748d7884e 0x1f8432348358efe 0x1e92323c9eb0972 0x109a3f0c7af106a) (w 0xdd207dc8d701f6 0x109a1bacb5307e6 0xfce019811d09be 0x109a3f0c7e10eb9)))))) (q (q (q (q (q (w 0x30f453548d78166 0x1584504895691cb 0x253448f48ef840a 0xe0c29a491f89f2) (w 0x1dfc17a85fc9253 0x2eb43d7875d1782 0x123415e8a928bfb 0x253608984f8926b)) (q (w 0x27f24adc06514d1 0x17ec01184d10876 0x257635086a70c56 0x21da4b8c4b1117d) (w 0x69a235c54508d6 0x141c4a441a78706 0xad42408ae306b2 0x87c0a2890086b3))) (q (q (w 0x12342e945078866 0x2e0a480c2bb10ef 0xd64360494980ca 0x308a1acc01d0dbe) (w 0xd9c21986df8d22 0x9140cb8b7092ff 0x261e131832103d2 0x2b341fb80430491)) (q (w 0x65c2f283cb0b2a 0x2d9c1fc8b79161e 0x98c43a831903d2 0x10e4c3880105b6) (w 0x1d3c3b1827d0f01 0x1dc3a841978e26 0x1f045e984591192 0xc662f5881a83d3)))) (q (q (q (w 0x1efc3cc81150eb9 0xfde21984248797 0x10963df84cd0f71 0x10b425b83bf0d8d) (w 0x1f062588c488e27 0x1d743b780a90f49 0x1dbc40c87a48153 0x26600280989033)) (q (w 0x1b2002c005012d 0x1740054007800e 0x17e02f800a80bb 0x7a2005c0610015) (w 0x14c323406188aa 0x25e0cb80d680db 0x1f1206bcbc10639 0x110a0cbc7bf081e))) (q (q (w 0x69c04841e98426 0x2d0c13540918066 0x84e2dd843e834f 0x3f6152847f01f9) (w 0xc7617c829f0641 0xc7442180f912ed 0x8642f782f910ea 0x14ec2818b2e887f)) (q (w 0x278449e854506fa 0x140e23e882d0032 0x114428880f9168d 0x17a459783a90746) (w 0x11f4414884509ba 0x28940b88a2c8753 0x1c6447c46479626 0xd242b682031602))))) (q (q (q (q (w 0x23e626e8464905b 0xc9a49ec54f1259 0x292a4bbc1210542 0x29aa109c13f0426) (w 0x1d420a49878bd2 0x1ac4366845b1026 0x2b7a4c4c3670866 0x2e8c4c449958bce)) (q (w 0x203c07f80989313 0x3fe14e817b04c6 0x14ec00c82b91525 0x11f44f0837d0bee) (w 0x17de15486d28a77 0xade09085f9056d 0x111c1ce80550021 0x185c30f83c90786))) (q (q (w 0x5140a3813f13ae 0x111e1a487f51196 0x3b2369c3d506a9 0x3b62be85991812) (w 0x1192192c11d0649 0x23124d9c46f070a 0x106c2d848c58be2 0x1bc5ba441b8a82)) (q (w 0x1ee43eb84e504ae 0x1f2c2e284330e66 0x14fc3b787c704fe 0x266c2d849b98a86) (w 0x26e44cdc5ef0b0e 0xbec59a878f044e 0x157c17282f905fa 0x9fc3e549b9975a)))) (q (q (q (w 0x194438e49c1844e 0x10cc3e5864f04da 0x1a340b584a88e3b 0x2cfc36689b71292) (w 0x1bc5e388e10656 0x8843bf831510ea 0x1e3c286871d045a 0x1dbc3e384331382)) (q (w 0x1efc3dc8a3b15f6 0x2f9c5f185430a7e 0x266c27084e507e2 0x15a42b3855f0066) (w 0x17bc4dc8b7b0996 0x1792019cbad0b0e 0x9f43ae431587f2 0x10cc52e432b8ede))) (q (q (w 0x221423987b906ce 0x9b40ff87c315f6 0x30fc2a587a510da 0x2eb414787990bea) (w 0x21740378a4902a6 0xa543e382890efe 0xcac3c7876f0eba 0x138416d8ac889c3)) (q (w 0x17d4144877f04da 0x1e645d682950f8e 0xbe43ae876f051e 0x1dbc3ae828f0f32) (w 0x29a2144c32b0f1e 0x12344de80bd0be6 0x5ac495432b80ca 0x1b043aa87b9084a)))))))) (q (q (q (q (q (q (q (w 0xcac2f384e18f5e 0x31443e1801d0f4a 0x1f1c3c7877f03fe 0x1e6414882770506) (w 0xa241368bad0ede 0x146c0c683988507 0x1bfc38288670d6e 0x6244348806831b)) (q (w 0xbd40c6887b030e 0x1f0c3d287b906ce 0x2d840198036830f 0x1f6428280848067) (w 0x2b3401b85e50e62 0x1b3441883128313 0x12403288e10f5e 0x60418a88bb0f7e))) (q (q (w 0xcc0c480350b1a 0x98c452806f0f72 0x157c17c887512ea 0x2eb413682890506) (w 0xce1418bad0bde 0x7fc3d786c1030d 0x1f1c2ea83590bea 0x2eb4019878f04fe)) (q (w 0x1dbc141828904da 0x111411a86368067 0x20e44d587af1782 0xbd440386f90fd2) (w 0x17d43d289f30f5e 0x2f0c14587c70baa 0x2eb43b780330efe 0xce141828904da)))) (q (q (q (w 0x61e152808d109d 0x2fea0c4c2fd16f5 0x22dc284418d8bde 0xa262c4837a8507) (w 0xcae2a181750a71 0x6221acc2610a79 0x4745b9418989c6 0x22e4462831504c6)) (q (w 0xdee155821905f2 0x2b3a282c423166d 0x864282450d968a 0x17c05c45398bf2) (w 0x17564b0806880bf 0x11cc154829d00d1 0x17ce14d8a5e80d3 0x1c7629381e50a45))) (q (q (w 0x2e23aac4df14e5 0xecc19a805d1802 0x287421184911332 0xac44ad405d802e) (w 0x273c53e80368173 0x1d422c47d98e86 0x2622427c43309b2 0x2aaa434c00f0dfe)) (q (w 0x6042f280990b5a 0xbe442682630e3e 0x14fc2fa82a307a6 0x17d62a388788133) (w 0x21362478551104d 0xaa40be81a713f1 0x109c15c8122834f 0x209c2a98a6b004e))))) (q (q (q (q (w 0x1ee2013c5e90ba2 0x5743bb412388f2 0x17942ba85248553 0x19443f780610996) (w 0x574113864f0c6e 0x21e628f8bc10f1e 0x173c2a687410ec9 0x18426585e50aea)) (q (w 0x1d0628f864f0ca2 0x2a54113896f0ec1 0x1e6417389968ec3 0x1d92442c94b121e) (w 0x1e3c4428749150a 0x1d0432886890b96 0x21e43b0864f0b7a 0xd3c55147419782))) (q (q (w 0x21e64ca876e869f 0x6145e0834f0fc1 0x124c247874110f2 0x48c2f48479090a) (w 0xe4318434f8a3e 0x232443483cd09b2 0x194440b869106ce 0x18dc3f78ba30c9e)) (q (w 0xb3c33a823d0f4a 0x1e643bf8221182a 0xd3c136829d0546 0x13ac3a0824f10f2) (w 0x2f0424784930bd2 0xd3e0918479090a 0x179429f84ff047d 0x1f0c2f48587062a)))) (q (q (q (w 0x2d7a1a7c7c5069e 0x177c425878f034e 0x2f0424784cb07f2 0x1d740918479090a) (w 0xa7441a41a78926 0x13fe3ae87af054e 0x13fc2e7852f04c5 0x1a241ae898289ff)) (q (w 0x9b43a0c5bd079a 0x89c03b8c370b9e 0x69c2f284ff0f1e 0x124c2f487a50eba) (w 0x11e42428bc1091e 0x69e1a785970246 0x2bcc3c744ff8f86 0x884113845b0efe))) (q (q (w 0x1c1434883670ca2 0x13fc5de87a50dfe 0x12145e0848f034e 0xd3c2cb812308f2) (w 0xc9c16d821c834f 0x1dc210ec11d0646 0x9c6138874b04fa 0x1e34497875b0f69)) (q (w 0x13fe5e08bcc869f 0x1c163668479090a 0x222c1cb85990a2d 0x1e0c3adc34906ce) (w 0x1ad43f787050f0a 0x123c36686d110ce 0x219c4694705890a 0x2842cc869a8f1b)))))) (q (q (q (q (q (w 0x1bfc1cb83991116 0xd9c22d878d0d62 0x1e143c1874d0692 0x1f4402683168143) (w 0xf3412d883906d2 0x1d4426c80770c9e 0x1bfc40b899f0f36 0x1840d382e50d02)) (q (w 0xd3c38280a1044e 0x1214249848f1782 0x284113869108f2 0x12145e0834f0e0a) (w 0x28623c8493091e 0x96e1138bad1499 0x1e843d5878b0692 0x12145e0848f0142))) (q (q (w 0x237400840a188f2 0x1e3c1b382270dbe 0x3cc31784150c36 0xd9c22d871d102e) (w 0x9f43b2406180c2 0x89c3c887e71296 0x1843a8878311e2 0x1a0435886cd0dfe)) (q (w 0x1f0c27f85971782 0x123c0d382e50142 0x13ac23c84850926 0x1bfc5de40618f1e) (w 0x2844338bb08143 0x30e458a40a1932a 0x1c1c102877f0cd6 0x2ef43b78367185a)))) (q (q (q (w 0x1e643d2875d0f8a 0x143a20acbc10f86 0x21f402c82e301ca 0x1ebc3d2875d106a) (w 0x10742c681cf0b96 0x123c24980a1082a 0xbe423c84851782 0xc0401b83f90bd2)) (q (w 0x1860d3806105fe 0x1ee2050c2211185 0x1d02030c47900c2 0x124c2fe40e580ee) (w 0x105623c8485091e 0x1d7a27fcae70b5d 0x9ce27f827d04e6 0x1ee2072c0e50ef1))) (q (q (w 0x3941728b250fc6 0x9cc42b89850606 0x2f0424784930bd2 0x2a541728479090a) (w 0x14d41ae81ff04da 0x14fc2c3853703e2 0x1e3c0d38061082a 0x39418d874c81cb)) (q (w 0x7fc29b826d02a6 0x124c20a85870a7e 0xb9423c84851782 0x352072c061034e) (w 0xc0401b85910bea 0x121423c80e505fe 0x1840d3848f0926 0x9ce1ae80d681cb))))) (q (q (q (q (w 0xc6e13985e10a69 0x304a20ac5e1151d 0x5fc122824901c2 0x121420a85e10a7a) (w 0x17a40728aa10926 0x69c01885cb00c2 0x21c42c9853c882b 0xc6c20a8bb90606)) (q (w 0x39455080d706ba 0x124c24781a700c2 0x35e2f48479090a 0xc5c36287e9175d) (w 0x1b6402487af0607 0x124c06b829d01fe 0x2a8423c84851782 0x394004848f0bd2))) (q (q (w 0x2f0418140d780c2 0x242478479090a 0x14f2181c06101ca 0x124124817f04e6) (w 0x11e424284930606 0xabc17c848f1542 0xbf401b859101ca 0x1840d380d705f6)) (q (w 0x9f4573417f8bd2 0x1d4c3c28767044e 0x48c06b82f902fe 0x11e42428bc10926) (w 0x39455081a705ca 0x2592030c0610bd2 0xfe4030841d0622 0x35e17d82fd006e)))) (q (q (q (w 0x141a072c11d006d 0x1dfc030880d175a 0x317446b830e8247 0x20342e8884509ba) (w 0x5fe2f48ab900c2 0x93c091877f0f72 0x1d2415d87628247 0x16f432c8ae71262)) (q (w 0x132c24e844a834f 0x26dc0d382e50bca 0xd1c28c84c5027e 0x1bc4329833b067e) (w 0x18543278a4d0ece 0x5fc3b484330fd6 0x2ae43b285d1049e 0x20343b685610bd2))) (q (q (w 0x9b403088270a8e 0x209c2e885470ebe 0x48e03085e90246 0x18441385470edd) (w 0x48e091878e82ff 0x2eb43cc82e10efd 0x48c40d880d02fe 0x1dfa091c5e900c2)) (q (w 0x48e091817f8442 0xe1c20e84190aa5 0xfe418a8301006e 0x142c32888c8834f) (w 0x10cc3e1881b0c9e 0x1462139c2a70f72 0x10cc30a86f11786 0xc0e2a5827d975a))))))) (q (q (q (q (q (q (w 0x132c26e87b904e6 0xa9c0d382ff0bca 0x209c2e8881b1376 0x5fc09185e900c2) (w 0x1841818826834f 0x2d443c74273909a 0x1bc1ae87c30f8a 0x1794172846708ca)) (q (w 0x48c13987b909ba 0x174413681a702fe 0x184413854b0bd2 0x1e1c0c887688607) (w 0xc3e3ce8a190f2a 0x1e143c981910f35 0x220c2288bef0722 0x119461082e50162))) (q (q (w 0xc3c26e8887108a 0x1744136842d0866 0x3152058c5e900c2 0xafc05886910d02) (w 0x69c0bf81230aa6 0x17a403085d1104e 0x2ee407d40b18606 0x2a143ca40fb8bca)) (q (w 0x1e043a7864f0ca2 0x1a0401e430f8f22 0x193434887770d1e 0x9b44f6836506c2) (w 0xf62f480610ba2 0xf43ce8ae70ea1 0x1842e8826d05ce 0x1e1a01ec30f0bd2)))) (q (q (q (w 0xd3c01e878315da 0xc3e21987b8807b 0x3ec26584dd007a 0x48c058854d11ca) (w 0x18441381a702fe 0x1c9201ec3030bd2 0x132c26e87790866 0x184535874b01f6)) (q (w 0x69c3b881230bd2 0x1de2058c7730606 0x1fc41ae836711f2 0x1dcc058854d0ebe) (w 0x69c01e87710eea 0xf61818061104e 0x1dd43a587c90ebd 0x23b43a440b18ee2))) (q (q (w 0x1fbc3d2836711ba 0x10cc44a86370ca2 0x221c058878f0f72 0x2a2415c855301ae) (w 0x69c0bf8123007a 0x17a403085d1104e 0xf609187c30606 0x1e3c62a815d0985)) (q (w 0x15143e1876f0f8a 0x209c2e882b3156e 0x18401e886b10da 0x295c47840b18bd2) (w 0x1ecc3cb87590866 0x1c943ae40d7844e 0x2407d84cb0247 0x1744159894301ae))))) (q (q (q (q (w 0x18443680b110d6 0xf4402830f0bd2 0x16cc3ca41a78f72 0x3ec26581a70e9e) (w 0x21ac4a180d70012 0x1744159886d100a 0x2c401e85e900c2 0x17a4030886d0f1e)) (q (w 0x2461840d7807a 0x2cbc07d8c2108ce 0x2c406b84dd0bca 0xf4435880510da) (w 0x216a01ec0610bd2 0x13742c7858d0b56 0xfec2ca80268163 0x20a405884dd165e))) (q (q (w 0x35e2f48061007a 0x16444228bf3006d 0x2c426e80d70b26 0x17a4030803d1052) (w 0x1d7440587ae81af 0x1e3c5e187c30ede 0x29bc18c83a90efe 0xe8c28880b3070e)) (q (w 0x13742ca8b2f06ba 0x18401e80b10ba2 0x213441485450bd2 0x1374030846701ae) (w 0x1ee40bf827c8163 0x1f0c48d876e8167 0x21b406bc7990f1e 0x2adc4d7884d0166)))) (q (q (q (w 0xf42ba80610bd2 0x9cc3dc40b38162 0x2cc4358319152a 0xafa059c0b100c2) (w 0xdc1d3811b023a 0x16442978547084e 0x177c05985870b26 0x1842e88827007a)) (q (w 0xdd401340fb8bd2 0x261c2a985950572 0x209c01e85df0166 0x3ec2f480610ba2) (w 0x75c5a280d4804f 0xe9c0c081350266 0x46c08e88cf05be 0x16b401b85090a22))) (q (q (w 0x16342a685a90b56 0x209c07d80270b1e 0xf403085e90bbe 0x319a013c0b30162) (w 0x21b443580b30162 0x17a403085d10566 0xf3c22540d5804e 0x3ee0158b450a12)) (q (w 0x1ee43c784630eb9 0x1e94187876f0f32 0xacc136886d0162 0x21ac2c880090ba2) (w 0x9c40280b300c2 0x262f4803d01aa 0x109a013c57f1889 0xf626e846518b6)))))) (q (q (q (q (q (w 0x2d1c617835508a1 0x2c6207891e80c3 0x133c259840109e1 0x133404f88e08167) (w 0x135c26c862e813f 0x48436d897681ab 0x110a09ac2f90542 0x15dc3e2417f885a)) (q (w 0xd404241a78f86 0x11f42f2871f04ca 0xc6415182f90bd6 0x133442540858012) (w 0x9ce2a281a683af 0x256a13ec2e3098d 0x2f615a848d017a 0x12d425983e70e4d))) (q (q (w 0x22343be8b5d0286 0x1bac3098aff0eba 0x1c8c05e86670d66 0x259c3d7871b0e42) (w 0x1e943cc8971081e 0x50e3b78bad003a 0x151c2bd82bf8f7e 0x1dfa16fc1a704e6)) (q (w 0x1e643d2830391de 0xb7c3df831b8ede 0x69c2a382730f8a 0xc7c2f242df8012) (w 0x17ac17c887501fe 0x2a443c740ff855e 0x30d423987b901fe 0x1bd436789570efe)))) (q (q (q (w 0x1d7400487bf0ede 0x24dc50140ff936a 0xd1c355431f899a 0x27641b8834f80a2) (w 0x250437d86b10cfa 0x2f0c54a827112ae 0x11cc61a83190efe 0x1dbc1cf831f0f72)) (q (w 0x243df89b50eba 0x9c607f86e70e36 0x1efc0cb89710f5e 0x1e942bc857b0012) (w 0x147c13985750f8a 0xb7c0d38bad0a8e 0x3de03a80f684e7 0x27641b88141069d))) (q (q (w 0x1be437d86b70cfa 0x1dea0a0c40f12ae 0xb7e3b5878907b6 0x15843c185070ee9) (w 0xc7e3d187650f3a 0x219c418809b0a35 0xd3e157882e8137 0x1dba1b8c8af12bd)) (q (w 0x1efc3d2877f11de 0x281c15e82b50f8a 0x1e640048575034e 0xe46369845086eb) (w 0x15d44948a070ffe 0xe7e23981a704e6 0x89c102856304a5 0x1d443a687491882))))) (q (q (q (q (w 0x1efa1d1c7570e9e 0x94c341869716ba 0x1dbc3c782e7044e 0x2f1c0b783a30f32) (w 0x9b4037825f073e 0xdd43e285790af6 0x14dc0a98a070012 0x69c13985751252)) (q (w 0x5bc2ec87fc82df 0xafa0b7c27313a6 0x15ec0d382b30a06 0x94e00483750f8a) (w 0x1dfc3ae89c30f5d 0x97e37c88390f7e 0xdf423e87390dc5 0x9cc00c879f0636))) (q (q (w 0x94c12f81a70f8a 0xafe1ba800902de 0x1df21cfc8af0dc5 0x168a1d1c8310dca) (w 0x13f41d187af085a 0x15d412f82bf073e 0x5bc0b58375034e 0x1eba0b7c2530012)) (q (w 0x1240b583a302fe 0x214c5848045008e 0x24a424084790a6e 0x15d429a8461140e) (w 0x1160d3816f04e6 0xe8c0d781d30f5d 0x1140b5877f04be 0x11e4503816f10a6)))) (q (q (q (w 0x69c13985750902 0x116139816f0ba6 0x27a2023c273105e 0x9cc29d82b9055e) (w 0x69c02280470576 0x11c2f589d2808f 0x9c2022c273008a 0x147c2ba857b0af2)) (q (w 0x11e0d387c5081e 0x1f1402382df0f61 0x9cc40f8231008a 0x1dc44d085b2808f) (w 0xd3c40f87790ef6 0x11e0228273008e 0x9cc1a7881f063d 0x24043ae8047008a))) (q (q (w 0x11e0d3885904e6 0x11c2f58497105d 0xc6a023c273008a 0x1f14023857b0286) (w 0x1efc2ba81a70bea 0x5be022830e8287 0x424115805b1575 0x187c31d862b05de)) (q (w 0x16e03b82790c46 0x10943ae83cb0161 0x50c3df87a50f1e 0x5bc02387c5008a) (w 0x21dc21587ae808f 0x2c63d287bf056a 0x2f8421589350f5d 0x1efc3d281970162)))))))))) (q (q (q (q (q (w 0x9cc0d38143008e 0x11e02287b902de 0x1f7c5f08c3d0eb9 0x1e62058c78f0462) (w 0x31941a7875d07ee 0x1ebc0b580b10efe 0x1472058c78f0f7e 0x16c1d9830d0386)) (q (w 0x219c32586890c26 0x1b5425a84b307fe 0xfdc48f82050d9a 0x1d741e5876f1522) (w 0x1dfc6328c6915ae 0x9b4244843d0f7e 0x2c9a02dc7990dae 0x2f843488c3d0d9a))) (q (q (w 0x1e3c02d8231043e 0x2eb405889b10bd6 0x109413981a7008e 0x1f142bc857b008a) (w 0x49c5bc405b8866 0x1ef4166869d0ede 0x1b0c309890d0092 0x299c37386ef0efe)) (q (w 0x10943d7816b015e 0x2be3df85f70eba 0xa743b78a310efd 0xf2c05786d716c6) (w 0x16c40f87990bee 0x1140d387c504e6 0x49c4be4047808e 0x11402387b880b7)))) (q (q (q (w 0x1c43e740458012 0x87c4c0404780ea 0x11a408080608163 0x1752030c473148e) (w 0x2aa093c47312c6 0x278a0a1c115051e 0xda403880471582 0x1b3c3808ab311c2)) (q (w 0x384015416f8cce 0x334056417f83a2 0x2f2458040c98192 0x101c26a41af9062) (w 0x74e11686148387 0x169a115c4d10f81 0x13c2129c5bf104a 0x4ea12fc407099e))) (q (q (w 0x150c570413b8372 0x17942c68bf084e3 0x2ca2139c2f915a6 0x279429b427988f6) (w 0xb7e19d844c857f 0x1a52177cbdb11ed 0xca218dc02b168a 0x2a7c27a431f855a)) (q (w 0xfe409086be8653 0x53e14b814f04e6 0x194588814d16d9 0xbe445c8314829b) (w 0xf640c643758be2 0xbf41fc80370a1e 0x200421085f90e62 0x2c820c6c2b7063e))))) (q (q (q (w 0xa640ba8b790a92 0xc940ea850e856f 0x8642c68037023a 0x24b41fc85650a72) (w 0xf20eac54f0846 0x12fc289403d8be2 0xe7e20e8036863f 0x1ee21d1c743172d)) (q (w 0x1e643c7875d07ee 0xfbc2db43a98f7e 0x150411f43cf8c0a 0xf6e2728bf8847f) (w 0xa8615082f905a9 0x1b0414e88511545 0x17c40a7813485ab 0xf9e26e87d2826b))) (q (q (w 0x11ec1d185931595 0xfee26d89b28747 0x2c14400835308a1 0x1dba200c48b00ca) (w 0x9fc3c744078106 0x1cd2203c40704ff 0x2f0420ac5c1179a 0x1006203878f0802)) (q (w 0x1a4220cc5ef0e61 0x170439a87af085a 0x1e3c2038227084f 0x2f1a200c40111b2) (w 0x2e3c29e440795b2 0x118621689a28857 0x173c2e8847d0aa5 0x11e65a28a6288c7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854557343762),(2,819744752983539863),(3,954870335467126933),(4,2040033),(5,959373385405841557),(6,1477255999693332548),(13,8744797139563191902377),(17,224855228514332),(18,14832795821),(19,1765473183786131486),(23,222656339492894),(25,11275182137),(29,10182981076687983411221),(30,72543851184606650215964832),(32,128149162370373057381564435),(33,5192891137762883263382887425548465),(34,16712073327),(35,26297014565956549695709207),(37,36574175498446683272290329),(40,1387139475112697881),(44,7084378486152512127128),(45,9187523510827990048937),(46,4888635186667774761822311968743577),(47,534854479429344209761427701896),(48,616559127186155482906608713880),(49,66801121355909952204644488),(51,1013428677709832349),(52,616563660731806546457364209847),(53,463915845958426665),(54,25692699225603722379993096),(61,12618009843415447429151),(64,10256777044239291965461),(65,905329640121639065),(66,616566079136794050882308472984),(67,66526963736596),(71,873798943896756375),(72,70126220906306273830756503),(73,127008560046263),(75,67707742005708272277192856),(76,5050916748836395586628973665517720),(77,15385413319316709457988),(79,106398090135933531935940629),(80,382851052665741337),(84,7379454317792222953492),(87,2776758597639567379958372039850482232656928800),(88,11437733457627709874198),(89,193520556695629),(92,4543794605697329718690700487499912),(94,75263897371727973898723464),(97,3763473600595984924699),(100,10330451431642890444808),(104,5679758057313661730065217503830024),(105,129660688624812113319378964),(106,217709678354478),(107,1035933479626670190),(109,11437526295343385714710),(110,5192851514010108866806617711296664),(114,1013423178809458849),(118,58488324001677146796930515295005057068),(119,118210789105823),(123,130869688353018369414520857),(125,77379554490087315307069596),(126,67707778903700019390783641),(127,1042420777492251829841798955121),(129,13023910283277224247344),(136,1585320401456832537),(143,66526158184501),(145,5608233584606935785527),(147,616566985277810486687594717336),(148,855784546662473897),(149,195720317820963),(152,15975105570906134839331),(154,8301904128514842755225),(157,1860043274509951011),(160,18777414486427871579655874265148104729),(161,84628386334130859327799304),(166,1013427026294808729),(167,77380144799395826497921192),(168,103915929772194),(171,8052849503982644782159869711294472),(177,196819494035503),(180,6004321182253668927820097734909960),(181,15034122333),(183,573052621672915259962091802530308761550873),(185,1044962122109862046),(187,64987179291726390381420702),(188,802210535703354209212077121545),(191,112162870960277),(193,31132533399492327435911186),(195,1040449723704877209),(196,1085494518890373279),(198,4888617845835191006768275880411289),(200,93997782833115113118408745),(201,42540184180869501483526748819601825800),(203,131956428382281),(209,213312839983132),(210,41376886855392946000521438505370574997),(211,16108011631),(212,574457377200217653264509681767),(215,1032476148312995015457891516450),(223,11216124833512066236456),(224,1657386792661942317),(225,66528037576783),(227,11806407135271785529389),(228,233650583347241),(231,633898146676441610717519790248),(233,27716632611),(234,9445818456958035304617),(235,436896998114123801),(241,11806208974138999431207),(244,227806659927695028712764506120),(245,75264118741675603815604374),(246,633898146455076187030410559663),(247,1117019164311470248),(249,591804859909002772684238684311),(250,9445818463005819003055),(252,11806353092075250327577),(255,136905372786872),(261,33852800929542432855785502),(262,5192853996842433368176954202054808),(263,72846340826355751168843929),(265,1878047777616207907),(269,42540184515161372647941853069813596328),(270,42540164200553539693632612690111561887),(277,1585320400853147679),(284,25692699261639118348001330),(287,9445818460257040015535),(288,7010586999661312336025),(289,414377900465791031),(291,140754200363091),(293,99517682000020),(294,42540184500305789576100482492153725096),(297,544997684567212080),(301,131946898817079),(303,1585329197751697487),(308,7933059322881624055961),(311,419241834279351912785577028532142443003922),(312,77380144857966264375058601),(313,9445818455308230910105),(316,1013431976378753177),(318,1008927825452310684),(319,100063678767145),(321,633893310382795286448174571714),(324,132506654990537),(336,118210453495961),(340,3800398610091498463273),(347,1040442027123581097),(351,71939646596770361905701022),(355,126940679461798170595917874),(362,633900564232856359858217484452),(367,990910679572709445),(368,59377990410281),(369,13758890173),(374,96718234826095758131191840),(375,4464472393944639283225),(378,13422469189),(385,6641336826624544874537),(391,1753171),(392,68010268680583499793031353),(393,186923486978068),(394,1153052361591603374),(395,1531333830173671444),(396,136903694753975),(397,8302007727800288903324),(398,9445602263833748308137),(399,72846082639509208333557920),(402,9445746381770938777759),(404,871611341558262914637089013792),(405,8892402627246200119465),(407,1459212463790161989),(408,1860200506820411426),(409,15827675751098868072515),(411,64079857656638373778096279),(412,14499451614501533876242),(416,13578415989046484197455),(423,136904768495797),(427,123160134983836),(428,8781690619464139595927),(429,130306356609221),(431,1540282755446284355),(440,8781690628811464974505),(441,199018853228623),(442,1071980419325812905),(445,77380144799395826497921193),(447,968381133946601622),(451,633893310382795284248077254808),(453,12544200348022960529433),(455,106389051217826614434390085),(456,8154433775210545561748),(457,5679624399382661933175353878249497),(463,1085491219281592478),(464,999917328803635350),(465,8560329705424642449561),(466,5050896939075351826470987952758933),(467,100616455331999),(468,8265105220907467735132),(470,113949818693227299350437973),(471,1396221449815392294),(472,8892344063958369771673),(477,186930399248469),(478,869295345141883030),(482,1585320401457225797),(485,123158188458017),(486,391858252256002070),(487,633898146676441619514149888176),(489,633898146159757123073441390744),(491,122608902586519),(493,1153054010188095678),(498,98967321780332),(499,127008694264009),(500,1540292101295194191),(501,127006546518185),(502,31133049917338539635580953),(505,633897843965299307398567567519),(506,122609439637699),(507,3579082729298489434137),(508,15101321390),(509,1040455223410860239),(510,1076483471210889374),(512,7416460412427028340857),(514,65139636487752002157112567365642936345),(515,7822149156164592656533),(516,1585320401457225801),(522,66525956866103),(524,1085473625417834656),(525,77380144857966264375173321),(527,188571747541045),(530,15034138719),(531,116556353175602),(533,71939609554650231502864546),(535,216059739791394),(536,1085498367583903945),(543,72846045642421775199707288),(547,7221379717263090432829185858117660),(560,8120868914),(561,77380440014875343373926568),(565,75264155635157153627930792),(572,1013428127953944724),(588,871543943390340506309597077529),(605,1769967986112372780),(608,896272955058085929),(610,23891189805),(617,106398090135930782821769248),(624,77380439888747611611258953),(640,9445818463007429484711),(641,75264487748615771623170200),(642,77380144848953015792959657),(646,77380144799411771429953708),(661,1612398079213682791),(665,9445773419313433657527),(695,4169401054356797120573),(696,66525956866101),(697,15906611372),(709,132507192058014),(714,131957436235935),(717,58492522465417467091385146262461808672),(732,9445818460807668277424),(761,959370087005331609),(765,213859441066002),(767,216058464321554),(768,216059135492124),(769,218257487577106),(770,633898146676441619514552549552),(771,220457182003228),(772,224855362748446),(773,544986138151632969),(774,36573585135081779057991705),(775,28521824292),(776,23019331640),(777,3547457),(778,27716632626),(781,3252489),(782,3350793),(783,213310356422684),(784,2878034374362090684444),(785,217708402933788),(786,126940605530679197676290068),(787,222656205258780),(788,126940679326662691903455254),(789,213860246470686),(790,968384434092302489),(791,217708537167902),(792,23576045938027306682605586),(793,15237235807957752774691),(794,15386196902770717016099),(795,28454830130),(796,3219733),(800,3252503),(801,423386199232135218),(802,3350807),(803,8302003207706644914329),(804,3514649),(805,3547417),(806,28253503538),(807,28723265586),(808,3514711),(809,3514715),(813,2892123),(815,3252517),(817,3252519),(820,3481897),(822,3416379),(823,614085967448978315447620894901),(827,3416373),(829,227807264501303328064137478169),(831,67707741924630282831274049),(833,3449143),(836,3547447),(837,3383611),(838,3416411),(840,27985068082),(841,107598382784731776127565842),(844,279807698323324831315656048672),(846,96718234970215894344867865),(847,169329153187881),(849,3219781),(850,3252549),(855,36573806464479969159872534),(857,3449161),(858,3481929),(859,3514697),(864,1153058408234393753),(865,3449173),(867,544986138151632964),(869,54500619694765224065958981640206401561),(871,3449175),(876,828761848514101396),(880,13909281931323559649305),(885,3514721),(886,118761551593629),(889,66527701696548),(890,3449189),(891,414377900465750052),(894,7084369471803210170471),(896,3449191),(897,4058747618660606165062),(900,3416427),(902,3481963),(905,66526158397517),(910,196819494158383),(911,4665506394781947418004091710013592),(916,1630365194763690058),(917,1085498367583789254),(918,1008928922883293336),(919,959372835851509917),(923,4464548966684787482649),(929,14967038126),(930,1396149973103861798),(931,1693459025088544889),(938,1013428677844066463),(941,886472674627851054566368518217),(944,1121528810580631592),(958,106394327572159028538835036),(979,1040449725718405289),(980,8781690621113876734121),(982,616566683636700941232385892488),(987,89464679908399735604805657),(989,1558297154291425306),(997,66525956866098),(998,215509513912350),(1000,31132717844420014532444178),(1002,2809977),(1003,3383607),(1004,968391031363322009),(1005,2804202360970796040210),(1006,196820165517350),(1007,28413151353713248679927833),(1010,93695551328666912121307177),(1011,93694961032856553415655449),(1012,3481957),(1014,102765631471777038054629427),(1015,3481959),(1016,463909248888660009),(1017,3800452665383399792678),(1018,8120729636),(1019,1044962120968954014),(1020,199019188830250),(1021,131407143297182),(1022,1121518367436087446),(1023,1121517267924459668),(1024,112163139592373),(1025,1067474072463122637),(1027,195718774595620),(1028,3383655),(1031,1121496924677259414),(1032,66524480446505),(1033,188023401275471),(1034,6247190154822971281194417232568344),(1035,13209409044479287640143),(1036,7379454300744222801945),(1038,7969961830872748826777),(1039,136904768495799),(1040,3088713),(1041,1612349146651025481),(1042,3088753),(1045,337794163590529042),(1046,4169401056556357263405),(1048,3416405),(1049,22885007428),(1051,382851052866928660),(1053,824258248953872534),(1054,27918278712),(1055,4464526444837890097172),(1056,544968543952085028),(1057,77380144655278989020307616),(1059,123709488275606),(1060,869299193969549462),(1063,188022327074841),(1064,1153058408234655928),(1066,1153058409375342761),(1068,136904701386921),(1070,1121500773102297238),(1071,544996034964029478),(1072,5192893613643810496970165000257688),(1073,3449209),(1074,108207753199580967094173799),(1075,3416421),(1078,1153058408301519029),(1079,1153058409979633880),(1081,1040432131384615062),(1082,106115154485398),(1085,1612406327765426214),(1087,544992184458739750),(1088,1121523865061089461),(1089,1035941177416278213),(1091,1085498367181250750),(1092,12987016787982039982112),(1093,1612349146651091017),(1095,3383639),(1096,101167351906343),(1097,1153058409375244441),(1098,28723265589),(1099,132506655056073),(1100,103371939267652659410780182),(1101,1585320401323089952),(1102,1085495069049020623),(1103,8117540287063193460908),(1104,544982289659494420),(1105,968387732828266646),(1106,968378385771700377),(1107,66526158331940),(1108,132506654941350),(1109,136905372786886),(1110,8781695141206379839646),(1112,9445818460806728720560),(1113,84627500849882925092773908),(1114,8301940162808614428822),(1116,106115154436265),(1118,13577312605486631624745),(1119,59379802611785),(1120,486439342995816521),(1122,8301904129064732852384),(1123,544988886930489364),(1124,12618036868861838114889),(1125,195720318197833),(1126,240188780772708477731258933273),(1128,337795263773261852),(1129,195720653742153),(1130,1387175210046103588),(1133,11806208971939237896224),(1135,13577312604387119833125),(1136,188022998622230),(1137,23892721732),(1139,101167217803285),(1140,23891451981),(1141,841827035144198526891679121442),(1144,1396163717603188761),(1145,1477228511432826888),(1146,195720318132297),(1147,206716306530329),(1149,13577312605488510935113),(1150,1121499673590669476),(1151,1396151622371303446),(1153,206716306726937),(1154,1067474619869798548),(1155,544983389372350514),(1156,8121057316),(1157,479136183784248833237107495046275626401817),(1160,959378883769442473),(1161,1585320400987529296),(1162,12987016787981905879113),(1163,1531274456680013892),(1164,186923151433801),(1166,4464535452037144838166),(1168,207265190289481),(1169,544983389372465174),(1170,12986944728738600329241),(1171,4464364296557258154004),(1172,1071984270166909123),(1177,1612349146650828835),(1178,1121523315103834265),(1180,1612349146650828841),(1181,1121514518205628585),(1182,9445818447612186321065),(1183,195720317935657),(1184,126038486647562444502089764),(1186,196820165517382),(1187,188022797295638),(1188,959367338091905177),(1189,136905372475561),(1190,12986944728737795022877),(1191,77380439803184168507408544),(1192,14314907612571175788578),(1193,4058747618660606165065),(1194,12618036865013211799574),(1195,195720653479977),(1196,3481969),(1198,7018518413208342623904548203626530),(1199,1040453574143418569),(1203,13577312604387119996969),(1204,195720653414436),(1205,1657386792662081613),(1206,1657386790648553517),(1209,1396172513696210985),(1210,106115154305177),(1212,136905372795096),(1213,12617996332616565530703),(1215,3800421132487614677033),(1221,11437233557518980358191),(1222,188022797295686),(1223,11437481256048577101871),(1224,140753461821535),(1225,77379775864512703039332510),(1226,136905372393641),(1230,65289410719595254227607702),(1233,8120844338),(1234,186922681647181),(1235,1531277205324841037),(1236,23891124265),(1237,1153058408234492057),(1238,1153058407294886041),(1240,1153058409308397769),(1242,136903493427353),(1243,342309858516942875),(1247,855785096552505507),(1248,66525956857897),(1249,1531277205324603417),(1250,373841653112520731),(1251,96718530190178667869995049),(1252,31132717844412317951049746),(1253,27984945202),(1255,999917329072120009),(1256,126038486647562444502089769),(1257,1153058409375523029),(1258,26642898978),(1259,213860716535842),(1260,12101424440460393652249),(1261,89463204128345290686382105),(1262,1540282755446382614),(1263,1153058409308299417),(1264,1153058409308414153),(1267,1153058408234410137),(1268,954873084246294680),(1270,508963388245196850),(1271,1540282755445907475),(1272,693312920889844495899747885078),(1274,12101501009351378804744),(1276,1071983718196240559),(1277,69955451063623578025846685664467673138),(1278,1558298803693043741),(1279,12544222867120810532893),(1280,128106796474565),(1282,14462634706242028232770),(1285,1540282755446251587),(1286,990910129816936596),(1287,990910129817329860),(1289,13577312605487772573765),(1290,29319255323512129057988617),(1291,7220805242965688707678198017892380),(1293,96717644530288698027540505),(1295,10920972421984172711944),(1297,792301272474878621168185958437),(1299,6166585413865649138679527527186440),(1300,15680241429891399819337),(1303,8302030245798358851778),(1305,96718234826099057001693231),(1306,414377900465750066),(1307,1080967826297438376),(1310,1558297154291408922),(1311,68010047216058077268836488),(1314,11437233557518980341782),(1315,1121518367436087494),(1316,1121500773102297254),(1317,229253677752355),(1318,59379131383858),(1319,1612350795918204966),(1320,1080969475766157422),(1321,36574175493945281862967337),(1322,4464621033075992297528),(1325,31133049908326391303356434),(1326,3800421137436423536662),(1328,195720653479981),(1329,1013430876867567764),(1330,3136257265096450080786),(1331,240188780772717486579781115929),(1334,1085498367583641769),(1338,12986944727638283100185),(1339,66526292410418),(1340,132506654728361),(1341,12987016787981905764384),(1343,1531271707766693965),(1344,11806208975238511067165),(1345,7464694291124384699911276423692335),(1347,13909268417776233930777),(1352,1540284404713578521),(1355,132506654679203),(1356,968391031027605652),(1357,11806208975238511042597),(1358,111225344864155832655814697),(1363,1040437629144195241),(1364,99135717566478937183559705),(1367,968378385771577503),(1368,1540278907021025305),(1369,188022998622278),(1370,1540287703919812681),(1375,9187325324954648723604),(1376,2804202359321729925138),(1377,855784546662342809),(1378,34155032438498081972142108),(1379,66528037339192),(1382,131405465313438),(1385,132506050896047),(1386,1121517267924459716),(1389,199019188830282),(1390,1153058407294886057),(1392,77380144857966264442167465),(1393,990910679572979865),(1396,14462751801482010001480),(1397,96716463925156082222358553),(1399,16107118628),(1400,1657386792527847503),(1402,544986138285875268),(1403,12617996332616565383199),(1405,94569275646117),(1406,1585326998728319008),(1409,8121057348),(1410,959372836119945369),(1412,7822248249101296885912),(1413,6491123774564741343056225133461536),(1415,855785096552456355),(1416,959366237774971033),(1417,968374537346662553),(1419,106115154485414),(1420,1396146674501730326),(1422,8560262141533687939208),(1423,70125113998057619821199513),(1429,12214345791),(1430,1071984270166646959),(1434,13826007231),(1437,1040449725718405294),(1438,58035376141532163795591326),(1440,64685132308770366667554967),(1442,123709890928812),(1443,819742003801809045),(1444,67103352950425747769720981),(1446,121508921319596),(1447,121508921319589),(1451,13135468919956313620525),(1455,1040435979876753583),(1456,127005942538415),(1458,77380440014875341092094105),(1461,16040911006),(1462,1013427025690697876),(1466,8523395679380267319446),(1467,69823657405488098287272086),(1468,1040435979809628329),(1469,1085494518689046718),(1470,22971509232241996432949276),(1472,10920724719606218121224),(1475,118209782268063),(1478,1040449723704852642),(1480,968391031027835033),(1481,14314961658515886014504),(1482,215506963595273),(1484,990910129817165977),(1485,1603318854296428565),(1488,196819493969958),(1489,196819493969961),(1490,215509514051639),(1491,72846082666531905810735257),(1493,13825990839),(1494,1966189),(1497,7121267470700773654676),(1498,1612350795918270505),(1499,846776247090618516),(1503,824258248953856148),(1504,14363033683),(1505,12080971813),(1506,12618608891992795234386),(1510,27985068087),(1511,544982289659494429),(1512,4464494916890578559001),(1514,846777347407683748),(1515,633893310419657238951633584304),(1516,10330847748410300375062),(1519,13577312604388663500841),(1522,5192893617573557248950511798157480),(1523,9445818463006825767088),(1524,846777347407683732),(1525,13577884607725190365292),(1526,7158165462447820128407),(1530,196828688343110),(1531,196825936961639),(1534,117661166788679),(1536,873798943896707223),(1537,101167352037399),(1539,869299193969549478),(1541,23891517517),(1543,99141657449598617896943640),(1544,102761830983068566870712357),(1546,27716632629),(1547,990909029500231833),(1548,12544200348022960726045),(1549,1914091971288031279),(1550,968380583385440407),(1551,77378373754329416634458265),(1552,9445818455309170507958),(1554,1153052361390301359),(1555,123709488029849),(1557,846777347407716521),(1559,878301993499820183),(1561,101167216762901),(1562,136903694753973),(1565,414377900465791026),(1566,136902687924377),(1567,1153058409375260853),(1569,11437233557518980227103),(1571,1612350795918204963),(1573,59485244978699422901676454855594704914),(1574,136905372541081),(1578,1396221449816309863),(1585,1121528813937238199),(1586,1121523314298626201),(1588,1121513418693976233),(1589,1657386792661819437),(1590,199027711656010),(1591,72846340749793457857699976),(1592,196828017311814),(1593,1085494517279678639),(1594,833232458899841062),(1595,196823789453415),(1596,8120844343),(1598,56660310941868741843692061357165084712),(1601,188031521447958),(1602,188031522488342),(1603,207272975974422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc21682f50ded 0x2d14241889e890b 0x124e2b9850e891f 0xd42c6841d17c9) (w 0x1ebc17a851a892f 0x1d741f6877e893b 0xfb63b787b90f4a 0x12ac4ea84b50c45)) (q (w 0xbe42f244ad895a 0x11bc3df44c38bde 0x1e42fd44c78f72 0x6dc0dc804680f3) (w 0x13f60868ac489ab 0x2b14185856f0619 0x141e0a98b1689ff 0x13e2106c46f0419))) (q (q (w 0x2b1434c41038206 0x144e005844e8a17 0x1262272c4e5139d 0x4344684499881e) (w 0x2d1c55f451d8226 0x11a401482e3000a 0x182234c47300c2 0x7aa030c3d51402)) (q (w 0x20405641a5834a 0x20608a828f0286 0x2b64fe865b0221 0x596317866302c9) (w 0x7ae01a803109d1 0x69656a81a50ffd 0x15042c3823f039d 0x1762a7805c847f)))) (q (q (q (w 0xd4e1a984170765 0x6ae0d581cb0359 0x6ac0b68c0100bd 0xd4c0158b1d06a2) (w 0xcba015c017054a 0x15dc394896b12ba 0xcbc00186a680bf 0x5b6320862e8007)) (q (w 0x2e20d5c6270ce5 0x18e00b82b100c6 0x307a05cc28b124d 0x94429341ad85fa) (w 0x14d2128c3cd0dfe 0xbf610c8543079e 0x98c132859503e5 0xa8c40f8add0132))) (q (q (w 0x5b40404099935a 0x1f6a040c00f03f2 0x18aa027c04f00ae 0xa9c30b878f05da) (w 0x1b2449d80150c26 0x109426784d103d2 0x10b446680551386 0x243df816b0f5e)) (q (w 0x15e1428185071a 0xeec36287e911a5 0x1ebc0b587c502db 0xc0a0f9c7a50012) (w 0x24d43b7801d017a 0x1f1418287a503e6 0x291a00ec0090f7e 0x76428e40bd97ee))))) (q (q (q (q (w 0x2f4265874309ee 0xcec0dd8ad5095e 0x31b43fc88e30a32 0x1bd438087090dd6) (w 0x167438d87190e42 0x243df87c5175a 0x1e940048197008a 0x1c0a05ec01d0f86)) (q (w 0x10943dc8bfd0866 0x1f0c0048045017a 0x2a7463e40bd803a 0x20b4362856b12b2) (w 0x1e941dd82f51182 0x1ebc216816b032e 0x243df87c5017a 0x1b9407641bb8f4a))) (q (q (w 0x230441688310ad6 0x1ebc21681bb0776 0x743e180bd02d6 0x1f143d280090f7e) (w 0x5ac0b687ae803b 0x2400e8799136a 0x1ee200ec7c50f4a 0x1dfa05ec4250f76)) (q (w 0x214461a826d0282 0x26dc05e845508e6 0x6d41da83b9076e 0x1c2c3fc8adb0372) (w 0x17ac00487bf01fe 0x2f63e188590ede 0x274c3a1852d148d 0x28dc19140ed8b26)))) (q (q (q (w 0x41c3c782a3129e 0x10943dc84f31522 0x16442c98b3501da 0x1df42f58859017a) (w 0x1f1436886dd0dd2 0x1e9400e875d032e 0x1140f980090f7e 0x1145d68a290f86)) (q (w 0x1f143d280090f7e 0x2451487be817b 0x239c02041418ac2 0x1ee40db822f008e) (w 0x4b456082af15aa 0x14643bf833b0272 0x1062b089570a2e 0xbe415180dd129d))) (q (q (w 0x1ee4073807b0f1e 0x8040ed8ad511a2 0x27642d0833b03ee 0x1be443386b70e32) (w 0xedc251849f0082 0x12d4257875d0772 0x17ac00487bf0966 0x1060a086d10ac2)) (q (w 0x11e07389f50c41 0xdc3dc820103b6 0x16442c980ed0b42 0x1c2435980ff0e32) (w 0x12d40208adb0e16 0x17ac00487bf0966 0x1d7442c876f001e 0x7ec02340418ac2)))))) (q (q (q (q (q (w 0x168401b87b90402 0x1c642c8859301da 0x1c2c38486b301fe 0x158402280410ff2) (w 0x12cc25a87c5032e 0x3c2f580090f7e 0x1063ae88590ede 0x1c24375849915b5)) (q (w 0x2eb42ce87190e42 0x1043cc8047808a 0x243df875d032e 0x7cc3e287a5003a) (w 0x11a020c0bd0f86 0x1e943df875d032e 0x2400e87990f8a 0x10cc0228952803b))) (q (q (w 0x1e9400484250f72 0xae42a940478082 0x1eba03dc85113a6 0x2eb403d816b117e) (w 0x147c00e85eb008e 0x763d280090082 0x4e416a82430f1d 0x147c4d5848513d2)) (q (w 0x1e9400e85e71296 0x1ebc216800902d6 0xc6403081a48083 0x10423989d3024e) (w 0x742f389ab0a3e 0x2cd422e85e48083 0x21bc44e88ab0b0e 0x179c02087c30a7e)))) (q (q (q (w 0x67410d4041803a 0x227429b81ed0c0a 0x2429f858703fe 0x30bc5f640478bce) (w 0x3bc36085cb000a 0xd743bf846508da 0x1e3c62a87f10322 0x179c3d285e31756)) (q (w 0x10402387c30f32 0x18600e854d0ede 0x3c0b5838f0325 0x1dfc360875d08d2) (w 0x1fc434381910dd6 0x1e3c62a82e704ee 0x179c3d280090f7e 0x10402387c30f32))) (q (q (w 0x132c00e854d0ede 0x26fc19b407b89ce 0x279c14e885d10a2 0x19e419d860e817b) (w 0x2f0c34f885100d2 0x279c05e877f13d2 0x130403d40698ede 0x17943a180690f1e)) (q (w 0x11c3e187990bce 0x742a6876f0082 0x214412e87fc80d3 0x121409c82d480f7) (w 0x279c03d816b13d2 0x1a42f180611842 0x11c2f380090a9a 0x1e3a030c01d0082))))) (q (q (q (q (w 0x1543bf829d0552 0x156136800f03d2 0x265417a87611469 0x1d741e580550ede) (w 0x173c0b587af0902 0x1564e982470b9a 0x179c3d2800900c2 0x10402387c30f32)) (q (w 0x2402a4061803a 0x1f0c3cc85e70f4a 0x15600e8041008e 0x2543fe885d13d1) (w 0x1542a680d713ce 0x10402385e70bc2 0x1d0c2c680370aea 0x10600e80610b1e))) (q (q (w 0x1e3a023c00f0285 0x173c63182bb07da 0x10400e85e70f86 0xaf40914055869e) (w 0x26542e787990f1e 0x742f3854d10aa 0x1ee42198009084a 0x1a2405840618082)) (q (w 0x1b543bf85870a6e 0x2a4403b834f00aa 0x243df875d012e 0x179c2e7826d00c2) (w 0x1043dc878f003a 0x1f0c2c389fa80ab 0xb3c173897f058e 0x1e643bf816b0f5e)))) (q (q (q (w 0x15415d8893091a 0x10cc212878f044e 0x243d280410f72 0x9b42e680610ede) (w 0x15600e85e70b9e 0x2cb410d83810499 0x179c00485871156 0x2ff43214069903e)) (q (w 0x1dfc11080690f86 0x742f38055187e 0x1043dc8433084a 0x138202ac0610012) (w 0x1bc023875d091a 0x21b458b880f0f32 0x192c44a878f0efe 0x1b54328815302ba))) (q (q (w 0x14fc3e18bc50fe6 0x10cc030876f00aa 0x179c02084250f72 0x243df87a5003a) (w 0x1c5c0e9816e803b 0x2b41b5840d0e36 0x2eb4381810317be 0x152c3e28205008a)) (q (w 0x15443b7828f0796 0x1d7421984250f32 0x1f0c3dc80090f7e 0x744d6801d0a8a) (w 0x1560228a508083 0x1544020847d10da 0x1d72020c01d0a96 0x924166869d074a))))))) (q (q (q (q (q (q (w 0x184c28c813911fa 0x2f7c38d87230dea 0x243df8bad00aa 0x1f0c3e285510ede) (w 0x742a587990a8a 0x602020c0410b92 0xb0c51140618266 0x292430a851905ca)) (q (w 0x184c3ee855d02a6 0x1c8c37a87010e12 0x2f7c38d87190e2e 0x10cc0228bad00aa) (w 0x1e6410280410f72 0x152c3e285510ede 0x10600e85450f86 0xbe42f580090131))) (q (q (w 0xa8c4d68463010a 0x152c2a880410bd6 0x962020c01d0a8a 0x89c3dc875d09aa) (w 0xabc0c5846316ca 0x57437e859f0bd6 0x1c0438d87070d12 0x1dfc02287f906e6)) (q (w 0x1ca428c83b912ae 0x2ed437f88670e12 0x1dbc3e280410f1e 0x2eb42a287c30aa2) (w 0x1dfa020c01d0a96 0xfdc3ef8799069e 0x1a602080090f7e 0x1e6203dc9df0039)))) (q (q (q (w 0x30fc3bf8a67103e 0x1ec3ae80690f1e 0x5ac3d784250f72 0x243df89b113c2) (w 0x15203dc041003a 0x17ac2f3804100b6 0x2a4202dc01d00f6 0x1efc02d878f083e)) (q (w 0x1ee4219877f0eba 0x1ea400c405b8012 0x291c59d87ad0bba 0x2161be85e70012) (w 0x16c042805708d5 0x179c3e2801d0efe 0x241e5875d0f32 0xea202dc07b0bd6))) (q (q (w 0x1e643e2816b015e 0x140c3dc85eb0796 0x10403d85e700b6 0x19fa042c009003a) (w 0x21463484891102 0x74004805b0a06 0x1e642f387c50082 0x15202dc07b0bd6)) (q (w 0x1ec2f585e7187a 0x15600e805b18ca 0x1142f582b514a1 0x313461e85cd0ba6) (w 0x16e020801d092a 0x1f0c52888810df9 0x25e45d680450f8a 0x15402085cd0bd6))))) (q (q (q (q (w 0xd04635805e80f7 0x306c19686531266 0x293437f87190e1a 0x1a4431b89ed0c9e) (w 0xd042ff8a04810b 0x1bfc38c85231266 0x1fe40968002812f 0x1c244a088e30e52)) (q (w 0x2eb422a809710ce 0xc3c21e821f0f8a 0x10f404284390876 0x1dfc3c78057043e) (w 0xf2c03d82b3054e 0x2eb42f5826d0f32 0x17342e987c5008a 0xe3400487bf12f2))) (q (q (w 0x1543e18041003a 0x142a001c05b0eba 0x28c1668045175a 0x1fb42f387c500a6) (w 0x269c4ee8ab11026 0x193461f829d0626 0x1b9c3bf86c30d9e 0x1e641e58925119a)) (q (w 0x2f04034878f103e 0x10943dc816b0f5e 0x1d74001847d0912 0x7400487bf00b6) (w 0xe02a87c30082 0x1af2004cb450899 0x1af200ec4110046 0x5ac48c40238c12)))) (q (q (q (w 0x12dc48b40418f5e 0x12c461d40458696 0xe141ac846c80ab 0x107426d8ba680af) (w 0x22405d405b806e 0x136c1c340698236 0x2a6c484407b806e 0x83c01b4085838e)) (q (w 0xbc339402b8056 0x134408a82070113 0x94c27884fb03c2 0x25ac2b5840d0966) (w 0x291204bc0210166 0xdec0a74099843e 0x2b614a89da8147 0xc32057c9210b89))) (q (q (w 0x17a058c30701d6 0x17e39483730772 0x59205dc33f0a2d 0x1b2a05ec5270e3a) (w 0x4bc0b288f71042 0x16141b385270c2a 0xfa4404802f0e2a 0x25ec52a40d7911e)) (q (w 0x1cec4ac83e915e2 0x95206ec733111e 0xaa075c12b0452 0x305a015c48b0a9e) (w 0x18e041848b00c6 0x2c12051c5f90145 0x484243831f1002 0x864155832081db)))))) (q (q (q (q (q (w 0xbec1088bd681df 0x108401b880115a6 0x8fa07fc5f9083a 0xe1a081c4230bda) (w 0x1cd208dc42308ee 0x2e6c45041238136 0x3c407a89dc824f 0x4b61e9874281e3)) (q (w 0xe7402584bb1729 0x51c09f86b5035e 0x2c0c39a873b028a 0xd242df840f114e) (w 0x12f422384448097 0xf0c1b088eb009e 0x20c41a4839d0732 0x51c465873b0d6a))) (q (q (w 0x1cd44338807027e 0x2f440288446809f 0xd240278011051a 0x1cec35a86771062) (w 0x1cd44338807028a 0x13e063823c8023 0x2eda0a0c3c50699 0xde401b414780ca)) (q (w 0x2eac04688a2829f 0x132c1c9416b914a 0x5b608a873709f6 0x187a0b7c60115d1) (w 0x62e278894d1816 0xb44c58a1b00fd 0x17fc31f866102ce 0x10cc21d825511fe)))) (q (q (q (w 0x272c34887d70c26 0x89c39a87330e7e 0xed42c2855a82cf 0x1c4431180b30ace) (w 0x1cf437587350e12 0x64e1ec88028323 0x30412c86830c51 0x89c085807305e6)) (q (w 0x12b425984aa8183 0x6be08984fc834b 0x1f420dac9b70349 0x2d3c58841b785e6) (w 0x14c5324147828e 0x29b20ddc4410886 0x213c06b41c78b0e 0x1fbc447888b0e3a))) (q (q (w 0x2ff42e2873b0e66 0x35e3dc84330f4a 0x16614c80590925 0x1ebc02c80a10efd) (w 0xc5410a83010a1a 0x24f42db85b107f2 0x1ee421980d70846 0x1e643ae82930f1e)) (q (w 0x1ebc05787a480b3 0x16c423784770abe 0xc045d5841d00f6 0xa4c02c888705fe) (w 0x1663c787990eba 0x37c1ea802b0991 0x1a428885090766 0xa94211849107f2))))) (q (q (q (q (w 0x392015c0170a9e 0xbe44628ad307b6 0x1a626e829f0432 0x221c1ed858f006d) (w 0x1dfc0248bbe8143 0x10b409c8445182a 0x11bc3d7849d0692 0xbfc5d5841d00f6)) (q (w 0x1e943c780690142 0x2abc2ba8c76815f 0x1fbc0578301110e 0x1cec39988671062) (w 0x2be3c785c50e6a 0x6640ce81a10351 0x1f1c07c83a704ca 0x16e426440df8006))) (q (q (w 0x9ac082819d01b2 0x19ea06cc30104ca 0x101a082c221059e 0x2f545f480e30296) (w 0x1ebc5a681050efe 0x12bc01280d90f72 0x144428784770906 0xa4c211854f09c6)) (q (w 0x1d743e381d50f32 0xc2f680310056 0xc542ba854f01be 0x71c3e180310602) (w 0x163401b40258bda 0x108c0128059127a 0x71c3e180d70a9e 0x1e6414984eb0bda)))) (q (q (q (w 0x1f1c12785970eba 0x161c19540258006 0x5411180d080b3 0x18740af81b30c66) (w 0x1af431585fb0c72 0x104c46d86b90d76 0x1f0c464836902de 0x13e4038835d00b2)) (q (w 0x213c22c84d31566 0x223c32486eb0c26 0x1cfc25a84b30962 0x170c39b87330e7a) (w 0x943df83cb084a 0x1e6414987b90866 0x1f1c0c285970eba 0x23843dc40158006))) (q (q (w 0x1fbc29287c2804b 0x1ee206bc5c10e76 0x3662658743128e 0x29dc1b3869104a1) (w 0x31e43c740df8866 0x4163e8852681c7 0x2aca0a3c1471731 0x52e3df87b90faa)) (q (w 0x1f9421d85fb12a1 0x2b020afc6911396 0x1a7c3bf41999416 0x1d720cec6770ede) (w 0x45413741a18e6e 0x27543388b0b0226 0x10b410f8841027e 0xe4428941a98876)))))))) (q (q (q (q (q (q (q (w 0x2a1c3c7400b8016 0x109400a875d0b7e 0x2ff40a541b38866 0x6ce0d987b88297) (w 0x155a0edc0030aa9 0xc3e341e18006 0x7b600181ee83d3 0x99a001c0030cdd)) (q (w 0xe220f7c08d054a 0x7ce23683ef0742 0x1dfc0f482870f31 0x83c2f6802a83ef) (w 0x8844d1402b8a9e 0x162c53641f98866 0x7fe26f827883f7 0xc92100c5890835))) (q (q (w 0x17bc0ea42078be2 0x83e2f7827283ab 0x10fa108c5bf03d1 0xa6c02e421b8146) (w 0x8a614a88b280bb 0x14ca11fc4830635 0x1d0c5ba42438126 0x9261f281e8848f)) (q (w 0x2072126caef03d1 0x2a40f4425188ea 0x97640c81e88153 0x3da131c5ed092d) (w 0x10b403640f789b2 0x876018821c80db 0x7a2071c0e303d1 0x17b4430414b8296)))) (q (q (q (w 0x3de08480f684cf 0x832084c42d062d 0x11dc133420d984e 0x88e111881484cf) (w 0x18c2021c2970085 0x149c38e81650002 0x2c4c0f888a48003 0x7c6146875c82cb)) (q (w 0x24cc29181630305 0x9be21986908307 0xc9a01ec47b0079 0xa7c10c88b901ca) (w 0x2abc295846c81cb 0x130c01b8575012a 0x6ba139c2f915a6 0x9de20784f90812))) (q (q (w 0x134426784b50c41 0x284c50a888909f6 0x70445e839b072e 0x70620785a503fa) (w 0x13ec57e84b51589 0x4545098c0e84f3 0x18bc30d8279035e 0x7041b2827709a2)) (q (w 0x22f42ce85a503fa 0x160441141af881e 0x78e0f18ba08383 0x9540b08a9b02bd) (w 0x44c25a8a7a82bf 0x146c2b581a3069a 0x17ec350815f0a32 0x1f5c433825502c2))))) (q (q (q (q (w 0x184c39e86eb0e66 0x10ec21689cb0e7e 0x57e2e087350d22 0x103c444849b09f5) (w 0x17fc623860883fb 0x9de1b686a90d5a 0x145c2b685990315 0x9c31586a30282)) (q (w 0x12a20a0c57f0afa 0x1ab4322807d13de 0x1f61ef843306de 0x35422c8a0b00f1) (w 0x10cc32e865f0c56 0x62e12e875c80f3 0x2eac2c8809300ad 0xd7c41581b480af))) (q (q (w 0x223c0e9822f13fa 0x1ccc4d182798d1a 0x133421985bf0e6a 0x144422487ae850b) (w 0x12459e81090a1e 0x16d412581cd0396 0xa143df8263083a 0xcc2e387351062)) (q (w 0x1ee42b485670f4a 0x157c5d6820114da 0x17842ed82f90efe 0x7a45d585e30602) (w 0x40c55987be8213 0x23c3998875111e 0x5ec1ae83770b82 0x22a43958c73115a)))) (q (q (q (w 0x1ee42c38b790a82 0x5ee2f68314811f 0x5ec3df84cd13f9 0x3c47985fb0c3e) (w 0x10cc0188ac30eba 0x9ac14d8b408397 0xdc0be8b5f13f2 0x1cec34686b50396)) (q (w 0x1714117822d0e6a 0x159c04787a514ee 0x161c3dc876f0ad2 0x7a45bc8bad0066) (w 0x9e2047c77f0212 0x1cd43998a77099a 0x17043d287bf0866 0x5ec3dc85690ace))) (q (q (w 0xd45d680330512 0x2de40f4808f0b22 0xe6201ac77f0212 0x54c1ae818b0a2a) (w 0x2ac037826b08da 0x1cf400786b50c92 0x1e943ae83cb0e76 0x221c44b8b7b0ede)) (q (w 0x7a45d680330b82 0x2de412188a50bae 0x1dfc01a809300ae 0x12d42688620806b) (w 0xe4c0b6808f89f2 0xd9432486eb0b06 0xa4c43f873d10be 0x1d743df83cb1206)))))) (q (q (q (q (q (w 0x1e943cc88a5110e 0x16d40cf81da8157 0x9841bf81f30b62 0x2ac17f85db0602) (w 0x11b2055c1530f86 0x4265d5826106f2 0x29c11580530c41 0x11b4238806f0f5e)) (q (w 0x16042c1835d08ca 0x217c43f86490dd6 0xf2c48182930e7a 0x2294443875d0f7e) (w 0x54c3e180ab0212 0x1bac48540ab8f32 0x1cf425a8581071a 0xcc06b81db0eba))) (q (q (w 0x14040b282110342 0x17643df81d902e2 0x2ac26584dd0e86 0x1f0c2cb855f0f32) (w 0x54c2b3856903d2 0x17bc051812c8067 0x2ae15084c3052e 0x12c432489f10f5d)) (q (w 0x1bc22f873d095e 0xf2c13582110342 0x132c26e85e30f7e 0x1e64589875d0526) (w 0x1ebc238844e81af 0x8a084c4af0962 0x13ec19483e109a2 0x1e9402481090c1a)))) (q (q (q (w 0x1dbc0378047014e 0x76417f812904d6 0x8e589875d0526 0x273c0b780530f5d) (w 0xb2a029c3dd071a 0x74c09782cd094a 0x148c05e8be90ab2 0x2041c9876f0a4e)) (q (w 0x93c02480530f4a 0xf742b3856908aa 0x76c0e7405389a2 0x273c135883b0bb6) (w 0x231c05387af00de 0x1cdc27d83ff00a6 0x1ccc06b82930f86 0x1cec3f787350cda))) (q (q (w 0x8c01b873f0c26 0x240c39e86490dd6 0x1efc58983cb0eba 0x165c0f485670f32) (w 0x14e0558033170e 0xb340378bd917d1 0x3c3b78b0b1076 0x18f433987a501a2)) (q (w 0x1ebc3038627139e 0xdc02984b1096a 0x192437586130046 0xf2c481873d0e7e) (w 0x159c2b485970f7e 0x2c4c3ae8293170e 0x2ac01980d70f32 0x8e3bf803503d2))))) (q (q (q (q (w 0x16c423b80af03b5 0x2eac17f841d00f6 0xa4c01185ed110e 0xcc5c38b130eba) (w 0x1dfc12780ab0f32 0xd43e181e90abe 0x54c63a82648047 0x178401b8b87012a)) (q (w 0x8c2ba858f0b1a 0x2eb40f480350f86 0x17ec09785248047 0xda4348890b0b06) (w 0x187c2198ab506d6 0x15a43e184cd0222 0x238455980710ace 0x1cec3f787350b2e))) (q (q (w 0x1cf43758733111e 0xce3ae87bf0b7e 0x1a4451e822d136d 0x122c16f40538d1a) (w 0x1ee5a6814b0fea 0x2bec0cd83fd15c1 0x83c58b85ef12ea 0x1940e8813900f6)) (q (w 0x14a03dc5f31292 0x16fc57a87350686 0x13342b485670866 0x1ec3d784b10f7e) (w 0x157c01987c30f7e 0x43431040338f72 0x275431140538226 0x29e25e838a80f7)))) (q (q (q (w 0x4fc068c1610261 0x6e406840d78372 0x7440bf800881a3 0x4260e983308013) (w 0x10a2094c28b0edd 0x641d583d107e2 0x283c5c8837d12be 0x209447d401988e2)) (q (w 0x11fc4ce412d8b7e 0x9d43bf408b8116 0x22a097c1e90f1e 0x21c3df408b8232) (w 0x13443e6408783d2 0x3d607a8af68233 0x32098c57d1045 0x41c22980b70676))) (q (q (w 0x1bac48a84f9095e 0x18ba006c40f0d6e 0x6ac10440b793aa 0x275407581550ace) (w 0x1f5c39a88670322 0x57a075c1dd0e66 0x135c4c6410785ce 0x133c27c415f86c6)) (q (w 0xe5428b416d8806 0x5ee25986e082e3 0x5ec088816f09f1 0x45639e86eb022a) (w 0x5f608984b51135 0x166a0bfc56b11e9 0x219c0a080f5021a 0x184c39e86eb0e6a))))))) (q (q (q (q (q (q (w 0x223c22b83690e7e 0x29d2086c5c30e66 0x4fc02f4141896a 0x14c04784fa80bf) (w 0x103c0bf813100a7 0x28ca047c1af0afe 0xb5c027419b85d2 0x3a448e404f8442)) (q (w 0x2b142d340e989b2 0x10b44d2419f8822 0x6e60d1819e8343 0x72e56281a30b3d) (w 0x201a0d1c1a30a2d 0x219c41886911822 0x6e635c81b8839b 0x94c4b382030291))) (q (q (w 0xf1c1e489168293 0x3c4074830a839f 0x3c6084861e81d3 0xc3406380cb107d) (w 0x6fc18440c785a6 0x29fc00e40cb8616 0x740e78966803b 0x148449141bf8c3e)) (q (w 0x45c0ca87b7014a 0xb440cf830d038a 0x195435c81bf0042 0x81406380e90c56) (w 0x19a44ac87351062 0x204c39f86130e76 0x15fc2e18733111e 0x10b425c8c188043)))) (q (q (q (w 0x31e262861e814b 0x26dc25c80d51479 0x3561a18a650c06 0x2b0441583690665) (w 0x146c2228441019e 0x26a4474842d01aa 0xd1419e80f0819f 0x2aa41e080f081d3)) (q (w 0x1b407482ef0882 0x1462036c42d001e 0x31a074c5691536 0x236c28c40c791d2) (w 0x184c39a88670ad2 0x8dc3fa40f18e7e 0x1a441128a65088a 0x1314418821313ae))) (q (q (w 0x18aa063c867018e 0xc3418486b903be 0x33608980cd0652 0x65608982d30611) (w 0x52635c84110291 0x80c16880b10371 0x2c61a18a650bf6 0x745be80211179)) (q (w 0x2c428b851b0ada 0x244c04f807c803b 0x1ecc2668ab311c2 0x72c0be82768043) (w 0x17fc3e680270e3a 0x841988691045e 0x223c346860b0456 0x11041a184430342))))) (q (q (q (q (w 0x10b40e9825f1062 0x1f626781188043 0x127c60582230349 0x49a058c49b0942) (w 0x292c4d1822514ca 0x1cd441880a510ce 0x31a08cca610b86 0x682052c831014a)) (q (w 0x31e2b5834b1066 0x18fc3e6807f0131 0x134462184f480ff 0x1fe2ff807f0133) (w 0x53a093c4330ae1 0x234316808b077a 0x5940308b128117 0x504207834c829f))) (q (q (w 0x27542fd86230d42 0x272c04b89a30876 0x10ec058807e812f 0x87c4e589a30866) (w 0x4fc262868d0cee 0x70c43385610a32 0xb2416b882a80ff 0x27145d2807d034a)) (q (w 0xdcc21d81630bfe 0x272c3f780d716ae 0x19b434687090d22 0x1cec39f88670cee) (w 0xc9a058c21f0e6a 0x15208ec11d05ee 0x159c3ed4055885a 0x131439f80b101ae)))) (q (q (q (w 0x1862058c73510ce 0x2008c011085e 0x1f40d240d789b2 0x10ec2ff89c51056) (w 0x4f40c7407d8872 0x16045d2820b0bfe 0x14943f28ba30182 0x17fa060c22702ba)) (q (w 0xbc45d2820b1702 0x1cc05b416585e6 0x95412b815902aa 0x10e421d822702ca) (w 0xa7c08e81fa816f 0x4bc09485f90432 0x10b42b8411d83ee 0x7a43d7877f023a))) (q (q (w 0x7dc0ea8128823b 0x305439941658efe 0x10b42b8877e831f 0x25520b2c165033f) (w 0x2ff426c828b0002 0x2f140e085c70f72 0x1b3437f8735184e 0x2f440e6878f0eba)) (q (w 0x1e9417a87c3023e 0x5943bf8001885a 0x4760f487af023a 0x16ec1198235106d) (w 0x5960cf87ae823f 0x2c3c0a88b1f0eb9 0x8642f782f9063a 0x1dfc094828d0a9e)))))) (q (q (q (q (q (w 0x5940fb812f04da 0x161c2f782fc82a3 0x7ec17b824082cb 0x4411c41a182ea) (w 0x219c403813f0466 0x1efc17a85bf0e6a 0x1d740d087c30f4a 0x7dc3bf828d0252)) (q (w 0x67c08e8151025e 0x4a2008c1e90f5e 0x67c136812f154e 0x384003411d8efe) (w 0x30042488323147e 0x409088b5002e 0x17c4146811d0eba 0x4a413682f9161e))) (q (q (w 0x60cf812f0efe 0x170439a88670231 0x1dfc0fb842d0f8a 0x63d780010022) (w 0x1a441128a65023d 0x1ee45e089ff1496 0x4a4146875d0116 0x298405281f7025e)) (q (w 0x1cd43d288671062 0x1efc3e282110096 0x1ebc00880010efe 0x5e401d400183d2) (w 0x88460a80b91396 0x421e819d144e 0x146c39d86690e66 0x1dbc2e0873510ce)))) (q (q (q (w 0x189c339877f1786 0x188c35286070c7a 0x1e12485670ad2 0x1dbc00382d71021) (w 0x2443fb40118efe 0x131c44383fb108e 0xee27585870f72 0x17bc138404b824e)) (q (w 0x5d45c6408b8b0e 0x10cc0d487b90f1e 0x88460a82cf1396 0x1e642b48a97030a) (w 0x1ccc3e2855f0116 0x1cfc30987350cee 0x2c2a048c7bf0b82 0xd1c1678623009e))) (q (q (w 0xdc40b287a50f32 0x10cc4ea87b90ce2 0x6143e28587182a 0x145c28c84c5027e) (w 0x1cfc43386770c26 0x2442e087350e66 0x4454b85430096 0x463bf80010f8a)) (q (w 0x1dba025c4dd12bd 0x4da048c77f12ae 0x6c41d18c1d0a62 0xb5c02882cb0eba) (w 0x5fc3118383136e 0x211c02584650f4a 0x27543dc84c709ba 0x63c2dd84330872))))) (q (q (q (q (w 0x14642628139027e 0x1cd4336867710ce 0x40488bad09d6 0x1cd443385970efe) (w 0x242052c0110b82 0x442e0873510ce 0x61c03f878e8123 0x10cc04b87b90eba)) (q (w 0x63c262813f0b76 0x165c5d688e30a32 0x1cec4ac873510ce 0x1cf437587330fae) (w 0x1efc04881850b82 0x1dfc000843d014a 0x29e41cf40118022 0x161c0c482190b6e))) (q (q (w 0x75c3ae407f8a86 0x19c2048c4330f7e 0x6ac065409793aa 0xb5c09d807a814b) (w 0x1ccc0c785bb0476 0x24fc26285670b82 0x1dbc3e188670cee 0x443bf8bc3107a)) (q (w 0x36c0db825880f7 0x211c034806f0f1e 0x10ec21c81c10f72 0x1fbc3eb85bb0866) (w 0x17b439d8733031e 0x1ec2e381d50f4a 0x4008877f0f86 0x1dfc0c7874680d3)))) (q (q (q (w 0x26dc2ac82ca80f7 0x15a4291868b0276 0xb8437f86750ace 0xd744e8869f059e) (w 0x1ee426384dd08ca 0x1ec2dd84330872 0x1e643bf84eb0ede 0x2e609387b880f7)) (q (w 0x145c1aa855f0a09 0x12fc19d8335042a 0x124531845108f2 0x11bc4338677047a) (w 0x7bc08d80ae8197 0x149c3c781530eaa 0x32c34086ff11fe 0x1bc1ae8221059e))) (q (q (w 0x1374237884708ca 0x1f0c3cc807b0172 0x17b400080110efe 0x1074106406980d2) (w 0xd745fa407b9756 0x1374065c46f08ca 0x170439d87ef0172 0x443bf87c300d2)) (q (w 0x1d0c13940698002 0x1e3c17c88b907b6 0x1fbc2cb80070162 0x10ec2dd87bf0e76) (w 0x10cc3dc85ef0872 0x1a43bf85c1031e 0x2a641ab8a0c800f 0x2fc312875d0092))))))))) (q (q (q (q (q (q (q (q (w 0x12d416b8051009e 0x19dc4318007018a 0x63c21987b90f7e 0x1a43bf85c10e6a) (w 0x159c31140078002 0x4fc03e89d506e6 0x19dc16788d503c6 0x1cec3f787090d1a)) (q (w 0x219c262873f0c26 0x1262e0818f0e6a 0x51409f80970411 0x44c0f1823b061a) (w 0x1c3cc804905b2 0x1efc0c784c50b76 0x219c33b87ef0c26 0x170439a873b0e7e))) (q (q (w 0x1e2cb877f00d2 0x306c379812d00bd 0x1a345d681a711c6 0x298439d89590e12) (w 0x170439a88670f8a 0x421e80070f7e 0x1f0c3bf80690022 0x16341ba40078022)) (q (w 0x462f682f901ca 0x3c0ad8a1f0a51 0x11bc3aa40498d96 0x7fc02d404f8142) (w 0x15d4073818280a3 0x16e1ed85e5006e 0x83c0d68be709d1 0x17e10c85ef0542)))) (q (q (q (w 0x617c82690001 0x1dfc00081f90f71 0x409780068003 0x1dfc09480068003) (w 0x1c3bf81f10002 0x1a64c78a828003 0xfcc01b87fb1849 0x137423783fb08ca)) (q (w 0x7a203ec7a70be2 0x7dc00340018002 0x69c0d740018002 0x600081e8800f) (w 0x53c4a440978462 0x160429140b18002 0xbcc0b087d114b6 0x10d43f38b19148a))) (q (q (w 0x1a443f787d7086e 0x171439a873b0e66 0x2baa05cc22700ee 0x2d40c940c585d6) (w 0x86c421805f1222 0x21d417c80a30bde 0x153c45840b58002 0x130c055871e81b7)) (q (w 0x54c1e985250aea 0xa5c17c8b171292 0x2b32070c0010bde 0x21d4055809507b6) (w 0x42f782f9162e 0x41568250812b 0x1418886d88157 0x81c07f80a11692))))) (q (q (q (q (w 0x211c07d82db042e 0x28c07685ef09ba 0x286237800100ce 0x86415581210319) (w 0x106402840e58002 0x14600082ad0242 0x25242f981d116d9 0x7d207dc00100ca)) (q (w 0x1f6423c8865120a 0x108c03285ed1732 0x308444140ff8002 0x17b426e8b9108ca) (w 0x44e00080fb090e 0x1d52067cba3019d 0x16a08cc11b08ee 0x464133411b85ca))) (q (q (w 0x13a08cc4dd0bda 0x362027c5ed00f6 0x83c03781eb0c22 0x420088750542) (w 0x119c23887ae80f7 0x49407c842d0e5a 0x210c3dc869105ba 0x2cd4048822701de)) (q (w 0x86410d80db0f1e 0x2c22048c0010bde 0xf4c0c0806101c2 0x42f78297162e) (w 0xb944c880c081b7 0x1f9421d84390aea 0x1e3c4e08939044e 0x2443b789a901b6)))) (q (q (q (w 0x219c33487ef0fae 0x171c39a873b0e66 0x1efc2f783050b2e 0x1ee3e1807b0eba) (w 0x1d1412b80730fa1 0xc402d4073844e 0x1cbc42181250e5a 0xc600085ef0556)) (q (w 0x344018813d0edd 0x1cc1728ba50bfe 0x89c34889cb0876 0x254055878f0eba) (w 0x1040e08ab50f72 0x20c43f787d7111e 0x1cd439d87330e7e 0x1ec3d287bf0b8a))) (q (q (w 0x3b421340318f86 0x46c039405b8002 0x1fbc3eb843b0382 0x1ccc56986911396) (w 0x171426e87350e76 0x7543d28a770f72 0x89c02d875d0bde 0x43e180a30f1e)) (q (w 0x1ee4050842680f7 0x89c02d875d0172 0x1ec00080a30f1e 0x1ee2018c7c30062) (w 0x10b41d680e301fa 0x153c03180170f5e 0x10202dc0010f7e 0x16c3d2814b028e)))))) (q (q (q (q (q (w 0x1f0c2e087351062 0x9f203dc0010062 0x11c41228a0f0dda 0x292048c0010532) (w 0x1e3c5958163032a 0x78c0448b0a812b 0x4e412282cd018a 0x8c14c851906e6)) (q (w 0x1c243f78613012a 0x1cfc0bd80f110ce 0x6cc2e187350e76 0x1efc3cc87c30b2e) (w 0xc41e5875d030a 0x1ee04b800100f6 0x2b02044c16b0001 0x1f2c50583c5007e))) (q (q (w 0x23840be8b031212 0x1ee40198433099a 0x1ccc447876f0f7e 0x42e0873d0dd6) (w 0x25602087a4807f 0x20c401f80b10112 0x1e642e081ed0e6a 0x34a050c07b0062)) (q (w 0x13b405f82d3019a 0x1bac08a816f09a2 0x5ec39f86130e7a 0xe40888692814b) (w 0x8a405d808101e6 0xdcc02980a5008e 0x26a40bd84550046 0x219c3df8597007e)))) (q (q (q (w 0x1bac32487350e12 0x2e8c39f86130e7a 0x1f5c4b9873b0fde 0x25c3b787c30e66) (w 0x84439987d718aa 0x1ec050875d0796 0xe601887990f86 0x2f0417a81230b85)) (q (w 0x3ec613805d0f5e 0xa0a01fc0010562 0xcd463783f90a1a 0xec400b893d0766) (w 0x17b4211854f0922 0x109a00bc0010562 0x1e9406f87b90226 0xfc3c78227002e))) (q (q (w 0x5e01c80310f86 0x1ee400a80b90f1d 0x70403940158eba 0x272c3f787d70876) (w 0x1cd439d87330d22 0x1e9411382e70b8a 0x1e6400a8119015e 0x1f0c00b875d0bda)) (q (w 0x33a00ac0390062 0x219c418868d0fde 0x1cec39e822d045e 0x1ee42e384270e6a) (w 0x5e07d8c270f5e 0x1ebc3dc80ff0225 0x1a1421684330fde 0x5c3c78c5500d6))))) (q (q (q (q (w 0x1dbc01c80310f32 0xe1a00bc7c3002a 0x1bc265826b0602 0x116c4c6848302a6) (w 0x33c52d87af0a4e 0x1fbc44780f71746 0x1cfc43388310d1a 0x1cd439d87330e7a)) (q (w 0x171c3c7822d045e 0x1ee421980b90f96 0x17b43cc84230232 0xfe3ae87c30ede) (w 0x1ee45fe80f70091 0x1b462a87af009e 0x1fbc0e487d70382 0x1cfc41886690d6a))) (q (q (w 0x23dc39a873b0e66 0x1e642cb803f0f4a 0x1dbc01c84eb0062 0x5c3ae87c3002a) (w 0x25244df8060802b 0x100417c8b171766 0x403282ad0106 0x5c055814a802f)) (q (w 0x1bc01240178f86 0xbd407188750112 0x1ccc4478001085a 0x84421684b10d8e) (w 0x5e3df80170f5e 0x1ee40998c0311c1 0xa6c04489490db2 0x1efc032806303da)))) (q (q (q (w 0x22401040258002 0x10b425880e3049e 0x1e643df80250f5e 0x25b40474021911e) (w 0x1bac01087a5032e 0x219c4ac86b50fde 0x1cd439d87330e7a 0x543e287bf0b82)) (q (w 0x5e00b87990f86 0x2c5c0a9857710bd 0x9600087c50f86 0x412018c33b11c5) (w 0x12bc12f809904ee 0xe3423880310896 0x1ee43c787bf0f8a 0x15b446f89688073))) (q (q (w 0x7f40a0810b1896 0x1e940cb813102fe 0x89c21d84390072 0x943c780e31522) (w 0x256439a88670f7e 0x223c3eb873b0fde 0x171c39e86eb0e66 0x149201cc7c30f8a)) (q (w 0x21fa01fc153034e 0x17fc0a986a906da 0x1040e98343162e 0x1ebc21687c301c6) (w 0x97c04f804d0002 0x10b425880870d8e 0x20c43df80390f5e 0x1bac399888f0e6a))))))) (q (q (q (q (q (q (w 0xe63e285c70e7a 0xcec09c809117d5 0x8c28b8519034e 0x17ec0e54041812e) (w 0x213c0e98071021a 0x2acc0be881306d2 0x1ee421988e1099a 0x1cd4433838d0082)) (q (w 0x1ccc447873b12b2 0x5ec21e873d0dd6 0x1f0c3df87c50b8e 0x5c3ae80390f32) (w 0x1c3d24041802a 0x1ad44ac87bf0082 0x171c39e86eb0e76 0xe43cc87c30f8a))) (q (q (w 0x1e00a80170eba 0x1c3c78227020d 0x1e643df87c50f86 0x5400b875d0072) (w 0x1c4c27f4007812e 0x8ac053825f09f6 0x1c3d7842d0962 0x184c01c87990796)) (q (w 0x1cf439f88310dd6 0x1efc3ae85c70e6a 0x1e00a80170f8a 0x4d200bc22714ed) (w 0xe600084010106 0x17c417c80431189 0x1060008121055a 0x1ee201ec1210079)))) (q (q (q (w 0x10401e878f002e 0x5340f640398072 0x89c213803d8002 0x5401c80890f1e) (w 0xcd45174043800e 0x13745c88b9908ca 0x145a023c00108f6 0x10b417a80e30046)) (q (w 0x170439a8867012e 0x10c02380238f5e 0xcec0044043800e 0x4e417188670a36) (w 0x17044a485f30e6a 0x124400a8039007a 0x352004c001000e 0x7c1698bcf0336))) (q (q (w 0x74c483822f003a 0x223c4098433008a 0x2564309801d812e 0x1cfc43388310d1a) (w 0x84439a873b0e66 0x13ac1c680090f5e 0x1f0c01c87990f8a 0x10c3dc8015000e)) (q (w 0x21ec14d88908013 0x1ee421987c301c6 0x1bc39d87ef0002 0x243d286af0b8e) (w 0x1f0c02187b90866 0x1e3c0ae8b188013 0x24440bb86890ede 0x2fd401485950e0e))))) (q (q (q (q (w 0x2cd41ae848f0bca 0x211c272846500de 0x17c426e84770f86 0x141c292401f8002) (w 0x1cec11387ef0f1e 0x69c00f85c5084e 0x251200fc0010f86 0xd74481873b0fde)) (q (w 0x137423b87c508ca 0x1f0c003801f0f32 0x7e004875d002a 0x8c26e80cb0f85) (w 0x7c2e3873b0fde 0x1e3a00fc015000e 0x10cc0128023882a 0x1f0c01f8b16804b))) (q (q (w 0x272452740298002 0x68a01cc36914b6 0xb940428a810672 0x9c0a9862b04d6) (w 0x31c4293871d00de 0x219c102803908b6 0x223c39d87ef0e6a 0x171c39f86130e66)) (q (w 0xb3461540278f86 0x296c033823f0336 0x8bc013876f017a 0x1fbc39981d31346) (w 0x171c39f86130e76 0x4241878f0f86 0x1ccc44788130866 0x3dc3e187c50b8e)))) (q (q (q (w 0x1ccc3eb88f10e7e 0x1d7401287990b8e 0xe400e87ae8073 0x20c434689590c26) (w 0x1cec399873f10ce 0x943cc85c70e6a 0x1f0c00384eb071a 0x7c3dc80150f8a)) (q (w 0x1bc52e40078012 0x10cc58b887502a6 0x5c3c7401d8002 0x1f0c5fe87b9003a) (w 0x1f0c01380bc802f 0x223c40986350f1e 0x1c403a80770fde 0x1abc39a873b0e66))) (q (q (w 0x1f1400b87990b8e 0x1d743dc8433002a 0x1c5fe87a50012 0x5ca003c01f0f86) (w 0x130c5b0810107ae 0x42c3829710ea 0x400d808a8013 0x2c5c10e8992802b)) (q (w 0x59200bc29705f2 0x10aa00dc5ef00fe 0x91c01b8005070a 0x1374443805115a6) (w 0x40c480a30b0e 0x42f88016800b 0x2a4619818a802f 0x301c452806f02a6)))))) (q (q (q (q (q (w 0x7600082971092 0x1344d4813d0375 0x93425888c7085a 0x1d743df87af112e) (w 0x24c04483e712be 0x170439a883110ce 0x7e00082b70ede 0x13340be83c50331)) (q (w 0x1e64081822f0f7e 0x2428b86910a32 0xadc3b780350a82 0x43dc843310ce) (w 0x1bc6414009812e 0x5e0008875002e 0x4c160869d0821 0x2b1c0b48691077e))) (q (q (w 0x18bc33286bd0c36 0xbac174802f0c12 0x184c39d86690e6a 0xf8c10285c10e7e) (w 0x12a406184a68027 0x10cc2668ab309de 0x285c1df88e2804b 0x4c1858a81004a)) (q (w 0x2fac102896707c6 0x243e280170f32 0x7c3dc843303a6 0x256444786eb0c26) (w 0x1cf439f88670d1a 0x170439a873b0e66 0x147c1c682b70ede 0x25c0008035049e)))) (q (q (q (w 0x9ac0738b768013 0x50c0b6806f0102 0x115412787bf0796 0x1dbc452875d001e) (w 0x4e000879916f2 0x7842328755057d 0x1ebc00985ed08de 0x7412188cb0bae)) (q (w 0xd4049805716f2 0x4e04b80010f4a 0x15740f383e90b09 0x1bc06c401d858a) (w 0xbe443a8b7b16c2 0xc2200fc001052e 0x2a6c31182d3021e 0x1d7400e801f0f32))) (q (q (w 0x17fc30189490e1e 0xcfc3d7822f0272 0x232c53b8519068e 0xd428f85970a2e) (w 0x10cc0e9888f0e12 0x1cfc30980130f72 0x219c39e86490dd6 0x1e942e087330e6a)) (q (w 0x7604b80010012 0x259c317817102ad 0x5c3cc82e9040a 0xb9407a8b790ede) (w 0x19a44ac824f0a3e 0x374399888f0e76 0x1ee4219801d0f8a 0x1bac39f86130026))))) (q (q (q (q (w 0x1cd4433873d0c92 0x243d280350b82 0x5a00fc0970002 0x2dac44c401787d6) (w 0x2de4439830100de 0x96000843302ea 0xb40f280ad022d 0x9c0b88168804f)) (q (w 0x181c31386570cca 0xb4c168830b0816 0x271c102896714a6 0x1e64012876f17d6) (w 0x743e2801f002e 0x1bac30980130f72 0x2564334888f0c92 0x1ccc39e873f10ce))) (q (q (w 0x1e942e087350e76 0x147c12780350012 0x10c43dc4009812e 0x4e3e585870866) (w 0x65407583cb0615 0x1efc59580e908ea 0xec3cc83af0016 0x150c54b801b1252)) (q (w 0x1ee42c385970a3e 0x184c39987d710ce 0x1a4421687af0e7e 0x43c782270e6a) (w 0x2b040aa825c8017 0x2cc1db8111036a 0x1d7400780b7099e 0xc1400280ab0f7e)))) (q (q (q (w 0x1ebc21d87a50b2e 0x642002c76f085a 0x275442387bf032a 0x23fc0ac815500de) (w 0x143cc83af1656 0x1ebc005876f1352 0x1f5c3758613085a 0x1a344e586910cd2)) (q (w 0x1ccc39e873f10ce 0x17043dc87350e76 0x147c2cb801314ee 0x1c004878f044e) (w 0x1e9c23087ae800b 0x4e5e6878e8017 0x1ebc02580310031 0x219c0038013085a))) (q (q (w 0x1e3c113800b0002 0x170439a80070012 0x9bc3dc400b800a 0x243c782270016) (w 0x2e2e08735000e 0x169c31581bd1725 0x310c5d6824d0386 0x1efc0cb81fd00d2)) (q (w 0x1a4421687af00fa 0x1cec4ac8735060a 0x1cf437587330fae 0x4e0c287c50b82) (w 0x59a00bc0090045 0x211c3df8bad0256 0x1bc00b842d0f5e 0x1e641d78b2b11fe)))))))) (q (q (q (q (w 0x89c28f81850026 0x1ccc3eb80090f1e 0x1cd4433800b0f4a 0x4e00380050b82) (w 0x3242bc8ba50591 0x2e443ae800f080a 0x2b0419d85ff136e 0x93447189a9027a)) (q (w 0x10e40bf87af175a 0x1dbc348842d0876 0x243c782270026 0x1cd43368867000e) (w 0x1ccc3eb873b12b2 0x1f142e0873d0c92 0x400587a5000a 0x1453b87b8800b))) (q (q (w 0x1c004878f044e 0x2b8c1ea8b90800b 0x1e00084751222 0x2004c22701bd) (w 0xa443b7400b828e 0x9ec3c7400f8f32 0x53400040138f32 0x1dbc14a875c802f)) (q (w 0x1e3c140875c8033 0x7613f876e8037 0x17c107835b07e9 0xdc0418011016a) (w 0x4600088b912ea 0x1bc00fcc870b7d 0x443a808d0082 0x2c3c43a8c010022)))) (q (w 0x4002826d05f2 0x1cec3f780288023 0x4410d83eb0b7e 0x94400040118002) (w 0x1e3c00487a48047 0x20c01187c30f72 0x4008800504da 0x2600880050036)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,180),(1,67707963429699097655279797),(2,991288),(3,968391030826410137),(4,1035945025236967545),(5,968391030759301273),(6,583959936064060398752374555340810178191433),(7,105564391546937),(8,106115154387065),(9,105565331071033),(10,1085494518085066921),(11,123709353697433),(12,92369178271801),(13,100065759666233),(14,100066833408057),(15,123159664599062),(16,4650267581515538095675385362867787360833052785),(18,1540358078436024407),(21,8892344063957363138713),(25,596756620435286349638521528429),(42,53332018798642),(44,1085494517078352041),(45,113950150838239158055805081),(60,103373967760934041400229922),(65,905329640121639065),(74,186932010844360),(75,53),(77,15385413319316709457988),(99,7583998029),(107,59485042134799065913305260091915829271),(114,1085491218207809689),(132,1860200506820542530),(154,8301904128514842755225),(164,290369687059339975314386790166965020855831971171180578),(166,1013427026294808729),(175,188022327468105),(227,132506654793897),(233,27716632611),(244,120),(264,376),(294,1966116),(301,131946898817079),(347,1040442027123581097),(369,13758890173),(378,13422469189),(761,959370087005331609),(803,8302003207706644914329),(858,3481929),(885,3514721),(941,886472674627851054566368518217),(1015,3481959),(1035,13209409044479287640143),(1048,3416405),(1075,3416421),(1082,106115154485398),(1095,3383639),(1156,8121057316),(1188,959367338091905177),(1196,3481969),(1409,8121057348),(1447,121508921319589),(1494,1966189),(1504,14363033683),(1506,12618608891992795234386),(1549,1914091971288031279),(1602,188031522488342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x3214266806f0019 0x1f143dc87a50f7e 0x16fc399873d111e 0x20c0328017000e) (w 0x2400a800504da 0x44002801b0002 0x1efc1138054800f 0x3943d7878f0f4a)) (q (w 0x404180070022 0xbd4216825a8013 0x1c00887af0f1e 0x6c00080090106) (w 0x7a003c0050022 0x21d409a806f011a 0x40038005003a 0x1e00380050032))) (q (q (w 0x26003805b0421 0x1fbc37580210f89 0x1cec399873d12b2 0xadc00485bf0e6a) (w 0x2422004c001000e 0xd5419a80590066 0x4e41718b4f0006 0x1c4a485f30016)) (q (w 0x252001c0010012 0x2e2df87351062 0x932001c0090006 0x400189490272) (w 0x522001c0090016 0x306c1a180790212 0x205c5d68b030a32 0x25643f7888f03a6)))) (q (q (q (w 0x1cd439d873310ce 0x1f143dc87c3018e 0xac3cc87af0422 0x13ac003838d056e) (w 0xc0a686471782 0x116a004c001012e 0x1bfc5e2815f01ae 0xbd41b3809b0d9a)) (q (w 0x1ebc3d287b90f86 0x274002826d038e 0x245e0824f030a 0x40018647029a) (w 0x1d6c01287c28017 0x1ebc3e287a50f72 0x219c35a87ef111e 0x16fc39a873b0e66))) (q (w 0x53432380090016 0x1c00980010006 0x1c0074001800a 0x1d72000c0050002) (w 0x1c00287990526 0x1e90002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h45 h50 h52 h58 h59 h61 h62 h63 h64 h114 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u29 := (R (R (R Z4088 u62 62) u93 93) u126 126)
  have u53 := (R (R (R Z4160 u62 62) u117 117) u126 126)
  have u49 := (R u57 (R u53 (R u50 Z2493 50) 53) 57)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1176,Z2013,Z3320⟩,⟨(R Z500 u3 3),Z1385,Z2259,Z3574⟩,⟨(R u71 Z730 71),(R u127 Z1579 127),Z2468,Z3787⟩,⟨(R Z947 u67 67),Z1784,(R u53 Z2818 53),Z4064⟩⟩,⟨⟨(R u6 Z263 6),(R u57 (R u29 Z1223 29) 57),Z2051,Z3373⟩,⟨Z529,Z1407,(R u45 Z2283 45),Z3632⟩,⟨Z784,Z1635,Z2613,Z3831⟩,⟨Z985,Z1830,(R Z2882 u52 52),Z4107⟩⟩,⟨⟨Z391,(R Z1295 u58 58),(R (R Z2138 u44 44) u58 58),Z3425⟩,⟨(R u45 (R u29 Z596 29) 45),(R u29 Z1429 29),Z2368,Z3708⟩,⟨Z856,(R u50 Z1699 50),Z2679,Z3866⟩,⟨(R u6 Z1073 6),(R u6 Z1920 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4154⟩⟩,⟨⟨Z457,Z1365,Z2205,Z3500⟩,⟨(R u70 Z676 70),(R (R Z1530 u93 93) u126 126),(R u127 Z2416 127),Z3756⟩,⟨Z913,Z1749,(R u53 (R u50 Z2754 50) 53),Z4033⟩,⟨(R u7 Z1120 7),(R u7 Z1967 7),(R u127 (R u125 Z3252 125) 127),(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1186 u8 8),Z2022,Z3328⟩,⟨Z506,Z1389,Z2263,Z3579⟩,⟨Z745,(R Z1610 u64 64),Z2482,Z3803⟩,⟨Z959,(R Z1795 u67 67),Z2838,Z4069⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1231 57),(R Z2061 u72 72),Z3380⟩,⟨(R Z551 u44 44),Z1411,(R (R u45 Z2299 45) u61 61),Z3644⟩,⟨(R Z790 u72 72),Z1639,(R (R Z2619 u52 52) u59 59),Z3837⟩,⟨Z1000,Z1839,Z2886,Z4115⟩⟩,⟨⟨Z421,(R (R Z1319 u89 89) u122 122),Z2156,Z3437⟩,⟨(R u6 Z647 6),(R (R u29 Z1451 29) u61 61),(R (R Z2380 u109 109) u126 126),Z3715⟩,⟨(R Z866 u2 2),(R u50 Z1707 50),Z2683,Z4015⟩,⟨Z1079,(R u6 Z1925 6),Z3096,Z1079⟩⟩,⟨⟨(R Z468 u66 66),(R Z1373 u123 123),(R (R Z2220 u105 105) u123 123),Z3512⟩,⟨(R u7 Z691 7),(R u29 Z1536 29),(R Z2430 u109 109),Z3761⟩,⟨(R Z924 u3 3),Z1760,(R u53 (R u50 Z2760 50) 53),Z4038⟩,⟨(R u71 Z1142 71),(R u7 Z1977 7),(R u127 Z3296 127),(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1198,(R Z2033 u8 8),Z3337⟩,⟨Z513,Z1393,Z2267,Z3596⟩,⟨Z752,Z1620,Z2486,Z3821⟩,⟨(R Z975 u52 52),Z1803,(R u127 Z2849 127),Z4090⟩⟩,⟨⟨(R u71 Z311 71),Z1269,(R u57 Z2074 57),Z3386⟩,⟨Z556,Z1415,(R u45 Z2330 45),Z3653⟩,⟨(R Z814 u49 49),(R u1 Z1653 1),Z2630,Z3854⟩,⟨Z1004,Z1850,Z2906,Z4124⟩⟩,⟨⟨Z433,Z1330,(R (R Z2167 u105 105) u122 122),Z3463⟩,⟨(R u6 Z653 6),(R u29 Z1483 29),(R u45 Z2386 45),Z3721⟩,⟨(R (R Z896 u66 66) u114 114),Z1721,Z2693,Z4020⟩,⟨(R u70 Z1100 70),(R u70 Z1946 70),(R (R Z3101 u122 122) u123 123),(R u70 Z1100 70)⟩⟩,⟨⟨Z478,Z1377,Z2251,Z3547⟩,⟨(R u7 Z703 7),(R u29 Z1545 29),(R (R Z2456 u44 44) u64 64),Z3775⟩,⟨Z929,(R Z1772 u3 3),(R (R (R Z2801 u114 114) u117 117) u126 126),Z4048⟩,⟨(R u71 Z1153 71),(R u71 Z1993 71),(R u127 Z3300 127),(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1207,Z2042,Z3352⟩,⟨(R Z522 u67 67),Z1403,Z2274,Z3617⟩,⟨Z771,Z1627,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3827⟩,⟨Z979,(R (R Z1823 u44 44) u52 52),Z2862,(R (R Z4100 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z370 1),Z1283,(R u57 (R u45 Z2081 45) 57),Z3413⟩,⟨Z577,Z1419,(R u45 Z2336 45),Z3689⟩,⟨Z845,(R (R Z1687 u105 105) u113 113),(R Z2643 u113 113),Z3861⟩,⟨(R u53 (R u29 Z1022 29) 53),(R u53 (R u45 Z1869 45) 53),Z2911,(R (R Z4130 u62 62) u126 126)⟩⟩,⟨⟨(R Z443 u2 2),(R Z1346 u59 59),(R (R Z2193 u44 44) u59 59),Z3477⟩,⟨(R u70 Z668 70),Z1493,(R u45 Z2395 45),Z3735⟩,⟨Z903,(R (R Z1744 u66 66) u114 114),(R u53 Z2704 53),Z4026⟩,⟨Z1110,(R u70 Z1951 70),(R u127 (R u125 Z3240 125) 127),Z1110⟩⟩,⟨⟨Z487,Z1381,Z2255,Z3568⟩,⟨(R u71 Z717 71),(R u127 Z1567 127),(R (R Z2460 u44 44) u64 64),Z3782⟩,⟨Z937,Z1777,(R u53 Z2809 53),Z4053⟩,⟨Z1168,(R u71 Z2002 71),Z3310,Z1168⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1178,Z2016,Z3321⟩,⟨Z501,Z1386,Z2260,Z3575⟩,⟨(R u71 Z732 71),(R Z1581 u93 93),Z2469,Z3789⟩,⟨(R Z950 u67 67),Z1786,(R u53 Z2819 53),Z4065⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z1225 57),Z2054,Z3375⟩,⟨Z530,Z1408,(R u45 Z2285 45),Z3633⟩,⟨(R Z786 u72 72),Z1636,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3832⟩,⟨Z986,Z1831,(R Z2883 u64 64),Z4109⟩⟩,⟨⟨(R u65 Z396 65),Z1312,(R (R Z2140 u44 44) u58 58),Z3427⟩,⟨(R u45 (R u29 Z599 29) 45),(R u29 Z1433 29),(R (R Z2376 u109 109) u126 126),Z3710⟩,⟨(R u50 Z858 50),(R u50 Z1701 50),Z2680,Z3868⟩,⟨(R u6 Z1074 6),(R u6 Z1921 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z4156 u62 62) u126 126)⟩⟩,⟨⟨Z459,(R (R Z1370 u89 89) u123 123),Z2214,Z3501⟩,⟨(R u70 Z677 70),(R (R Z1531 u93 93) u126 126),(R u127 Z2418 127),Z3758⟩,⟨Z916,Z1751,(R u53 Z2756 53),Z4035⟩,⟨(R u7 Z1127 7),(R u7 Z1968 7),(R u127 (R u125 Z3253 125) 127),(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1187 u8 8),Z2023,Z3331⟩,⟨Z507,Z1390,Z2264,Z3589⟩,⟨Z746,(R Z1612 u64 64),Z2483,Z3805⟩,⟨Z962,(R Z1798 u67 67),Z2839,Z4071⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z1232 57),(R u57 Z2067 57),Z3382⟩,⟨(R Z552 u44 44),Z1412,(R (R u45 Z2300 45) u61 61),Z3645⟩,⟨(R u1 Z795 1),Z1640,(R (R Z2620 u49 49) u59 59),Z3839⟩,⟨Z1001,Z1847,Z2891,Z4117⟩⟩,⟨⟨Z424,(R (R Z1320 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),Z3439⟩,⟨(R u6 Z648 6),(R (R u29 Z1453 29) u61 61),Z2382,Z3716⟩,⟨Z873,(R u50 Z1710 50),Z2690,Z4016⟩,⟨(R u70 Z1095 70),(R u70 Z1935 70),Z3098,(R u70 Z1095 70)⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1374 u89 89) u123 123),(R Z2221 u123 123),Z3515⟩,⟨(R u7 Z694 7),(R u29 Z1537 29),Z2435,Z3762⟩,⟨Z925,Z1763,(R u50 Z2765 50),Z4040⟩,⟨(R u71 Z1144 71),(R u7 Z1978 7),(R u127 Z3297 127),(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1200,(R Z2034 u8 8),Z3339⟩,⟨Z516,Z1394,Z2268,Z3613⟩,⟨Z755,Z1621,Z2487,Z3823⟩,⟨(R Z976 u52 52),Z1806,(R u127 Z2850 127),Z4091⟩⟩,⟨⟨(R u71 Z312 71),Z1271,(R u57 (R u45 Z2076 45) 57),Z3388⟩,⟨Z559,Z1416,(R u45 Z2331 45),Z3654⟩,⟨(R u65 Z821 65),(R Z1661 u49 49),Z2639,Z3858⟩,⟨Z1005,Z1851,Z2907,Z4126⟩⟩,⟨⟨Z434,Z1343,(R (R Z2168 u105 105) u122 122),Z3467⟩,⟨Z656,(R u29 Z1484 29),Z2387,Z3722⟩,⟨Z898,Z1730,(R Z2696 u114 114),Z4021⟩,⟨(R u70 Z1102 70),(R u70 Z1947 70),(R (R Z3102 u122 122) u123 123),(R u70 Z1102 70)⟩⟩,⟨⟨Z480,Z1378,Z2252,Z3550⟩,⟨(R u7 Z704 7),(R u29 Z1546 29),(R Z2457 u44 44),Z3776⟩,⟨Z931,Z1773,(R (R (R Z2804 u114 114) u117 117) u126 126),Z4050⟩,⟨(R u71 Z1155 71),(R u71 Z1994 71),Z3307,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1210 u72 72),Z2043,Z3353⟩,⟨(R Z526 u67 67),Z1404,(R u45 Z2277 45),Z3619⟩,⟨Z772,Z1629,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3828⟩,⟨Z981,(R (R Z1824 u44 44) u52 52),Z2869,Z4102⟩⟩,⟨⟨(R u1 Z377 1),(R Z1291 u58 58),(R u57 (R u45 Z2083 45) 57),Z3415⟩,⟨Z578,Z1420,Z2340,Z3690⟩,⟨Z847,Z1693,(R (R Z2644 u113 113) u123 123),Z3862⟩,⟨(R u6 Z1063 6),(R (R (R Z1902 u69 69) u109 109) u117 117),(R u57 Z2928 57),Z4143⟩⟩,⟨⟨(R Z446 u2 2),(R Z1348 u59 59),(R (R Z2194 u44 44) u59 59),Z3486⟩,⟨(R u70 Z670 70),Z1518,Z2413,Z3737⟩,⟨Z905,(R (R Z1745 u66 66) u114 114),(R (R u53 (R Z2721 u49 49) 53) u61 61),Z4028⟩,⟨(R u7 Z1113 7),Z1952,(R u127 (R u125 Z3241 125) 127),(R u7 Z1113 7)⟩⟩,⟨⟨Z493,Z1382,Z2256,Z3569⟩,⟨(R u71 Z720 71),(R u127 Z1569 127),(R (R Z2461 u44 44) u64 64),Z3783⟩,⟨Z939,Z1778,(R u53 Z2810 53),Z4055⟩,⟨Z1170,(R u71 Z2003 71),Z3317,Z1170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1181,Z2017,Z3323⟩,⟨Z503,Z1387,Z2261,Z3577⟩,⟨Z735,Z1587,Z2470,Z3791⟩,⟨Z951,Z1789,(R Z2831 u63 63),Z4066⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1226 57),(R Z2059 u72 72),Z3376⟩,⟨Z532,Z1409,(R u45 Z2289 45),Z3635⟩,⟨(R Z787 u72 72),Z1637,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3833⟩,⟨Z998,Z1835,(R (R Z2884 u52 52) u64 64),(R (R Z4111 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1317 u89 89) u122 122),(R (R Z2141 u44 44) u58 58),Z3430⟩,⟨Z633,(R u29 Z1439 29),(R (R Z2378 u109 109) u126 126),Z3712⟩,⟨(R u50 Z860 50),Z1704,Z2681,Z3875⟩,⟨(R u6 Z1076 6),(R u6 Z1923 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z4163 u62 62) u126 126)⟩⟩,⟨⟨Z463,(R (R Z1371 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),Z3505⟩,⟨(R u70 Z679 70),Z1534,(R u127 Z2425 127),Z3759⟩,⟨(R Z919 u3 3),Z1752,(R u53 Z2757 53),Z4036⟩,⟨(R u7 Z1129 7),(R u7 Z1971 7),(R u127 (R Z3262 u123 123) 127),(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨Z141,Z1194,Z2025,Z3333⟩,⟨Z510,Z1391,Z2265,Z3591⟩,⟨Z749,(R Z1613 u64 64),Z2484,Z3806⟩,⟨Z965,Z1799,(R u127 Z2840 127),Z4073⟩⟩,⟨⟨(R u7 Z295 7),(R u57 (R u29 Z1234 29) 57),(R u57 (R u45 Z2070 45) 57),Z3384⟩,⟨(R Z553 u44 44),Z1413,(R (R u45 Z2302 45) u61 61),Z3651⟩,⟨(R u1 Z798 1),(R u1 Z1644 1),Z2626,Z3840⟩,⟨Z1002,Z1848,Z2892,Z4120⟩⟩,⟨⟨Z425,(R Z1321 u122 122),(R Z2165 u105 105),Z3454⟩,⟨(R u6 Z650 6),Z1481,(R u45 Z2383 45),Z3718⟩,⟨Z882,(R Z1715 u2 2),Z2691,Z4017⟩,⟨(R u70 Z1097 70),(R u70 Z1941 70),(R (R Z3099 u122 122) u123 123),(R u70 Z1097 70)⟩⟩,⟨⟨(R Z472 u66 66),Z1375,(R (R Z2222 u105 105) u123 123),Z3531⟩,⟨(R u7 Z695 7),Z1539,Z2437,Z3763⟩,⟨Z926,(R Z1768 u3 3),(R u50 Z2766 50),Z4044⟩,⟨(R u71 Z1146 71),(R u71 Z1988 71),(R u127 Z3298 127),(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1202,(R Z2035 u8 8),Z3341⟩,⟨Z519,Z1395,Z2269,Z3614⟩,⟨Z758,Z1624,(R u50 Z2560 50),Z3824⟩,⟨(R Z977 u52 52),Z1812,(R Z2855 u117 117),Z4092⟩⟩,⟨⟨(R u71 Z313 71),Z1272,(R u57 Z2078 57),Z3390⟩,⟨Z560,Z1417,(R u45 Z2333 45),Z3656⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),(R (R Z2641 u113 113) u123 123),Z3859⟩,⟨(R u53 (R u29 Z1013 29) 53),(R u53 (R u45 Z1860 45) 53),Z2909,Z4128⟩⟩,⟨⟨Z437,(R Z1344 u59 59),Z2170,Z3469⟩,⟨(R u70 Z664 70),(R u29 Z1486 29),Z2389,Z3724⟩,⟨Z900,(R (R Z1742 u66 66) u114 114),(R Z2697 u114 114),Z4022⟩,⟨(R u70 Z1103 70),(R u70 Z1949 70),(R Z3103 u123 123),(R u70 Z1103 70)⟩⟩,⟨⟨Z481,Z1379,Z2253,Z3563⟩,⟨(R u7 Z706 7),Z1565,(R (R Z2458 u44 44) u64 64),Z3778⟩,⟨Z933,Z1774,Z2806,Z4051⟩,⟨(R u71 Z1156 71),(R u71 Z1999 71),Z3308,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1212 u72 72),Z2045,Z3359⟩,⟨Z527,Z1405,(R u45 Z2278 45),Z3620⟩,⟨Z775,Z1633,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3829⟩,⟨Z982,(R (R Z1825 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z4103⟩⟩,⟨⟨(R u1 Z379 1),(R Z1292 u58 58),Z2117,Z3417⟩,⟨Z579,Z1421,Z2342,Z3696⟩,⟨(R u50 Z849 50),Z1695,(R (R Z2646 u113 113) u123 123),Z3863⟩,⟨(R u6 Z1069 6),(R u6 Z1912 6),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4144⟩⟩,⟨⟨Z450,Z1354,Z2201,Z3488⟩,⟨(R u70 Z673 70),Z1519,(R u127 Z2414 127),Z3738⟩,⟨Z907,Z1746,(R (R u53 (R Z2722 u49 49) 53) u61 61),(R (R Z4030 u62 62) u126 126)⟩,⟨(R u7 Z1116 7),Z1958,(R u127 Z3245 127),(R u7 Z1116 7)⟩⟩,⟨⟨(R Z495 u3 3),Z1383,Z2257,Z3570⟩,⟨(R u71 Z721 71),(R u127 Z1570 127),Z2465,Z3784⟩,⟨Z942,Z1780,Z2812,Z4059⟩,⟨Z1172,(R u71 Z2004 71),Z3318,Z1172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1184 u8 8),Z2019,Z3327⟩,⟨Z504,Z1388,Z2262,Z3578⟩,⟨Z739,(R Z1609 u64 64),Z2477,Z3792⟩,⟨Z953,(R Z1794 u67 67),(R u127 Z2837 127),Z4067⟩⟩,⟨⟨(R u70 Z278 70),(R u57 (R u29 Z1229 29) 57),(R Z2060 u72 72),Z3378⟩,⟨(R Z550 u44 44),Z1410,(R (R u45 Z2297 45) u61 61),Z3641⟩,⟨(R Z789 u72 72),Z1638,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3835⟩,⟨Z999,Z1837,(R (R Z2885 u52 52) u64 64),Z4113⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z1318 u89 89) u122 122),(R (R Z2143 u44 44) u58 58),Z3433⟩,⟨(R u6 Z644 6),(R (R u29 Z1450 29) u61 61),(R (R Z2379 u109 109) u126 126),Z3713⟩,⟨(R u50 Z863 50),(R u50 Z1705 50),Z2682,Z3881⟩,⟨(R u6 Z1077 6),(R u6 Z1924 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R Z4165 u62 62) u126 126)⟩⟩,⟨⟨Z466,(R (R Z1372 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),Z3510⟩,⟨Z686,(R u29 Z1535 29),(R u127 Z2427 127),Z3760⟩,⟨(R Z921 u3 3),Z1754,(R u53 (R u50 Z2759 50) 53),Z4037⟩,⟨(R u7 Z1130 7),(R u7 Z1976 7),(R u127 Z3295 127),(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨Z161,Z1196,Z2028,Z3335⟩,⟨Z512,Z1392,Z2266,Z3593⟩,⟨Z751,Z1619,Z2485,Z3820⟩,⟨(R Z973 u52 52),Z1800,(R u127 Z2841 127),(R (R Z4075 u62 62) u126 126)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 (R u29 Z1235 29) 57),(R u57 Z2072 57),Z3385⟩,⟨Z554,Z1414,Z2329,Z3652⟩,⟨(R u1 Z806 1),(R u1 Z1647 1),Z2627,Z3841⟩,⟨Z1003,Z1849,Z2895,(R (R Z4121 u62 62) u126 126)⟩⟩,⟨⟨Z431,Z1322,(R (R Z2166 u105 105) u122 122),Z3456⟩,⟨(R u6 Z651 6),(R u29 Z1482 29),(R u45 Z2384 45),Z3719⟩,⟨(R (R Z894 u66 66) u114 114),Z1720,Z2692,Z4019⟩,⟨(R u70 Z1099 70),(R u70 Z1944 70),(R (R Z3100 u122 122) u123 123),(R u70 Z1099 70)⟩⟩,⟨⟨Z474,Z1376,Z2250,Z3545⟩,⟨(R u7 Z697 7),Z1540,Z2450,Z3764⟩,⟨Z928,(R Z1769 u3 3),(R (R (R Z2800 u114 114) u117 117) u126 126),(R (R Z4046 u62 62) u126 126)⟩,⟨(R u71 Z1150 71),(R u71 Z1991 71),(R u127 Z3299 127),(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨Z187,Z1204,Z2038,Z3351⟩,⟨(R Z521 u67 67),Z1402,Z2271,Z3616⟩,⟨(R Z761 u8 8),Z1626,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3826⟩,⟨Z978,(R (R Z1820 u44 44) u52 52),Z2859,Z4096⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1277,(R u57 Z2080 57),Z3407⟩,⟨Z574,Z1418,(R u45 Z2334 45),Z3658⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123),Z3860⟩,⟨(R u53 (R u29 Z1019 29) 53),(R u53 (R u45 Z1866 45) 53),Z2910,Z4129⟩⟩,⟨⟨Z440,(R Z1345 u59 59),(R (R Z2191 u44 44) u59 59),Z3472⟩,⟨(R u70 Z667 70),(R u29 Z1487 29),(R u45 Z2393 45),Z3733⟩,⟨Z902,(R (R Z1743 u66 66) u114 114),(R Z2699 u114 114),Z4024⟩,⟨Z1105,(R u70 Z1950 70),(R u127 (R u125 Z3239 125) 127),Z1105⟩⟩,⟨⟨Z484,Z1380,Z2254,Z3564⟩,⟨Z709,Z1566,(R Z2459 u64 64),Z3780⟩,⟨Z935,Z1775,(R u53 Z2807 53),Z4052⟩,⟨Z1163,(R u71 Z2000 71),Z3309,Z1163⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z1220 57),Z2048,Z3372⟩,⟨Z528,Z1406,(R u45 Z2281 45),Z3629⟩,⟨Z777,Z1634,Z2594,Z3830⟩,⟨Z984,Z1828,(R (R Z2881 u52 52) u64 64),Z4105⟩⟩,⟨⟨(R u1 Z382 1),(R Z1293 u58 58),Z2126,Z3424⟩,⟨(R u45 (R u29 Z590 29) 45),Z1422,Z2366,Z3707⟩,⟨(R u50 Z854 50),(R u50 Z1696 50),Z2678,Z3864⟩,⟨(R u6 Z1071 6),(R u6 Z1918 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4145 u62 62) u126 126)⟩⟩,⟨⟨Z451,Z1356,Z2203,Z3491⟩,⟨(R u70 Z674 70),(R (R Z1529 u93 93) u126 126),Z2415,Z3739⟩,⟨Z911,Z1748,Z2753,Z4032⟩,⟨(R u7 Z1118 7),(R u7 Z1965 7),(R u127 (R u125 Z3251 125) 127),(R u7 Z1118 7)⟩⟩,⟨⟨(R Z496 u3 3),Z1384,Z2258,Z3572⟩,⟨(R u71 Z729 71),(R u127 Z1578 127),Z2466,Z3786⟩,⟨(R Z945 u67 67),Z1783,Z2813,(R (R Z4061 u62 62) u126 126)⟩,⟨Z1174,Z2011,Z3319,Z1174⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
